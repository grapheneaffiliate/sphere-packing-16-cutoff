import Drop

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

/-- The first kernel bounds the number of sites that lack their mate. -/
theorem from_first (p : I → I) (A : Finset I) (K : I → I → ℝ)
    (a b c price h : ℝ) (bp : 0 < b)
    (budget : (A.card:ℝ)*(a+b+price-c*A.card) ≤ h*b)
    (pay : -(price*A.card) ≤ total A K)
    (pt : ∀ x ∈ A, ∀ y ∈ A, K x y ≤ bound p a b c x y) :
    ((leftover p A).card:ℝ) ≤ h := by
  have t := (total_le A K _ pt)
  rw [total_bound] at t
  rw [← split_size]
  apply (mul_le_mul_iff_left₀ bp).mp
  linarith only [budget,pay,t]

/-- Subtract the diagonal and opposite terms before pairing the second kernel. -/
def residue (K : I → I → ℝ) (p : I → I) (a b c : ℝ) (x y : I) :=
  K x y - bound p a b c x y

theorem total_residue (K : I → I → ℝ) (p : I → I) (A : Finset I) (a b c : ℝ) :
    total A (residue K p a b c) = total A K -
      (a*(A.card:ℝ)+b*(paired p A).card-c*(A.card:ℝ)^2) := by
  rw [← total_bound A p a b c]
  simp only [total,residue,sum_sub_distrib]

theorem from_second {p : I → I} (inv : Function.Involutive p) (A : Finset I)
    (hn : A.Nonempty) (K : I → I → ℝ)
    (a b c price h r : ℝ) (rp : 0 ≤ r)
    (budget : a+b+price < c*A.card) (cost : r*h ≤ b)
    (size : ((leftover p A).card:ℝ) ≤ h)
    (pay : -(price*A.card) ≤ total A K)
    (h1 : ∀ x ∈ A, ∀ y ∈ A, p x ∈ A →
      residue K p a b c x y + residue K p a b c (p x) y ≤ 0)
    (h2 : ∀ x ∈ A, ∀ y ∈ A, p y ∈ A →
      residue K p a b c x y + residue K p a b c x (p y) ≤ 0)
    (hi : ∀ x ∈ A, ∀ y ∈ A, residue K p a b c x y ≤ r) : False := by
  have u := charge_leftover inv A _ r h1 h2 hi
  rw [total_residue] at u
  have d : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr hn
  have e := (mul_le_mul_of_nonneg_left size rp).trans cost
  have w := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) (leftover p A).card)
  have f : total A K - (a*A.card+b*(paired p A).card-c*(A.card:ℝ)^2)
      ≤ b * ((leftover p A).card:ℝ) := by
    rw [pow_two ((leftover p A).card:ℝ),← mul_assoc r] at u
    exact u.trans w
  rw [← split_size] at f
  linarith only [f,pay,mul_lt_mul_of_pos_left budget d]

#print axioms PhaseSix.from_first
#print axioms PhaseSix.total_residue
#print axioms PhaseSix.from_second
