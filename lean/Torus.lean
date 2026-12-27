import SixGrid

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

def profile (A : Finset Site) (t : Shape) : ℝ := mass A shape t / (A.card:ℝ)
def miss (A : Finset Site) := 1 - profile A allThree

theorem raw_signed (A : Finset Site) (T : Finset Shape) :
    diff reverse T (mass A shape) ≤ ((A.card:ℝ)-mass A shape allThree)^2 := by
  rw [opposite_mass]
  exact mass_cut torus_flip _ _

theorem profile_eq (A : Finset Site) (h : A.Nonempty) (t : Shape) :
    mass A shape t = (A.card:ℝ)*profile A t := by
  have c : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr h
  rw [profile,mul_div_cancel₀ _ c.ne']

theorem diff_eq (A : Finset Site) (h : A.Nonempty) (T : Finset Shape) :
    diff reverse T (mass A shape) = (A.card:ℝ)*diff reverse T (profile A) := by
  have c : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr h
  unfold diff
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [profile_eq A h i,profile_eq A h (reverse i),← mul_sub]
  by_cases e : 0 ≤ profile A i - profile A (reverse i)
  · rw [max_eq_right e,max_eq_right (mul_nonneg c.le e)]
  · rw [max_eq_left (le_of_not_ge e),mul_zero,max_eq_left
      (mul_nonpos_of_nonneg_of_nonpos c.le (le_of_not_ge e))]

theorem torus_anti (A : Finset Site) (h : A.Nonempty) (T : Finset Shape) :
    diff reverse T (profile A) ≤ (A.card:ℝ)*(miss A)^2 := by
  have c : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr h
  have u := raw_signed A T
  rw [diff_eq A h T,profile_eq A h allThree] at u
  apply (mul_le_mul_iff_right₀ c).mp
  unfold miss
  linarith only [u]

theorem segment (A : Finset Site) (h : A.Nonempty) (T : Finset Shape) (L U : ℝ)
    (lo : L ≤ miss A) (hi : miss A ≤ U) :
    diff reverse T (profile A) ≤ (A.card:ℝ)*((L+U)*miss A-L*U) := by
  apply (torus_anti A h T).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

#print axioms PhaseSix.raw_signed
#print axioms PhaseSix.profile_eq
#print axioms PhaseSix.diff_eq
#print axioms PhaseSix.torus_anti
#print axioms PhaseSix.segment
