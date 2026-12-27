import SmallBalls
import Prices

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

def radix : ℤ := 2^152

structure Kernel where
  q : Polynomial
  c : ℕ

def price (k : Kernel) := 32*(k.c:ℤ)
def entry (k : Kernel) (t : Form) :=
  transformed radix 4623 k.q t - (k.c:ℤ) * (hits t:ℤ)
def func (k : Kernel) (x y : Site) : ℝ := entry k (hist x y)
def light (k : Kernel) := 2*(weight k.q * 6^16) < radix

theorem hit_total (A : Finset Site) (h : Separates A) :
    total A (fun x y => (hits (hist x y):ℝ)) ≤ 32 * (A.card:ℝ) := by
  calc
    _ ≤ ∑ _ ∈ A, (32:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      dsimp only
      exact_mod_cast charge_bound A h x
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem paid (A : Finset Site) (h : Separates A) (k : Kernel) (hk : light k) :
    -((price k:ℝ) * (A.card:ℝ)) ≤ total A (func k) := by
  have t := psd_certificate radix (by decide +kernel) 4623 k.q hk A
  have e := mul_le_mul_of_nonneg_left (hit_total A h) (Nat.cast_nonneg (α:=ℝ) k.c)
  simp only [total] at e t
  simp only [total,func,price,entry,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Int.cast_ofNat,sum_sub_distrib,← mul_sum]
  linarith only [t,e]

def Short (cut : ℕ) (A : Finset Site) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    distance x y=24 ∨ distance x y=36 ∨ cut<distance x y

def permit (cut : ℕ) (t : Form) :=
  t.a==16 || distOf t==24 || distOf t==36 || decide (cut<distOf t)

theorem permitted {A : Finset Site} {cut : ℕ} (h : Short cut A) {x y : Site}
    (hx : x ∈ A) (hy : y ∈ A) : permit cut (hist x y)=true := by
  simp only [permit,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,diagonal,oriented]
  by_cases e : x=y
  · exact .inl (.inl (.inl e))
  · rcases h x hx y hy e with a|a|a
    · exact .inl (.inl (.inr a))
    · exact .inl (.inr a)
    · exact .inr a

theorem short_subset {A B : Finset Site} {cut : ℕ} (h : Short cut A) (s : B ⊆ A) :
    Short cut B := fun x hx y hy => h x (s hx) y (s hy)

theorem separates_short {A : Finset Site} {cut : ℕ} (c : 23 ≤ cut) (h : Short cut A) :
    Separates A := by
  intro x hx y hy hn
  have t := h x hx y hy hn
  omega

structure Ticket where
  k : Kernel
  a : ℤ
  b : ℤ
  c : ℤ

def excess (r : Ticket) (t : Form) :=
  entry r.k t - ((if t.a=16 then r.a else 0) + (if t.d=16 then r.b else 0) - r.c)

theorem excess_eq (r : Ticket) (x y : Site) : (excess r (hist x y) : ℝ) =
    residue (func r.k) opposite r.a r.b r.c x y := by
  by_cases e : x=y <;> by_cases f : opposite x=y <;>
    simp [excess,diagonal,across,residue,bound,func,e,f]

structure PairTest where
  cut : ℕ
  first : Ticket
  second : Ticket
  h : ℤ
  rho : ℤ

def test (p : PairTest) (t : Form) : Bool :=
  if permit p.cut t then
    decide (excess p.first t ≤ 0) &&
    decide (excess p.second t ≤ p.rho) &&
    (if permit p.cut (rev t) then decide (excess p.second t+excess p.second (rev t) ≤ 0)
     else true)
  else true

def budgets (p : PairTest) (n : ℕ) : Prop :=
  23 ≤ p.cut ∧ 0 < p.first.b ∧ 0 ≤ p.rho ∧
  (n:ℤ)*(p.first.a+p.first.b+price p.first.k-p.first.c*n) ≤ p.h*p.first.b ∧
  p.second.a+p.second.b+price p.second.k < p.second.c*n ∧
  p.rho*p.h ≤ p.second.b ∧ light p.first.k ∧ light p.second.k

instance (p : PairTest) (n : ℕ) : Decidable (budgets p n) := by
  unfold budgets light
  infer_instance

def AllTests (p : PairTest) :=
  ∀ t : Form, t.a+t.b+t.c+t.d=16 → test p t=true

#print axioms PhaseSix.hit_total
#print axioms PhaseSix.paid
#print axioms PhaseSix.permitted
#print axioms PhaseSix.short_subset
#print axioms PhaseSix.separates_short
#print axioms PhaseSix.excess_eq
