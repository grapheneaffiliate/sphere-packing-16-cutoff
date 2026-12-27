import MaskSix
import SharpGrid

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

def extraShell (s m : ℕ) : Prop :=
  m=24 ∨ m=36 ∨ 46<m ∨ (s≤m ∧ m%2=1)

def Sparse (s : ℕ) (A : Finset Site) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x≠y → extraShell s (distance x y)

def oddRule (s : ℕ) (t : Form) : Bool :=
  permit 46 t || (decide (s ≤ distOf t) && distOf t%2==1)

theorem sparse_admissible {A : Finset Site} {s : ℕ} (h : Sparse s A) (hs : 24≤s) :
    Fits (oddRule s) A := by
  constructor
  · intro x hx y hy ne
    have g := h x hx y hy ne
    unfold extraShell at g
    omega
  · intro x hx y hy
    simp only [oddRule,permit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      diagonal,oriented]
    by_cases e : x=y
    · exact .inl (.inl (.inl (.inl e)))
    rcases h x hx y hy e with q|q|q|q
    · exact .inl (.inl (.inl (.inr q)))
    · exact .inl (.inl (.inr q))
    · exact .inl (.inr q)
    · exact .inr q

theorem include_short {s : ℕ} {A : Finset Site} (h : Short 46 A) : Sparse s A := by
  intro x hx y hy ne
  have g := h x hx y hy ne
  rcases g with t|t|t
  · exact .inl t
  · exact .inr (.inl t)
  · exact .inr (.inr (.inl t))

theorem sparse_bound (p : PairTest) (hs : 24 ≤ p.cut)
    (tests : maskAll (oddRule p.cut) p) (hb : budgets p 104977)
    (A : Finset Site) (h : Sparse p.cut A) : A.card ≤ 104976 := by
  have q := maskSize _ p tests (by decide) hb A (sparse_admissible h hs)
  omega

#print axioms PhaseSix.sparse_admissible
#print axioms PhaseSix.include_short
#print axioms PhaseSix.sparse_bound
