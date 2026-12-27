import HeadOdd
import TailOdd
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

theorem mask27 : maskAll (oddRule 27) price27 := by
  refine maskScan (oddRule 27) price27 ?_
  intro i hi
  interval_cases i
  · exact price27row0
  · exact price27row1
  · exact price27row2
  · exact price27row3
  · exact price27row4
  · exact price27row5
  · exact price27row6
  · exact price27row7
  · exact price27row8
  · exact price27row9
  · exact price27row10
  · exact price27row11
  · exact price27row12
  · exact price27row13
  · exact price27row14
  · exact price27row15
  · exact price27row16

theorem grid27 (A : Finset Site)
    (h : ∀ x ∈ A, ∀ y ∈ A, x≠y →
      distance x y=24 ∨ distance x y=36 ∨ 46<distance x y ∨
      (27≤distance x y ∧ distance x y%2=1)) : A.card ≤ 104976 :=
  sparse_bound price27 (by decide +kernel) mask27 price27_base A h

theorem sharp27 : IsGreatest (Finset.card '' {A : Finset Site | Sparse 27 A}) 104976 :=
  ⟨⟨code,include_short code_admitted,code_card⟩, by
    rintro _ ⟨A,h,rfl⟩
    exact grid27 A h⟩

theorem force46 (A : Finset Site) (h : Short 44 A) (hn : 104976 < A.card) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ distance x y = 46 := by
  by_contra! e
  apply not_le.mpr hn
  apply grid27 A
  intro x hx y hy ne
  have a := h x hx y hy ne
  have b := e x hx y hy ne
  omega

theorem normalized27 (A : Finset Site) (h : Sparse 27 A) :
    (A.card:ℝ)/6^8 ≤ 1/16 := by
  have t : (A.card:ℝ) ≤ 104976 := by exact_mod_cast grid27 A h
  linarith

#print axioms PhaseSix.mask27
#print axioms PhaseSix.grid27
#print axioms PhaseSix.sharp27
#print axioms PhaseSix.force46
#print axioms PhaseSix.normalized27
