import FirstRow
import OtherRows
import Transfer
import Torus
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

theorem every46 : AllTests price46 := by
  refine exhaustive price46 ?_
  intro i h
  interval_cases i
  · exact price46row0
  · exact price46row1
  · exact price46row2
  · exact price46row3
  · exact price46row4
  · exact price46row5
  · exact price46row6
  · exact price46row7
  · exact price46row8
  · exact price46row9
  · exact price46row10
  · exact price46row11
  · exact price46row12
  · exact price46row13
  · exact price46row14
  · exact price46row15
  · exact price46row16

/-- No symmetry, closure, lattice or neighbor-count assumption. -/
theorem grid46 (A : Finset Site)
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      distance x y=24 ∨ distance x y=36 ∨ 46<distance x y) :
    A.card ≤ 104976 := by
  have t := size_limit price46 every46 (by decide) price46_base A h
  omega

theorem normalized46 (A : Finset Site) (h : Short 46 A) :
    (A.card:ℝ) / 6^8 ≤ 1/16 := by
  have e : (A.card:ℝ) ≤ 104976 := by exact_mod_cast grid46 A h
  linarith

#print axioms PhaseSix.every46
#print axioms PhaseSix.grid46
#print axioms PhaseSix.normalized46
