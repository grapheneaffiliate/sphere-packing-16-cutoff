import DataOdd

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

set_option maxRecDepth 12000
set_option maxHeartbeats 25000000

theorem price27row1 : maskRow (oddRule 27) price27 1 = true := by decide +kernel

theorem price27row2 : maskRow (oddRule 27) price27 2 = true := by decide +kernel

theorem price27row3 : maskRow (oddRule 27) price27 3 = true := by decide +kernel

theorem price27row4 : maskRow (oddRule 27) price27 4 = true := by decide +kernel

theorem price27row5 : maskRow (oddRule 27) price27 5 = true := by decide +kernel

theorem price27row6 : maskRow (oddRule 27) price27 6 = true := by decide +kernel

theorem price27row7 : maskRow (oddRule 27) price27 7 = true := by decide +kernel

theorem price27row8 : maskRow (oddRule 27) price27 8 = true := by decide +kernel

theorem price27row9 : maskRow (oddRule 27) price27 9 = true := by decide +kernel

theorem price27row10 : maskRow (oddRule 27) price27 10 = true := by decide +kernel

theorem price27row11 : maskRow (oddRule 27) price27 11 = true := by decide +kernel

theorem price27row12 : maskRow (oddRule 27) price27 12 = true := by decide +kernel

theorem price27row13 : maskRow (oddRule 27) price27 13 = true := by decide +kernel

theorem price27row14 : maskRow (oddRule 27) price27 14 = true := by decide +kernel

theorem price27row15 : maskRow (oddRule 27) price27 15 = true := by decide +kernel

theorem price27row16 : maskRow (oddRule 27) price27 16 = true := by decide +kernel

#print axioms PhaseSix.price27row1
#print axioms PhaseSix.price27row2
#print axioms PhaseSix.price27row3
#print axioms PhaseSix.price27row4
#print axioms PhaseSix.price27row5
#print axioms PhaseSix.price27row6
#print axioms PhaseSix.price27row7
#print axioms PhaseSix.price27row8
#print axioms PhaseSix.price27row9
#print axioms PhaseSix.price27row10
#print axioms PhaseSix.price27row11
#print axioms PhaseSix.price27row12
#print axioms PhaseSix.price27row13
#print axioms PhaseSix.price27row14
#print axioms PhaseSix.price27row15
#print axioms PhaseSix.price27row16
