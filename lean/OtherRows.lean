import ValuesSix

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

set_option maxRecDepth 12000
set_option maxHeartbeats 25000000

theorem price46row1 : testRow price46 1 = true := by decide +kernel

theorem price46row2 : testRow price46 2 = true := by decide +kernel

theorem price46row3 : testRow price46 3 = true := by decide +kernel

theorem price46row4 : testRow price46 4 = true := by decide +kernel

theorem price46row5 : testRow price46 5 = true := by decide +kernel

theorem price46row6 : testRow price46 6 = true := by decide +kernel

theorem price46row7 : testRow price46 7 = true := by decide +kernel

theorem price46row8 : testRow price46 8 = true := by decide +kernel

theorem price46row9 : testRow price46 9 = true := by decide +kernel

theorem price46row10 : testRow price46 10 = true := by decide +kernel

theorem price46row11 : testRow price46 11 = true := by decide +kernel

theorem price46row12 : testRow price46 12 = true := by decide +kernel

theorem price46row13 : testRow price46 13 = true := by decide +kernel

theorem price46row14 : testRow price46 14 = true := by decide +kernel

theorem price46row15 : testRow price46 15 = true := by decide +kernel

theorem price46row16 : testRow price46 16 = true := by decide +kernel

#print axioms PhaseSix.price46row1
#print axioms PhaseSix.price46row2
#print axioms PhaseSix.price46row3
#print axioms PhaseSix.price46row4
#print axioms PhaseSix.price46row5
#print axioms PhaseSix.price46row6
#print axioms PhaseSix.price46row7
#print axioms PhaseSix.price46row8
#print axioms PhaseSix.price46row9
#print axioms PhaseSix.price46row10
#print axioms PhaseSix.price46row11
#print axioms PhaseSix.price46row12
#print axioms PhaseSix.price46row13
#print axioms PhaseSix.price46row14
#print axioms PhaseSix.price46row15
#print axioms PhaseSix.price46row16
