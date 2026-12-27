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

theorem price46row0 : testRow price46 0 = true := by decide +kernel

#print axioms PhaseSix.price46row0
