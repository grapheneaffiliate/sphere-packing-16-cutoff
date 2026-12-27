import TableSix

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

/-- Inclusive scan. The starting index is zero. -/
def allThrough : ℕ → (ℕ → Bool) → Bool
  | 0,f => f 0
  | n+1,f => f (n+1) && allThrough n f

theorem scanned (f : ℕ → Bool) (n i : ℕ) (lt : i ≤ n)
    (h : allThrough n f=true) : f i=true := by
  induction n with
  | zero =>
    have e : i=0 := by omega
    subst i;exact h
  | succ n ih =>
    rw [allThrough,Bool.and_eq_true] at h
    by_cases a : i=n+1
    · rw [a];exact h.1
    exact ih (by omega) h.2

def testRow (p : PairTest) (a : ℕ) :=
  allThrough (16-a) fun b => allThrough (16-a-b) fun c =>
    test p ⟨a,b,c,16-a-b-c⟩

theorem exhaustive (p : PairTest) (h : ∀ i ≤ 16, testRow p i = true) : AllTests p := by
  rintro ⟨a,b,c,d⟩ e
  change a+b+c+d=16 at e
  have h1 := h a (by omega)
  unfold testRow at h1
  have h2 := scanned _ _ b (by omega) h1
  have h3 := scanned _ _ c (by omega) h2
  rwa [show 16-a-b-c=d by omega] at h3

#print axioms PhaseSix.scanned
#print axioms PhaseSix.exhaustive
