import ScanSix
import Transfer

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

/-- A table restriction is shared by the primal set and the two charge tests. -/
def Fits (f : Form → Bool) (A : Finset Site) :=
  Separates A ∧ ∀ x ∈ A, ∀ y ∈ A, f (hist x y)=true

theorem fits_subset {A B : Finset Site} {f : Form → Bool} (h : Fits f A) (s : B ⊆ A) :
    Fits f B :=
  ⟨fun x hx y hy => h.1 x (s hx) y (s hy),fun x hx y hy => h.2 x (s hx) y (s hy)⟩

def maskTest (f : Form → Bool) (p : PairTest) (t : Form) : Bool :=
  if f t then
    decide (excess p.first t ≤ 0) &&
    decide (excess p.second t ≤ p.rho) &&
    (if f (rev t) then decide (excess p.second t+excess p.second (rev t) ≤ 0)
     else true)
  else true

def maskAll (f : Form → Bool) (p : PairTest) :=
  ∀ t : Form, t.a+t.b+t.c+t.d=16 → maskTest f p t=true

def maskRow (f : Form → Bool) (p : PairTest) (a : ℕ) :=
  allThrough (16-a) fun b => allThrough (16-a-b) fun c =>
    maskTest f p ⟨a,b,c,16-a-b-c⟩

theorem maskScan (f : Form → Bool) (p : PairTest) (h : ∀ i ≤ 16, maskRow f p i = true) : maskAll f p := by
  rintro ⟨a,b,c,d⟩ e
  change a+b+c+d=16 at e
  have h1 := h a (by omega)
  unfold maskRow at h1
  have h2 := scanned _ _ b (by omega) h1
  have h3 := scanned _ _ c (by omega) h2
  rwa [show 16-a-b-c=d by omega] at h3



theorem maskTested {A : Finset Site} (f : Form → Bool) (p : PairTest) (a : maskAll f p)
    (h : Fits f A) {x y : Site} (hx : x ∈ A) (hy : y ∈ A) :
    excess p.first (hist x y) ≤ 0 ∧ excess p.second (hist x y) ≤ p.rho ∧
      (f (rev (hist x y))=true →
        excess p.second (hist x y) + excess p.second (rev (hist x y)) ≤ 0) := by
  have t := a _ (hist_size x y)
  simp only [maskTest,h.2 x hx y hy,ite_true,Bool.and_eq_true,decide_eq_true_eq] at t
  refine ⟨t.1.1,t.1.2,?_⟩
  intro e
  simpa only [e,ite_true,decide_eq_true_eq] using t.2

theorem maskPaired {A : Finset Site} (f : Form → Bool) (p : PairTest) (a : maskAll f p)
    (h : Fits f A) {x y v w : Site} (hx : x ∈ A) (hy : y ∈ A) (hv : v ∈ A)
    (hw : w ∈ A) (e : hist v w=rev (hist x y)) :
    residue (func p.second.k) opposite p.second.a p.second.b p.second.c x y +
    residue (func p.second.k) opposite p.second.a p.second.b p.second.c v w ≤ 0 := by
  rw [←excess_eq,←excess_eq]
  have r := (maskTested f p a h hx hy).2.2
  rw [← e] at r
  exact_mod_cast r (h.2 v hv w hw)

theorem maskImpossible (f : Form → Bool) (p : PairTest) (a : maskAll f p)
    (A : Finset Site) (hn : A.Nonempty) (h : Fits f A) (hb : budgets p A.card) : False := by
  obtain ⟨_,b,r,m,n,t,l1,l2⟩ := hb
  have hs := h.1
  have size := from_first opposite A (func p.first.k) p.first.a p.first.b p.first.c
      (price p.first.k) p.h (by exact_mod_cast b) (by exact_mod_cast m)
      (paid A hs _ l1) (by
        intro x hx y hy
        apply sub_nonpos.mp
        change residue (func p.first.k) opposite p.first.a p.first.b p.first.c x y ≤ 0
        rw [← excess_eq]
        exact_mod_cast (maskTested f p a h hx hy).1)
  refine from_second double_turn A hn (func p.second.k) p.second.a p.second.b p.second.c
    (price p.second.k) p.h p.rho (by exact_mod_cast r) (by exact_mod_cast n)
    (by exact_mod_cast t) size (paid A hs _ l2) ?_ ?_ ?_
  · exact fun x hx y hy hz => maskPaired f p a h hx hy hz hy (rev_left x y)
  · exact fun x hx y hy hz => maskPaired f p a h hx hy hx hz (rev_right x y)
  · intro x hx y hy
    rw [← excess_eq]
    exact_mod_cast (maskTested f p a h hx hy).2.1

theorem maskSize (f : Form → Bool) (p : PairTest) (a : maskAll f p) {n : ℕ} (hn : 0<n)
    (hb : budgets p n) (A : Finset Site) (h : Fits f A) : A.card<n := by
  by_contra q
  obtain ⟨B,hb',he⟩ := exists_subset_card_eq (not_lt.mp q)
  apply maskImpossible f p a B (card_pos.mp (by omega)) (fits_subset h hb')
  rwa [he]

#print axioms PhaseSix.fits_subset
#print axioms PhaseSix.maskScan
#print axioms PhaseSix.maskTested
#print axioms PhaseSix.maskPaired
#print axioms PhaseSix.maskImpossible
#print axioms PhaseSix.maskSize
