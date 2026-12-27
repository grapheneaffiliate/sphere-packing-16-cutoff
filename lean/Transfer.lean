import TableSix

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

theorem tested {A : Finset Site} (p : PairTest) (a : AllTests p)
    (h : Short p.cut A) {x y : Site} (hx : x ∈ A) (hy : y ∈ A) :
    excess p.first (hist x y) ≤ 0 ∧ excess p.second (hist x y) ≤ p.rho ∧
      (permit p.cut (rev (hist x y))=true →
        excess p.second (hist x y) + excess p.second (rev (hist x y)) ≤ 0) := by
  have t := a _ (hist_size x y)
  simp only [test,permitted h hx hy,ite_true,Bool.and_eq_true,decide_eq_true_eq] at t
  refine ⟨t.1.1,t.1.2,?_⟩
  intro e
  simpa only [e,ite_true,decide_eq_true_eq] using t.2

theorem paired_test {A : Finset Site} (p : PairTest) (a : AllTests p)
    (h : Short p.cut A) {x y v w : Site} (hx : x ∈ A) (hy : y ∈ A) (hv : v ∈ A)
    (hw : w ∈ A) (e : hist v w=rev (hist x y)) :
    residue (func p.second.k) opposite p.second.a p.second.b p.second.c x y +
    residue (func p.second.k) opposite p.second.a p.second.b p.second.c v w ≤ 0 := by
  rw [←excess_eq,←excess_eq]
  have r := (tested p a h hx hy).2.2
  rw [← e] at r
  exact_mod_cast r (permitted h hv hw)

theorem impossible (p : PairTest) (a : AllTests p)
    (A : Finset Site) (hn : A.Nonempty) (h : Short p.cut A) (hb : budgets p A.card) : False := by
  obtain ⟨c,b,r,m,n,t,l1,l2⟩ := hb
  have hs := separates_short c h
  have size := from_first opposite A (func p.first.k) p.first.a p.first.b p.first.c
      (price p.first.k) p.h (by exact_mod_cast b) (by exact_mod_cast m)
      (paid A hs _ l1) (by
        intro x hx y hy
        apply sub_nonpos.mp
        change residue (func p.first.k) opposite p.first.a p.first.b p.first.c x y ≤ 0
        rw [← excess_eq]
        exact_mod_cast (tested p a h hx hy).1)
  refine from_second double_turn A hn (func p.second.k) p.second.a p.second.b p.second.c
    (price p.second.k) p.h p.rho (by exact_mod_cast r) (by exact_mod_cast n)
    (by exact_mod_cast t) size (paid A hs _ l2) ?_ ?_ ?_
  · exact fun x hx y hy hz => paired_test p a h hx hy hz hy (rev_left x y)
  · exact fun x hx y hy hz => paired_test p a h hx hy hx hz (rev_right x y)
  · intro x hx y hy
    rw [← excess_eq]
    exact_mod_cast (tested p a h hx hy).2.1

theorem size_limit (p : PairTest) (a : AllTests p) {n : ℕ} (hn : 0<n)
    (hb : budgets p n) (A : Finset Site) (h : Short p.cut A) : A.card<n := by
  by_contra q
  obtain ⟨B,hb',he⟩ := exists_subset_card_eq (not_lt.mp q)
  apply impossible p a B (card_pos.mp (by omega)) (short_subset h hb')
  rwa [he]

#print axioms PhaseSix.tested
#print axioms PhaseSix.paired_test
#print axioms PhaseSix.impossible
#print axioms PhaseSix.size_limit
