import OrbitSix

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

def Separates (A : Finset Site) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 24 ≤ distance x y

def coordinate (a b : Letter) := (wrap a b).val ^ 2

theorem double_point : ∀ a b c : Letter,
    coordinate a b ≤ 2*(coordinate c a+coordinate c b) := by decide +kernel

theorem double_distance (x y z : Site) :
    distance x y ≤ 2*(distance z x+distance z y) := by
  unfold distance
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => double_point (x i) (y i) (z i)

def counted (d k : ℕ) := if d ≤ k then (1:ℕ) else 0

theorem small_ball (A : Finset Site) (h : Separates A) (z : Site) :
    (∑ y ∈ A, counted (distance z y) 5) ≤ 1 := by
  unfold counted
  rw [sum_boole,Nat.cast_id]
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  by_contra e
  have t := h x hx y hy e
  have u := double_distance x y z
  omega

def moved (k : ℕ) (a : Letter) : Letter :=
  ⟨(a.val+k)%6,Nat.mod_lt _ (by decide)⟩

def centre (x : Site) (i : Fin 16) (k : ℕ) : Site :=
  fun j => if j=i then moved k (x j) else opposite x j

theorem shifted (x y : Site) (i : Fin 16) (k : ℕ) :
    distance (centre x i k) y + coordinate (translate (x i)) (y i) =
      distance (opposite x) y + coordinate (moved k (x i)) (y i) := by
  have q : (∑ j ∈ univ.erase i, coordinate (centre x i k j) (y j)) =
      ∑ j ∈ univ.erase i, coordinate (opposite x j) (y j) := by
    refine sum_congr rfl fun j hj => ?_
    simp only [centre,ite_eq_right (mem_erase.mp hj).1]
  change (∑ j, coordinate _ _) + _ = (∑ j, coordinate _ _) + _
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j =>
    coordinate (opposite x j) (y j)) (mem_univ i),q]
  simp [centre,opposite,add_right_comm]

def compareOne (a b : Letter) (k d : ℕ) : ℕ :=
  counted (d + coordinate (moved k a) b) (5 + coordinate (translate a) b)

def fee (d : ℕ) (j : Bin) :=
  if j=0 then 2 * counted d 10
  else if j=1 then counted d 8 + counted d 0
  else if j=2 then counted d 6 + counted d 2
  else 2 * counted d 4

theorem feeSmall : ∀ a b : Letter, ∀ d : Fin 15, fee d.val (wrap a b) =
    compareOne a b 2 d.val + compareOne a b 4 d.val := by decide +kernel

theorem feeBig : ∀ a b : Letter, coordinate (translate a) b ≤ 9 := by decide +kernel

theorem feeCount (a b : Letter) (d : ℕ) : fee d (wrap a b) =
    compareOne a b 2 d + compareOne a b 4 d := by
  by_cases e : d<15
  · exact feeSmall a b ⟨d,e⟩
  have u := feeBig a b
  simp only [fee,counted,compareOne]
  simp only [ite_eq_right (show ¬d≤10 by omega),ite_eq_right (show ¬d≤8 by omega),
    ite_eq_right (show ¬d≤0 by omega),ite_eq_right (show ¬d≤6 by omega),
    ite_eq_right (show ¬d≤2 by omega),ite_eq_right (show ¬d≤4 by omega),
    ite_eq_right (show ¬d+coordinate (moved 2 a) b≤5+coordinate (translate a) b by omega),
    ite_eq_right (show ¬d+coordinate (moved 4 a) b≤5+coordinate (translate a) b by omega),
    mul_zero,add_zero,ite_self]

theorem compareEq (x y : Site) (i : Fin 16) (k : ℕ) :
    compareOne (x i) (y i) k (distance (opposite x) y) =
      counted (distance (centre x i k) y) 5 := by
  have h := shifted x y i k
  unfold compareOne counted
  simp only [← h,add_le_add_iff_right]

def hits (t : Form) :=
  let D := distOf (rev t)
  t.a * fee D 0 + t.b * fee D 1 + t.c * fee D 2 + t.d * fee D 3

theorem hits_count (x y : Site) : hits (hist x y) =
    ∑ i, (counted (distance (centre x i 2) y) 5 +
          counted (distance (centre x i 4) y) 5) := by
  have h := histogram_sum (fee (distance (opposite x) y)) x y
  rw [Fin.sum_univ_four] at h
  simp only [feeCount,compareEq] at h
  rw [h]
  simp only [hits,← rev_left,oriented]
  rfl

theorem charge_bound (A : Finset Site) (h : Separates A) (x : Site) :
    (∑ y ∈ A, hits (hist x y)) ≤ 32 := by
  simp only [hits_count]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin 16, (1+1:ℕ) := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_add_distrib]
      exact add_le_add (small_ball A h (centre x i 2)) (small_ball A h (centre x i 4))
    _ = 32 := by simp

#print axioms PhaseSix.double_point
#print axioms PhaseSix.double_distance
#print axioms PhaseSix.small_ball
#print axioms PhaseSix.shifted
#print axioms PhaseSix.feeSmall
#print axioms PhaseSix.feeBig
#print axioms PhaseSix.feeCount
#print axioms PhaseSix.compareEq
#print axioms PhaseSix.hits_count
#print axioms PhaseSix.charge_bound
