import LimitOdd
import AllSix

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

open scoped Real

def physical27 (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u≠v →
    ∃ k : ℕ, 6*‖u-v‖^2=k ∧ extraShell 27 k

def admits27 (S : Set V) := gridSet S ∧ physical27 S

theorem desc27 {A : Finset Site} (h : physical27 (gridPacking A)) : Sparse 27 A := by
  intro x hx y hy ne
  obtain ⟨n,hn⟩ := achieved x y
  rw [show period n + (offset x-offset y)=period n+offset x-offset y by abel] at hn
  have d : period n+offset x≠offset y := by
    intro a
    rw [a,sub_self,norm_zero] at hn
    have c : (0:ℝ)<distance x y := by exact_mod_cast positive_distance _ _ ne
    linarith
  have hy' : offset y ∈ gridPacking A := ⟨y,hy,by rw [sub_self];exact periods.zero_mem⟩
  obtain ⟨k,e,t⟩ := h _ (grid_point hx n) _ hy' d
  rw [hn] at e
  have eq : distance x y=k := by exact_mod_cast e
  rw [eq];exact t

theorem lift27 {A : Finset Site} (h : Sparse 27 A) : physical27 (gridPacking A) := by
  rintro u ⟨x,hx,hu⟩ v ⟨y,hy,hv⟩ ne
  obtain ⟨n,hn⟩ := (period_mem _).mp (periods.sub_mem hu hv)
  have t : period n + (offset x-offset y) = u-v := by rw [hn];abel
  have alt : x≠y ∨ period n≠0 := by
    by_contra! hp
    rw [hp.1,sub_self,hp.2,zero_add] at t
    exact ne (sub_eq_zero.mp t.symm)
  have z := expanded_min n x y
  refine ⟨(expanded n x y).toNat,?_,?_⟩
  · rw [←t,←expanded_eq]
    exact_mod_cast (show expanded n x y = ((expanded n x y).toNat:ℤ) by omega)
  · unfold extraShell
    by_cases e : x=y
    · subst y
      have r := expanded_self n (alt.resolve_left (not_not.mpr rfl)) x
      omega
    have r := h x hx y hy e
    unfold extraShell at r
    omega

theorem classify27 (S : Set V) :
    admits27 S ↔ ∃ A : Finset Site, S = gridPacking A ∧ Sparse 27 A := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨A,rfl⟩ := grid_equiv.mp h
    exact ⟨A,rfl,desc27 k⟩
  · rintro ⟨A,rfl,h⟩
    exact ⟨grid_equiv.mpr ⟨A,rfl⟩,lift27 h⟩

theorem upper27 (S : Set V) (h : admits27 S) :
    S.Pairwise (fun x y => 2 ≤ dist x y) ∧ density S ≤ optimum := by
  obtain ⟨A,rfl,q⟩ := (classify27 S).mp h
  have s := (sparse_admissible q (by decide)).1
  exact ⟨(space_iff A).mpr s,card_to_density A s (grid27 A q)⟩

theorem maximum27 :
    IsGreatest (density '' {S | admits27 S}) (π^8/(16 * (Nat.factorial 8 : ℝ))) := by
  refine ⟨⟨gridPacking code,?_,physical_attained⟩,?_⟩
  · exact (classify27 _).mpr ⟨code,rfl,include_short code_admitted⟩
  · rintro _ ⟨S,h,rfl⟩
    exact (upper27 S h).2

#print axioms PhaseSix.desc27
#print axioms PhaseSix.lift27
#print axioms PhaseSix.classify27
#print axioms PhaseSix.upper27
#print axioms PhaseSix.maximum27
