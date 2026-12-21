import A211384Track22FiniteGreedyOriginTollRim

/-!
# A second row deleting the repeated prime forces a strict multiplier curvature test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originTipping (p : Nat) (l : Finset Nat) (i : Nat) :=
  (originTill 1 l i).filter (fun u=>¬p*u∣i)

def OriginCutHere (p z : Nat) (l : Finset Nat) (i : Nat) :=
  ∃ j∈l,j≠i ∧ z=p*j

theorem origin_till_tip (hp : IsPrime p) (hl : ∀ j∈l,0<j) (hi : i∈l) :
    originUpperRim p l i = (originTipping p l i).image (fun u=>p*u) := by
  ext u
  rw [origin_till_outer hp hl hi,Finset.mem_image]
  exact ⟨fun ⟨v,hv,he,hd⟩=>⟨v,Finset.mem_filter.mpr ⟨hv,hd⟩,he.symm⟩,
    fun ⟨v,hv,he⟩=>⟨v,(Finset.mem_filter.mp hv).1,he.symm,(Finset.mem_filter.mp hv).2⟩⟩

theorem origin_till_bottom (hp : IsPrime p) (hz : 0<z) (hl : l⊆primeRows z)
    (hi : i∈l) (hh : OriginCutHere p z l i) :
    originLowerRim p l i = originTipping p l i := by
  have hv : ∀ j∈l,0<j := fun _ hj=>((prime_rows_iff hz).mp (hl hj)).1.1
  unfold OriginCutHere at hh
  ext u
  rw [origin_till_inner hp hz hl hi,and_iff_left hh,originTipping,Finset.mem_filter]
  apply (and_iff_left_iff_imp.mpr _).symm
  intro hu he
  obtain ⟨j,hj,hn,hm⟩ := hh
  have hd := Nat.dvd_trans he ((prime_rows_iff hz).mp (hl hi)).1.2.2
  rw [hm] at hd
  exact ((origin_till_one hv hi).mp hu).2 j hj hn
    (Nat.dvd_of_mul_dvd_mul_left (Nat.zero_lt_of_lt hp.large) hd)

theorem origin_till_absent (hp : IsPrime p) (hz : 0<z) (hl : l⊆primeRows z)
    (hi : i∈l) (hh : ¬OriginCutHere p z l i) :
    originLowerRim p l i = ∅ := by
  ext u
  rw [origin_till_inner hp hz hl hi]
  exact iff_of_false (fun h=>hh h.2) (Finset.notMem_empty _)

theorem OriginTillSet.curve (h : OriginTillSet p p z d k l) (hp : IsPrime p)
    (hz : 0<z) (hi : i∈l) (hh : OriginCutHere p z l i) :
    originWeight z d k i *
      (∏ u∈originTipping p l i,multiplier (p*(p*u))*multiplier u) <
    originTillCost p z l i * (∏ u∈originTipping p l i,multiplier (p*u)^2) := by
  have hv : ∀ j∈l,0<j := fun _ hj=>((prime_rows_iff hz).mp (h.1 hj)).1.1
  have hx : Function.Injective (fun u=>p*u) :=
    fun _ _ he=>Nat.mul_left_cancel (Nat.zero_lt_of_lt hp.large) he
  have hu := h.cancel hp hz hi
  rw [origin_till_bottom hp hz h.1 hi hh,origin_till_tip hp hv hi,
    Finset.prod_image hx.injOn,Finset.prod_image hx.injOn] at hu
  simp only [pow_two,Finset.prod_mul_distrib]
  exact hu

theorem OriginTillSet.fall (h : OriginTillSet p p z d k l) (hp : IsPrime p)
    (hz : 0<z) (hi : i∈l) (hh : ¬OriginCutHere p z l i) :
    originWeight z d k i * (∏ u∈originTipping p l i,multiplier (p*(p*u))) <
    originTillCost p z l i * (∏ u∈originTipping p l i,multiplier (p*u)) := by
  have hv : ∀ j∈l,0<j := fun _ hj=>((prime_rows_iff hz).mp (h.1 hj)).1.1
  have hx : Function.Injective (fun u=>p*u) :=
    fun _ _ he=>Nat.mul_left_cancel (Nat.zero_lt_of_lt hp.large) he
  have hu := h.cancel hp hz hi
  rw [origin_till_absent hp hz h.1 hi hh,origin_till_tip hp hv hi,
    Finset.prod_image hx.injOn,Finset.prod_image hx.injOn,Finset.prod_empty,Finset.prod_empty,
    Nat.mul_one,Nat.mul_one] at hu
  exact hu

end A211384Rounding
#print axioms A211384Rounding.OriginTillSet.curve
#print axioms A211384Rounding.OriginTillSet.fall
