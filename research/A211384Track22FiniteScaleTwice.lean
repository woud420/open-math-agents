import A211384Track22FiniteScaleDouble

/-!
# Simultaneous resets for odd bases via scaled deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieLeast.twice (h : TieLeast r (r*x)) (hh : 2<r)
    (hx : 0<x) (ha : a (r*x)=modulus (r*x)) (hb : a (2*(r*x))=modulus (2*(r*x)))
    (l : Finset Nat) (hl : ∀ i, i∈l ↔ Removed r x i) :
    a (2*(r*x))≤(∏ i∈l, Q r (2*i))*a (2*x) := by
  have he : SpanAbove (r*x) r := fun _ hs _=>h.2 _ hs
  have ho : ¬2∣r*x := by
    intro hd
    have := h.2 2 ⟨twoPrime,hd⟩
    omega
  have ht : SpanOddSet r x (l.toList.map (2*·)) := by
    intro i
    rw [List.mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨s,hs,hu,hv⟩ := (hl _).mp (Finset.mem_toList.mp hj)
      have := h.2 s ⟨hs,Nat.dvd_mul_left_of_dvd (show s∣x from ⟨j,hv⟩) _⟩
      exact ⟨s,hs,by omega,by rw [hv,Nat.mul_left_comm]⟩
    rintro ⟨s,hs,hu,hv⟩
    obtain ⟨j,hj⟩ := (hs.coprime_of_not_dvd (fun h₁=>by
      have := Nat.le_of_dvd (by decide : 0<2) h₁;omega)).dvd_of_dvd_mul_left
      (show s∣2*x from ⟨i,hv⟩)
    exact ⟨j,Finset.mem_toList.mpr ((hl _).mpr ⟨s,hs,by omega,hj⟩),
      Nat.mul_left_cancel (by omega : 0<s) (by rw [←hv,Nat.mul_left_comm,←hj])⟩
  have hu := ht.single h.1 hh hx he ho ha hb
  have hf := fee_pos (by omega : 0<r) (by omega : 0<2*x) (l:=l.toList.map (2*·))
    (by
      intro i hi
      obtain ⟨s,hs,hh',hv⟩ := (ht _).mp hi
      exact ⟨s,hs,by omega,hv⟩)
  have hv := Nat.le_of_dvd (Nat.mul_pos (positive (by omega : 0<2*x)) hf) hu
  rw [fee,List.map_map,Finset.prod_map_toList,Nat.mul_comm (a (2*x))] at hv
  exact hv

end A211384Rounding
#print axioms A211384Rounding.TieLeast.twice
