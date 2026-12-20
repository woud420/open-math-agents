import A211384Track22FiniteRungNeed
import A211384Track22OriginRungTop

/-!
# Converting the top modulus into a local cluster
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieLeast.rung_top (h : TieLeast r (r*x)) (hs : SmallFour (r*x)) (hx : 0<x)
    (hv : 0<v) (hy : v<r)
    (hu' : ∀ l : List Nat, (∀ i, i∈l ↔ Removed r x i) →
      modulus (v*(r*x))∣fee r (l.map (v*·))*a (v*x))
    (hh : a (r*x-1)^(k+2)<c*modulus (v*(r*x))) (hc : c≤a (Nat.sqrt (r*x))^k) :
    ScaleCluster r x r (k+1) := by
  have hm := h.1.large
  have hd := Nat.mul_lt_mul_of_pos_right hy hx
  have hf : ∀ i, Removed r x i → r*(v*i)<r*x := by
    intro i hi
    have hv := Nat.pos_of_dvd_of_pos hi.dvd hx
    obtain ⟨s,hs,hs',he⟩ := hi
    have := h.2 s ⟨hs,Nat.dvd_mul_left_of_dvd (show s∣x from ⟨i,he⟩) _⟩
    rw [he]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) hv) (by omega)
  obtain ⟨m,_,hem⟩ := span_removals (p:=r) hx
  let l := m.toFinset
  have hl : ∀ i, i∈l ↔ Removed r x i := fun i=>List.mem_toFinset.trans (hem i)
  apply scale_packet hx h (fun i hi=>(hl i).mp hi)
  intro hw
  have hz : 1<r*x := Nat.lt_of_lt_of_le h.1.large (Nat.le_mul_of_pos_right _ hx)
  have hr := hw.scaled (by omega : 0<v) hm (z:=r*x-1)
    (fun i hi=>⟨Nat.pos_of_dvd_of_pos ((hl i).mp hi).dvd hx,
      by have := hf _ ((hl _).mp hi);omega⟩) (by omega)
    (show Nat.sqrt (r*x)≤r*x-1 by have := Nat.sqrt_lt_self hz;omega)
    (fun i hi j hj=>h.root hs hx ((hl _).mp hi) ((hl _).mp hj))
  have hu : modulus (v*(r*x))≤(∏ i∈l, Q r (v*i))*a (v*x) := by
    have h₁ := hu' l.toList (fun i=>Finset.mem_toList.trans (hl i))
    rw [fee,List.map_map,Finset.prod_map_toList] at h₁
    exact Nat.le_of_dvd (Nat.mul_pos (Finset.prod_pos (fun i hi=>q_pos (by omega : 0<r)
      (Nat.mul_pos hv (Nat.pos_of_dvd_of_pos ((hl _).mp hi).dvd hx)))) (positive
      (Nat.mul_pos hv hx))) h₁
  apply Nat.not_lt_of_ge _ hh
  apply Nat.le_trans (Nat.mul_le_mul hc hu)
  rw [←Nat.mul_assoc,Nat.mul_comm _ (∏ i∈l,Q r (v*i)),Nat.pow_succ _ (k+1)]
  exact Nat.mul_le_mul hr (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.TieLeast.rung_top
