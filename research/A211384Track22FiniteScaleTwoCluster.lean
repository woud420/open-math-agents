import A211384Track22FiniteScaleTwice

/-!
# Unified overlap bound for both parities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def scaleRatio (r : Nat) := if r=2 then 4 else r

theorem TieLeast.two_cluster (h : TieLeast r (r*x)) (hs : SmallFour (r*x)) (hx : 0<x)
    (ha : a (r*x)=modulus (r*x)) (hb : a (2*(r*x))=modulus (2*(r*x)))
    (hh : a (r*x-1)^(k+2)<c*a (2*(r*x))) (hc : c≤a (Nat.sqrt (r*x))^k) :
    ScaleCluster r x (scaleRatio r) (k+1) := by
  have hm := h.1.large
  by_cases ht : r=2
  · subst r
    rw [show scaleRatio 2=4 by rfl]
    refine h.cluster hs hx (by decide) ?_ (by omega : x<2*x)
      (fun _ hl=>span_five_double hx hl ha hb) hh hc
    intro i hi
    have hv := Nat.pos_of_dvd_of_pos hi.dvd hx
    obtain ⟨s,hs,hs',he⟩ := hi
    have := hs.large
    have := Nat.mul_le_mul_right i (by omega : 3≤s)
    omega
  have hy : 2<r := by omega
  rw [show scaleRatio r=r by simp [scaleRatio,ht]]
  have hd := Nat.mul_lt_mul_of_pos_right hy hx
  have hf : ∀ i, Removed r x i → r*(2*i)<r*x := by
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
  have hr := hw.doubled hm (z:=r*x-1)
    (fun i hi=>⟨Nat.pos_of_dvd_of_pos ((hl i).mp hi).dvd hx,
      by have := hf _ ((hl _).mp hi);omega⟩) (by omega)
    (show Nat.sqrt (r*x)≤r*x-1 by have := Nat.sqrt_lt_self hz;omega)
    (fun i hi j hj=>h.root hs hx ((hl _).mp hi) ((hl _).mp hj))
  have hu := h.twice hy hx ha hb l hl
  apply Nat.not_lt_of_ge _ hh
  apply Nat.le_trans (Nat.mul_le_mul hc hu)
  rw [←Nat.mul_assoc,Nat.mul_comm _ (∏ i∈l,Q r (2*i)),Nat.pow_succ _ (k+1)]
  exact Nat.mul_le_mul hr (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.TieLeast.two_cluster
