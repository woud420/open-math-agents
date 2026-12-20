import A211384Track22FiniteRungLift

/-!
# Covering two resets up to the least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def rungRatio (p r : Nat) := if p=r then r*r else r

theorem TieLeast.rung_cluster (hp : IsPrime p) (hl : p≤r) (h : TieLeast r (r*x)) (hs : SmallFour (r*x)) (hx : 0<x)
    (ha : a (r*x)=modulus (r*x)) (hb : a (p*(r*x))=modulus (p*(r*x)))
    (hh : a (r*x-1)^(k+2)<c*a (p*(r*x))) (hc : c≤a (Nat.sqrt (r*x))^k) :
    ScaleCluster r x (rungRatio p r) (k+1) := by
  have hm := h.1.large
  have hp' := hp.large
  by_cases ht : p=r
  · subst p
    rw [show rungRatio r r=r*r by simp [rungRatio]]
    refine h.cluster hs hx (Nat.lt_of_lt_of_le hm (Nat.le_mul_of_pos_right _ (by omega)))
      ?_ (lt_index hm hx) (fun _ h₁=>rung_same h.1 hx h₁ ha hb) hh hc
    intro i hi
    have hv := Nat.pos_of_dvd_of_pos hi.dvd hx
    obtain ⟨s,hs,hs',he⟩ := hi
    have := h.2 s ⟨hs,Nat.dvd_mul_left_of_dvd (show s∣x from ⟨i,he⟩) _⟩
    rw [he,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) hv) (by omega)
  have hy : p<r := by omega
  rw [show rungRatio p r=r by simp [rungRatio,ht]]
  have hd := Nat.mul_lt_mul_of_pos_right hy hx
  have hf : ∀ i, Removed r x i → r*(p*i)<r*x := by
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
  have hr := hw.scaled (by omega : 0<p) hm (z:=r*x-1)
    (fun i hi=>⟨Nat.pos_of_dvd_of_pos ((hl i).mp hi).dvd hx,
      by have := hf _ ((hl _).mp hi);omega⟩) (by omega)
    (show Nat.sqrt (r*x)≤r*x-1 by have := Nat.sqrt_lt_self hz;omega)
    (fun i hi j hj=>h.root hs hx ((hl _).mp hi) ((hl _).mp hj))
  have hu := h.lifted hp hy hx ha hb l hl
  apply Nat.not_lt_of_ge _ hh
  apply Nat.le_trans (Nat.mul_le_mul hc hu)
  rw [←Nat.mul_assoc,Nat.mul_comm _ (∏ i∈l,Q r (p*i)),Nat.pow_succ _ (k+1)]
  exact Nat.mul_le_mul hr (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.TieLeast.rung_cluster
