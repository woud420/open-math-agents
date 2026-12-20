import A211384Track22FiniteScalePacket

/-!
# Concentrated prime divisors forced by a large modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ScaleCluster (r x p k : Nat) :=
  ∃ e, ScalePacket x r p e ∧ k<e.card

theorem TieLeast.cluster (h : TieLeast r (r*x)) (hs : SmallFour (r*x)) (hx : 0<x)
    (hp : 1<p) (hf : ∀ i, Removed r x i → p*i<r*x) (hd : d<r*x)
    (hu : ∀ l : List Nat, (∀ i, i∈l ↔ Removed r x i) → u≤fee p l*a d)
    (hh : a (r*x-1)^(k+2)<c*u) (hc : c≤a (Nat.sqrt (r*x))^k) :
    ScaleCluster r x p (k+1) := by
  obtain ⟨m,_,hm⟩ := span_removals (p:=r) hx
  let l := m.toFinset
  have hl : ∀ i, i∈l ↔ Removed r x i := fun i=>List.mem_toFinset.trans (hm i)
  apply scale_packet hx h (fun i hi=>(hl i).mp hi)
  intro hw
  have hz : 1<r*x := Nat.lt_of_lt_of_le h.1.large (Nat.le_mul_of_pos_right _ hx)
  have hr := hw.roots hp (z:=r*x-1)
    (fun i hi=>⟨Nat.pos_of_dvd_of_pos ((hl i).mp hi).dvd hx,
      by have := hf _ ((hl _).mp hi);omega⟩) (by omega)
    (show Nat.sqrt (r*x)≤r*x-1 by have := Nat.sqrt_lt_self hz;omega)
    (fun i hi j hj=>h.root hs hx ((hl _).mp hi) ((hl _).mp hj))
  have ht := hu l.toList (fun i=>Finset.mem_toList.trans (hl i))
  rw [fee,Finset.prod_map_toList] at ht
  apply Nat.not_lt_of_ge _ hh
  apply Nat.le_trans (Nat.mul_le_mul hc ht)
  rw [←Nat.mul_assoc,Nat.mul_comm _ (∏ i∈l,Q p i),Nat.pow_succ _ (k+1)]
  exact Nat.mul_le_mul hr (term_mono (by omega))

theorem TieLeast.triple (h : TieLeast r (r*x)) (hs : SmallFour (r*x))
    (hx : 0<x) (hu : a (r*x-1)^3<c*modulus (r*x))
    (hc : c≤a (Nat.sqrt (r*x))) : ScaleCluster r x r 2 := by
  have hr := h.1.large
  have hd := lt_index hr hx
  refine h.cluster (k:=1) hs hx hr ?_ hd (fun _ hl=>span_pre_modulus h.1 hx hl) hu
    (by rwa [Nat.pow_one])
  exact fun i hi=>Nat.mul_lt_mul_of_pos_left (hi.lt hx) (by omega)

end A211384Rounding
#print axioms A211384Rounding.TieLeast.cluster
#print axioms A211384Rounding.TieLeast.triple
