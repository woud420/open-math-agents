import A211384Track22FiniteGreedyOriginWideManyCeiling

/-!
# A lower bound for the aggregate cost of widely recurring prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L K : Finset Nat}

theorem OriginManyRows.total (o : OriginManyRows p z i L) (h : Peak p p z)
    (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hi : L.card*L.card≤ i) (hk : 0<k) (hl : 4*k≤L.card)
    (hb : 0<c) (he : OriginGreedyCeiling (p*p*z) k c) :
    a (z-1)^(i-L.card*L.card)<c^((p*p*z).log2+1) := by
  by_contra! hn
  let C := fun r=>originManyCost L z r*c^((p*p*z).log2+1)
  have hc : ∀ r∈L,0<C r ∧ C r≤a (z-1)^i := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := origin_many_cost h.base L r
    refine ⟨Nat.mul_pos h₁ (Nat.pow_pos hb),?_⟩
    apply le_trans (Nat.mul_le_mul h₂ hn)
    rw [←Nat.pow_add,Nat.add_sub_of_le hi]
  obtain ⟨t,ht,h₁⟩ := o.abundant h hz hs hf hh hc (by omega : 0<2*k) (by omega)
  have h₂ := origin_many_select (q:=t^(c.factorization t+1)) o.row
    (Finset.filter_subset ..) h₁ (fun r hr=>o.above h hb (Finset.mem_filter.mp hr).1
      ht (Finset.mem_filter.mp hr).2)
  have h₃ := he t _ ht (Nat.succ_pos _) h₂
  rw [ht.pow_dvd_iff_le_factorization hb.ne'] at h₃
  omega

theorem Peak.origin_many_total (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (ho : OriginManyDeletes p z K)
    (hk : 0<k) (hl : 4*k≤K.card) (hi : 16*(k*k)≤ i) (ha : 24*(i*i)≤p)
    (hc : 0<c) (he : OriginGreedyCeiling (p*p*z) k c) :
    a (z-1)^(i-16*(k*k))<c^((p*p*z).log2+1) := by
  obtain ⟨J,hJ,hj⟩ := Finset.exists_subset_card_eq hl
  have o : OriginManyDeletes p z J := ⟨fun _ hr=>ho.1 _ (hJ hr),
    fun _ hr _ ht _ hv=>ho.2 _ (hJ hr) _ (hJ ht) _ (hJ hv)⟩
  have hp := h.pair.left.large
  have hz' := lt_of_le_of_lt (Nat.le_mul_of_pos_left p (show 0<p by omega))
    (origin_many_fraction (by omega : 0<z) (by omega : 3≤J.card) o)
  have hv := Nat.mul_pos hk hk
  obtain ⟨L,hL,f⟩ := o.build h hz' (by omega : 0< i) ha
  have ht : L.card*L.card=16*(k*k) := by rw [hL,hj];ring
  rw [←ht]
  exact f.total h hz hs hf hh (by omega) hk (by omega) hc he

end A211384Rounding
#print axioms A211384Rounding.OriginManyRows.total
#print axioms A211384Rounding.Peak.origin_many_total
