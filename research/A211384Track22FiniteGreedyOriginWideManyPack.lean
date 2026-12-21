import A211384Track22FiniteGreedyOriginWideManyCount

/-!
# Linear multiplicity of a single earlier prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L K : Finset Nat}

theorem OriginRowFrame.many (o : OriginRowFrame p z u i L) (h : Peak p p z)
    (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hi : L.card*L.card+1≤ i) (hk : 0<k) (hl : 4*k≤L.card)
    (hb : Nat.lcmUpto b^((p*p*z).log2+1)≤a (z-1)) :
    OriginManyPack (p*p*z) b k := by
  let C := fun r=>originManyCost L z r*Nat.lcmUpto b^((p*p*z).log2+1)
  have hc : ∀ r∈L,0<C r ∧ C r≤a (z-1)^i := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := origin_many_cost h.base L r
    refine ⟨Nat.mul_pos h₁ (Nat.pow_pos (Nat.lcmUpto_pos _)),?_⟩
    apply le_trans (Nat.mul_le_mul h₂ hb)
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (A211384Rounding.positive (by omega)) hi
  obtain ⟨t,ht,h₁⟩ := o.abundant h hz hs hf hh hc (by omega : 0<2*k) (by omega)
  have h₂ := origin_many_select (q:=t^((Nat.lcmUpto b).factorization t+1)) o.row
    (Finset.filter_subset ..) h₁ (fun r hr=>o.retrieve h (Finset.mem_filter.mp hr).1
      ht (Finset.mem_filter.mp hr).2)
  obtain ⟨T,hT,h₃,h₄⟩ := h₂
  have hx : ¬t^((Nat.lcmUpto b).factorization t+1)∣Nat.lcmUpto b := by
    rw [ht.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos b).ne'];omega
  exact ⟨t,_,T,ht,Nat.succ_pos _,Nat.lt_of_not_ge
    (fun h=>hx (tie_lcm_dvd (Nat.pow_pos ht.pos) h)),hT,h₃,h₄⟩

theorem Peak.origin_many_pack (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hu : 3≤u) (ho : ¬2∣u) (hg : v*v≤u) (hp : u*u*u≤p)
    (hr : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p<v*r)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hk : 0<k) (hl : 4*k≤K.card) (ha : 24*((K.card*K.card+1)*(K.card*K.card+1))≤p)
    (hb : Nat.lcmUpto b^((p*p*z).log2+1)≤a (z-1)) :
    OriginManyPack (p*p*z) b k := by
  obtain ⟨o,hz'⟩ := origin_row_setup (by omega : 0<z) hu ho hg hp (by omega : 3≤K.card) hr he
  obtain ⟨L,hL,f⟩ := o.build h hz' (Nat.succ_pos _) ha
  exact f.many h hz hs hf hh (by rw [hL]) hk (by omega) hb

end A211384Rounding
#print axioms A211384Rounding.OriginRowFrame.many
#print axioms A211384Rounding.Peak.origin_many_pack
