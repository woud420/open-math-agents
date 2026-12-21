import A211384Track22FiniteGreedyOriginWideManyLayers

/-!
# An antichain of minimal sources from the thinner range
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L K : Finset Nat}

theorem OriginManyRows.retrieve (o : OriginManyRows p z i L) (h : Peak p p z)
    (hr : r∈L) (ht : Nat.Prime t)
    (ha : (originManyCost L z r*Nat.lcmUpto b^((p*p*z).log2+1)).factorization t<
      (a r).factorization t) :
    ∃ d,OriginMinimal L (t^((Nat.lcmUpto b).factorization t+1)) d ∧ d∣r := by
  have hc := (origin_many_cost h.base L r).1
  rw [origin_value_mul hc (Nat.pow_pos (Nat.lcmUpto_pos _)),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ha
  obtain ⟨h₁,h₂,h₃⟩ := o.row _ hr
  obtain ⟨d,hd,hd',he,hf⟩ := origin_row_large_power h₁ h₂.le ht ha
  apply origin_many_minimal (u:=d) _ hd'
  refine ⟨hd,?_,hf⟩
  intro x hx y hy w hw h₄ h₅ h₆
  by_contra! hn
  by_cases h₈ : r=x
  · subst x
    exact Nat.not_le_of_gt he (joint_value_dvd (A211384Rounding.positive hd) hc
      (o.charge hr hy hw hn.1 hn.2.1 hn.2.2 hd' h₅ h₆) t)
  by_cases h₉ : r=y
  · subst y
    exact Nat.not_le_of_gt he (joint_value_dvd (A211384Rounding.positive hd) hc
      (o.charge hr hx hw hn.1.symm hn.2.2 hn.2.1 hd' h₄ h₆) t)
  exact Nat.not_le_of_gt he (joint_value_dvd (A211384Rounding.positive hd) hc
    (o.charge hr hx hy h₈ h₉ hn.1 hd' h₄ h₅) t)

theorem OriginManyRows.many (o : OriginManyRows p z i L) (h : Peak p p z)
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

end A211384Rounding
#print axioms A211384Rounding.OriginManyRows.retrieve
#print axioms A211384Rounding.OriginManyRows.many
