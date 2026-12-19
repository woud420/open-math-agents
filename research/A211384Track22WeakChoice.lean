import A211384Track22SevenQR

/-!
# Choose a first nonincrease with largest predicted top term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


structure WeakPeak (p q z : Nat)  : Prop extends FirstWeak p q z where
  best : ∀ u v t, Pair u v → 1<t → u*v*t=p*q*z → value u v t≤value p q z

theorem weak_value (hq : 0<q) (hz : 0<z) :
    Q p (q*z)≤Q p z ↔ a (p*q*z)≤value p q z := by
  rw [value,Nat.mul_assoc,←quot p (q*z)]
  exact ⟨fun h => Nat.mul_le_mul_right _ h,fun h => Nat.le_of_mul_le_mul_right h
    (positive (Nat.mul_pos hq hz))⟩

theorem FirstWeak.choose (h : FirstWeak p q z) :
    ∃ u v t, WeakPeak u v t ∧ u*v*t=p*q*z := by
  let P := fun i => ∃ u v t, Pair u v ∧ 1<t ∧ u*v*t=p*q*z ∧ value u v t=i
  have hm (i) (hi : P i) : i≤a (p*q*z)*a (p*q*z) := by
    obtain ⟨u,v,t,hh,ht,he,rfl⟩ := hi
    rw [←he]
    exact value_le hh ht
  obtain ⟨i,⟨u,v,t,hh,ht,he,hv⟩,hi⟩ := largest_bounded (P:=P)
    ⟨_,p,q,z,h.pair,h.base,rfl,rfl⟩ hm
  have hq := h.pair.right.large
  have hk := hh.right.large
  have hz := h.base
  refine ⟨u,v,t,⟨⟨hh,ht,he.symm ▸ h.large,he.symm ▸ h.before,?_⟩,?_⟩,he⟩
  · apply (weak_value (by omega) (by omega)).mpr
    rw [he,hv]
    exact Nat.le_trans ((weak_value (by omega) (by omega)).mp h.weak)
      (hi _ ⟨p,q,z,h.pair,h.base,rfl,rfl⟩)
  intro a b c hab hc hg
  rw [hv]
  exact hi _ ⟨a,b,c,hab,hc,hg.trans he,rfl⟩

theorem WeakPeak.symm (h : WeakPeak p q z) : WeakPeak q p z := by
  refine ⟨h.toFirstWeak.symm,?_⟩
  rw [Nat.mul_comm q p,value_symm q p]
  exact h.best

theorem weak_peak_exists (h : ¬Prior n) :
    ∃ p q z, WeakPeak p q z ∧ p≤q ∧ p*q*z<n := by
  obtain ⟨a,b,c,hh,hl⟩ := weak_of_drop h
  obtain ⟨p,q,z,hw,he⟩ := hh.choose
  rcases Nat.le_total p q with hs|hs
  · exact ⟨p,q,z,hw,hs,by omega⟩
  exact ⟨q,p,z,hw.symm,hs,by rw [Nat.mul_comm q];omega⟩

end A211384Rounding
#print axioms A211384Rounding.weak_value
#print axioms A211384Rounding.FirstWeak.choose
#print axioms A211384Rounding.WeakPeak.symm
#print axioms A211384Rounding.weak_peak_exists
