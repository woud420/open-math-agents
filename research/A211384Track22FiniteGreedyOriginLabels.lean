import A211384Track22FiniteGreedyOriginFilter

/-!
# Large local multiplier powers from different prime deletion rows have distinct bases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginLabel (p q z b c k : Nat) (l : Finset Nat) (i t : Nat) :=
  k*originReturn p q z i l<originBid p q z (originCutoff z b*c) i l ∧
  k*Nat.gcd (originFoot p q z i) (originBill p q z (originCutoff z b*c) i l) <
    originTop p q z i*originRepeat p q z i l ∧
  IsPrime t ∧ ∃ u v w, OriginInside p q i u v ∧ 0<w ∧ b<t^w ∧
    t^w∣originJoint p q z (originStrip p q z b c i l) u v ∧
    t^w∣originBid p q z (originCutoff z b*c) i l ∧
    CornerSupply p z b (t^w) u ∧ CornerSupply q z b (t^w) v

theorem OriginLabel.prime (h : OriginLabel p q z b c k l i t) :
    IsPrime t ∧ t∣originBid p q z (originCutoff z b*c) i l := by
  obtain ⟨_,_,ht,_,_,_,_,hw,_,_,hd,_⟩ := h
  exact ⟨ht,Nat.dvd_trans (dvd_pow_self t hw.ne') hd⟩

def OriginObstacle (p q z b c k m : Nat) :=
  ∃ l : Finset Nat,OriginFamily p q z (originCutoff z b*c) k m l ∧ l.Nonempty ∧
  ∃ f : Nat→Nat,Set.InjOn f ↑l ∧ ∀ i∈l,OriginLabel p q z b c k l i (f i)

theorem OriginFamily.labels (h : OriginFamily p q z (originCutoff z b*c) k m l)
    (hh : Peak p q z) (hc : ¬Nat.Prime z) (ha : a (q*z)=modulus (q*z))
    (hb : 3≤b) (hk : Nat.lcmUpto b≤k) : OriginObstacle p q z b c k m := by
  have hp := hh.pair.left
  have hq := hh.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz := Nat.zero_lt_of_lt hh.base
  have he : ∀ i∈l,∃ t,OriginLabel p q z b c k l i t := by
    intro i hi
    obtain ⟨t,u,v,w,ht,hu,hv,hh',hw,hw',hd,hf⟩ := h.local_power hp hq hz ha hk hi
    have h₁ := Nat.dvd_trans hd (Nat.gcd_dvd_right ..)
    have h₂ := Nat.dvd_trans h₁ (corner_new_raw (z:=z) hp' hq' hu.1 hv.1)
    have h₃ := Nat.dvd_trans h₁ (corner_charge hp' hq' hu.1 hv.1)
    exact ⟨t,h.bid hp' hq' hz hi,h.collision hh (fun h'=>hc (prime_iff.mp h')) hi,
      ht,u,v,w,hh',hw,hw',hd,hf,
      corner_supply hp hq hz hu hv hb hw' h₂ (Nat.dvd_trans h₃ (Nat.gcd_dvd_left ..)),
      corner_supply hq hp hz hv hu hb hw' (by rwa [corner_link_swap])
        (Nat.dvd_trans h₃ (Nat.gcd_dvd_right ..))⟩
  choose! f hf using he
  refine ⟨l,h,h.nonempty,f,?_,hf⟩
  intro i hi j hj heq
  by_contra hn
  obtain ⟨ht,h₁⟩ := (hf i hi).prime
  have h₂ := (hf j hj).prime.2
  rw [←heq] at h₂
  have h₃ := Nat.dvd_gcd h₁ h₂
  rw [show Nat.gcd _ _=1 from h.private_separate hp' hq' hz hi hj hn] at h₃
  exact (Nat.ne_of_gt ht.large) (Nat.eq_one_of_dvd_one h₃)

end A211384Rounding
#print axioms A211384Rounding.OriginFamily.labels
#print axioms A211384Rounding.OriginLabel.prime
