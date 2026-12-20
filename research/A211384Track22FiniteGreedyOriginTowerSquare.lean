import A211384Track22FiniteGreedyOriginTowerDemand

/-!
# Apportion the large repeated-side denominator to one strict rise with a large common prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginLargeRise (p z s : Nat) :=
  ∃ i t b, CornerIndex z i ∧ 1< i ∧ z/i<originCeiling p (2*(2*s)) ∧
    IsPrime t ∧ 0<b ∧ t^b∣multiplier (p*i) ∧ t^b∣lossDiv p p i ∧
    a (z-1)<(t^b)^originDemandPrice p p s ∧ Q p i<Q p (p*i)

theorem OriginDemand.rise (h : OriginDemand p p z c s)
    (hh : Peak p p z) (hz : originCeiling p (2*(2*s))≤z) :
    OriginLargeRise p z s := by
  have hp := Nat.zero_lt_of_lt hh.pair.left.large
  obtain ⟨t,w,i,j,ht,_,hx,b,hb,hw⟩ := h
  have hw' := hw.diagonal hp ht
  obtain ⟨hi,hj,hu,hv,_,hd,he⟩ := hw
  have h₀ : a (z-1)<(t^(b+1))^originDemandPrice p p s := by
    rw [originDemandPrice,Nat.pow_mul,←Nat.pow_mul t]
    exact lt_of_lt_of_le hx (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (Nat.zero_lt_of_lt ht.large) hb) _)
  have aux {x : Nat} (hi : CornerIndex z x) (hu : z/x<originCeiling p (2*(2*s)))
      (hd : t^(b+1)∣multiplier (p*x))
      (hl : t^((w-1)/2+b+1)∣lossDiv p p x) :
      OriginLargeRise p z s := by
    have h₁ := Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : b+1≤(w-1)/2+b+1)) hl
    have h₂ : 1<x := by
      have := hi.1
      by_contra! h₂
      rw [show x=1 by omega,Nat.div_one] at hu
      omega
    refine ⟨x,t,b+1,hi,h₂,hu,ht,by omega,hd,h₁,h₀,?_⟩
    have h₃ : 1<t^(b+1) := by
      simpa using Nat.pow_lt_pow_right ht.large (by omega : 0<b+1)
    apply hh.origin_strict_loss hi h₂ h₃ (c:=1)
    apply Nat.dvd_trans h₁
    have hm : 0<lossDiv p p x := loss_pos hp hi.1
    simpa using (residual_spec (v:=1) hm).mp (Nat.dvd_refl _)
  exact hw'.elim (aux hi hu hd) (aux hj hv he)

theorem Peak.origin_large_rise_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (hc : 0<c) (he : (2*c)^2≤a (z-1))
    (ho : (residual (requirement p p z) c).primeFactors.card≤s)
    (hr : originCeiling p (2*(2*s))≤z) (hv : ¬OriginLargeRise p z s) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.test_descent (by omega) hn (fun hf=>hv
    ((h.origin_demand hz hs hf hh hn hc he ho).rise h hr))

end A211384Rounding
#print axioms A211384Rounding.OriginDemand.rise
#print axioms A211384Rounding.Peak.origin_large_rise_descent
