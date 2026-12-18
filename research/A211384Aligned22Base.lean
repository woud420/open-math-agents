import A211384Aligned22Sharp

/-!
# Strict prime-power growth on the upper side gives a smaller bad term or a decrease
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem lower_multiple (h : Aligned n p q l V) (hm : ¬Earlier n)
    (hr : r.Prime) (hs : a (n-1)=r^k) :
    ∃ j d, 2≤j ∧ 7≤d ∧ 6∣d-1 ∧ V=r^j ∧ a q=V^(d-1) ∧ k=j*d := by
  obtain ⟨j,d,hj,hd,hf,hv,hq,hk⟩ := h.lower_six hr hs
  have hj' : 2≤j := by
    by_contra! hh
    rw [show j=1 by omega,pow_one] at hv
    exact hm (h.prime_lower (hv.symm ▸ hr)).2
  exact ⟨j,d,hj',hd,hf,hv,hq,hk⟩

theorem upper_multiple (h : Aligned n p q l V) (hm : ¬Decrease n)
    (hr : r.Prime) (hs : a n=r^k) :
    ∃ j d, 2≤j ∧ 4≤d ∧ 3∣d-1 ∧ V+1=r^j ∧ a p=(V+1)^(d-1) ∧ k=j*d := by
  obtain ⟨j,d,hj,hf,hd,hv,hp,hk⟩ := h.power_third hr hs
  have hj' : 2≤j := by
    by_contra! hh
    rw [show j=1 by omega,pow_one] at hv
    exact hm (h.prime_upper (hv.symm ▸ hr)).2.2.2.2.2
  exact ⟨j,d+1,hj',by omega,by omega,hv,by rwa [Nat.add_sub_cancel],hk⟩

theorem lower_short (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a (n-1)=r^k) (hk : k<14) : Earlier n := by
  by_contra hm
  obtain ⟨j,d,hj,hd,_,_,_,he⟩ := h.lower_multiple hm hr hs
  have := Nat.mul_le_mul hj hd
  omega

theorem upper_short (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a n=r^k) (hk : k<8) : Decrease n := by
  by_contra hm
  obtain ⟨j,d,hj,hd,_,_,_,he⟩ := h.upper_multiple hm hr hs
  have := Nat.mul_le_mul hj hd
  omega

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.lower_multiple
#print axioms A211384Reflect19.Aligned.upper_multiple
#print axioms A211384Reflect19.Aligned.lower_short
#print axioms A211384Reflect19.Aligned.upper_short
