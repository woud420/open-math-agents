import A211384BridgeGcdLarge

/-!
# A small common divisor rules out the two large alternatives
-/

namespace A211384Bridge.SharedHalf
open A211384ABC
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 100000000

theorem fine {X Y H D N E K c : ℕ} (hh : 1<H) (hl : 100000*L 2≤L H)
    (hx : X=Y+1) (hk : 1<K) (he : 1<E) (hx' : X+K=K*E+1)
    (he' : E∣Y*(X*H+1)) (hc : c=E.gcd Y) (hc' : c^4000≤H)
    (hd : 0<D) (hd' : D≤N) (hn : N^100000000≤H)
    (hs : X≤N*H^3) (hv : H+1∣D*(X*H+1)) (ha : Avoid X H) :
    16*E<H^2 ∧ 4*E^2<H*X := by
  by_contra! h
  have h₀ : H^2≤16*E ∨ H*X≤4*E^2 := by omega
  let e := E/c
  let g := e.gcd (H+1)
  obtain ⟨hc₀,he₀,hg,he₁,hv₁,hgc⟩ := factor hx he' (by omega) hc rfl rfl
  have h₁ : X+K=K*(c*e)+1 := by rw [hx',←show E=c*e from he₁]
  obtain ⟨t,m,ht,hm,ht',hm'⟩ := quotients hh hk hd h₁ hv₁ hv rfl
  have hn₀ := hd.trans_le hd'
  have h₂ := lmono (pow_pos hn₀ 100000000) hn
  have h₃ := lmono (pow_pos hc₀ 4000) hc'
  have h₄ := lmono (show 0<X by omega) hs
  rw [lpow] at h₂ h₃
  rw [lmul hn₀ (by positivity),lpow] at h₄
  norm_num at h₂ h₃ h₄
  have h₅ : 2000*L (D*g)≤L H := by
    rw [lmul hd hg]
    linarith only [h₂,h₃,lmono hd hd',lmono hg (Nat.le_of_dvd hc₀ hgc),lpos hh]
  have h₆ := large hh hl (by omega : 0<X) hk he he₁ (Nat.mul_pos hd hg) hc₀ ht hm
    hx' ht' hm' ha h₀ h₅ (by linarith only [h₂,h₄,lpos hh])
  linarith only [h₃,h₆,lpos hh]

#print axioms fine

end A211384Bridge.SharedHalf
