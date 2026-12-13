import A211384BridgeGcdAvoid

/-!
# The large branch forces a large common divisor
-/

namespace A211384Bridge.SharedHalf
open A211384ABC
set_option maxHeartbeats 2200000

variable {X H K E e c J g D t m : ℕ}

theorem large (hh : 1<H) (hl : 100000*L 2≤L H)
    (hx' : 0<X) (hk : 1<K) (he' : 1<E) (he : E=c*e)
    (hj : 0<J) (hc : 0<c) (ht : 0<t) (hm : 0 < m)
    (hx : X+K=K*E+1) (ha : e*t+(H+1)=H*K)
    (hb : J*(c*K+t)=(H+1)*m) (hv : Avoid X H)
    (hs : H^2≤16*E ∨ H*X≤4*E^2) (hj' : 2000*L J≤L H)
    (hs' : 10000*L X≤30001*L H) : L H < 2000*L c := by
  by_contra! h
  have hH : 0<H := by omega
  have hK : 0<K := by omega
  have hE : 0<E := by omega
  have he₀ : 0<e := Nat.pos_of_mul_pos_left (show 0<c*e by omega)
  have h₁ := lmono (Nat.mul_pos hK hE) (show K*E≤2*X by
    have := Nat.mul_le_mul_left K (show 2≤E by omega)
    omega)
  have h₂ := lmono (Nat.mul_pos he₀ ht) (show e*t≤H*K by omega)
  have h₃ := lmono (Nat.mul_pos hH hm) (show H*m ≤ J*(2*max (c*K) t) by
    apply le_trans _ (Nat.mul_le_mul_left J (show c*K+t≤2*max (c*K) t by omega))
    rw [hb,add_mul,one_mul];omega)
  rw [lmul hK hE,lmul (by decide) hx'] at h₁
  rw [lmul he₀ ht,lmul hH hK] at h₂
  rw [lmul hH hm,lmul hj (by positivity),lmul (by decide) (by positivity)] at h₃
  have h₄ : L E=L c+L e := by rw [he,lmul hc he₀]
  have h₅ : 1000*L t≤L H ∧ 10000*L K ≤ 10002*L H := by
    rcases hs with hs|hs
    · have h₆ := lmono (pow_pos hH 2) hs
      rw [lpow,lmul (by decide) hE,show L 16=4*L 2 by simpa using lpow 2 4] at h₆
      norm_num at h₆
      constructor <;> linarith only [h₆,h₁,h₂,h₄,hl,hs',h,lpos hh]
    have h₆ := lmono (Nat.mul_pos hH hx') hs
    rw [lmul hH hx',lmul (by decide) (pow_pos hE _),UpperCube.log_four,lpow] at h₆
    norm_num at h₆
    constructor <;> linarith only [h₆,h₁,h₂,h₄,hl,hs',h,lpos hh]
  have h₆ : L (max (c*K) t) ≤ 1001*L H/1000 := by
    apply UpperCube.log_max
    · rw [lmul hc hK];linarith only [h,h₅.2,lpos hh]
    linarith only [h₅.1,lpos hh]
  let M := max (max J c) (max t m)
  have hm₀ : 0<M := by unfold M;omega
  have h₇ : L M ≤ L H/500 := by
    unfold M
    apply UpperCube.log_max <;> apply UpperCube.log_max <;>
      linarith only [h₃,h₅.1,h₆,h,hl,hj',lpos hh]
  rw [he] at hx
  have h₈ := lmono hH (avoid (M:=M) hh hj hc ht hm (by unfold M;omega)
    (by unfold M;omega) (by unfold M;omega) (by unfold M;omega) hx ha hb hv).le
  rw [lpow,lmul (by decide) (pow_pos hm₀ _),lpow,
    show L 64=6*L 2 by simpa using lpow 2 6] at h₈
  norm_num at h₈
  linarith only [h₇,h₈,hl,lpos hh]

#print axioms large

end A211384Bridge.SharedHalf
