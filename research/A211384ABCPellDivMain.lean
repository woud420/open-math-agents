import A211384ABCPellDivScale
import A211384ABCPellDivDetect
import A211384ABCPellDivDisc

/-!
# Exclusion of the regular conic

Use the cubic pair F and D G, whose product is a sixth power
times the small factor R |Q|³ k.
-/

namespace A211384ABC.DivGap
open CubicSplit OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2600000
set_option exponentiation.threshold 120000000

theorem exclude {H K X u v t g D s R k Z b : ℕ} {j X₀ Y W G₀ k₀ : ℤ}
    {U T : ℤ} (hU : U.natAbs=u) (hT₀ : T.natAbs=t) (hk : 100≤K) (hh : (K^40)^100000≤H)
    (hη : (heightThreshold (1/1000):ℝ) ≤ L H / 10)
    (hx : X₀=Y+1) (hy : X≤Y.natAbs+1) (hx' : H^3≤K*X)
    (hb₀ : 0<b) (hb₁ : b≤K)
    (hd : 0<D) (hd' : D≤K) (hs : 0<s) (hs' : s≤K) (hr : 0<R) (hr' : R≤K)
    (hk' : k≤K) (hkk : k₀.natAbs=k) (hk₁ : 0<k) (hz₁ : 0<Z)
    (hj : j.natAbs≤K) (ht : 1≤t) (ht' : 2*t≤K*H)
    (her : b*(b*Y+T)*R+s*b*T*(W+1)=s*W*T^2)
    (hu : t=g*u) (hu₁ : T=G₀*U) (hv₁ : b*(W+1)=G₀*v)
    (hW : W.natAbs=H) (hG : G₀.natAbs=g)
    (he : G₀*quad D s R j U v=b*lin D R j U v)
    (hco : IsCoprime U (v:ℤ)) (hZ : res D s R j≠0)
    (hprod : D*(X₀*W+1)=(W+1)*k₀*Z^6) : False := by
  have hk₀ : 100≤K^40 := hk.trans (Nat.le_self_pow (by decide) _)
  have hh₀ : 2≤H := le_trans (le_trans (by decide : 2≤100) hk₀)
    ((Nat.le_self_pow (by decide) _).trans hh)
  have hgv := congrArg Int.natAbs hv₁
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,hG,Int.natAbs_natCast] at hgv
  have hv : H≤g*v+1 := by
    have h₀ := Nat.le_mul_of_pos_left (W+1).natAbs hb₀
    clear * - h₀ hgv hW;omega
  have hv' : g*v≤2*K*H := by
    rw [←hgv,mul_comm 2 K,mul_assoc]
    exact Nat.mul_le_mul hb₁ (by clear * - hW hh₀;omega)
  obtain ⟨hg₀,hv₀,hu₀,hQ,hQ'⟩ :=
    coordinates hG hU hk hd' hs' hr' hj hb₀ hb₁ hh₀ ht' hu hv he hco hZ
  obtain ⟨hT,hT',huv,hsize⟩ := heights hU hT₀ hW hk
    ((Nat.le_self_pow (by decide) _).trans hh) hy hx' hb₀ hb₁ hs' hr hr' ht her hu hv hv' hg₀ hv₀ hu₀
    hQ (first_factor he (by positivity) hu₁ hv₁)
  have hd₁ : (D:ℤ).natAbs≤K := hd'
  have hs₁ : (s:ℤ).natAbs≤K := hs'
  have hr₁ : (R:ℤ).natAbs≤K := hr'
  obtain ⟨hp,hq,hr₂,_,_⟩ := small_coeff hk hd₁ hs₁ hr₁ hj
  obtain ⟨ha,hb,hc,hb',hc',hm,hn⟩ := first_coeff hk hd₁ hs₁ hr₁ hj
  obtain ⟨hf,hg,hi,hj'⟩ := second_coeff hk hd₁ hs₁ hr₁ hj
  have h₁ : K^3≤K^40 := Nat.pow_le_pow_right (by clear * - hk;omega) (by decide)
  have h₂ : K^8≤K^40 := Nat.pow_le_pow_right (by clear * - hk;omega) (by decide)
  have h₃ : K^12≤K^40 := Nat.pow_le_pow_right (by clear * - hk;omega) (by decide)
  have h₄ : K^40≤K^40 := le_rfl
  let Q := quad D s R j U v
  have h₅ : ((D:ℤ)*Q^2).natAbs ≤ K^40 := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    apply (Nat.mul_le_mul hd₁ (Nat.pow_le_pow_left hQ' 2)).trans
    rw [←pow_mul,←pow_succ']
    exact Nat.pow_le_pow_right (by clear * - hk;omega) (by decide)
  have h₆ : R*Q.natAbs^3*k ≤ K^40 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul hr' (Nat.pow_le_pow_left hQ' 3)) hk').trans
    rw [←pow_mul,←pow_succ',←pow_succ]
    exact Nat.pow_le_pow_right (by clear * - hk;omega) (by decide)
  have h₇ : Q≠0 := Int.natAbs_pos.mp hQ
  let G' := cubic (D*C₃ D s R j) (D*C₂ D s R j) (D*C₁ D s R j) (D*C₀ R j) U v
  have hG' : G' = D*G D s R j U v := by unfold G' G cubic;ring
  have hfg : (F D s R j U v).natAbs*G'.natAbs=R*Q.natAbs^3*k*Z^6 := by
    have hz := product (Q:=Q) rfl he (by positivity) hu₁ hv₁ (by clear * - hh₀ hW;omega) hx her hprod
    rw [hG',←Int.natAbs_mul,←mul_left_comm (D:ℤ),hz]
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,hkk]
  have hFG : 0<(F D s R j U v).natAbs*G'.natAbs := by
    rw [hfg]
    change 0<R*(quad D s R j U v).natAbs^3*k*Z^6
    positivity
  have hQe : (2*(D:ℤ)*s*U^2+(-2*D*(s+R))*U*v+(-j)*v^2)=Q := by
    unfold Q quad;ring
  have hJ : (D:ℤ)*Q^2≠0 := mul_ne_zero (by positivity) (pow_ne_zero _ h₇)
  refine detect hk₀ hh hT (hT'.trans (Nat.mul_le_mul_right _ h₄)) hη hco
    (show U.natAbs≤u+v by rw [hU];exact Nat.le_add_right ..) (show (v:ℤ).natAbs≤u+v by simp)
    (by rw [hU,Int.natAbs_natCast];exact huv.trans (Nat.mul_le_mul_right _ h₄))
    (by positivity) (hp.trans h₁) (hq.trans h₁) (hr₂.trans h₁)
    (by rw [hQe];exact hQ) (by rw [hQe];exact hQ'.trans h₃)
    (by unfold A;exact mul_ne_zero (mul_ne_zero (by decide) (by positivity)) (by positivity))
    (ha.trans h₂) (hb.trans h₂) (hc.trans h₂) (hb'.trans h₂) (hc'.trans h₂) ?_
    (hf.trans h₂) (hg.trans h₂) (hi.trans h₂) (hj'.trans h₂)
    (hm.trans h₂) (hn.trans h₂) (neg_ne_zero.mpr (by positivity)) h₅ hJ
    (Nat.pos_of_mul_pos_right hFG) (Nat.pos_of_mul_pos_left hFG)
    (hsize.trans (Nat.mul_le_mul_right _ h₄)) hfg h₆ ?_ ?_
  · intro hj₀
    unfold B
    rw [hj₀,sub_zero]
    positivity
  · intro w hw hw'
    apply common_dvd (Q:=Q) rfl hw
    rw [←hG']
    exact hw'
  · intro hΔ
    obtain ⟨hΔ₁,hΔ₂⟩ := disc (by exact_mod_cast hr) (by exact_mod_cast hs)
      (by exact_mod_cast hd) hΔ
    refine ⟨hΔ₁,?_⟩
    simp only [cubic,A,B,neg_neg,zero_mul,add_zero]
    exact hΔ₂

end A211384ABC.DivGap

#print axioms A211384ABC.DivGap.exclude
