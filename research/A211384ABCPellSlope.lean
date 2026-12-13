import A211384ABCPellCriticalTight
import A211384ABCPellSlopeSize
import A211384BridgeCubic

/-!
# A forbidden interval about every short rational slope

Write E=a(q), F=a(q−1), G=E−F, K=a(p−1)/F and H for the
square multiplier. In the small-mass case the normalized quotient
GK stays more than H^(1/1700) away from short rational multiples of H
after clearing the denominator. No primality assumption on q is needed.
-/

namespace A211384ABC
open A211384Bridge Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 30000000

theorem away_slope {X H D K R N : ℕ}
    (hn : 64≤N) (hh : N^1700≤H)
    (hx : X≤N*H^3) (hx' : H^3≤N*X) (hX : 0<X)
    (hk : 2≤K) (hr : 0<R)
    (he : (X:ℤ)*R=K^3*H-K^2*(H+1)+(1-(K:ℤ))*R)
    (hd : 0<D) (hd' : D≤N) (hmod : (H:ℤ)-1∣2*D*X)
    (hav : Avoid X H) {u v : ℕ}
    (hu : 0<u) (hu' : u≤N) (hv : 0<v) (hv' : v≤N) :
    u*H+N<v*K ∨ v*K+N<u*H := by
  by_contra! h
  have hh' : N^12≤H := (Nat.pow_le_pow_right (by omega) (by decide : 12≤1700)).trans hh
  let w := (v:ℤ)*K-u*H
  have hw : |w|≤N := by unfold w; rw [abs_le]; omega
  obtain ⟨x,y,hx₀,hy₀,hx₁,hy₁,h₀⟩ := Slope.near
    (K:=K) (D:=D) (R:=R) (H:=H) (X:=X) (N:=N) (u:=u) (v:=v) (by omega) (by exact_mod_cast hh')
    (by exact_mod_cast hx) (by exact_mod_cast hx') (by omega) (by omega) (by omega)
    he (by omega) (by omega) hmod (by omega) (by omega) (by omega) (by omega)
    hw (by unfold w; ring)
  lift x to ℕ using hx₀.le
  lift y to ℕ using hy₀.le
  have h₁ := hav x y (N^17) (by omega) (by omega) (by exact_mod_cast hx₁) (by exact_mod_cast hy₁)
    (by rw [←pow_mul];exact hh)
  rw [abs_le] at h₀
  rcases h₁ with h₁|h₁
  · have h₂ : 2*(y:ℤ)*X+N^17*(H:ℤ)^2<x*(H:ℤ)^3 := by exact_mod_cast h₁
    omega
  have h₂ : x*(H:ℤ)^3+N^17*(H:ℤ)^2<2*(y:ℤ)*X := by exact_mod_cast h₁
  omega

private theorem slope_size {X H D m : ℕ} (hh : 1<H) (hx : 0<X)
    (hd : 0<D) (hd' : D^100000<H) (hl : 50000000*L 2≤L X)
    (h₁ : 29999*L H<10000*L X) (h₂ : 10000*L X<30001*L H) (hm : m^1700≤H) :
    ∃ N : ℕ, 64≤N ∧ N^1700≤H ∧ D≤N ∧ m≤N ∧ X≤N*H^3 ∧ H^3≤N*X := by
  have hH : 0<H := by omega
  have hp := lpos (by decide : 1<(2:ℕ))
  have h₃ : ∀ P Q : ℕ, 0<Q → 1700*(L 2+L P-L Q)≤L H → (P/Q+1)^1700≤H := by
    intro P Q hQ h₅
    by_cases ht : P/Q=0
    · simpa [ht] using hh.le
    have h₄ : 0<P := by
      by_contra! he
      simp [show P=0 by omega] at ht
    have h₆ : (P/Q+1)*Q≤2*P := by
      apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self P Q))
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (show P/Q+1≤2*(P/Q) by omega)
    have h₇ := lmono (Nat.mul_pos (Nat.succ_pos _) hQ) h₆
    rw [lmul (by positivity) hQ,lmul (by decide) h₄] at h₇
    by_contra! he
    have h₈ : L H<L ((P/Q+1)^1700) := by
      exact Real.log_lt_log (by positivity) (by exact_mod_cast he)
    rw [lpow] at h₈
    norm_num at h₈
    linarith only [h₇,h₈,h₅]
  have h₄ := h₃ X (H^3) (by positivity) (by
    rw [lpow];norm_num;linarith only [hl,h₂,hp])
  have h₅ := h₃ (H^3) X hx (by
    rw [lpow];norm_num;linarith only [hl,h₁,h₂,hp])
  have h₆ : 64^1700≤H := by
    by_contra! h
    have h₇ := lmono hH h.le
    rw [show (64:ℕ)=2^6 by decide,←pow_mul,lpow] at h₇
    norm_num at h₇
    linarith only [h₇,hl,h₂,hp]
  have h₇ : D^1700≤H := (Nat.pow_le_pow_right hd (by decide : 1700≤100000)).trans hd'.le
  let N := max 64 (max D (max m (max (X/H^3+1) (H^3/X+1))))
  refine ⟨N,by unfold N;omega,?_,by unfold N;omega,by unfold N;omega,?_,?_⟩
  · have h : N=64 ∨ N=D ∨ N=m ∨ N=X/H^3+1 ∨ N=H^3/X+1 := by unfold N;omega
    rcases h with h|h|h|h|h <;> rw [h]
    · exact h₆
    · exact h₇
    · exact hm
    · exact h₄
    · exact h₅
  · apply (Nat.lt_mul_div_succ X (pow_pos hH 3)).le.trans
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (by unfold N;omega)
  apply (Nat.lt_mul_div_succ (H^3) hx).le.trans
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (by unfold N;omega)

theorem slope_gap :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, p+1=2*q → p.Prime →
      a (p^2)=a (p^2-1)+1 →
      let K := a (p-1)/a (q-1)
      let G := a q-a (q-1)
      let H := (a (p^2)-a p)/(a p*a (p-1))
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 20000000 ∨
        ∀ u v m : ℕ, 0<u → u≤ m → 0<v → v≤ m → m^1700≤H →
          u*H+m<v*(G*K) ∨ v*(G*K)+m<u*H := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (heightThreshold (1/20000000) : ℝ)),
    h.eventually (eventually_ge_atTop (50000000*L 2)),eventually_ge_atTop 10,
    avoid_cubic] with p ht hl hp₀ hs q hq hp hu K G H
  by_cases hm : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 20000000
  · exact .inl hm
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have he : a q=a (q-1)+G := by have := increasing (show q-1<q by omega); unfold G; omega
  have hg : 0<G := by have := increasing (show q-1<q by omega); omega
  have hk : a (p-1)=K*a (q-1) := by
    have h₀ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
    rw [mul_comm K,Nat.mul_div_cancel' h₀]
  have hy := pos (p-1) (by omega)
  obtain ⟨J,hJ,ha,hb⟩ := split_square hp (by omega) hu
  have hH : H=J := by
    unfold H
    rw [ha,mul_add,mul_one,←mul_assoc,Nat.add_sub_cancel,
      Nat.mul_div_cancel_left _ (Nat.mul_pos (pos p hp.pos) hy)]
  rw [←hH] at ha hb
  obtain ⟨hlo,_,hav⟩ := (hs hp hu H ha).resolve_left fun h' => hm (h'.trans_le
    (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  have hh : 1<H := by
    by_contra! h
    have h₀ := Nat.pow_le_pow_left h 100
    rw [one_pow] at h₀
    have h₁ : 1≤(a p)^32 := Nat.one_le_pow _ _ (pos p hp.pos)
    omega
  have hK : 2≤K := by
    have h := increasing (show q-1 < p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1) < K*a (q-1) by omega)
  have h₁ := lmono hp.pos (increasing.id_le p)
  have ht' : (heightThreshold (1/20000000) : ℝ) ≤ L (a p) := le_trans ht h₁
  have hl' : 50000000*L 2 ≤ L (a p) := le_trans hl h₁
  obtain ⟨D,hD,hD',hmod,h₂,h₃⟩ := tight_modulus hx hy hh ha hb ht' hl' hm
  have h₄ : (H:ℤ)-1 ∣ 2*D*(a p:ℤ) := by
    obtain ⟨z,hz⟩ := hmod
    have h₅ : (D:ℤ)*(H*((a p:ℤ)+a (p-1))+1)=(H^2-1)*(z:ℤ) := by
      rw [←show ((H^2-1:ℕ):ℤ)=H^2-1 by
        rw [Nat.cast_sub ((one_lt_pow₀ hh (by decide : 2≠0)).le)]
        push_cast
        rfl]
      exact_mod_cast hz
    refine ⟨(H+1:ℤ)*z-D*(a p+a (p-1):ℤ), ?_⟩
    have hx' : (a p:ℤ)=a (p-1)+1 := by exact_mod_cast hx
    linear_combination h₅+D*hx'
  have hdiv : a q ∣ K*a (q-1)*(a p*H+1) := by
    rw [← hk,← hb]
    exact term_dvd (show q ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,hq]
      exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have hx' : a p=K*a (q-1)+1 := by omega
  obtain ⟨R,hr,her⟩ := Slope.initial hx' he hK hg hh hdiv
  have h₅ := Slope.normalized (X:=a p) (K:=K) (E:=a q) (F:=a (q-1)) (G:=G) (R:=R) (H:=H)
    (by exact_mod_cast hx') (by exact_mod_cast he) (by exact_mod_cast her)
  right
  intro u v m hu₀ hu' hv₀ hv' hM
  obtain ⟨N,hn,hn',hND,hNm,hNX,hNH⟩ := slope_size hh (pos p hp.pos) hD hD' hl' h₂ h₃ hM
  have h₆ := away_slope hn hn' hNX hNH (pos p hp.pos) (K:=G*K) (R:=G*R)
    (hK.trans (Nat.le_mul_of_pos_left _ hg)) (by positivity) (by push_cast;exact h₅)
    hD hND h₄ hav hu₀ (hu'.trans hNm) hv₀ (hv'.trans hNm)
  omega

end A211384ABC

#print axioms A211384ABC.slope_gap
