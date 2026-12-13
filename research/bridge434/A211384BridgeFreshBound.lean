import A211384BridgeFreshQuadratic
import A211384BridgeCubeHalf

/-!
# The large fresh case at the upper half-index

The quadratic obstruction bounds E via (E−1)K=X−1, Et<H K and
m(H+1)=D(K+t). The bound does not require that E is any perfect power.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2200000

namespace Fresh

variable {X E K H D t m : ℕ}

theorem bound (hh : 1<H) (hd : 0<D) (he : 1<E) (hk : 1<K) (hx : 0<X)
    (h : X+K=K*E+1) (ht : 0<t) (hm : 0 < m)
    (ht' : E*t+(H+1)=H*K) (hm' : D*(K+t)=(H+1)*m)
    (h₀ : H-1 ≤ (16*max m (D*t))^2) (hl : 100000*L 2≤L H)
    (hd' : D^100≤H) (hₗ : 332*L X < 1000*L H) (hᵤ : 999*L H < 334*L X) :
    E^500 < X^293 := by
  by_contra! he'
  have hh' : 0<H := by omega
  have hk' : 0<K := by omega
  have he₀ : 0<E := by omega
  have h₁ := lmono (pow_pos hx 293) he'
  have h₂ := lmono (pow_pos hd 100) hd'
  have h₃ := lmono (Nat.mul_pos hk' he₀) (show K*E ≤ 2*X by
    have := Nat.mul_le_mul_left K (show 2≤E by omega)
    omega)
  have h₄ := lmono (Nat.mul_pos he₀ ht) (show E*t ≤ H*K by omega)
  have h₅ := lmono (Nat.mul_pos hh' hm) (show H*m ≤ D*(2*max K t) by
    apply le_trans _ (Nat.mul_le_mul_left D (show K+t≤2*max K t by omega))
    rw [hm',add_mul,one_mul];omega)
  have h₆ := lmono hh' (show H ≤ 2*(16*max m (D*t))^2 by omega)
  rw [lpow,lpow] at h₁
  rw [lpow] at h₂
  rw [lmul hk' he₀,lmul (by decide) hx] at h₃
  rw [lmul he₀ ht,lmul hh' hk'] at h₄
  rw [lmul hh' hm,lmul hd (by positivity),lmul (by decide) (by positivity)] at h₅
  rw [lmul (by decide) (by positivity),lpow,lmul (by decide) (by positivity),
    show L 16=4*L 2 by simpa using lpow 2 4] at h₆
  norm_num at h₁ h₂ h₆
  have h₇ : L (max K t)≤13*L H/10 := by
    apply UpperCube.log_max <;> linarith only [h₁,h₃,h₄,hl,hₗ,hᵤ,lpos hh]
  have h₈ : L (max m (D*t))≤499*L H/1000 := by
    apply UpperCube.log_max
    · linarith only [h₂,h₅,h₇,hl,lpos hh]
    rw [lmul hd ht]
    linarith only [h₁,h₂,h₃,h₄,hl,hᵤ,lpos hh]
  linarith only [h₆,h₈,hl,lpos hh]

theorem coprime {Y : ℕ} (hx : X=Y+1) (he : E∣X*H+1) (hc : E.Coprime Y) :
    E.Coprime (H+1) := by
  have h₁ : (X*H+1).Coprime H := by rw [Nat.coprime_mul_right_add_left];exact Nat.coprime_one_left _
  have h₂ := hc.mul_right (h₁.of_dvd_left he)
  obtain ⟨s,hs⟩ := he
  have h₃ : E.gcd (H+1) ∣ Y*H := by
    have h₄ : E.gcd (H+1) ∣ Y*H+(H+1) := by
      rw [show Y*H+(H+1)=X*H+1 by rw [hx];ring,hs]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
    exact (Nat.dvd_add_left (Nat.gcd_dvd_right ..)).mp h₄
  exact Nat.eq_one_of_dvd_coprimes h₂ (Nat.gcd_dvd_left ..) h₃

end Fresh

theorem Early.fresh_size {p H E K : ℕ} (hp : Early p H)
    (hl : 100000*L 2≤L H) (hk : 1<K) (he : 1<E)
    (hx : a p + K=K*E+1) (hc : E.Coprime (a p-1)) (hv : E∣a p*H+1) :
    E^500 < (a p)^293 := by
  obtain ⟨D,J,B,C,F,h⟩ := hp.twist
  have hx' := h.pos.1
  have hv' := Fresh.coprime (show a p=a p-1+1 by omega) hv hc
  obtain ⟨t,m,ht,hm,ht',hm'⟩ := Fresh.quotients h.hh hk h.hd hx hv' hv ⟨_,h.hv⟩
  have hu : H-1 ∣ D*a p := by
    have h' : (H-1) ∣ D*((a p-1)*H+1) := ⟨_,h.hu⟩
    have h'' : D*((a p-1)*H+1)=D*a p+D*(a p-1)*(H-1) := by
      have h₁ : 1≤H := h.hh.le
      nth_rw 1 [←Nat.sub_add_cancel h₁]
      have h₂ : a p-1+1=a p := by omega
      linear_combination D*h₂
    rw [h''] at h'
    exact (Nat.dvd_add_left (dvd_mul_left ..)).mp h'
  exact Fresh.bound h.hh h.hd he hk (by omega) hx ht hm ht' hm'
    (Fresh.quadratic h.hh h.hd ht hx ht' hm' hu) hl h.ht hp.lower hp.upper

theorem fresh_half :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, q.Prime → p+1=2*q → (a q).Coprime (a (p-1)) →
        large_five p ∨ (a q)^500 < (a p)^293 := by
  filter_upwards [early_avoid,eventually_ge_atTop 7] with p hw hp₀ hp hu q hq hpq hc
  rcases hw hp hu with h | ⟨H,h,hb,_,hl⟩
  · exact .inl h
  have hq₀ : 3≤q := by omega
  have he := OMA.A211384.prime_increment q hq₀ hq
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hy : a (q-1) < a (p-1) := increasing (by omega)
  obtain ⟨K,hK⟩ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
  rw [mul_comm] at hK
  have hK' : 1<K := by
    by_contra! hn
    have := Nat.mul_le_mul_right (a (q-1)) hn
    rw [one_mul] at this
    omega
  have hv := term_dvd (show q ∣ p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,hpq]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  rw [hb] at hv
  exact .inr (h.fresh_size (E:=a q) hl hK' ((show 1<q by omega).trans_le (increasing.id_le q))
    (by rw [hx,hK,he];ring) (by rw [hx,Nat.add_sub_cancel];exact hc)
    (hc.dvd_of_dvd_mul_left hv))

#print axioms fresh_half

end A211384Bridge
