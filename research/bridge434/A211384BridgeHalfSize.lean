import A211384BridgeDenomAvoid

/-!
# Quantitative exclusions at the upper half

At a polynomially small increment G=a(q)−a(q−1), a polynomially small
increase to a(p+1) in units of a(q), and p+1=2q, the reduced denominator
of a(p−1)/(a(q−1)a(q)) cannot be small as well.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 110000

private theorem scale_cut {H X F G E t s m : ℕ}
    (hh : 1<H) (he : E=F+G) (hf : 2≤F) (hs : 0<s)
    (ht : 0<t) (hg : G≤ m) (hm : 0< m) (hl : 100000*L 2≤L H)
    (hX : 999*L H<334*L X) (hX' : 332*L X<1000*L H) (he' : E≤X)
    (hx : s*X=t*F*(F+G)+s) (hm' : m^100000≤E) (he₀ : 2^20≤E) :
    30000*L m≤L H ∧ 2*m^3<H ∧ 12*m^3≤F ∧ 4*m^3*H<t*F := by
  have hp := Nat.lt_trans Nat.zero_lt_one hh
  have h₁ := lmono (pow_pos hm 100000) hm'
  have h₂ := lmono (by decide) he₀
  rw [lpow] at h₁ h₂
  norm_num at h₁ h₂
  have hE : 0<E := by omega
  have h₃ := lmono hE he'
  have h₄ : 30000*L m≤L H := by linarith only [h₁,h₃,hX',lpos hh]
  have h₅ : 2*m^3<H := by
    by_contra! h
    have h₅ := lmono hp h
    rw [lmul (by decide) (pow_pos hm _),lpow] at h₅
    norm_num at h₅
    linarith only [h₅,h₄,hl,lpos hh]
  have h₆ : 12*m^3≤F := by
    by_contra! h
    have h₆ := lmono hE (show E≤2^4*m^3 by have := Nat.le_self_pow (by decide : 3≠0) m;omega)
    rw [lmul (by decide) (pow_pos hm _),lpow,lpow] at h₆
    norm_num at h₆
    linarith only [h₁,h₂,h₆,lpos (by decide : 1<(2:ℕ))]
  refine ⟨h₄,h₅,h₆,?_⟩
  have h₇ : G≤F := by have := Nat.le_self_pow (by decide : 3≠0) m;omega
  have h₈ : F+G≤2*(t*F) := by have := Nat.le_mul_of_pos_left F ht;omega
  have h₉ : X≤3*(t*F)^2 := by
    have h₉ : X≤t*F*(F+G)+1 := by
      have h₁₀ : X-1≤ s*(X-1) := Nat.le_mul_of_pos_left _ hs
      rw [Nat.mul_sub,mul_one] at h₁₀
      omega
    linarith only [h₉,Nat.mul_le_mul_left (t*F) h₈,show 0<(t*F)^2 by positivity]
  by_contra! h
  have h₁₀ := lmono (show 0<X by omega)
    (h₉.trans (Nat.mul_le_mul (by decide : 3≤2^2) (Nat.pow_le_pow_left h 2)))
  rw [lmul (by decide) (by positivity),lpow,lpow,lmul (by positivity) hp,
    lmul (by decide) (pow_pos hm 3),show L 4=2*L 2 by simpa using lpow 2 2,lpow] at h₁₀
  norm_num at h₁₀
  linarith only [h₁₀,h₄,hX,hl,lpos hh]

theorem Early.half_size {p q H s k m : ℕ} (hp : Early p H) (hp' : p.Prime)
    (hq : 3≤q) (hpq : p+1=2*q) (hl : 100000*L 2≤L H)
    (hb : a (p^2-1)=a (p-1)*(a p*H+1)) (hav : Avoid (a p) H)
    (hs : 0<s) (hd : a q ∣ s*(a (p-1)/a (q-1))) (he₀ : 2^20≤a q)
    (hk : 0<k) (hk' : a (p+1)≤a (p-1)+k*a q)
    (hm : s*k≤ m) (hg : a q-a (q-1)≤ m) : a q < m^100000 := by
  obtain ⟨_,_,_,_,_,z⟩ := hp.twist
  obtain ⟨t,δ,ht,hδ,hδ',hx,hv⟩ := half_denominator hp' hq hpq hs hd hb hk'
  have hf : 2≤a (q-1) := (show 2≤q-1 by omega).trans (increasing.id_le _)
  have he : a q=a (q-1)+(a q-a (q-1)) := by have := increasing (show q-1<q by omega);omega
  have hs' := (Nat.le_mul_of_pos_right s hk).trans hm
  have h₀ : s*a p=t*a (q-1)*(a (q-1)+(a q-a (q-1)))+s := by rwa [←he]
  by_contra! h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := scale_cut z.hh he hf hs ht hg (hs.trans_le hs') hl hp.upper hp.lower
    (increasing.monotone (by omega)) h₀ h he₀
  exact no_denominator hav hl hp.upper h₁ h₂ hδ ht hs (hδ'.trans hm) hs' hg h₃ h₄ h₀ hv

#print axioms Early.half_size

end A211384Bridge
