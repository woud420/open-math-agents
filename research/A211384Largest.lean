import A211384OrderPair
import A211384TwoCrossings

/-!
# Largest prime factor of a(p)+1 at the upper prime half-index

Write p+1=2q with p and q prime, X=a(p), E=a(q), Y=a(p+1).
Suppose a(p²)=X². Then E−1 divides X−1, and Y is a multiple of E
between X and X+3E. For each prime r with X+1=kr, we obtain r ≤ 16 k²
unless X+1=2E. In the latter case qp already gives a composite unit
step by descent along the multiples of p. Thus the bound always holds
at a first counterexample. No sequence term is assumed prime.
-/

namespace A211384Largest
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem descent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q)
    (h : p+1=2*q) (he : a (p^2) = (a p)^2) (hs : a p+1=2*a q) :
    a (q*p) = a (q*p-1)+1 := by
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  have hc₁ : (a (q-1)).Coprime (a p) := by
    have hh : (a (p-1)).Coprime (a p) := by
      rw [hp',Nat.coprime_self_add_right]; exact Nat.coprime_one_right _
    exact hh.coprime_dvd_left (term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩))
  have hc₂ : (a q).Coprime (a p) := by
    apply Nat.coprime_of_dvd
    intro l hl hlq hlp
    have hh := dvd_mul_of_dvd_right hlq 2
    rw [← hs] at hh
    exact hl.not_dvd_one ((Nat.dvd_add_right hlp).mp hh)
  have hprev := Nat.le_of_dvd
    (positive _ (Nat.mul_pos (show 0 < q-1 by omega) hp.pos))
    (hc₁.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  obtain ⟨m,hm⟩ := hc₂.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right q p))
    (term_dvd (dvd_mul_left p q))
  have hm0 := positive _ (Nat.mul_pos hq.pos hp.pos)
  rw [hm] at hm0
  have hm' := Nat.pos_of_mul_pos_left hm0
  have hlt := increasing (Nat.mul_lt_mul_of_pos_right (show q < p-1 by omega) hp.pos)
  rw [hm,mul_comm (p-1) p,(A211384SquareInterval.equality hp (by omega)
    (A211384GapDescent.equality hp (by omega) he) he).1] at hlt
  have hm'' : m < 2 := Nat.lt_of_mul_lt_mul_left
    (hlt.trans (show a (p-1)*a p < a q*a p*2 by
      rw [show a q*a p*2=2*a q*a p by ring]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (positive _ hp.pos)))
  rw [show m=1 by omega,mul_one] at hm
  exact A211384SquareRatios.descent hp hq hq3 (by omega) hprev hm ⟨2,by omega⟩

private theorem on_half {E X r k : ℕ} (hE : 3 ≤ E) (hl : 2*E ≤ X+1)
    (hd : E-1 ∣ X-1) (hs : X+1 = k*r) (hre : r ∣ E) :
    r ≤ k ∨ X+1 = 2*E := by
  obtain ⟨s,hs'⟩ := hre
  by_cases h : X+1=2*E
  · exact Or.inr h
  have hks : 2*s < k := Nat.lt_of_mul_lt_mul_right (show 2*s*r < k*r by
    rw [mul_assoc,mul_comm s r,← hs',← hs]; omega)
  have hm : (X-1)*s = (E-1)*k + (k-2*s) := by
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul]
    have h₁ := Nat.le_mul_of_pos_left s (by omega : 1 ≤ X)
    have h₂ := Nat.le_mul_of_pos_left k (by omega : 1 ≤ E)
    have h₃ : (X+1)*s = E*k := by rw [hs,hs']; ring
    rw [add_mul,one_mul] at h₃
    omega
  have hd' := dvd_mul_of_dvd_left hd s
  rw [hm,Nat.dvd_add_right (dvd_mul_right ..)] at hd'
  have hl' := Nat.le_of_dvd (show 0 < k-2*s by omega) hd'
  have he' := Nat.le_of_dvd (by omega : 0 < E) (show r ∣ E from ⟨s,hs'⟩)
  have h0 := Nat.pos_of_mul_pos_left (show 0 < r*s by omega)
  exact Or.inl (by omega)

private theorem on_multiplier {E X L r k : ℕ} (hk : 1 ≤ k)
    (hs : X+1 = k*r) (hlt : X+2 ≤ L*E) (hle : L*E ≤ X+3*E)
    (hrl : r ∣ L) : r ≤ 6*k := by
  obtain ⟨s,hs'⟩ := hrl
  by_cases h : r < 6
  · omega
  have hr : r*E ≤ L*E := Nat.mul_le_mul_right _
    (Nat.le_of_dvd (Nat.pos_of_mul_pos_right (by omega : 0 < L*E)) ⟨s,hs'⟩)
  have he : E < 2*k := by
    by_contra! hh
    have h₁ := Nat.mul_le_mul_right E (by omega : 6 ≤ r)
    have h₂ := Nat.mul_le_mul_right r hh
    rw [mul_comm E r] at h₂
    rw [mul_assoc] at h₂
    omega
  have h₁ : L*E = (s*E)*r := by rw [hs']; ring
  have h₂ : k < s*E := Nat.lt_of_mul_lt_mul_right (show k*r < s*E*r by omega)
  have h₃ := Nat.mul_le_mul_right r (show k+1 ≤ s*E by omega)
  rw [add_mul,one_mul] at h₃
  omega

private theorem away {E X L r k : ℕ} (hE : 3 ≤ E) (hX : 1 < X) (hk : 1 ≤ k)
    (hd : E-1 ∣ X-1) (hs : X+1 = k*r) (hlt : X < L*E)
    (hle : L*E ≤ X+3*E) (hpow : L*E ∣ X^2-1)
    (hr : r.Prime) (hn : ¬r ∣ L*E) : r ≤ 16*k^2 := by
  rw [show X^2-1=(X+1)*(X-1) by simpa using Nat.pow_two_sub_pow_two X 1,
    hs,show k*r*(X-1)=k*(X-1)*r by ring] at hpow
  have hv := (hr.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_right hpow
  have hcop : E.Coprime (E-1) := by
    rw [Nat.coprime_self_sub_right (by omega : 1 ≤ E)]
    exact Nat.coprime_one_right _
  have h₁ := hcop.mul_dvd_of_dvd_of_dvd ((dvd_mul_left E L).trans hv)
    (dvd_mul_of_dvd_right hd k)
  have h₂ := Nat.le_of_dvd (Nat.mul_pos hk (by omega : 0 < X-1)) h₁
  obtain ⟨s,hs'⟩ := hv
  have hsk : s < k := Nat.lt_of_mul_lt_mul_left (show L*E*s < L*E*k by
    rw [← hs',mul_comm k (X-1)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hk)
  have h₃ := Nat.mul_le_mul_left (L*E) (show s+1 ≤ k by omega)
  rw [mul_add,mul_one,← hs'] at h₃
  have h₄ := Nat.mul_le_mul_right k hle
  rw [add_mul,mul_comm X k] at h₄
  have h₅ := Nat.le_mul_of_pos_left k (by omega : 1 ≤ E)
  have hX' : X < 4*k*E := by
    rw [Nat.mul_sub,mul_one] at h₃
    rw [mul_assoc 3 E k] at h₄
    rw [mul_assoc,mul_comm k E]
    omega
  have hE' : E*(E-1) < E*(4*k^2) := by
    apply h₂.trans_lt
    rw [show E*(4*k^2)=k*(4*k*E) by ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hk
  have hE'' : E ≤ 4*k^2 := by have := Nat.lt_of_mul_lt_mul_left hE'; omega
  have hu := (show X+1 ≤ 4*k*E by omega).trans (Nat.mul_le_mul_left _ hE'')
  rw [hs,show 4*k*(4*k^2)=k*(16*k^2) by ring] at hu
  exact Nat.le_of_mul_le_mul_left hu hk

theorem bound {p q r k : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q)
    (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (hr : r.Prime) (hs : a p+1=k*r) :
    r ≤ 16*k^2 ∨ a p+1 = 2*a q := by
  have h₀ := A211384GapDescent.equality hp (by omega) he
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  have hq' := OMA.A211384.prime_increment q (by omega) hq
  have hd : a q-1 ∣ a p-1 := by
    rw [hq',hp',Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
  have hE : q ≤ a q := increasing.id_le q
  obtain ⟨b,hb⟩ := term_dvd (dvd_mul_left (q-1) 2)
  obtain ⟨L,hL⟩ := term_dvd (dvd_mul_left q 2)
  rw [mul_comm _ L] at hL
  rw [mul_comm _ b] at hb
  have hk' := A211384Jump.window hq (by omega) hL hb
  have hX : 1 < a p := hp.one_lt.trans_le (increasing.id_le p)
  have hlt : a p < L*a q := by rw [← hL,← h]; exact increasing (by omega)
  have hle : L*a q ≤ a p+3*a q := by
    obtain ⟨_,_,_,hjump,_⟩ := hk'
    have ht := increasing (show 2*(q-1) < p by omega)
    unfold A211384Jump.jump at hjump
    rw [show 2*q-1 = p by omega,hb,hq',mul_add b,mul_one] at hjump
    rw [hb] at ht
    rw [hq']
    omega
  have hf : L*a q ∣ (a p)^2-1 := by
    rw [← he,h₀,Nat.add_sub_cancel,← hL,← h]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)

  have hmin : 2*a q ≤ a p+1 := by
    have h₁ := Nat.mul_le_mul_right (a (q-1)) hk'.1
    rw [← hb,show 2*(q-1)=p-1 by omega] at h₁
    omega
  have hk : 1 ≤ k := Nat.pos_of_mul_pos_right (show 0 < k*r by omega)
  have hkk : k ≤ k^2 := by rw [sq]; exact Nat.le_mul_of_pos_right k hk
  by_cases hr' : r ∣ a q
  · rcases on_half (by omega) hmin hd hs hr' with h₁ | h₁
    · exact Or.inl (by omega)
    · exact Or.inr h₁
  left
  by_cases hry : r ∣ L*a q
  · have hrl := (hr.dvd_mul.mp hry).resolve_right hr'
    have hlt' : a p + 2 ≤ L*a q := by
      have hgap := (A211384OddSquare.signed hp (by omega) (show 2 ≤ 2 by decide) he h₀).1
      rw [h,hL] at hgap
      omega
    have := on_multiplier hk hs hlt' hle hrl
    omega
  exact away (by omega) hX hk hd hs hlt hle hf hr hry

theorem minimal {p q r k : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (hr : r.Prime) (hs : a p+1=k*r)
    (hmin : ∀ j : ℕ, 26 ≤ j → j < p^2 → ¬ j.Prime → a j ≠ a (j-1)+1) :
    r ≤ 16*k^2 := by
  apply (bound hp hq (by omega) h he hr hs).resolve_right
  intro hs'
  apply hmin (q*p) (by nlinarith) (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos)
    _ (descent hp hq (by omega) h he hs')
  intro hpr
  rcases (Nat.dvd_prime hpr).mp (dvd_mul_right q p) with h₁|h₁
  · omega
  have := Nat.mul_lt_mul_of_pos_left hp.one_lt hq.pos
  omega

end A211384Largest
