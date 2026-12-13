import A211384Jump
import A211384GapDescent

/-!
# A rigid upper-half pair at a prime square

Let p+1 = 2q with p, q and E = a(q) prime. Equality a(p²) = a(p)²
forces one of two values for a(p−1) and a(p+1). In both cases the
greedy sequence more than squares from q−1 to 2(q−1), and a(p+1)+1
is a square. The proof uses the two factors of a(p)²−1 and the step
bound at 2q. In the small exceptional case the proper divisors 2(p−1)
and q(p−1) of p²−1 give incompatible term sizes.
-/

namespace A211384OrderPair
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000


private theorem classify {E X L : ℕ} (hE : 32 ≤ E) (he : E.Prime) (h₃ : 3 ∣ E-1)
    (hx : E < X) (hd : E-1 ∣ X-1) (hl : 3 ∣ L)
    (hlt : X < L*E) (hle : L*E ≤ X+3*E) (hpow : L*E ∣ X^2-1) :
    X+1 = 2*E ∨
    (X-1 = (E+2)*(E-1) ∧ L = E+2) ∨ (X-1 = 9*E*(E-1) ∧ L+6 = 9*E) := by
  have h₀ : X^2-1=(X+1)*(X-1) := by simpa using Nat.pow_two_sub_pow_two X 1
  have hp := (dvd_mul_left E L).trans hpow
  rw [h₀,he.dvd_mul] at hp
  have hcop : E.Coprime (E-1) := by
    rw [Nat.coprime_self_sub_right (by omega : 1 ≤ E)]
    exact Nat.coprime_one_right _
  rcases hp with h|h
  · obtain ⟨s,hs⟩ := h
    have hs1 := Nat.lt_of_mul_lt_mul_left (show E*1 < E*s by omega)
    have hs2 := Nat.lt_of_mul_lt_mul_left (show E*s < E*(L+1) by
      rw [mul_add,mul_one,mul_comm E L]; omega)
    have hs3 := Nat.lt_of_mul_lt_mul_left (show E*L < E*(s+3) by
      rw [mul_add,mul_comm E 3,mul_comm E L]; omega)
    have hsd : E-1 ∣ s-2 := by
      have h1 : (E-1)*s + (s-2) = X-1 := by
        rw [Nat.sub_mul,one_mul]
        have : s ≤ E*s := Nat.le_mul_of_pos_left _ he.pos
        omega
      exact (Nat.dvd_add_right (dvd_mul_right (E-1) s)).mp (h1.symm ▸ hd)
    have hsl := h₃.trans hsd
    have hL : L=s+1 := by omega
    have heq : L*E = X+1+E := by rw [hL,add_mul,one_mul,mul_comm s E]; omega
    have h1 : (E+1)^2 ≡ X^2 [MOD L*E] := by
      apply (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : E+1 ≤ X) 2)).mpr
      rw [Nat.pow_two_sub_pow_two]
      exact dvd_mul_of_dvd_left (by rw [show X+(E+1)=L*E by omega]) _
    have hdiv : L*E ∣ E*(E+2) := by
      have hh := ((Nat.modEq_iff_dvd' (Nat.one_le_pow 2 X (by omega))).mpr hpow).trans h1.symm
      rw [show E*(E+2)=(E+1)^2-1 by rw [show (E+1)^2=E*(E+2)+1 by ring,Nat.add_sub_cancel]]
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 (E+1) (by omega))).mp hh
    rw [mul_comm L E] at hdiv
    have hL1 := Nat.le_of_dvd (show 0 < E+2 by omega) (Nat.dvd_of_mul_dvd_mul_left he.pos hdiv)
    by_cases hs' : s=2
    · left; rw [hs,hs',mul_comm]
    have hs' := Nat.le_of_dvd (by omega : 0 < s-2) hsd
    right; left
    rw [show s=E+1 by omega,mul_add,mul_one] at hs
    constructor
    · rw [Nat.mul_sub,mul_one,add_mul]; omega
    · omega
  · have h₂ := hcop.mul_dvd_of_dvd_of_dvd h hd
    have hth := Nat.le_of_dvd (by omega : 0 < X-1) h₂
    obtain ⟨t,ht⟩ := h₂
    rw [mul_assoc] at ht
    let s := (E-1)*t
    have hs : X-1 = E*s := ht
    have h3s : 3 ∣ s := dvd_mul_of_dvd_left h₃ _
    have h1 := Nat.lt_of_mul_lt_mul_left (show E*s < E*L by rw [mul_comm E L]; omega)
    have h2 := Nat.lt_of_mul_lt_mul_left (show E*L < E*(s+4) by
      rw [mul_add,mul_comm E 4,mul_comm E L]; omega)
    have hL : L=s+3 := by omega
    have hle' : L*E = X-1 + 3*E := by rw [hL,add_mul,mul_comm s E]; omega
    have hdiv : L*E ∣ (3*E-1)^2-1 := by
      have had : L*E ∣ X+(3*E-1) := by rw [show X+(3*E-1) = L*E by omega]
      have h₁ : L*E ∣ X^2-(3*E-1)^2 := by
        rw [Nat.pow_two_sub_pow_two]; exact dvd_mul_of_dvd_left had _
      have h₂ : 3*E-1 ≤ X := by
        have := Nat.mul_le_mul_left E (by omega : 4 ≤ E-1)
        omega
      have hh := Nat.pow_le_pow_left h₂ 2
      have hh' := Nat.one_le_pow 2 (3*E-1) (by omega)
      have h₃ := Nat.dvd_sub hpow h₁
      rwa [show X^2-1-(X^2-(3*E-1)^2)=(3*E-1)^2-1 by omega] at h₃
    have hsq : (3*E-1)^2-1 = E*(9*E-6) := by
      have hh : 3*E-1+1 = 3*E := by omega
      rw [show (3*E-1)^2-1=(3*E-1+1)*(3*E-1-1) by simpa using Nat.pow_two_sub_pow_two (3*E-1) 1,hh]
      rw [show 3*E-1-1=3*E-2 by omega,mul_comm 3 E,mul_assoc]
      congr 1; omega
    rw [hsq,mul_comm L E] at hdiv
    obtain ⟨u,hu⟩ := Nat.dvd_of_mul_dvd_mul_left he.pos hdiv
    have hL' : L=(E-1)*t+3 := hL
    rw [hL',add_mul,mul_assoc] at hu
    have ht0 : 1 ≤ t := by by_contra! ht0; rw [show t=0 by omega,mul_zero,mul_zero] at ht; omega
    have hu0 : 1 ≤ u := by by_contra! hu0; rw [show u=0 by omega,mul_zero,mul_zero] at hu; omega
    have h₁ : t*u ≤ 9 := by
      by_contra! hh
      have := Nat.mul_le_mul_left (E-1) (by omega : 10 ≤ t*u)
      omega
    have h₄ : 9 ≤ t*u := by
      by_contra! hh
      have := Nat.mul_le_mul_left (E-1) (by omega : t*u ≤ 8)
      have := Nat.le_mul_of_pos_left u ht0
      omega
    rw [show t*u=9 by omega] at hu
    have hu1 : u=1 := by omega
    rw [hu1,mul_one] at h₁ h₄
    rw [show t=9 by omega] at ht hL'
    right; right
    exact ⟨by rw [ht]; ring,by omega⟩

private theorem no_short {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (h : p+1=2*q) (he : (a q).Prime)
    (hpow : a (p^2-1) = (a p)^2-1)
    (hs : a p+1 = 2*a q) : False := by
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  have h₁ : p^2-1 = (2*(p-1))*q := by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,h]
    ring
  have h₂ : a (p^2-1) = a (p-1)*(2*a q) := by
    rw [hpow,show (a p)^2-1=(a p+1)*(a p-1) by simpa using Nat.pow_two_sub_pow_two (a p) 1,
      hs,hp',Nat.add_sub_cancel,mul_comm]
  obtain ⟨c,hc⟩ := term_dvd (dvd_mul_left (p-1) 2)
  have hc' : c ∣ 2*a q := by
    apply Nat.dvd_of_mul_dvd_mul_left (positive (p-1) (by omega))
    rw [← hc,← h₂]
    exact term_dvd (by rw [h₁]; exact dvd_mul_right ..)
  have hd : a q ∣ a (q*(p-1)) := term_dvd (dvd_mul_right ..)
  have hd' : a (p-1) ∣ a (q*(p-1)) := term_dvd (dvd_mul_left ..)
  have hc₀ : ¬ a q ∣ a (p-1) := by
    intro hh
    have hh' := Nat.dvd_sub (dvd_mul_left (a q) 2) hh
    rw [show 2*a q-a (p-1)=2 by omega] at hh'
    have ht : q ≤ a q := increasing.id_le q
    have := Nat.le_of_dvd (by decide : 0 < 2) hh'
    omega
  have hlt := increasing (show q*(p-1) < p^2-1 by
    rw [h₁,mul_comm _ q]
    exact Nat.mul_lt_mul_of_pos_left (by omega : p-1<2*(p-1)) hq.pos)
  have hh := (he.coprime_iff_not_dvd.mpr hc₀).mul_dvd_of_dvd_of_dvd hd hd'
  obtain ⟨u,hu⟩ := hh
  rw [h₂,hu] at hlt
  have hu₂ := Nat.lt_of_mul_lt_mul_left (show a q*a (p-1)*u < a q*a (p-1)*2 by
    rw [show a q*a (p-1)*2=a (p-1)*(2*a q) by ring]; exact hlt)
  have hQ := positive _ (Nat.mul_pos hq.pos (show 0 < p-1 by omega))
  rw [hu] at hQ
  have h₀ := Nat.pos_of_mul_pos_left hQ
  have hlt' := increasing (Nat.mul_lt_mul_of_pos_right (show 2 < q by omega)
    (show 0 < p-1 by omega))
  rw [hc,hu,show u=1 by omega,mul_one,mul_comm (a q)] at hlt'
  have hcq := Nat.lt_of_mul_lt_mul_left hlt'
  have hc2 := ((he.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (Nat.pos_of_dvd_of_pos hc' (Nat.mul_pos (by decide) he.pos)) hcq)).symm).dvd_of_dvd_mul_right hc'
  have hc2' := Nat.le_of_dvd (by decide : 0 < 2) hc2
  have h4 : 4 ∣ a (3*q) := (by decide : 4 ∣ a 3).trans (term_dvd (dvd_mul_right ..))
  have ht : q ≤ a q := increasing.id_le q
  have h4' := (he.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (by decide : 0 < 4) (by omega : 4 < a q))).mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_left q 3)) h4
  have h4'' := Nat.le_of_dvd (positive _ (by omega : 0 < 3*q)) h4'
  have h3 := increasing (show 3*q < 2*(p-1) by omega)
  rw [hc] at h3
  have := Nat.mul_le_mul_left (a (p-1)) hc2'
  omega

/-- The square branch forces one of two exact values at each of p−1 and p+1
whenever the upper half-index is prime and so is its term. -/
theorem square_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq' : 32 ≤ q)
    (h : p+1=2*q) (he : (a q).Prime)
    (hm : a (p^2) = (a p)^2) :
    (a (p-1) = (a q+2)*(a q-1) ∧ a (p+1) = (a q+2)*a q) ∨
    (a (p-1) = 9*a q*(a q-1) ∧ a (p+1) = (9*a q-6)*a q) := by
  have hu := A211384GapDescent.equality hp (by omega) hm
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  have hq₁ := OMA.A211384.prime_increment q (by omega) hq
  have hq₂ : 2 ∣ q-1 := by obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega); omega
  have hq₃ : 3 ∣ a q-1 := by
    rw [hq₁,Nat.add_sub_cancel]
    exact (show 3 ∣ a 2 by decide).trans (term_dvd hq₂)
  have hd : a q-1 ∣ a p-1 := by
    rw [hq₁,hp',Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
  have hpow : a (p^2-1) = (a p)^2-1 := by rw [← hm,hu,Nat.add_sub_cancel]
  obtain ⟨L,hL⟩ := term_dvd (dvd_mul_left q 2)
  obtain ⟨k,hk⟩ := term_dvd (dvd_mul_left (q-1) 2)
  rw [mul_comm _ L] at hL
  rw [mul_comm _ k] at hk
  have h₃ : 3 ∣ a (2*q) := (show 3 ∣ a 2 by decide).trans (term_dvd (dvd_mul_right ..))
  rw [hL] at h₃
  have h₃' := (Nat.prime_three.dvd_mul.mp h₃).resolve_right (by omega)
  have hlt : a p < L*a q := by rw [← hL,← h]; exact increasing (by omega)
  have hle : L*a q ≤ a p+3*a q := by
    obtain ⟨_,_,_,hjump,_⟩ := A211384Jump.window hq (by omega) hL hk
    have ht := increasing (show 2*(q-1) < p by omega)
    unfold A211384Jump.jump at hjump
    rw [show 2*q-1 = p by omega,hk,hq₁,mul_add k,mul_one] at hjump
    rw [hk] at ht
    rw [hq₁]
    omega
  have hf : L*a q ∣ (a p)^2-1 := by
    rw [← hpow,← hL,← h]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  have hl : q ≤ a q := increasing.id_le q
  rcases classify (by omega) he hq₃ (increasing (by omega : q < p)) hd h₃' hlt hle hf with
    h₀ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact (no_short hp hq (by omega) h he hpow h₀).elim
  · rw [hp',Nat.add_sub_cancel] at h₁
    exact Or.inl ⟨h₁,by rw [h,hL,h₂]⟩
  · rw [hp',Nat.add_sub_cancel] at h₁
    exact Or.inr ⟨h₁,by rw [h,hL,show L=9*a q-6 by omega]⟩

theorem jump {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq' : 32 ≤ q)
    (h : p+1=2*q) (he : (a q).Prime)
    (hm : a (p^2) = (a p)^2) :
    (a (q-1))^2 < a (2*(q-1)) := by
  have hq₁ := OMA.A211384.prime_increment q (by omega) hq
  have hx := positive (q-1) (by omega)
  rw [← show p-1=2*(q-1) by omega,sq]
  rcases square_pair hp hq hq' h he hm with h|h <;>
    rw [h.1,hq₁,Nat.add_sub_cancel] <;> exact Nat.mul_lt_mul_of_pos_right (by omega) hx


theorem next_square {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq' : 32 ≤ q)
    (h : p+1=2*q) (he : (a q).Prime) (hm : a (p^2) = (a p)^2) :
    a (p+1)+1 = (a q+1)^2 ∨ a (p+1)+1 = (3*a q-1)^2 := by
  have h₁ : q ≤ a q := increasing.id_le q
  rcases square_pair hp hq hq' h he hm with h|h
  · left; rw [h.2]; ring
  right
  rw [h.2]
  have h₃ : 3*a q-1+1=3*a q := by omega
  have h₄ : 9*a q-6+6=9*a q := by omega
  nlinarith only [congrArg (· ^ 2) h₃,congrArg (· * a q) h₄,h₃]

end A211384OrderPair
