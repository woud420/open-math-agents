import A211384SplitGcd

/-!
# A bound for arbitrary normalized predecessors at a prime pair
-/

namespace A211384Split
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2400000

theorem gcd_window {p q H : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₅ : 5≤q)
    (he : p+1=2*q) (hv : a (p^2-1)=a (p-1)*(a p*H+1)) (hh : 0<H) :
    let g := (a q).gcd (a p*H+1)
    36*g^3*H≤a (q-1) → H≤g^2+3*g+2 ∧ H∣a (p-1) ∧ H*a q*a (q-1)∣g*a (p-1) ∧
      4*(H+1)*a q*a (q-1)≤H*a (p-1) ∧
      a (p-1)≤9*H*g*a q*a (q-1) := by
  intro g hb
  have hf := pos _ hq.pos
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hf
  obtain ⟨s,hs⟩ := Nat.gcd_dvd_left (a q) (a p*H+1)
  change a q=g*s at hs
  have hs₀ := Nat.pos_of_mul_pos_left (show 0<g*s by omega)
  obtain ⟨_,hF⟩ := pair_six hp hq hq₅ he
  obtain ⟨hP,hP'⟩ := pair_round hp hq hq₅ he
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hd := term_dvd (show p+1∣p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  rw [hv] at hd
  have hQ := (dvd_mul_left (a q) 3).trans hP
  have h₀ : a q ∣ a (p-1)*g := by
    rw [show a (p-1)*g = (a (p-1)*a q).gcd (a (p-1)*(a p*H+1))
      from (Nat.gcd_mul_left _ _ _).symm]
    exact Nat.dvd_gcd (dvd_mul_left ..) (hQ.trans hd)
  rw [hs,mul_comm (a (p-1))] at h₀
  have h₁ := Nat.dvd_of_mul_dvd_mul_left hg h₀
  have h₂ : s.Coprime (a (q-1)) := by
    have h₃ : (a q).Coprime (a (q-1)) := by rw [hF,Nat.coprime_self_add_left];simp
    exact h₃.of_dvd_left ⟨g,by rw [hs,mul_comm]⟩
  obtain ⟨t,ht⟩ := h₂.mul_dvd_of_dvd_of_dvd h₁
    (term_dvd (show q-1∣p-1 from ⟨2,by omega⟩))
  rw [mul_assoc,mul_comm (a (q-1))] at ht
  have ht₀ := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left
    (show 0<s*(t*a (q-1)) by rw [←ht];exact pos _ (by omega)))
  obtain ⟨d,hd'⟩ := Nat.dvd_sub ((show s∣a q from ⟨g,by rw [hs,mul_comm]⟩).trans hQ) h₁
  have h₃ := increasing (Nat.lt_succ_self p)
  change a p<a (p+1) at h₃
  have h₄ := Nat.pos_of_mul_pos_left (show 0<s*d by omega)
  have h₅ : d≤3*g := by
    by_contra! hn
    have h₆ := Nat.mul_le_mul_left s (show 3*g+1≤d by omega)
    have h₇ : s*(3*g+1)=3*a q+s := by rw [hs];ring
    have h₈ : 1<s := by
      by_contra! hle
      rw [show s=1 by omega,mul_one] at hs
      have := Nat.le_mul_of_pos_right (36*g^3) hh
      have := Nat.pow_le_pow_right hg (by decide : 1≤3)
      simp only [pow_one] at *
      omega
    omega
  have h₆ : a (p+1)=s*(t*a (q-1)+d) := by rw [mul_add,←ht];omega
  rw [ht,h₆,mul_assoc s (t*a (q-1))] at hd
  have h₇ := Nat.dvd_of_mul_dvd_mul_left hs₀ hd
  have h₈ := dvd_mul_right (t*a (q-1)+d) (a p*H+1)
  rw [add_mul] at h₈
  have h₉ := (Nat.dvd_add_right h₇).mp h₈
  have hc : H.Coprime g := by
    have h : H.Coprime (a p*H+1) := by
      have h₁₀ : (a p*H).Coprime (a p*H+1) := by rw [Nat.coprime_self_add_right];simp
      exact h₁₀.of_dvd_left (dvd_mul_left ..)
    exact h.of_dvd_right (Nat.gcd_dvd_right ..)
  obtain ⟨h₁₁,h₁₂⟩ := (carry_gcd hg ht₀ hh h₄ h₅ hc (hs.symm.trans hF)
    (hx.trans (congrArg (·+1) ht)) h₉ hb)
  have h₁₃ : 4*(H+1)*g≤H*t := by
    apply Nat.le_of_mul_le_mul_right _ ht₀
    zify at h₁₁ ⊢
    nlinarith only [h₁₁,mul_nonneg (Int.natCast_nonneg H) (sq_nonneg ((t:ℤ)-2*d))]
  have h₁₄ : t≤9*H*g^2 := by
    have h₁₅ : g*(H+1)<d*H := by
      apply Nat.lt_of_mul_lt_mul_left (a:=t)
      nlinarith only [h₁₁,Nat.mul_pos hh (pow_pos h₄ 2)]
    have h₁₆ := Nat.mul_le_mul_left t (show g*(H+1)+1≤d*H by omega)
    nlinarith only [h₁₆,h₁₁,Nat.mul_le_mul_left H (Nat.pow_le_pow_left h₅ 2)]
  have h₁₇ : H∣t := by
    apply hc.dvd_of_dvd_mul_left
    have h₁₈ : H∣H*(d^2+g*t)+g*t := by
      rw [show H*(d^2+g*t)+g*t=d*t*H by linear_combination h₁₁]
      exact dvd_mul_left ..
    exact (Nat.dvd_add_right (dvd_mul_right ..)).mp h₁₈
  rw [ht,hs]
  refine ⟨h₁₂,dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h₁₇ _) _,?_,?_,?_⟩
  · obtain ⟨v,hv'⟩ := h₁₇
    exact ⟨v,by rw [hv'];ring⟩
  · nlinarith only [Nat.mul_le_mul_right (s*a (q-1)) h₁₃]
  · nlinarith only [Nat.mul_le_mul_right (s*a (q-1)) h₁₄]

#print axioms gcd_window
end A211384Split
