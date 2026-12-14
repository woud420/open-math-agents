import A211384GreedyTriple

/-!
# Collapse when the doubling multipliers agree
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem collapsed {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 3≤q) (he : p+1=2*q)
    (hu : Bad (p^2)) (heq : mult 2 (q-1)=mult 2 q) :
    let K := mult 2 (q-1)
    let H := scale p
    a q∣(K-1)*H-1 ∧ (K-1)*H=1+a q*(((K-1)*H-1)/a q) := by
  intro K H
  have h₀ : a (p-1)=K*a (q-1) := by rw [show p-1=2*(q-1) by omega];exact mult_eq ..
  have h₁ : a (p+1)=K*a q := by rw [he,mult_eq,←heq]
  have h₂ := OMA.A211384.prime_increment p (by omega) hp
  have h₃ := OMA.A211384.prime_increment q hq₀ hq
  have h₄ : a p+K=K*a q+1 := by rw [h₂,h₀,h₃];ring
  have h₅ := term_dvd (show p+1∣p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  obtain ⟨h₆,h₇⟩ := scale_eq hp (by omega) hu
  rw [h₁,h₇,h₀,mul_assoc] at h₅
  have h₈ : 2≤K := mult_lower (by omega) _
  have h₉ : (a q).Coprime (a (q-1)) := by rw [h₃];simp
  have h₁₀ : a q∣a p*H+1 := h₉.dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (by omega : 0<K) h₅)
  have h₁₁ : 1≤(K-1)*H := Nat.mul_pos (by omega) h₆
  have h₁₂ : a p*H+1+((K-1)*H-1)=a q*(K*H) := by
    have h₁₃ : a p+(K-1)=a q*K := by rw [mul_comm];omega
    rw [←mul_assoc,←h₁₃,add_mul]
    omega
  have h₁₃ := (Nat.dvd_add_right h₁₀).mp
    (show a q∣a p*H+1+((K-1)*H-1) by rw [h₁₂];exact dvd_mul_right ..)
  exact ⟨h₁₃,by rw [Nat.mul_div_cancel' h₁₃];omega⟩

theorem exact_gain {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 3≤q) (he : p+1=2*q)
    (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hd : q-1∣d) (hd' : d∣p^2-1) (h₃ : 3∣a d/a (q-1)) :
    a q+2≤mult 2 (q-1) ∧ a (q-1)^2<a (p-1) := by
  have h₀ := (gain_exact hp hq hq₀ he hu ha hd hd' h₃).1
  have h₁ : 2≤mult 2 (q-1) := mult_lower (by omega) _
  have h₂ := OMA.A211384.prime_increment p (by omega) hp
  have h₃' : scale p=1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos (p-1) (by omega)) (pos p hp.pos))
    have h₄ := hu.2.2.2.2
    rw [ha,(scale_eq hp (by omega) hu).2,h₂] at h₄
    rw [h₂]
    nlinarith only [h₄]
  have h₄ : a q+2≤mult 2 (q-1) := by
    by_contra! h
    have h₅ := (collapsed hp hq hq₀ he hu (equal_quotients hp hq hq₀ he h₀ (by omega))).1
    rw [h₃',mul_one] at h₅
    have := Nat.le_of_dvd (by omega : 0<mult 2 (q-1)-1-1) h₅
    omega
  refine ⟨h₄,?_⟩
  rw [show p-1=2*(q-1) by omega,mult_eq,sq]
  have := increasing (show q-1<q by omega)
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pos _ (by omega))

#print axioms collapsed
#print axioms exact_gain
end A211384Greedy
