import A211384GreedyForce

/-!
# The greedy system at a prime pair with an exact square
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem square_data {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 5≤q)
    (he : p+1=2*q) (hu : Bad (p^2)) (ha : a (p^2)=a p^2) :
    let E := a q
    let D := a (p+1)-a p
    let K := mult 2 (q-1)
    let L := mult 2 q
    E%3=1 ∧ E%2=1 ∧ 3∣L ∧ 2≤D ∧ D≤3*E ∧ 3∣D+1 ∧
    a p+K=K*E+1 ∧ L*E+K=K*E+1+D ∧ L*E∣D^2-1 ∧ E∣a p^2-1 := by
  intro E D K L
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ := OMA.A211384.prime_increment q (by omega) hq
  have h₂ := (pair_mod hp hq he hq₀).2.2.2.2.2.2.1
  obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
  have h₃ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣q-1 by omega))
  have h₄ := increasing (show p<p+1 by omega)
  have h₅ : a (p+1)=L*E := by rw [he];exact mult_eq ..
  have h₆ : a (p-1)=K*a (q-1) := by rw [show p-1=2*(q-1) by omega];exact mult_eq ..
  have h₇ : a p+K=K*E+1 := by unfold E;rw [h₀,h₆,h₁];ring
  have h₈ : a p+D=a (p+1) := Nat.add_sub_of_le h₄.le
  have h₉ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣p-1 by omega))
  have h₁₀ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣p+1 from ⟨q,by omega⟩))
  have h₁₁ := greedy (p+1) (by omega)
  rw [Nat.add_sub_cancel,he] at h₁₁
  have h₁₂ := h₁₁.trans (twice_modulus hq)
  rw [←he] at h₁₂
  have h₁₃ := term_dvd (show p+1∣p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  have h₁₄ := hu.2.2.2.2
  rw [ha] at h₁₄
  refine ⟨by unfold E;omega,by unfold E;omega,prime_multiple hq (by omega),by omega,
    h₁₂,by omega,h₇,by omega,?_,?_⟩
  · have h₁₅ : D^2+a (p+1)*(2*a p)=a p^2+a (p+1)^2 := by rw [←h₈];ring
    have h₁₆ := dvd_add h₁₃ (dvd_pow_self (a (p+1)) (by decide : 2≠0))
    have h₁₇ := Nat.dvd_sub h₁₆ (dvd_mul_right (a (p+1)) (2*a p))
    rw [←h₅]
    rwa [show a (p^2-1)+a (p+1)^2-a (p+1)*(2*a p)=D^2-1 by omega] at h₁₇
  rw [show a p^2-1=a (p^2-1) by omega]
  exact (term_dvd (show q∣p+1 from ⟨2,by omega⟩)).trans h₁₃

#print axioms square_data
end A211384Greedy
