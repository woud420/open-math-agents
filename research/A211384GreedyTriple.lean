import A211384GreedyThree

/-!
# A close pair with both doubling multipliers divisible by three
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem twice_modulus {q : ℕ} (hq : q.Prime) : M (2*q)≤3*a q := by
  apply Nat.le_of_dvd (Nat.mul_pos (by decide) (pos q hq.pos))
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨m,hm⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
  have hdq : q∣d*m := hm ▸ dvd_mul_left ..
  rcases hq.dvd_mul.mp hdq with h|h
  · obtain ⟨r,rfl⟩ := h
    have hr : r*m=2 := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rw [←mul_assoc,←hm,mul_comm]
    rcases (Nat.dvd_prime Nat.prime_two).mp (show r∣2 from ⟨m,hr.symm⟩) with h'|h'
    · rw [h',mul_one];exact dvd_mul_left ..
    rw [h',mul_comm q 2] at hlt
    omega
  obtain ⟨r,rfl⟩ := h
  have hr : d*r=2 := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [mul_left_comm,←hm,mul_comm]
  have h₂ := term_dvd (show d∣2 from ⟨r,hr.symm⟩)
  rw [show a 2=3 by decide] at h₂
  exact h₂.trans (dvd_mul_right ..)

theorem equal_quotients {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 3≤q)
    (he : p+1=2*q) (h₃ : 3∣mult 2 (q-1)) (hK : mult 2 (q-1)≤a q+1) :
    mult 2 (q-1)=mult 2 q := by
  let K := mult 2 (q-1)
  let L := mult 2 q
  have h₀ : a (p-1)=K*a (q-1) := by rw [show p-1=2*(q-1) by omega];exact mult_eq ..
  have h₁ : a (p+1)=L*a q := by rw [he];exact mult_eq ..
  have h₂ := OMA.A211384.prime_increment p (by omega) hp
  have h₄ := OMA.A211384.prime_increment q hq₀ hq
  have h₅ : a p+K=K*a q+1 := by rw [h₂,h₀,h₄];ring
  have h₆ := increasing (show p<p+1 by omega)
  have h₇ := greedy (p+1) (by omega)
  rw [Nat.add_sub_cancel,he] at h₇
  have h₈ := h₇.trans (twice_modulus hq)
  rw [←he] at h₈
  have h₉ : 2≤K := mult_lower (by omega) _
  have h₁₀ := prime_multiple hq hq₀
  change 3∣L at h₁₀
  change 3∣K at h₃
  change K≤a q+1 at hK
  rcases lt_trichotomy K L with h|h|h
  · have hs := Nat.mul_le_mul_right (a q) (by omega : K+3≤L)
    rw [add_mul] at hs
    omega
  · exact h
  have hs := Nat.mul_le_mul_right (a q) (by omega : L+1≤K)
  rw [add_mul,one_mul] at hs
  omega

#print axioms equal_quotients
end A211384Greedy
