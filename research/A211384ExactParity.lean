import A211384ExactSecond
import A211384CrossingLeft

/-!
# An earlier increment forced by the square offset four

For p=2q−1 with p,q primes >3, p+2 is a multiple of three. If a(p−2)
is odd then at a putative exact square X² the gap to a(p²−4) has
parity different from (X−a(p−2))². Their difference is a positive
multiple of a(p−2). This forces a large earlier step at p−1.
-/

namespace A211384ExactParity
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384Joint
set_option maxHeartbeats 1800000

private theorem plus_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 5 ≤ q) (h : p+1=2*q) :
    4 ∣ a (p^2-2^2) := by
  have h₁ : ¬ 3 ∣ p := fun hd => by
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  have h₂ : ¬ 3 ∣ q := fun hd => by
    rcases (Nat.dvd_prime hq).mp hd with h|h <;> omega

  have hq' : q%3 < 3 := Nat.mod_lt _ (by decide)
  have h₃ : 3 ∣ p+2 := by
    rcases show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega with h'|h'|h' <;> omega
  have h₄ : 3 ∣ p^2-2^2 := by rw [Nat.pow_two_sub_pow_two]; exact dvd_mul_of_dvd_left h₃ _
  exact (show 4 ∣ a 3 by decide).trans (term_dvd h₄)

theorem growth {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 5 ≤ q) (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (ho : ¬ 2 ∣ a (p-2)) :
    a (p-2)+4 ≤ (a p-a (p-2))^2 := by
  have h₀ := plus_two hp hq hq₀ h
  obtain ⟨hs,_,hm,_⟩ := residues hp (by omega) he (by decide : 0 < 2) (by omega)
  have hl := A211384CrossingLeft.left_le hp (by omega) (by decide : 1 ≤ 2) (by omega) he
  have hP : (2:ℕ)^2 < p^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hX := increasing (show p-2 < p by omega)
  have hV := increasing (show p^2-2^2 < p^2 by omega)
  have hneq : gap p 2 ≠ (left p 2)^2 := by
    intro hh
    have h₁ : (a p)^2%2 = a p%2 := by
      have h₃ : a p%2 < 2 := Nat.mod_lt _ (by decide)
      rw [Nat.pow_mod]; interval_cases (a p%2) <;> decide
    have h₂ : (left p 2)^2%2 = left p 2%2 := by
      have h₃ : left p 2%2 < 2 := Nat.mod_lt _ (by decide)
      rw [Nat.pow_mod]; interval_cases (left p 2%2) <;> decide
    unfold gap left at *
    omega
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne hl hneq))
    ((Nat.modEq_iff_dvd' hl).mp hm)
  unfold left at *
  omega

theorem second {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 5 ≤ q) (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (ho : ¬ 2 ∣ a (p-2)) (hl : a (p-1)=9*a q*a (q-1)) :
    a (p-2)+3*a (q-1) < a (p-1) := by
  have h₀ := growth hp hq hq₀ h he ho
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  have hq' := OMA.A211384.prime_increment q (by omega) hq
  by_contra! hn
  have h₁ := Nat.pow_le_pow_left (show a p-a (p-2) ≤ 3*a (q-1)+1 by omega) 2
  have h₂ : a (p-1) = 9*(a (q-1))^2+9*a (q-1) := by rw [hl,hq'];ring
  nlinarith only [h₀,h₁,h₂,hn]

private theorem earlier {p q d : ℕ} (h : p+1=2*q)
    (hd : d ∈ (p-1).properDivisors) :
    d < q ∧ (d=q-1 ∨ 3*d ≤ p-1) := by
  obtain ⟨⟨k,hk⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
  have hd' := Nat.pos_of_mem_properDivisors hd
  have hk' : 2 ≤ k := Nat.lt_of_mul_lt_mul_left (show d*1 < d*k by omega)
  rcases eq_or_lt_of_le hk' with h₂|h₂
  · rw [← h₂,mul_comm] at hk
    omega
  have h₃ := Nat.mul_le_mul_left d h₂
  rw [mul_comm d 3] at h₃
  omega

theorem source {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 5 ≤ q) (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (ho : ¬ 2 ∣ a (p-2)) (hl : a (p-1)=9*a q*a (q-1)) (hpr : (a q).Prime) :
    modulus (p-1) = 9*a (q-1) ∧
    ∃ d ∈ (p-1).properDivisors, 3*d ≤ p-1 ∧
      a d ∣ 9*a (q-1) ∧ ¬a d ∣ 3*a (q-1) := by
  have hx := second hp hq hq₀ h he ho hl
  have hy := step_bound (p-1) (by omega)
  rw [show p-1-1=p-2 by omega] at hy
  have h₁ : 3*a (q-1) < modulus (p-1) := by omega
  have hb (d : ℕ) (hd : d ∈ (p-1).properDivisors) : a d ∣ 9*a (q-1) := by
    have h₂ := term_dvd (Nat.mem_properDivisors.mp hd).1
    rw [hl,mul_right_comm] at h₂
    have h₃ := (hpr.coprime_iff_not_dvd.mpr (show ¬ a q ∣ a d from fun h' =>
      (increasing (earlier h hd).1).not_ge (Nat.le_of_dvd
        (positive _ (Nat.pos_of_mem_properDivisors hd)) h'))).symm
    exact h₃.dvd_of_dvd_mul_right h₂
  have hf := positive (q-1) (by omega)
  have h₄ : modulus (p-1) ∣ 9*a (q-1) := Finset.lcm_dvd hb
  have h₅ : a (q-1) ∣ modulus (p-1) := Finset.dvd_lcm (Nat.mem_properDivisors.mpr
    ⟨⟨2,by omega⟩,by omega⟩)
  obtain ⟨r,hr⟩ := h₅
  rw [hr,mul_comm 9] at h₄
  have h₆ := Nat.dvd_of_mul_dvd_mul_left hf h₄
  have h₇ : 3 < r := Nat.lt_of_mul_lt_mul_left (show a (q-1)*3 < a (q-1)*r by
    rw [mul_comm _ 3,← hr]; exact h₁)
  have hr' : r=9 := by
    have h₈ := Nat.le_of_dvd (by decide : 0 < 9) h₆
    interval_cases r <;> first | rfl | norm_num at h₆
  refine ⟨by rw [hr,hr',mul_comm],?_⟩
  by_contra! hn
  apply h₁.not_ge
  apply Nat.le_of_dvd (by omega : 0 < 3*a (q-1))
  apply Finset.lcm_dvd
  intro d hd
  rcases (earlier h hd).2 with h₂|h₂
  · rw [h₂]; exact dvd_mul_left ..
  exact hn d hd h₂ (hb d hd)

end A211384ExactParity
