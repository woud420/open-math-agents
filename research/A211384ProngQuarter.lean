import A211384ProngParity
import A211384JumpShort

/-!
# A small doubling quotient at one quarter of p²−1

In the short half interval let q=(p+1)/2 be prime, j=q−1,
F=a(j), E=a(q), d=qj and P=a(2q). Then a(d) is divisible by
both FE and P. In the first branch a(2d)=FP=FE(F+3), so
a(2d)/a(d) divides 3. In the second branch a(2d)=3FP=9FE(3F+1),
so this quotient divides 9. The same divisibilities apply to
a(2d)/M(d).
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem quarter_factors {q : ℕ} (hq : q.Prime) (hq₀ : 5≤q) :
    let d := q*(q-1)
    a (q-1)*a q∣M d ∧ a (2*q)∣M d ∧ M d∣a d := by
  intro d
  have h₀ := OMA.A211384.prime_increment q (by omega) hq
  have h₁ : (a (q-1)).Coprime (a q) := by rw [h₀];simp
  have h₂ : 2∣q-1 := by obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega);omega
  have h₃ : 2*q∣d := by unfold d;rw [mul_comm q];exact mul_dvd_mul h₂ dvd_rfl
  have h₄ : 2*q<d := by unfold d;rw [mul_comm q];exact Nat.mul_lt_mul_of_pos_right (by omega) hq.pos
  have h₅ (r : ℕ) (hr : r∣d) (hl : r<d) : a r∣M d :=
    Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr ⟨hr,hl⟩)
  exact ⟨h₁.mul_dvd_of_dvd_of_dvd (h₅ _ (dvd_mul_left ..) (by omega))
    (h₅ _ (dvd_mul_right ..) (by omega)),h₅ _ h₃ h₄,modulus_dvd (by omega)⟩

theorem quarter_arith {F E P W R Q : ℕ} (hf : 0<F) (he : 0<E)
    (hp : 0<P) (ha : F*E∣W) (hb : P∣W)
    (hm : 2≤Q)
    (h : (Q*R*W=F*P ∧ Q*R*W=(F+3)*(F*E)) ∨
      (Q*R*W=3*F*P ∧ Q*R*W=9*(3*F+1)*(F*E))) :
    (Q=3 ∧ R=1) ∨ (Q=3 ∧ R=3) ∨ (Q=9 ∧ R=1) := by
  have hR : 0<R := by
    by_contra! h'
    have hz : R=0 := by omega
    rw [hz,mul_zero,zero_mul] at h
    rcases h with h|h
    · exact (Nat.mul_pos hf hp).ne' h.1.symm
    exact (Nat.mul_pos (Nat.mul_pos (by decide) hf) hp).ne' h.1.symm
  have h₀ := mul_dvd_mul (dvd_rfl : Q*R∣Q*R) ha
  have h₁ := mul_dvd_mul (dvd_rfl : Q*R∣Q*R) hb
  have hd : Q*R∣9 := by
    rcases h with ⟨h,h'⟩|⟨h,h'⟩
    · rw [h'] at h₀
      rw [h] at h₁
      have h₂ := Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos hf he) h₀
      have h₃ := Nat.dvd_of_mul_dvd_mul_right hp h₁
      exact ((Nat.dvd_add_right h₃).mp h₂).trans (by decide)
    rw [h'] at h₀
    rw [h] at h₁
    have h₂ := Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos hf he) h₀
    have h₃ := Nat.dvd_of_mul_dvd_mul_right hp h₁
    rw [mul_add,mul_one] at h₂
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h₃ _)).mp h₂
  have h₂ := Nat.le_of_dvd (by decide : 0<9) hd
  have h₃ := Nat.le_mul_of_pos_right Q hR
  have h₄ := Nat.mul_le_mul_right R hm
  have h₅ : R≤4 := by omega
  have h₆ : Q≤9 := by omega
  interval_cases R <;> interval_cases Q <;> first | decide | exact False.elim ((by decide : ¬_∣9) hd)

#print axioms quarter_factors
#print axioms quarter_arith
end A211384Prong
