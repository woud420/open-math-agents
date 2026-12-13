import A211384ExactSecond
import A211384ExactAfter
import A211384ExactParity

/-!
# Descending from q(p−1) to q(q−1)

Write F=a(q−1), E=F+1, P=a(2q). When the lower half has the forced
endpoint cFP (c=1 or 3), the multiplier B at q(q−1) divides both cF and
cP since q(q−1) is divisible by q−1 and 2q. Each OrderPair formula
gives P = 3 mod F, hence B ∣ 3c. This forces B to be 3 or 9.
-/

namespace A211384ExactQuarter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1800000

private theorem multiplier {p q c D : ℕ} (hq : q.Prime)
    (hq₀ : 3 ≤ q) (h : p+1=2*q)
    (hP : a (p+1)=a (q-1)*D+3)
    (hV : a (q*(p-1))=c*a (q-1)*a (p+1)) :
    ∃ B, 2 ≤ B ∧ B ∣ 3*c ∧ a (q*(p-1)) = a (q*(q-1))*B := by
  have htwo : 2 ∣ q-1 := by obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega); omega
  have hd := term_dvd (show p+1 ∣ q*(q-1) by
    rw [h,mul_comm q]; exact Nat.mul_dvd_mul htwo dvd_rfl)
  have hd' := term_dvd (dvd_mul_left (q-1) q)
  have h₀ : 2*(q*(q-1))=q*(p-1) := by rw [mul_left_comm,show 2*(q-1)=p-1 by omega]
  obtain ⟨B,hB⟩ := term_dvd (dvd_mul_left (q*(q-1)) 2)
  rw [h₀] at hB
  have ht := increasing (Nat.mul_lt_mul_of_pos_left (show q-1 < p-1 by omega) hq.pos)
  have hb : 2 ≤ B := Nat.lt_of_mul_lt_mul_left
    (show a (q*(q-1))*1 < a (q*(q-1))*B by omega)
  have h₁ : B ∣ c*a (q-1) := by
    apply Nat.dvd_of_mul_dvd_mul_right (positive _ (by omega : 0 < p+1))
    rw [← hV,hB,mul_comm B]
    exact Nat.mul_dvd_mul hd dvd_rfl
  have h₂ : B ∣ c*a (p+1) := by
    apply Nat.dvd_of_mul_dvd_mul_right (positive _ (by omega : 0 < q-1))
    rw [mul_right_comm c,← hV,hB,mul_comm B]
    exact Nat.mul_dvd_mul hd' dvd_rfl
  rw [hP,mul_add,← mul_assoc] at h₂
  have h₃ := (Nat.dvd_add_right (dvd_mul_of_dvd_left h₁ D)).mp h₂
  exact ⟨B,hb,by rw [mul_comm];exact h₃,hB⟩

theorem first {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 3 ≤ q) (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (hplus : a (p+1)=(a q+2)*a q) (hodd : ¬2 ∣ a q) (hl : a (p-1)=(a q+2)*a (q-1))
    (hsmall : a (q*(p-1)) ≤ a ((q-1)*p)+a (q-1)*a p) :
    a ((q-1)*p)=a (q-1)*a p ∧
    a (q*(p-1))=a (q-1)*a (p+1) ∧
    a (q*(p-1))=a (q*(q-1))*3 := by
  obtain ⟨hu,hv⟩ := (A211384ExactDrop.first hp hq hq₀ h he hplus hodd hl).resolve_left
    (not_lt_of_ge hsmall)
  have hq' := OMA.A211384.prime_increment q hq₀ hq
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  have hP : a (p+1)=a (q-1)*(a (q-1)+4)+3 := by rw [hplus,hq'];ring
  have hV : a (q*(p-1))=a (q-1)*a (p+1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (a q))
    rw [hv,(A211384SquareInterval.equality hp (by omega)
      (A211384GapDescent.equality hp (by omega) he) he).2.1,hp',hl,hplus,hq',Nat.succ_eq_add_one];ring
  obtain ⟨B,hB,h₁,h₂⟩ := multiplier hq hq₀ h hP (c:=1) (by simpa using hV)
  rw [mul_one] at h₁
  have h₃ := (Nat.dvd_prime Nat.prime_three).mp h₁
  exact ⟨hu,hV,by rw [h₂,show B=3 by omega]⟩

theorem second {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 3 ≤ q) (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (hplus : a (p+1)=(9*a q-6)*a q) (hodd : ¬2 ∣ a q) (hl : a (p-1)=9*a q*a (q-1))
    (hsmall : a (q*(p-1)) ≤ a ((q-1)*p)+a (q-1)*a p) :
    a ((q-1)*p)=3*a (q-1)*a p ∧
    a (q*(p-1))=3*a (q-1)*a (p+1) ∧
    (a (q*(p-1))=a (q*(q-1))*3 ∨ a (q*(p-1))=a (q*(q-1))*9) := by
  obtain ⟨hu,hv⟩ := (A211384ExactSecond.second hp hq hq₀ h he hplus hodd hl).resolve_left
    (not_lt_of_ge hsmall)
  have hq' := OMA.A211384.prime_increment q hq₀ hq
  have hP : a (p+1)=a (q-1)*(9*a (q-1)+12)+3 := by
    rw [hplus,show 9*a q-6=9*a (q-1)+3 by omega,hq'];ring
  have hV : a (q*(p-1))=3*a (q-1)*a (p+1) := by rw [hv];ring
  obtain ⟨B,hB,h₁,h₂⟩ := multiplier hq hq₀ h hP hV
  have h₃ : B=3 ∨ B=9 := by
    have h₄ : B ≤ 9 := Nat.le_of_dvd (by decide) h₁
    interval_cases B <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num at h₁
  refine ⟨hu,hV,?_⟩
  rcases h₃ with h₃|h₃
  · left; rwa [h₃] at h₂
  right; rwa [h₃] at h₂

end A211384ExactQuarter
