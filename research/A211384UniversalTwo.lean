import A211384UniversalProngs
import A211384TriReset

/-!
# The reduced numerators at a drop with two prime bases

Writing n=pqz, the reduced numerator U of Q_p(z) / Q_q(z) is
exactly M(n)/a(qz). It has to carry most of Q₂(qz), while sharing
at most a factor of four with Q₂(pz).
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Edge
open A211384GreedyTable.Fifth A211384Prong A211384Drop
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m n u h d x q b j z p : ℕ}

def top (p q z : ℕ) := missing (mult p z) (mult q z)

theorem top_pos (h : TwoBases p q z) : 0<top p q z :=
  missing_pos _ (h.1.pos.trans_le (mult_lower h.2.2.1 _))

theorem top_dvd (p q z : ℕ) : top p q z ∣ mult p z :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

theorem top_coprime (h : TwoBases p q z) : (top p q z).Coprime (top q p z) := by
  unfold top missing
  rw [Nat.gcd_comm (mult q z)]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _
    (h.1.pos.trans_le (mult_lower h.2.2.1 _)))

theorem top_eq (h : TwoBases p q z) : M (p*q*z) = top p q z * a (q*z) := by
  rw [h.exact_lcm,mult_eq p z,mult_eq q z,Nat.lcm_mul_right,←mul_assoc]
  congr 1
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (mult q z)
    (h.1.pos.trans_le (mult_lower h.2.2.1 p)))
  rw [Nat.gcd_mul_lcm,←mul_assoc]
  unfold top missing
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]

theorem top_height (h : TwoBases p q z) (hn : 8 ≤ p*q*z) (hu : p*q*z ≤ 2^128)
    (hv : mult 2 (p*q*z)=2) (hw : 2 < mult 2 (p*q*z-1)) :
    108 < top p q z ∧ p^4 < 12*top p q z := by
  have ht := top_eq h
  rw [mul_assoc p q z] at hn hu hv hw ht
  exact covered_ratio hn hu hv hw h.1.two_le (top_pos h) (dvd_of_eq ht)

theorem top_doubling (h : TwoBases p q z) (hn : 8 ≤ p*q*z)
    (hv : mult 2 (p*q*z)=2) (hw : 2 < mult 2 (p*q*z-1)) :
    mult 2 (q*z) ∣ 4*top p q z := by
  have h₁ : a (2*(p*q*z)) ∣ 4*M (p*q*z) := by
    rw [mult_eq 2 (p*q*z),hv]
    rcases (drop_two hn hv hw).2.1 with he|he
    · rw [he]
      exact Nat.mul_dvd_mul_right (by decide : 2 ∣ 4) _
    rw [he,←mul_assoc]
    exact dvd_rfl
  rw [top_eq h,←mul_assoc 4] at h₁
  have h₂ : a (2*(q*z)) ∣ a (2*(p*q*z)) :=
    term_dvd (Nat.mul_dvd_mul_left _ (by rw [mul_assoc]; exact dvd_mul_left ..))
  rw [mult_eq 2 (q*z)] at h₂
  exact Nat.dvd_of_mul_dvd_mul_right (pos _ (Nat.mul_pos h.2.1.pos h.2.2.1)) (h₂.trans h₁)

theorem top_overlap (h : TwoBases p q z) (hn : 8 ≤ p*q*z)
    (hv : mult 2 (p*q*z)=2) (hw : 2 < mult 2 (p*q*z-1)) :
    (top p q z).gcd (mult 2 (p*z)) ∣ 4 := by
  have h' : TwoBases q p z := ⟨h.2.1,h.1,h.2.2.1,fun r a b => (h.2.2.2 r a b).symm⟩
  rw [mul_comm p q] at hn hv hw
  exact ((top_coprime h).of_dvd_left (Nat.gcd_dvd_left ..)).dvd_of_dvd_mul_right
    ((Nat.gcd_dvd_right ..).trans (top_doubling h' hn hv hw))

theorem raised (hp : p.Prime) (hq : q.Prime) (k : ℕ) : TwoBases p q (p^k) := by
  refine ⟨hp,hq,pow_pos hp.pos _,fun r hr hd => .inl ?_⟩
  exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)

end A211384Universal.Budget
#print axioms A211384Universal.Budget.top_height
#print axioms A211384Universal.Budget.top_overlap
#print axioms A211384Universal.Budget.top_doubling
