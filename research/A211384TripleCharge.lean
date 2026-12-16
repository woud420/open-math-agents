import A211384TripleStrip

/-!
# A quadratic descent test charging all three removed factors
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple

variable {p q r i j k : ℕ}

def losses (p q r i j k : ℕ) := lost p q i * lost p r j * lost q r k

theorem recover_div (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ht : LocalTest (p*q*r) 2 4) (i j k : ℕ) :
    M (p*q*r)*singles p q r*losses p q r i j k ∣ pairs p q r*overlap p q r := by
  have h := cancel_three (u:=a p) (v:=a q) (w:=a r) (x:=kept p q i)
    (kept_pos hp.pos hr.pos j) (kept_pos hq.pos hr.pos k)
    (dvd_mul_right ..) (dvd_mul_right ..) (dvd_mul_right ..)
  rw [joint_recovery hp hq hr ht i j k]
  apply (Nat.mul_dvd_mul_right h _).trans
  apply dvd_of_eq
  unfold pairs losses overlap
  rw [←kept_eq hp.pos hq.pos i,←kept_eq hp.pos hr.pos j,←kept_eq hq.pos hr.pos k]
  ring

theorem local_drop (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) :
    LocalTest (p*q*r) 2 4 := by
  have hn := eight hp hq hr
  intro t ht
  have h := ((double_iff (by omega)).mp hv).2 t ht
  apply h.trans
  rcases (drop_two hn hv hw).2.1 with ha|ha <;> rw [ha]
  · exact Nat.mul_dvd_mul_right (by decide) _
  rw [← mul_assoc]
  exact dvd_refl _

theorem charge_prime (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) (i j k d : ℕ) :
    lowerTerms p (q*r) d * singles p q r * losses p q r i j k ∣
      a (p*q)*a (p*r)*overlap p q r := by
  have h := recover_div hp hq hr (local_drop hp hq hr hv hw) i j k
  have hn := eight hp hq hr
  rw [mul_assoc p q r] at hv hw hn h
  rw [lower_exact hp hn hv hw d] at h
  apply Nat.dvd_of_mul_dvd_mul_left (pos _ (Nat.mul_pos hq.pos hr.pos))
  unfold pairs at h
  rw [mul_assoc (a (q*r)),mul_assoc (a (q*r)),mul_comm _ (a (q*r)),mul_assoc (a (q*r))] at h
  exact h

theorem small_prime (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hb : a (p*q)*a (p*r)*overlap p q r ≤ p^2*singles p q r*losses p q r i j k) :
    (∀ d, lowerTerms p (q*r) d ≤ p^2) ∧ Earlier (2*(p*q*r)) := by
  have h₀ := Nat.mul_pos (Nat.mul_pos (pos _ (Nat.mul_pos hp.pos hq.pos))
    (pos _ (Nat.mul_pos hp.pos hr.pos))) (overlap_pos hp.pos q r)
  have ht (d : ℕ) : lowerTerms p (q*r) d ≤ p^2 := by
    have h₁ := Nat.le_of_dvd h₀ (charge_prime hp hq hr hv hw i j k d)
    have h₂ := Nat.pos_of_mul_pos_left (h₀.trans_le hb)
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right (h₁.trans hb) h₂)
      (singles_pos hp.pos hq.pos hr.pos)
  have hn := eight hp hq hr
  rw [mul_assoc p q r] at hn hv hw ⊢
  exact ⟨ht,lower_descent hp hn hv hw (ht 0)⟩

end Triple

end A211384Short
#print axioms A211384Short.Triple.recover_div
#print axioms A211384Short.Triple.charge_prime
#print axioms A211384Short.Triple.small_prime
