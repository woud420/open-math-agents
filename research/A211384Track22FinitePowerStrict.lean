import A211384Track22FinitePowerHalfGain
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith

/-!
# Strict gain at the fifth power and above

Bertrand's postulate supplies the first strict inequality. Each
further pair preserves it. The strict bound uses neither a unit
step nor minimality.
-/

namespace A211384Rounding.PowerLoss

variable {p r t s m i k x n g : ℕ}

theorem four_square (hx : 2 ≤ x) (hn : 4 * x^2 ≤ n) : a x^2 < a n := by
  obtain ⟨q,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
  have h₀ := prime_step (prime_iff.mpr hq) (by omega)
  have hc : (a q).Coprime (a (q-1)) := by
    rw [h₀]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hd := hc.mul_dvd_of_dvd_of_dvd (divides (Nat.dvd_mul_right q (q-1)))
    (divides (Nat.dvd_mul_left (q-1) q))
  have h₁ := Nat.le_of_dvd (positive (Nat.mul_pos hq.pos (by omega))) hd
  have h₂ : q*(q-1) ≤ n := by
    apply le_trans (Nat.mul_le_mul hu (by omega : q-1 ≤ 2*x))
    nlinarith
  have h₃ := Nat.mul_lt_mul_of_lt_of_le (strict_index hl)
    (term_mono (by omega : x ≤ q-1)) (positive (by omega))
  rw [sq]
  exact lt_of_lt_of_le h₃ (h₁.trans (term_mono h₂))

theorem middle_power (hp : 4 ≤ p) (hi : 1 ≤ i) :
    a (p^i)^2 < a (p^(2*i+1)) := by
  have h₀ := Nat.le_pow (a:=p) hi
  apply four_square (by omega)
  rw [pow_succ' p (2*i),Nat.mul_comm 2 i,pow_mul]
  exact Nat.mul_le_mul_right _ hp

theorem odd_strict (hp : p.Prime) (hp₅ : 5 ≤ p) (hr : r.Prime)
    (ht : a p = r^t) (hg : 0 < g) (hm : 2 ≤ m)
    (hg' : g ∣ a p) (ha : a (p^2) = g * a p^m)
    (hb : a (p^2-1) = g * (a p^m-1)) (hi : 2 ≤ i)
    (htop : a (p^(2*i+1)) ∣ r^s) :
    g^2 * a p^(m*i) < a (p^(2*i+1)) := by
  have ht₀ : 0 < t := by
    have := above hp.one_lt
    by_contra! h
    rw [show t=0 by omega,pow_zero] at ht
    omega
  induction i,hi using Nat.le_induction with
  | base =>
    have h₀ := middle_power (by omega : 4 ≤ p) (by decide : 1 ≤ 2)
    rw [ha,mul_pow,← pow_mul] at h₀
    exact h₀
  | succ i hi ih =>
    have hd := Nat.dvd_trans (divides (Nat.pow_dvd_pow p
      (show 2*i+1 ≤ 2*(i+1)+1 by omega))) htop
    have hl := half_gain hp hr ht ht₀ hg hm hg' hb
      (dvd_pow_self p (by omega : 2*i+1 ≠ 0)) (Nat.pow_pos hp.pos) hd
    rw [Nat.mul_succ m,show 2*(i+1)+1 = 2*i+1+2 by omega,
      pow_add (a p) (m*i),pow_add p (2*i+1),← Nat.mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (ih hd)
      (Nat.pow_pos (positive hp.pos))) hl

theorem odd_full_gain (hp : p.Prime) (hp₅ : 5 ≤ p) (hr : r.Prime)
    (ht : a p = r^t) (hg : 0 < g) (hm : 2 ≤ m)
    (hg' : g ∣ a p) (ha : a (p^2) = g * a p^m)
    (hb : a (p^2-1) = g * (a p^m-1)) (hi : 2 ≤ i)
    (hs : a (p^(2*i+1)) = r^s)
    (hu : a (p^(2*i+1)) = a (p^(2*i+1)-1)+1) (he : g = a p) :
    a p^(m*i+3) ≤ a (p^(2*i+1)) := by
  have h₀ := odd_strict hp hp₅ hr ht hg hm hg' ha hb hi (dvd_of_eq hs)
  rw [he,← pow_add,Nat.add_comm 2] at h₀
  obtain ⟨z,hz⟩ := power_at_unit hp (by omega) hr ht hs hu
  have hz₁ := (Nat.pow_lt_pow_iff_right (hp.one_lt.trans (above hp.one_lt))).mp
    (h₀.trans_eq hz)
  rw [hz]
  exact Nat.pow_le_pow_right (positive hp.pos) hz₁

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.odd_strict
#print axioms A211384Rounding.PowerLoss.odd_full_gain
