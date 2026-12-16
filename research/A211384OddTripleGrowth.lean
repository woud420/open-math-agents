import A211384OddTripleCoupled

/-!
# Growth across the two intervals forces a normalized gcd to increase
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

theorem coupled_fall (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) :
    mult 2 (p*r)*mult 2 (q*r)*shared p q r ∣
      4*part p q r*mult 2 r*shared p q (2*r) ∧
    mult 2 r ∣ 4*part p q r*covered p q r ∧
    mult 2 (p*r)*mult 2 (q*r)*shared p q r ∣
      (4*part p q r)^2 * covered p q r * shared p q (2*r) := by
  have hd : 8≤p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  have hx := mult_eq 2 (p*q*r)
  rw [hv] at hx
  rcases (drop_two hd hv hw).2.1 with ha|ha
  · rw [ha] at hx
    have h : 2*part p q r ∣ 4*part p q r := Nat.mul_dvd_mul_right (by decide) _
    exact ⟨(coupled hp hq hr hx).trans (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right h _) _),
      (double_cover hp hq hr hx).trans (Nat.mul_dvd_mul_right h _),
      (common_bound hp hq hr hx).trans (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right
        (pow_dvd_pow_of_dvd h 2) _) _)⟩
  rw [ha,←mul_assoc 2 2] at hx
  exact ⟨coupled hp hq hr hx,double_cover hp hq hr hx,common_bound hp hq hr hx⟩

theorem comparison (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hs : q ≤ 2*p) :
    a (2*(q*r))*shared p q r ≤
      (4*pair p q)^2*covered p q r*shared p q (2*r)*a (p*r) := by
  have hr₂ := Nat.mul_pos (show 0<2 by decide) hr.pos
  have ht : 0 < covered p q r := Nat.gcd_pos_of_pos_left _
    ((by decide : 0<2).trans_le (mult_lower hr.pos _))
  have hu' : 0 < shared p q (2*r) := Nat.gcd_pos_of_pos_left _
    (hp.pos.trans_le (mult_lower hr₂ _))
  have hd := (coupled_fall hp hq hr hv hw).2.2
  have hd' := hd.trans (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right
    (pow_dvd_pow_of_dvd (Nat.mul_dvd_mul_left 4 (part_dvd hp hq r)) 2) _) _)
  have hpq : 0 < pair p q := Nat.pos_of_mul_pos_left (by
    rw [←pair_eq hp hq]
    exact pos _ (Nat.mul_pos hp.pos hq.pos) : 0 < M (p*q)*pair p q)
  have hh := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.mul_pos
    (by decide : 0<4) hpq) 2) ht) hu') hd'
  have hx : a (q*r) ≤ mult 2 (p*r)*a (p*r) := by
    rw [←mult_eq,←mul_assoc]
    exact increasing.monotone (Nat.mul_le_mul_right r hs)
  have hy := Nat.mul_le_mul_right (a (p*r)) hh
  rw [mult_eq 2 (q*r)]
  calc
    _ ≤ mult 2 (q*r)*(mult 2 (p*r)*a (p*r))*shared p q r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)
    _ = mult 2 (p*r)*mult 2 (q*r)*shared p q r*a (p*r) := by ring
    _ ≤ _ := hy

theorem obstruction (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hs : q ≤ 2*p)
    (hb : (4*pair p q)^2*b*a (p*r) < a (2*(q*r))) :
    b*shared p q r < covered p q r*shared p q (2*r) := by
  have ht : 0 < shared p q r :=
    Nat.gcd_pos_of_pos_left _ (hp.pos.trans_le (mult_lower hr.pos p))
  have hc := (Nat.mul_lt_mul_of_pos_right hb ht).trans_le (comparison hp hq hr hv hw hs)
  rw [mul_right_comm _ (a (p*r))] at hc
  have := Nat.lt_of_mul_lt_mul_right hc
  rw [mul_assoc,mul_assoc] at this
  exact Nat.lt_of_mul_lt_mul_left this

end A211384OddTriple
#print axioms A211384OddTriple.coupled_fall
#print axioms A211384OddTriple.comparison
#print axioms A211384OddTriple.obstruction
