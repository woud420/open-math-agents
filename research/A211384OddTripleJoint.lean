import A211384ShortAnyJump
import A211384TriPrimeCost

/-!
# Gcd restrictions on two simultaneous doubling quotients at a triple
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

def pair (p q : ℕ) := a (p*q) / M (p*q)

def part (p q r : ℕ) := missing (a (p*q)) ((a (p*r)).lcm (a (q*r)))

theorem pair_eq (hp : p.Prime) (hq : q.Prime) :
    a (p*q) = M (p*q)*pair p q := by
  have := Nat.mul_le_mul hp.two_le hq.two_le
  exact (Nat.mul_div_cancel' (modulus_dvd (by omega : 3≤p*q))).symm

theorem triple_lcm (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    M (p*q*r) = ((a (p*r)).lcm (a (q*r))).lcm (a (p*q)) := by
  have hpq := Nat.mul_pos hp.pos hq.pos
  have hpr := Nat.mul_pos hp.pos hr.pos
  have hqr := Nat.mul_pos hq.pos hr.pos
  apply Nat.dvd_antisymm
  · apply from_cofactors (Nat.mul_pos hpq hr.pos)
    intro t ht
    obtain ⟨ht,hd,_⟩ := Nat.mem_primeFactors.mp ht
    rcases ht.dvd_mul.mp hd with h|h
    · rcases ht.dvd_mul.mp h with h|h
      · rw [(Nat.prime_dvd_prime_iff_eq ht hp).mp h,mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
        exact (Nat.dvd_lcm_right ..).trans (Nat.dvd_lcm_left ..)
      rw [(Nat.prime_dvd_prime_iff_eq ht hq).mp h,mul_comm p q,mul_assoc,
        Nat.mul_div_cancel_left _ hq.pos]
      exact (Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_left ..)
    rw [(Nat.prime_dvd_prime_iff_eq ht hr).mp h,Nat.mul_div_cancel _ hr.pos]
    exact Nat.dvd_lcm_right ..
  apply Nat.lcm_dvd
  · apply Nat.lcm_dvd
    · rw [mul_comm p q,mul_assoc]
      exact Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
        ⟨dvd_mul_left ..,by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hpr⟩)
    rw [mul_assoc]
    exact Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_left ..,by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hqr⟩)
  exact Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right ..,by simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt hpq⟩)

theorem part_eq (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    M (p*q*r) = part p q r*((a (p*r)).lcm (a (q*r))) := by
  let L := (a (p*r)).lcm (a (q*r))
  have hu := pos _ (Nat.mul_pos hp.pos hq.pos)
  have hh := Nat.gcd_pos_of_pos_left L hu
  apply Nat.eq_of_mul_eq_mul_left hh
  change (a (p*q)).gcd L * M (p*q*r) = _ * (_ * L)
  rw [triple_lcm hp hq hr,Nat.lcm_comm L,Nat.gcd_mul_lcm,←mul_assoc]
  exact (congrArg (· * L) (Nat.mul_div_cancel' (Nat.gcd_dvd_left (a (p*q)) L))).symm

theorem part_dvd (hp : p.Prime) (hq : q.Prime) (r : ℕ) :
    part p q r ∣ pair p q := by
  have ht : TwoBases p q 1 := ⟨hp,hq,by decide,fun t h hd => by
    have := Nat.le_of_dvd (by decide : 0<1) hd
    have := h.two_le
    omega⟩
  have hm := ht.exact_lcm
  simp only [mul_one] at hm
  apply (lift_iff (pos _ (Nat.mul_pos hp.pos hq.pos))).mp
  rw [pair_eq hp hq]
  apply Nat.mul_dvd_mul_right
  rw [hm]
  exact Nat.lcm_dvd ((term_dvd (dvd_mul_right ..)).trans (Nat.dvd_lcm_left ..))
    ((term_dvd (dvd_mul_right ..)).trans (Nat.dvd_lcm_right ..))

theorem joint (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : a (k*(p*q*r)) = R*M (p*q*r)) :
    (mult k (p*r)).gcd (mult k (q*r)) ∣ R*part p q r := by
  let g := (mult k (p*r)).gcd (mult k (q*r))
  have hp' : g * a (p*r) ∣ a (k*(p*q*r)) := by
    have hd : p*r ∣ p*q*r := by rw [mul_comm p q,mul_assoc];exact dvd_mul_left ..
    have hx := term_dvd (Nat.mul_dvd_mul_left k hd)
    rw [mult_eq k (p*r)] at hx
    exact (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left ..) _).trans hx
  have hq' : g * a (q*r) ∣ a (k*(p*q*r)) := by
    have hd : q*r ∣ p*q*r := by rw [mul_assoc];exact dvd_mul_left ..
    have hx := term_dvd (Nat.mul_dvd_mul_left k hd)
    rw [mult_eq k (q*r)] at hx
    exact (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right ..) _).trans hx
  have hh := Nat.lcm_dvd hp' hq'
  rw [Nat.lcm_mul_left,ha,part_eq hp hq hr,←mul_assoc] at hh
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.lcm_pos (pos _ (Nat.mul_pos hp.pos hr.pos))
    (pos _ (Nat.mul_pos hq.pos hr.pos))) hh

theorem at_fall (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) :
    (mult 2 (p*r)).gcd (mult 2 (q*r)) ∣ 4*part p q r ∧
    4*part p q r ∣ 4*pair p q := by
  have hd : 8≤p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  have hx := mult_eq 2 (p*q*r)
  rw [hv] at hx
  refine ⟨?_,Nat.mul_dvd_mul_left _ (part_dvd hp hq r)⟩
  rcases (drop_two hd hv hw).2.1 with ha|ha
  · rw [ha] at hx
    exact (joint hp hq hr hx).trans (Nat.mul_dvd_mul_right (by decide : 2∣4) _)
  rw [ha,←mul_assoc 2 2] at hx
  exact joint hp hq hr hx

end A211384OddTriple

#print axioms A211384OddTriple.triple_lcm
#print axioms A211384OddTriple.part_eq
#print axioms A211384OddTriple.part_dvd
#print axioms A211384OddTriple.joint
#print axioms A211384OddTriple.at_fall
