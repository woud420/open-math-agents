import A211384Dual18Weights
import A211384TripleCancel

/-!
# The exact loss in the three-pair product
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


open A211384Short.Triple (singles overlap singles_pos pairs_pos overlap_pos modulus_product)
abbrev termPairs := A211384Short.Triple.pairs

/-- The integral residual factor after taking out the modulus
and singleton terms. -/
def defect (p q r : ℕ) :=
  termPairs p q r * overlap p q r / (M (p*q*r) * singles p q r)

theorem defect_eq (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    M (p*q*r)*singles p q r*defect p q r = termPairs p q r*overlap p q r :=
  Nat.mul_div_cancel' (modulus_product hp hq hr)

theorem defect_pos (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    0<defect p q r := by
  apply Nat.pos_of_mul_pos_left (a:=M (p*q*r)*singles p q r)
  rw [defect_eq hp hq hr]
  exact Nat.mul_pos (A211384Short.Triple.pairs_pos hp.pos hq.pos hr.pos) (overlap_pos hp.pos q r)

/-- Every prime absent from all three singleton terms contributes
to the defect through the two smaller valuations of the pair terms. -/
theorem defect_prime (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ht : ¬t∣a p) (ht' : ¬t∣a q) (ht'' : ¬t∣a r) :
    (defect p q r).factorization t + max (val (p*q) t) (max (val (p*r) t) (val (q*r) t)) =
      val (p*q) t + val (p*r) t + val (q*r) t := by
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  have h₁ := congrArg (fun a : ℕ => a.factorization t) (defect_eq hp hq hr)
  have hd : ¬t ∣ overlap p q r := fun hh => ht'' (hh.trans (Nat.gcd_dvd_right ..))
  simp only [Nat.factorization_mul (Nat.mul_pos
    (modulus_pos (by omega : 3≤p*q*r)) (singles_pos hp.pos hq.pos hr.pos)).ne'
      (defect_pos hp hq hr).ne',
    Nat.factorization_mul (modulus_pos (by omega : 3≤p*q*r)).ne'
      (singles_pos hp.pos hq.pos hr.pos).ne',
    Nat.factorization_mul (A211384Short.Triple.pairs_pos hp.pos hq.pos hr.pos).ne' (overlap_pos hp.pos q r).ne'] at h₁
  have hp₀ := pos p hp.pos
  have hq₀ := pos q hq.pos
  have hr₀ := pos r hr.pos
  have hpq := pos _ (Nat.mul_pos hp.pos hq.pos)
  have hpr := pos _ (Nat.mul_pos hp.pos hr.pos)
  have hqr := pos _ (Nat.mul_pos hq.pos hr.pos)
  rw [singles,A211384Short.Triple.pairs,A211384OddTriple.triple_lcm hp hq hr] at h₁
  rw [Nat.factorization_lcm (Nat.lcm_pos hpr hqr).ne' hpq.ne',
    Nat.factorization_lcm hpr.ne' hqr.ne',
    Nat.factorization_mul (Nat.mul_pos hp₀ hq₀).ne' hr₀.ne',Nat.factorization_mul hp₀.ne' hq₀.ne',
    Nat.factorization_mul (Nat.mul_pos hpq hpr).ne' hqr.ne',Nat.factorization_mul hpq.ne' hpr.ne'] at h₁
  simp only [Finsupp.add_apply,Finsupp.sup_apply,Nat.factorization_eq_zero_of_not_dvd hd,Nat.factorization_eq_zero_of_not_dvd ht,
    Nat.factorization_eq_zero_of_not_dvd ht',Nat.factorization_eq_zero_of_not_dvd ht''] at h₁
  unfold val
  omega

theorem Ladder.nine (h : Ladder (q*r) (p*r) (p*q))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp' : 3≤p) (hq' : 3≤q) (hr' : 3≤r) :
    9 ∣ defect p q r := by
  have h₀ := defect_prime hp hq hr (three_not_prime_term hp hp') (three_not_prime_term hq hq')
    (three_not_prime_term hr hr')
  have h₁ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 (q*r)))
  rw [mult_eq 2 (q*r),h.qx] at h₁
  have h₂ : 1≤val (q*r) 3 := (Nat.prime_three.pow_dvd_iff_le_factorization
    (k:=1) (pos _ (Nat.mul_pos hq.pos hr.pos)).ne').mp (by omega)
  have h₃ := h.three
  exact (Nat.prime_three.pow_dvd_iff_le_factorization (k:=2) (defect_pos hp hq hr).ne').mpr (by omega)

end A211384Dual18
#print axioms A211384Dual18.Ladder.nine
