import A211384Bit19Uncovered

/-!
# An explicit scale and a surviving prime power at every prime deletion
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

def strideHalf (p : ℕ) := max 1 (p/2)
theorem strideHalf_growth (hd : 2500000<d) (hp : p∈d.primeFactors) :
    24*a (strideHalf p*(d/p)) < a (2*d) := by
  have hp' := (Nat.prime_of_mem_primeFactors hp).two_le
  have hx := row_pos hp
  have hs : 2*strideHalf p ≤ p := by unfold strideHalf;omega
  have hs' : p≤3*strideHalf p := by unfold strideHalf;omega
  have h₁ := Nat.mul_le_mul_right (d/p) hs
  have h₂ := Nat.mul_le_mul_right (d/p) hs'
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp),mul_assoc] at h₁ h₂
  have h₃ := thirty (by omega : 10≤ strideHalf p*(d/p))
  have h₄ := increasing.monotone (by omega : 4*(strideHalf p*(d/p))≤2*d)
  have h₅ := pos _ (by omega : 0<strideHalf p*(d/p))
  omega

structure Transfer (d p q r i : ℕ) : Prop where
  start : p∈d.primeFactors
  finish : q∈d.primeFactors
  different : p≠q
  prime : r.Prime
  large : 3<r^i
  remains : r^i∣missing (a (d/q)) (a (strideHalf p*(d/p)))
  reaches : (a (d/q)).factorization r=(M d).factorization r
  limited : (mult 2 (d/q)).factorization r≤(4:ℕ).factorization r

theorem transfer (hd : 8≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) : ∃ q r i : ℕ, Transfer d p q r i := by
  have he := strideHalf_growth (low_double (by omega) hv) hp
  obtain ⟨q,hq,hn,r,i,hr,hi,hm,_,hu,hl⟩ := drop_survivor hd hv hw hp
    (by unfold strideHalf;omega : 0<strideHalf p) (by decide : 0<6) he
  have hh := pow_pos hr.pos i
  exact ⟨q,r,i,hp,hq,hn,hr,lt_of_not_ge (fun h => hi
    (show r^i∣(3:ℕ).factorial from Nat.dvd_factorial hh h)),hm,hu,hl⟩

theorem Transfer.earlier (h : Transfer d p q r i) :
    r^i∣missing (a (d/q)) (a (d/p)) ∧
    r^i∣missing (a (2*(d/q))) (a (strideHalf p*(d/p))) := by
  have hy := pos _ (row_pos h.finish)
  constructor
  · refine h.remains.trans ((lift_iff hy).mp ?_)
    exact dvd_trans ((lift_iff hy).mpr (dvd_refl _))
      (Nat.mul_dvd_mul_right (term_dvd (dvd_mul_left ..)) _)
  refine h.remains.trans ((lift_iff hy).mp ?_)
  exact dvd_trans (term_dvd (dvd_mul_left ..))
    ((lift_iff (pos _ (Nat.mul_pos (by decide : 0<2) (row_pos h.finish)))).mpr (dvd_refl _))

theorem Transfer.strict (h : Transfer d p q r i) :
    (a (strideHalf p*(d/p))).factorization r < (M d).factorization r ∧
    (a (d/p)).factorization r < (M d).factorization r := by
  have hi : 0< i := by
    have hs := h.large
    by_contra! he
    rw [show i=0 by omega,pow_zero] at hs
    omega
  have hh (x : ℕ) (hx : 0<x) (ht : r^i∣missing (a (d/q)) (a x)) :
      (a x).factorization r < (M d).factorization r := by
    have hy := pos _ (row_pos h.finish)
    have hv := (h.prime.pow_dvd_iff_le_factorization (missing_pos _ hy).ne').mp ht
    rw [val_missing hy (pos _ hx),h.reaches] at hv
    omega
  exact ⟨hh _ (Nat.mul_pos (by unfold strideHalf;omega) (row_pos h.start)) h.remains,
    hh _ (row_pos h.start) h.earlier.1⟩

end A211384Bit19
#print axioms A211384Bit19.strideHalf_growth
#print axioms A211384Bit19.transfer
#print axioms A211384Bit19.Transfer.earlier
#print axioms A211384Bit19.Transfer.strict
