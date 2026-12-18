import A211384Track21RatioSquareInner

/-!
# Descent at odd repeated-prime bases through a repeated prime of 1250000
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


theorem odd_square_far (he : ¬Decrease N) (ht : p*q*p<N)
    (hp : p.Prime) (hq : q.Prime) (ho : ¬2∣p) (ho' : ¬2∣q)
    (hj : 2*a (p*q*p-1)<a (p*q*p)) :
    1250000<p ∧ 5000000<q*p := by
  have hl := flat_square_lower he ht hp hq ho ho' hj
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hp.two_le
  have hm := (A211384Prong.low_multiplier (by omega : 3≤p*q*p)
    (by omega)).resolve_right (by have := greedy _ (by omega : 3≤p*q*p);omega)
  have hs : ∀ s∈(p*q*p).primeFactors, s=p ∨ s=q := by
    intro s hs
    obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hs
    rcases hr.dvd_mul.mp hd with hw|hw
    · exact (hr.dvd_mul.mp hw).imp (Nat.prime_dvd_prime_iff_eq hr hp).mp
        (Nat.prime_dvd_prime_iff_eq hr hq).mp
    exact .inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp hw)
  have hf := (reset_pair_flat he ht hp hq hp.one_lt (.inl ho) hm hs).2.2.2
  have hu : 5000000<q*p := lt_of_not_ge (flat_square_inner he ht hp hq ho' hf hl)
  exact ⟨by have := le_of_not_gt (flat_square_outer he ht hp hq ho ho' hf hj hu.le);omega,hu⟩

theorem First.repeat_descent (h : First p q z)
    (hx : x.Prime) (hy : y.Prime) (he : z=x*y*x) (ho : ¬2∣z)
    (hr : 2*upperG p q z≤factorG p q z) (hp : narrow p z) (hq : narrow q z)
    (hw : x≤1250000 ∨ y*x≤5000000 ∨ z≤6250000000000) :
    Bad z ∧ Earlier (p*q*z) := by
  have hx' : ¬2∣x := by intro hh; rw [he] at ho;exact ho (dvd_mul_of_dvd_right hh _)
  have hy' : ¬2∣y := by
    intro hh
    rw [he] at ho
    exact ho (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _)
  have hz : 26≤z := by
    rw [he]
    exact (by decide : 26≤3*3*3).trans (Nat.mul_le_mul
      (Nat.mul_le_mul (by have := hx.two_le;omega : 3≤x) (by have := hy.two_le;omega : 3≤y))
      (by have := hx.two_le;omega))
  have hc : ¬z.Prime := by
    intro hh
    have h₁ : x∣z := by rw [he];exact dvd_mul_left ..
    have := (Nat.prime_dvd_prime_iff_eq hx hh).mp h₁
    have h₂ := Nat.mul_le_mul_right x (Nat.mul_le_mul hx.two_le hy.two_le)
    omega
  apply (h.ratio_descent hz hc hr hp hq).resolve_right
  intro hh
  have h₀ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  have h₁ : z<p*q*z := by simpa using Nat.mul_lt_mul_of_pos_right h₀ (show 0<z by omega)
  obtain ⟨hl,hu⟩ := odd_square_far h.prior (he.symm.trans_lt h₁) hx hy hx' hy'
    (by rw [←he];exact hh.2.1)
  have := Nat.mul_le_mul hl hu
  rw [mul_assoc] at he
  omega

end A211384Track20
#print axioms A211384Track20.odd_square_far
#print axioms A211384Track20.First.repeat_descent
