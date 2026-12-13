import A211384MillionPrefix
import A211384OrderGap
import A211384GapOrder
import A211384ExponentTest
import A211384LongSquares
import A211384LongData
import A211384LongUpper

/-!
# Square exclusions from the verified prefix through 500000

The prime-power exclusion is independent of any unit step. Thus it
applies to arbitrary multiples of each square, including those for
which p²−1 does not divide n−1.
-/

namespace A211384SquareBound
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Million

set_option maxHeartbeats 1000000

theorem no_power {p : ℕ} (hp : p.Prime) (hk : p ≤ 500000) :
    ¬ IsPrimePow (a (p^2)) := by
  intro hn
  have hp3 : 3 ≤ p := by
    by_contra! h
    have := hp.two_le
    rw [show p=2 by omega] at hn
    have := even_index (by decide : 2 ∣ (2:ℕ)^2) hn
    omega
  exact hk.not_gt (A211384OrderData.large prefix_exact hp
    (A211384GapOrder.exclusion hp hp3 hn) hn)

theorem no_square_factor {n p : ℕ} (hn : IsPrimePow (a n))
    (hp : p.Prime) (hd : p^2 ∣ n) : 500000 < p := by
  by_contra! hk
  obtain ⟨r,t,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hn
  obtain ⟨k,_,hk'⟩ := (Nat.dvd_prime_pow hr).mp
    (show a (p^2) ∣ r^t by rw [he]; exact term_dvd hd)
  have hpos : 0 < k := by
    have := hp.two_le
    have hh : p^2 ≤ a (p^2) := increasing.id_le _
    by_contra! h
    rw [show k=0 by omega,pow_zero] at hk'
    nlinarith
  exact no_power hp hk ((isPrimePow_nat_iff _).mpr ⟨r,k,hr,hpos,hk'.symm⟩)

theorem squarefree {n : ℕ} (hn : IsPrimePow (a n)) (hu : n ≤ 500000^2) :
    Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  rw [← sq] at hd
  have hne : 0 < n := by
    by_contra! h
    rw [show n=0 by omega,show a 0=0 by decide] at hn
    exact hn.ne_zero rfl
  have h := no_square_factor hn hp hd
  have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  exact (hu.trans_lt this).not_ge (Nat.le_of_dvd hne hd)

theorem exponent {p m : ℕ} (hp : p.Prime) (hl : 1000 < p) (hk : p ≤ 500000)
    (hu : a (p^2) = a (p^2-1)+1) (he : a (p^2) = (a p)^m) : 256 < m :=
  A211384SmallExponent.lower lookup_exact hp hl hk hu he

theorem long {p : ℕ} (hp : p.Prime) (hl : 500 < p) (hk : p ≤ 144900)
    (hu : a (p^2) = a (p^2-1)+1) :
    a (p*(p-1)) + (a p)^2 ≤ a (p^2) := by
  by_cases h : p ≤ 34500
  · exact A211384LongSquares.long hp hl h hu
  by_cases h' : p ≤ 84500
  · exact A211384LongData.long lookup_exact hp (by omega) h' hu
  exact A211384LongUpper.long lookup_exact hp (by omega) hk hu

theorem strict {p : ℕ} (hp : p.Prime) (hl : 3 ≤ p) (hk : p ≤ 500000) :
    (a p)^2 < a (p^2) := by
  have h := (A211384Strict.product hp.one_lt hp hl (dvd_refl _)).1
  rw [← sq,← sq] at h
  refine lt_of_le_of_ne h ?_
  intro he
  have hu := A211384GapDescent.equality hp hl he.symm
  by_cases h : p ≤ 500
  · have hc : ¬ (p^2).Prime := Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)
    have hs := (A211384Stream.bounded (by nlinarith : 1 < p^2) hc (Nat.pow_le_pow_left h 2)).mp hu
    have hp5 : p=5 := by
      by_cases h' : p ≤ 3
      · have := Nat.pow_le_pow_left h' 2
        omega
      rcases hs with hh|hh <;> nlinarith
    subst p
    have h5 : (a 5)^2 < a (5^2) := by
      rw [← lookup_exact 5 (by decide) (by decide),← lookup_exact (5^2) (by decide) (by decide)]
      decide +kernel
    omega
  by_cases h' : p ≤ 1000
  · have hh := long hp (by omega) (by omega) hu
    have := A211384Research.positive _ (Nat.mul_pos hp.pos (by omega : 0 < p-1))
    omega
  have := exponent hp (by omega) hk hu he.symm
  omega

end A211384SquareBound
