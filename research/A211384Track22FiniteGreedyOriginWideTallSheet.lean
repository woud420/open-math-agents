import A211384Track22FiniteGreedyOriginWideTall

/-!
# The small part of the term and a width bound for tall divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originSmallPart (n z : Nat) :=
  (n.divisors.filter (fun d=>d<z)).lcm a

theorem origin_small_part_pos (n z : Nat) : 0<originSmallPart n z := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro d hd
  obtain ⟨hd,h₁⟩ := Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1
  exact (positive (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h₁))).ne'

theorem origin_small_part_dvd (hn : 0<n) (hd : d∣n) (hl : d<z) :
    a d∣originSmallPart n z :=
  Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,hl⟩)

theorem origin_small_part_bound (hz : 1<z) (n : Nat) :
    originSmallPart n z≤a (z-1)^(originSmallPart n z).primeFactors.card := by
  have h₁ := origin_small_part_pos n z
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h₁.ne']
  apply Finset.prod_le_pow_card
  intro t ht
  have hp := (Nat.mem_primeFactors.mp ht).1
  by_contra! hh
  have hy := positive (by omega : 0<z-1)
  have h₂ : 0<(originSmallPart n z).factorization t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.pow_zero] at hh
    omega
  apply Nat.not_le_of_gt (Nat.sub_lt h₂ (show 0<1 by decide))
  unfold originSmallPart
  apply origin_value_bound
  · intro d hd
    obtain ⟨hd,h₃⟩ := Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1
    exact positive (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h₃))
  intro d hd
  obtain ⟨hd,h₃⟩ := Finset.mem_filter.mp hd
  obtain ⟨hd,h₄⟩ := Nat.mem_divisors.mp hd
  have h₅ := positive (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h₄))
  apply Nat.le_sub_one_of_lt
  by_contra! hv
  exact Nat.not_le_of_gt hh (le_trans (Nat.le_of_dvd h₅
    ((hp.pow_dvd_iff_le_factorization h₅.ne').mpr hv))
    (term_mono (Nat.le_sub_one_of_lt h₃)))

end A211384Rounding
#print axioms A211384Rounding.origin_small_part_pos
#print axioms A211384Rounding.origin_small_part_dvd
#print axioms A211384Rounding.origin_small_part_bound
