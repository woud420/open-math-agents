import A211384Dual18Growth

/-!
# Every nontrivial cut of a minimal family forces large pairwise gcd growth
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {d p q r x y u v t k : ℕ} {S T U : Finset ℕ}

def pairs (d : ℕ) (T U : Finset ℕ) :=
  T.lcm (fun p => U.lcm (fun q => gain (d/p) (d/q)))

theorem private_max (hs : S ⊆ d.primeFactors) (hn : S.Nonempty) (r : ℕ) :
    ∃ p∈S, (scaled d S).factorization r = (a (2*(d/p))).factorization r := by
  have h₀ : ∀ p∈S, a (2*(d/p)) ≠ 0 :=
    fun _ hp => (pos _ (Nat.mul_pos (by decide) (row_pos (hs hp)))).ne'
  rw [scaled,Finset.factorization_lcm h₀]
  exact Finset.exists_mem_eq_sup _ hn _

theorem gcd_gain (hx : 0<x) (hy : 0<y) (r : ℕ) :
    (gain x y).factorization r =
      min ((a (2*x)).factorization r) ((a (2*y)).factorization r) -
      min ((a x).factorization r) ((a y).factorization r) := by
  have h₀ : (a x).gcd (a y) ∣ (a (2*x)).gcd (a (2*y)) := ⟨_,(gain_eq x y).symm⟩
  rw [gain,Nat.factorization_div h₀,Nat.factorization_gcd (pos _ hx).ne' (pos _ hy).ne',
    Nat.factorization_gcd (pos _ (by omega : 0<2*x)).ne' (pos _ (by omega : 0<2*y)).ne',
    Finsupp.tsub_apply,Finsupp.inf_apply,Finsupp.inf_apply]

theorem cross_dvd (ht : T ⊆ d.primeFactors) (hu : U ⊆ d.primeFactors)
    (ht' : T.Nonempty) (hu' : U.Nonempty) :
    cross d T U ∣ pairs d T U := by
  have h₀ : (basis d T).gcd (basis d U) ∣ (scaled d T).gcd (scaled d U) :=
    ⟨_,(cross_eq d T U).symm⟩
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro r k hr hk
  obtain ⟨p,hp,hep⟩ := private_max ht ht' r
  obtain ⟨q,hq,heq⟩ := private_max hu hu' r
  have hv : gain (d/p) (d/q) ∣ pairs d T U :=
    (Finset.dvd_lcm (f:=fun i => gain (d/p) (d/i)) hq).trans
      (Finset.dvd_lcm (f:=fun j => U.lcm (fun i => gain (d/j) (d/i))) hp)
  apply Dvd.dvd.trans _ hv
  have hh : 0<cross d T U := by
    apply Nat.pos_of_mul_pos_left (a:=(basis d T).gcd (basis d U))
    rw [cross_eq]
    exact Nat.gcd_pos_of_pos_left _ (scaled_pos ht)
  have h₁ := (hr.pow_dvd_iff_le_factorization hh.ne').mp hk
  rw [cross,Nat.factorization_div h₀,
    Nat.factorization_gcd (basis_pos ht).ne' (basis_pos hu).ne',
    Nat.factorization_gcd (scaled_pos ht).ne' (scaled_pos hu).ne',
    Finsupp.tsub_apply,Finsupp.inf_apply,Finsupp.inf_apply,hep,heq] at h₁
  apply (hr.pow_dvd_iff_le_factorization (gain_pos (row_pos (ht hp)) _).ne').mpr
  rw [gcd_gain (row_pos (ht hp)) (row_pos (hu hq))]
  have h₂ := (Nat.factorization_le_iff_dvd (pos _ (row_pos (ht hp))).ne'
    (basis_pos ht).ne').mpr (Finset.dvd_lcm hp) r
  have h₃ := (Nat.factorization_le_iff_dvd (pos _ (row_pos (hu hq))).ne'
    (basis_pos hu).ne').mpr (Finset.dvd_lcm hq) r
  exact h₁.trans (Nat.sub_le_sub_left (min_le_min h₂ h₃) _)

theorem Family.cut_dvd (h : Family d t S)
    (ht : T.Nonempty) (hu : U.Nonempty) (he : T ∪ U = S) :
    ratio d T * ratio d U ∣ t * pairs d T U := by
  subst S
  have h₁ := Finset.subset_union_left.trans h.sub
  have h₂ := Finset.subset_union_right.trans h.sub
  rw [←cross_balance h₁ h₂,mul_comm t]
  exact Nat.mul_dvd_mul (cross_dvd h₁ h₂ ht hu) ((cover_iff h.sub h.inhabited).mp h)

theorem pairs_pos (ht : T ⊆ d.primeFactors) (U : Finset ℕ) : 0<pairs d T U := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro p hp
  exact Finset.lcm_ne_zero_iff.mpr (fun _ _ => (gain_pos (row_pos (ht hp)) _).ne')

theorem MinimalFamily.cut (h : MinimalFamily d 2 S)
    (ht : T.Nonempty) (hu : U.Nonempty) (ht' : T ⊂ S) (hu' : U ⊂ S)
    (he : T ∪ U = S) :
    3*max (ratio d T) (ratio d U) ≤ 2*pairs d T U := by
  have h₁ := ht'.1.trans h.sub
  have h₂ := hu'.1.trans h.sub
  have h₃ := min_greater h₁ ht (h.minimal T ht')
  have h₄ := min_greater h₂ hu (h.minimal U hu')
  refine le_trans ?_ (Nat.le_of_dvd (Nat.mul_pos (by decide) (pairs_pos h₁ _))
    (h.toFamily.cut_dvd ht hu he))
  rcases le_total (ratio d T) (ratio d U) with hh|hh
  · rw [max_eq_right hh];exact Nat.mul_le_mul_right _ h₃
  rw [max_eq_left hh,mul_comm];exact Nat.mul_le_mul_left _ h₄

end A211384Dual18
#print axioms A211384Dual18.MinimalFamily.cut
