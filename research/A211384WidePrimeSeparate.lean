import A211384WidePrimeBudget

/-!
# Separate sources for many late prime divisors

For each selected index, discard every simple prime dividing any of
the other selected terms and all primes dividing a given Z. The loss
from overlap is at most W per other term, where W bounds the width
of the interval. A sufficiently large surviving product must include
a prime above any chosen cutoff subject to the primorial budget.
-/

namespace A211384Wide
open A211384ABC Filter Finset A211384Research
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2200000

variable {n p W Z u : ℕ} {S : Finset ℕ}

theorem distinct_large (hn : 0<n) (hZ : 0<Z)
    (hs : ∀ m∈S, m≠n ∧ a m≤a n+W ∧ a n≤a m+W)
    (h : 4^u*Z*W^#S < lateCharge n p) :
    ∃ r : ℕ, u<r ∧ r.Prime ∧ ¬r∣Z ∧ r∣a n ∧ (a n).factorization r=1 ∧
      ¬r∣earlyCost n p ∧ ∀ m∈S, ¬r∣a m := by
  have hx := pos n hn
  let G := ∏ m∈S,(a n).gcd (a m)
  have hg : 0<G := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ hx
  have h₁ : G≤W^#S := by
    rw [←prod_const]
    apply Finset.prod_le_prod
    intro m hm
    obtain ⟨hne,h₀,h₁⟩ := hs m hm
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing hlt))
        (Nat.dvd_sub (Nat.gcd_dvd_left (a n) (a m)) (Nat.gcd_dvd_right ..))).trans (by omega)
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing hlt))
      (Nat.dvd_sub (Nat.gcd_dvd_right (a n) (a m)) (Nat.gcd_dvd_left ..))).trans (by omega)
  by_contra! h'
  apply h.not_ge
  apply le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul_right Z (primorial_le_four_pow u)) h₁)
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (primorial_pos u) hZ) hg)
  apply A211384LowMass.mass_dvd
  intro r hr
  obtain ⟨hpr,hd,he,hk⟩ := A211384LowMass.mem (early_pos n p) hr
  by_cases h₀ : r≤u
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hpr.dvd_primorial_iff.mpr h₀) _) _
  by_cases hz : r∣Z
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hz _) _
  have h₃ : (a n).factorization r=1 := le_antisymm hk
    (hpr.factorization_pos_of_dvd hx.ne' hd)
  obtain ⟨m,hm,hm'⟩ := h' r (by omega) hpr hz hd h₃ he
  exact dvd_mul_of_dvd_right ((Nat.dvd_gcd hd hm').trans
    (dvd_prod_of_mem (fun m => (a n).gcd (a m)) hm)) _

theorem source_factor {q t r : ℕ} (hq : q.Prime) (ht : 0<t) (ht' : t<p)
    (hp : 2≤p) (hr : r.Prime) (hd : r∣a (q*t)) (he : ¬r∣earlyCost (q*t) p)
    (hk : (a (q*t)).factorization r=1) :
    ∃ j∈t.divisors, r∣round (q*j) ∧ ¬r∣before (q*t) (q*j) ∧
      (round (q*j)).factorization r=1 ∧ (r-1)*modulus (q*j)≤a (q*j-1) := by
  have hn := Nat.mul_pos hq.pos ht
  obtain ⟨d,hd',h₀,h₁,h₂⟩ := least_source hr hn hd
  have h₃ := (Nat.mem_divisors.mp hd').1
  have h₄ : p<d := by
    by_contra! h'
    apply he
    refine h₀.trans (dvd_prod_of_mem a (show d∈early (q*t) p from ?_))
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos h₃ hn,h'⟩,h₃⟩
  obtain ⟨j,rfl⟩ : q∣d := by
    by_contra h'
    have h₅ := (hq.coprime_iff_not_dvd.mpr h').symm.dvd_of_dvd_mul_left h₃
    exact h₄.not_ge ((Nat.le_of_dvd ht h₅).trans ht'.le)
  have hj := Nat.dvd_of_mul_dvd_mul_left hq.pos h₃
  have h₅ := (A211384LowMass.round_dvd (show 3≤q*j by omega)).trans (term_dvd h₃)
  have h₆ := h₂ (by omega)
  have h₇ : 0<round (q*j) := Nat.succ_pos _
  have h₈ := (Nat.factorization_le_iff_dvd h₇.ne' (pos _ hn).ne').mpr h₅
  have h₉ := (h₈ r).trans hk.le
  refine ⟨j,Nat.mem_divisors.mpr ⟨hj,ht.ne'⟩,h₆,h₁,
    le_antisymm h₉ (hr.factorization_pos_of_dvd h₇.ne' h₆),?_⟩
  have h₁₀ := Nat.le_of_dvd h₇ h₆
  unfold A211384LowMass.round at h₁₀
  exact (Nat.mul_le_mul_right _ (Nat.sub_le_iff_le_add.mpr h₁₀)).trans
    (Nat.div_mul_le_self _ _)

#print axioms distinct_large
#print axioms source_factor
end A211384Wide
