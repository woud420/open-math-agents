import A211384SuperTripleOffsetMass

/-!
# A shifted prime from any positive fraction of the primes
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

open Finset PrimeSieve A211384Strong Plateau.Shift
variable {h j r z : ℕ}

theorem select {J : ℕ} (hJ : 1 ≤ J) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ F G : ℕ → Prop, ∀ [DecidablePred F] [DecidablePred G], Cross false F G →
      ∀ N : ℕ, (#(PrimeSieve.E G N):ℝ) * Real.exp (PrimeSieve.harmonic (PrimeSieve.E F N))
        ≤ B * #(Pr N))
    (hl : x ≤ y) (hg : J*#(Pr x) ≤ (J-1)*#(Pr y)) (hp : 0 < #(Pr y))
    (hm : m ≤ n) (hn : n ≤ y) (hu : J*B < H n - H m) :
    ∃ p d : ℕ, p.Prime ∧ x < p ∧ p ≤ y ∧ d.Prime ∧ m < d ∧ d ≤ n ∧ d ∣ p-1 := by
  classical
  by_contra! h
  let F := fun d : ℕ => d.Prime ∧ m < d ∧ d ≤ n
  let G := fun p : ℕ => p.Prime ∧ x < p ∧ p ≤ y
  have hc : Cross false F G := by
    refine ⟨fun hd => hd.1,by simp,fun hp => hp.1,?_⟩
    intro d p hd hq he
    have hd' : p % d = 1 := he.resolve_right (by simp)
    exact h p d hq.1 hq.2.1 hq.2.2 hd.1 hd.2.1 hd.2.2
      ((Nat.modEq_iff_dvd' hq.1.one_lt.le).mp (show 1 ≡ p [MOD d] by
        change 1 % d = p % d
        rw [hd', Nat.mod_eq_of_lt hd.1.one_lt]))
  have ht := hb F G hc y
  have hf : PrimeSieve.E F y = Pr n \ Pr m := by
    ext d
    simp only [PrimeSieve.E, F, Pr, mem_filter, mem_Ioc]
    grind
  have hg' : PrimeSieve.E G y = Pr y \ Pr x := by
    ext p
    simp only [PrimeSieve.E, G, Pr, mem_filter, mem_Ioc]
    grind
  have hmn : Pr m ⊆ Pr n := filter_subset_filter _ (Ioc_subset_Ioc_right hm)
  have hxy : Pr x ⊆ Pr y := filter_subset_filter _ (Ioc_subset_Ioc_right hl)
  have hw : (#(Pr y):ℝ) ≤ J*#(Pr y \ Pr x) := by
    have := card_sdiff_add_card_eq_card hxy
    exact_mod_cast (show #(Pr y) ≤ J*#(Pr y \ Pr x) by
      rw [Nat.sub_mul,one_mul] at hg
      have hh := Nat.mul_le_mul_right (#(Pr y)) hJ
      have hu := congrArg (J * ·) this
      rw [mul_add] at hu
      rw [one_mul] at hh
      omega)
  have hs : 0 < (#(Pr y \ Pr x):ℝ) := by
    have : (0:ℝ) < #(Pr y) := by exact_mod_cast hp
    by_contra! hz
    exact (this.trans_le hw).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz)
  have he : J*B < Real.exp (H n - H m) := by
    linarith [Real.add_one_le_exp (H n-H m)]
  rw [hf,hg', PrimeSieve.harmonic, sum_sdiff_eq_sub hmn] at ht
  change (#(Pr y \ Pr x):ℝ) * Real.exp (H n - H m) ≤ _ at ht
  linarith [mul_le_mul_of_nonneg_left hw hB, mul_lt_mul_of_pos_left he hs]

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.select
