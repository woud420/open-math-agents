import A211384Track22OffsetLRestrict

open Nat Finset Real
open scoped BigOperators
namespace OffsetSieve
noncomputable section

variable {M N R Y p : ℕ} {P S : SetP}

def energy (P : SetP) (F : SetP → ℝ) :=
  main P F - ∑ p ∈ P, main (P.erase p) (dif F p) / p

theorem Good.norm_bound (h : Good M P) (hy : 2 ≤ Real.log Y) (hr : R≤Y)
    (F : SetP → ℝ) (hs : ∀ S ⊆ P, R < number S → F S = 0)
    (hm : ∀ S ⊆ P, |F S| ≤ Real.log Y) :
    norm P F ≤ (R : ℝ) * (9 * (Real.log Y)^3) := by
  have h₁ : norm P F = ∑ S ∈ P.powerset.filter (fun S => number S ≤ R),
      |F S| * err S := by
    symm
    apply Finset.sum_subset (filter_subset ..)
    intro S hS hT
    have hv : R < number S := lt_of_not_ge fun hh => hT (mem_filter.mpr ⟨hS,hh⟩)
    rw [hs _ (mem_powerset.mp hS) hv, abs_zero,zero_mul]
  rw [h₁]
  have ht := Finset.sum_le_sum (s:=P.powerset.filter (fun S => number S ≤ R))
      (f:=fun S => |F S| * err S) (g:=fun _ => 9*(Real.log Y)^3) (by
    intro S hS
    obtain ⟨hS,hR⟩ := mem_filter.mp hS
    have hu := mem_powerset.mp hS
    have hi := h.sub hu
    have he := hi.err_bounded (hR.trans hr) hy
    rw [show 9*(Real.log Y)^3 = Real.log Y * (9*(Real.log Y)^2) by ring]
    exact mul_le_mul (hm S hu) he hi.err_pos.le (by linarith))
  rw [Finset.sum_const,nsmul_eq_mul] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h.card_support R) ?_)
  have : 0≤Real.log Y := by linarith
  positivity

theorem Good.sift (h : Good M P) (hM : 1<M) (F : SetP → ℝ) (C : ℝ)
    (hc : (norm P F)^2 ≤ C)
    (hc' : ∀ p∈P, (norm (P.erase p) (dif F p))^2 ≤ C)
    (hN : ((P.card:ℝ)+1)*C + (lin P F 1)^2 < N/(M:ℝ) * energy P F) :
    ∃ n ∈ range N, 1<n ∧ n ≡ 1 [MOD M] ∧ ∀ p∈P, ¬p∣n := by
  have hM' := Nat.lt_trans (by decide : 0<1) hM
  have hu := h.ap_all hM' N F
  have ht := (abs_le.mp (hu.trans hc)).1
  have hv := Finset.sum_le_sum (s:=P) (fun p hp =>
    (abs_le.mp ((h.ap_prime hM' N F hp).trans (hc' _ hp))).2)
  rw [Finset.sum_sub_distrib,Finset.sum_comm,Finset.sum_const,nsmul_eq_mul] at hv
  have he : ∑ p ∈ P, (N : ℝ)/M/p * main (P.erase p) (dif F p) =
      (N : ℝ)/M * ∑ p ∈ P, main (P.erase p) (dif F p) / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _; ring
  rw [he] at hv
  by_contra hn
  have hh : ∑ n ∈ range N,
      (ap M n * (lin P F n)^2 -
        ∑ p ∈ P, ap M n * bit p n * (lin P F n)^2) ≤ (lin P F 1)^2 := by
    have hm := Finset.sum_le_sum (s:=range N)
        (f:=fun n => ap M n * (lin P F n)^2 -
          ∑ p ∈ P, ap M n * bit p n * (lin P F n)^2)
        (g:=fun n => if n=1 then (lin P F 1)^2 else 0) (by
      intro n hN
      have hs (p : ℕ) (_ : p∈P) : 0≤ap M n * bit p n * (lin P F n)^2 := by
        unfold bit ap
        split_ifs <;> positivity
      have ha := Finset.sum_nonneg hs
      by_cases h1 : n=1
      · subst n
        simp only [ap, Nat.ModEq.refl,↓reduceIte,one_mul] at ha ⊢
        exact sub_le_self _ ha
      rw [if_neg h1]
      by_cases hm : n ≡ 1 [MOD M]
      · have h2 : 1<n := by
          by_contra hh
          have : n=0 := by omega
          rw [this,Nat.ModEq,Nat.zero_mod,Nat.mod_eq_of_lt hM] at hm
          contradiction
        have hw : ¬∀ p∈P, ¬ p∣n := fun hh => hn ⟨n,hN,h2,hm,hh⟩
        push Not at hw
        obtain ⟨p,hp,hpn⟩ := hw
        have hx := Finset.single_le_sum hs hp
        rw [show bit p n=1 by simp [bit,hpn],mul_one] at hx
        exact sub_nonpos.mpr hx
      rw [show ap M n=0 by simp [ap,hm],zero_mul]
      simp)
    rw [Finset.sum_ite_eq'] at hm
    exact hm.trans (by split;exact le_rfl;positivity)
  rw [Finset.sum_sub_distrib] at hh
  unfold energy at hN
  linarith


end
end OffsetSieve
