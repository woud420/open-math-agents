import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic

/-!
# A small sum over the prime divisors of an integer in a short interval

Look among integers congruent to one modulo a fixed factorial. In a
block of m such integers, a prime r ≤ m divides at most 2m/r terms.
The contribution from larger primes uses only the product bound.
-/

noncomputable section
namespace A211384Wide
open Finset Filter Topology
set_option maxHeartbeats 1800000

def weight (α : ℝ) (r : ℕ) := (r:ℝ)^(-α)
def slope (α : ℝ) (t : ℕ) := ∑ r ∈ t.primeFactors, weight α r

theorem weight_nonneg (α : ℝ) (r : ℕ) : 0 ≤ weight α r := by
  unfold weight
  positivity

private theorem progression_card {n r d b : ℕ} (hd : r.Coprime d) :
    #{j ∈ range n | r ∣ b+d*j} ≤ n/r+1 := by
  rw [← card_range (n/r+1)]
  apply Finset.card_le_card_of_injOn (fun j => j/r)
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hj).1).le))
  intro i hi j hj h
  change i/r=j/r at h
  have hm : i≡j [MOD r] := by
    apply Nat.ModEq.cancel_left_of_coprime hd.gcd_eq_one
    apply Nat.ModEq.add_left_cancel' b
    exact (mem_filter.mp hi).2.modEq_zero_nat.trans (mem_filter.mp hj).2.modEq_zero_nat.symm
  have h₁ := Nat.div_add_mod i r
  have h₂ := Nat.div_add_mod j r
  change i%r=j%r at hm
  rw [h,hm] at h₁
  omega

private theorem tail {α ε : ℝ} (ha : 0<α) (he : 0<ε) :
    ∃ d : ℕ, 0<d ∧ ∀ S : Finset ℕ, (∀ r ∈ S, d<r) →
      (∑ r ∈ S, weight α r / r) < ε := by
  let f (r : ℕ) := (r:ℝ)^(-α-1)
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  obtain ⟨d,h₀,h₁⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_sum_nat_add f).eventually (gt_mem_nhds he))).exists
  refine ⟨d,h₀,fun S hs => ?_⟩
  let U := S.image (fun r => r-d)
  have heq : (∑ r ∈ S, weight α r / r) = ∑ i ∈ U, f (i+d) := by
    unfold U
    rw [sum_image (by
      intro i hi j hj hij
      change i-d=j-d at hij
      have := hs i hi
      have := hs j hj
      omega)]
    refine sum_congr rfl fun r hr => ?_
    have h := hs r hr
    rw [Nat.sub_add_cancel h.le]
    have hr₀ : 0<r := by omega
    unfold f weight
    rw [Real.rpow_sub_one (by positivity : (r:ℝ) ≠ 0)]
  rw [heq]
  apply lt_of_le_of_lt _ h₁
  exact Summable.sum_le_tsum U (fun i _ => by unfold f;positivity) ((summable_nat_add_iff d).mpr hf)

private theorem big_factors {α : ℝ} {m t : ℕ} (ha : 0<α) (hm : 0<m)
    (ht : 0<t) (hu : t≤m^8) :
    (∑ r ∈ t.primeFactors with m<r, weight α r) ≤ 8*weight α m := by
  let J := t.primeFactors.filter (fun r => m<r)
  have hc : #J ≤ 8 := by
    by_contra! h
    have h₁ : (m+1)^#J ≤ ∏ r ∈ J, r := by
      rw [←Finset.prod_const]
      exact Finset.prod_le_prod fun r hr => (mem_filter.mp hr).2
    have h₂ : (∏ r ∈ J, r) ∣ t := (Finset.prod_dvd_prod_of_subset _ _ id
      (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd t)
    have h₃ := Nat.pow_le_pow_right (Nat.succ_pos m) h.le
    exact (Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by decide : 8≠0)).not_ge
      (h₃.trans (h₁.trans ((Nat.le_of_dvd ht h₂).trans hu)))
  have h₁ : ∑ r ∈ J, weight α r ≤ ∑ _ ∈ J, weight α m := by
    refine sum_le_sum fun r hr => ?_
    have h := (mem_filter.mp hr).2
    unfold weight
    rw [Real.rpow_neg (by positivity),Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast hm) α) (Real.rpow_le_rpow
      (by positivity) (by exact_mod_cast h.le) ha.le)
  rw [sum_const,nsmul_eq_mul] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (weight_nonneg ..))

private theorem average {α ε : ℝ} {n b d : ℕ}
    (hn : 0<n) (hb : 0<b) (hpr : ∀ r : ℕ, r.Prime → r ∣ d.factorial → ¬r ∣ b)
    (he : ∀ S : Finset ℕ, (∀ r ∈ S, d<r) → (∑ r ∈ S, weight α r / r) < ε) :
    ∃ j<n, (∑ r ∈ (b+d.factorial*j).primeFactors with r≤n, weight α r) < 2*ε := by
  let S := (Ioc d n).filter Nat.Prime
  let t (j : ℕ) := b+d.factorial*j
  have hs := he S fun r h => (mem_Ioc.mp (mem_filter.mp h).1).1
  have h₀ (j : ℕ) : ((t j).primeFactors.filter fun r => r≤n) =
      S.filter fun r => r ∣ t j := by
    ext r
    simp only [S,mem_filter,mem_Ioc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp,hv,_⟩,hr⟩
      have hr₀ : d<r := by
        by_contra! h
        have hr₀ := Nat.dvd_factorial hp.pos h
        exact hpr r hp hr₀ ((Nat.dvd_add_left (dvd_mul_of_dvd_left hr₀ j)).mp hv)
      exact ⟨⟨⟨hr₀,hr⟩,hp⟩,hv⟩
    rintro ⟨⟨⟨_,hr⟩,hp⟩,hv⟩
    exact ⟨⟨hp,hv,by unfold t;omega⟩,hr⟩
  have h₁ (r : ℕ) (hr : r ∈ S) :
      (∑ j ∈ range n, if r ∣ t j then weight α r else 0) ≤ 2*n*(weight α r / r) := by
    rw [←sum_filter, sum_const,nsmul_eq_mul]
    obtain ⟨h,hp⟩ := mem_filter.mp hr
    change r.Prime at hp
    obtain ⟨hr₀,hr₁⟩ := mem_Ioc.mp h
    have hrp := hp.pos
    have hco := hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp hr₀.not_ge)
    have h₂ := progression_card (n:=n) (b:=b) hco
    have h₃ : (#{j ∈ range n | r ∣ t j}:ℝ)*r ≤ 2*n := by
      have h₃ := Nat.mul_le_mul_right r h₂
      rw [add_mul,one_mul] at h₃
      have h₄ := Nat.div_mul_le_self n r
      exact_mod_cast (show #{j ∈ range n | r ∣ t j}*r ≤ 2*n by unfold t;omega)
    rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₃ (weight_nonneg ..)
  have h₂ : (∑ j ∈ range n, ∑ r ∈ (t j).primeFactors with r≤n, weight α r)
      < ∑ _j ∈ range n, 2*ε := by
    simp_rw [h₀,Finset.sum_filter]
    rw [sum_comm]
    refine lt_of_le_of_lt (sum_le_sum h₁) ?_
    rw [←mul_sum,sum_const,card_range,nsmul_eq_mul]
    linarith only [mul_lt_mul_of_pos_left hs (by positivity : 0<2*(n:ℝ))]
  exact (exists_lt_of_sum_lt h₂).imp fun j hj => ⟨mem_range.mp hj.1,hj.2⟩


private theorem find_in_block {α ε : ℝ} {m d u : ℕ} (ha : 0<α) (hm : 0<m)
    (hd : ∀ S : Finset ℕ, (∀ r ∈ S, d<r) → (∑ r ∈ S, weight α r / r) < ε/4)
    (hw : 8*weight α m<ε/2) (hu : u+d.factorial*(m+1) ≤ m^8) :
    ∃ t : ℕ, u<t ∧ t≤u+d.factorial*(m+1) ∧ slope α t<ε := by
  let b := d.factorial*(u/d.factorial+1)+1
  have hb : 0<b := by unfold b;omega
  have hd₀ := Nat.factorial_pos d
  have h₀ : u<b := by
    have hx := Nat.lt_mul_div_succ u hd₀
    unfold b
    omega
  have h₁ : b ≤ u+d.factorial+1 := by
    unfold b
    rw [mul_add,mul_one]
    have := Nat.mul_div_le u d.factorial
    omega
  have h₂ (r : ℕ) (hp : r.Prime) (hg : r ∣ d.factorial) : ¬r ∣ b := fun h =>
    hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left hg _)).mp h)
  obtain ⟨j,hj,h⟩ := average hm hb h₂ hd
  let t := b+d.factorial*j
  have h₃ : u<t := by unfold t;omega
  have h₄ : t≤u+d.factorial*(m+1) := by
    have hh := Nat.mul_le_mul_left d.factorial (show j+1≤m from hj)
    rw [mul_add,mul_one] at hh ⊢
    unfold t
    omega
  have hb₀ := big_factors ha hm (show 0<t by omega) (h₄.trans hu)
  have heq : (∑ r ∈ t.primeFactors with r≤m, weight α r) +
      (∑ r ∈ t.primeFactors with m<r, weight α r) = slope α t := by
    simpa only [not_le,slope] using sum_filter_add_sum_filter_not t.primeFactors (fun r => r≤m) (weight α)
  change (∑ r ∈ t.primeFactors with r≤m, weight α r) < 2*(ε/4) at h
  exact ⟨t,h₃,h₄,by linarith only [h,hb₀,hw,heq]⟩

theorem rough {α ε : ℝ} (ha : 0<α) (he : 0<ε) :
    ∀ᶠ w : ℕ in atTop, ∀ u : ℕ, u+w≤w^4 →
      ∃ t : ℕ, u<t ∧ t≤u+w ∧ slope α t<ε := by
  obtain ⟨d,_,hd⟩ := tail ha (show 0<ε/4 by positivity)
  have ht : Tendsto (weight α) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds
    (show 0<ε/16 by positivity)))
  let D := 2*d.factorial
  have hd₀ := Nat.factorial_pos d
  have hD : 0<D := by unfold D;omega
  filter_upwards [eventually_ge_atTop (D*(D+n+1))] with w hw u hu
  let m := w/D
  have h₁ : D+n+1≤m := (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact hw)
  have hm : 0<m := by omega
  have h₂ : d.factorial*(m+1)≤w := by
    calc
      _ ≤ d.factorial*(2*m) := Nat.mul_le_mul_left _ (by omega)
      _ = D*m := by unfold D; ring
      _ ≤ _ := Nat.mul_div_le ..
  have h₃ : w ≤ m^2 := by
    have h₄ : w < (m+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
    have h₅ := Nat.mul_le_mul_left (m+1) (show D≤m-1 by omega)
    nlinarith [show m-1+1=m by omega]
  have h₆ : u+d.factorial*(m+1) ≤ m^8 := by
    rw [show 8=2*4 by decide,pow_mul]
    exact le_trans ((Nat.add_le_add_left h₂ _).trans hu) (Nat.pow_le_pow_left h₃ 4)
  obtain ⟨t,ht₁,ht₂,ht₃⟩ := find_in_block ha hm hd
    (by linarith only [hn m (by omega)]) h₆
  exact ⟨t,ht₁,by omega,ht₃⟩

#print axioms rough
end A211384Wide
