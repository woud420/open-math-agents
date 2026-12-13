import A211384BoxBlock

/-!
# Counting exceptional starts of reciprocal phase blocks

For starts in an arithmetic progression, group the bad starts by the
nearest integer to θ/m². The spacing estimate bounds each group, and
the range of θ/m² bounds the number of groups.
-/

noncomputable section
namespace A211384Box
open Finset

private theorem card_of_diameter {s : Finset ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → (j:ℝ)-i ≤ R) :
    (#s:ℝ) ≤ R+1 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]; positivity
  let a := s.min' h
  let b := s.max' h
  have ha : a ∈ s := min'_mem s h
  have hb : b ∈ s := max'_mem s h
  have hab : a ≤ b := min'_le s _ hb
  have hs : s ⊆ Icc a b := fun x hx => mem_Icc.mpr ⟨min'_le s x hx, le_max' s x hx⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc] at hc
  have hc' : (#s:ℝ) ≤ ((b+1-a:ℕ):ℝ) := by exact_mod_cast hc
  rw [Nat.cast_sub (by omega : a ≤ b+1), Nat.cast_add, Nat.cast_one] at hc'
  linarith [hd a ha b hb hab]

theorem spacing {θ a b U : ℝ} (ht : 0 < θ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ U) :
    θ * (b-a) / U^3 ≤ θ/a^2 - θ/b^2 := by
  have hb' := ha.trans_le hab
  have hu := hb'.trans_le hb
  calc
    _ ≤ θ * (b-a) / (a^2 * b) := by
      apply div_le_div_of_nonneg_left (mul_nonneg ht.le (sub_nonneg.mpr hab)) (by positivity)
      rw [pow_succ U 2]
      gcongr
      exact hab.trans hb
    _ ≤ _ := by
      field_simp
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hab)]

private theorem close {x y d : ℝ} (hx : ‖E x - 1‖ < d)
    (hy : ‖E y - 1‖ < d) (he : round x = round y) : x-y ≤ d := by
  have h₁ := (E_separation x).trans_lt hx
  have h₂ := (E_separation y).trans_lt hy
  rw [he] at h₁
  linarith [le_abs_self (x-round y), neg_le_abs (y-round y), norm_nonneg (E x-1)]

private theorem rounding {x T : ℝ} (hx : 0 ≤ x) (hT : x ≤ T) :
    round x ∈ Icc 0 ⌊T+1⌋ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (abs_sub_round x)
  have h₃ : (-1:ℝ) < round x := by linarith
  have h₄ : (-1:ℤ) < round x := by exact_mod_cast h₃
  exact mem_Icc.mpr ⟨by omega, Int.le_floor.mpr (by linarith)⟩

private theorem num_rounds {T : ℝ} (ht : 0 ≤ T) :
    (#(Icc 0 ⌊T+1⌋) : ℝ) ≤ T+2 := by
  rw [Int.card_Icc,sub_zero]
  have h : (0:ℤ) ≤ ⌊T+1⌋+1 := by
    have := Int.floor_nonneg.mpr (show 0 ≤ T+1 by linarith)
    omega
  have he : (((⌊T+1⌋+1).toNat:ℕ):ℝ) = ((⌊T+1⌋+1 : ℤ):ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h
  rw [he, Int.cast_add, Int.cast_one]
  linarith [Int.floor_le (T+1)]

theorem excluded {s : Finset ℕ} {M U θ d L J : ℝ}
    (hM : 0 < M) (hU : 0 < U) (ht : 0 < θ) (hd : 0 < d) (hJ : 0 < J)
    (hlo : ∀ i ∈ s, M ≤ L + J*i) (hhi : ∀ i ∈ s, L + J*i ≤ U)
    (hbad : ∀ i ∈ s, ‖E (θ/(L+J*i)^2) - 1‖ < d) :
    (#s:ℝ) ≤ (θ/M^2+2) * (d*U^3/(θ*J)+1) := by
  let f (i : ℕ) := round (θ/(L+J*i)^2)
  let t := Icc 0 ⌊θ/M^2+1⌋
  let R := d*U^3/(θ*J)
  have hR : 0 ≤ R := by unfold R; positivity
  have hmap : Set.MapsTo f (↑s) (↑t) := by
    intro i hi
    apply rounding (by positivity)
    exact div_le_div_of_nonneg_left ht.le (by positivity)
      (pow_le_pow_left₀ hM.le (hlo i hi) 2)
  have hcard (r : ℤ) (_ : r ∈ t) : (#{i ∈ s | f i = r} : ℝ) ≤ R+1 := by
    apply card_of_diameter hR
    intro i hi j hj hij
    obtain ⟨hi,hir⟩ := mem_filter.mp hi
    obtain ⟨hj,hjr⟩ := mem_filter.mp hj
    have h₁ : L + J*i ≤ L + J*j := by gcongr
    have h₂ := spacing ht (hM.trans_le (hlo i hi)) h₁ (hhi j hj)
    have h₃ := h₂.trans (close (hbad i hi) (hbad j hj) (hir.trans hjr.symm))
    apply (le_div_iff₀ (mul_pos ht hJ)).mpr
    rw [div_le_iff₀ (by positivity : 0 < U^3)] at h₃
    linarith
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  apply (sum_le_sum hcard).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (num_rounds (by positivity)) (by positivity)

end A211384Box
