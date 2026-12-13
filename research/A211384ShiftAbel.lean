import A211384ShiftPrime

/-!
# Finite summation by parts on arbitrary prime sets

If a complex sum has every initial subsum bounded by B, multiplying
by E(d/t) costs at most a factor of 1 + 2π|d|/T for t ≥ T.
-/

noncomputable section
namespace A211384Shift
open Filter Finset A211384Box

set_option maxHeartbeats 1600000

private theorem summation {B D R : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (f g : ℕ → ℂ) (r : ℕ → ℝ)
    (s : Finset ℕ) (t : ℕ) (ht : r t ≤ R)
    (hs : ∀ j ∈ s, j ≤ t ∧ r j ≤ R)
    (hm : ∀ i ∈ s, ∀ j, i ≤ j → ‖g i - g j‖ ≤ D * (r i - r j))
    (hf : ∀ j ∈ s, ‖∑ i ∈ s.filter (· ≤ j), f i‖ ≤ B) :
    ‖∑ i ∈ s, f i * (g i - g t)‖ ≤ B * (D * (R - r t)) := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases he : s.Nonempty
    · let v := s.max' he
      have hv : v ∈ s := max'_mem _ he
      have hv' (i : ℕ) (hi : i ∈ s) : i ≤ v := le_max' _ i hi
      have htv := hs v hv
      have tail (j : ℕ) (hj : j ∈ s.erase v) :
          (s.erase v).filter (· ≤ j) = s.filter (· ≤ j) := by
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        have hjv := hv' j hj'
        ext i
        simp only [mem_filter,mem_erase]
        grind
      have h₁ := ih (s.erase v) (erase_ssubset hv) v htv.2
        (fun i hi => ⟨hv' i (mem_erase.mp hi).2,(hs _ (mem_erase.mp hi).2).2⟩)
        (fun i hi => hm i (mem_erase.mp hi).2)
        (fun j hj => by rw [tail j hj]; exact hf _ (mem_erase.mp hj).2)
      have h₂ := hf v hv
      rw [filter_true_of_mem hv'] at h₂
      have h₃ : (∑ i ∈ s, f i * (g i - g t)) =
          (∑ i ∈ s.erase v, f i * (g i - g v)) + (∑ i ∈ s, f i) * (g v - g t) := by
        have hh := sum_erase_add _ (fun i => f i * (g i - g v)) hv
        simp only [sub_self,mul_zero,add_zero] at hh
        rw [hh,sum_mul,← sum_add_distrib]
        exact sum_congr rfl (fun _ _ => by ring)
      rw [h₃]
      apply (norm_add_le ..).trans
      rw [norm_mul]
      apply (add_le_add h₁ (mul_le_mul h₂ (hm v hv t htv.1) (norm_nonneg _) hB)).trans
      exact le_of_eq (by ring)
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero]
    exact mul_nonneg hB (mul_nonneg hD (sub_nonneg.mpr ht))

theorem reciprocal {B T d : ℝ} (hB : 0 ≤ B) (hT : 0 < T)
    (s : Finset ℕ) (f : ℕ → ℂ) (hs : ∀ i ∈ s, T < i)
    (hf : ∀ j ∈ s, ‖∑ i ∈ s.filter (· ≤ j), f i‖ ≤ B) :
    ‖∑ i ∈ s, f i * E (d / i)‖ ≤ B * (1 + 2*Real.pi*|d|/T) := by
  by_cases he : s.Nonempty
  · let t := s.max' he
    let g := fun i : ℕ => E (d/i)
    let r := fun i : ℕ => 1/(i:ℝ)
    have ht : t ∈ s := max'_mem _ he
    have h₀ : (0:ℝ) < t := hT.trans (hs t ht)
    have ht' (i : ℕ) (hi : i ∈ s) : i ≤ t := le_max' _ i hi
    have hi' (i : ℕ) (hi : i ∈ s) : r i ≤ 1/T := one_div_le_one_div_of_le hT (hs _ hi).le
    have hg (i : ℕ) (hi : i ∈ s) (j : ℕ) (hij : i ≤ j) :
        ‖g i - g j‖ ≤ 2*Real.pi*|d| * (r i - r j) := by
      apply (E_lipschitz _ _).trans
      have hm : r j ≤ r i := one_div_le_one_div_of_le (hT.trans (hs i hi))
        (by exact_mod_cast hij)
      rw [show d/(i:ℝ)-d/(j:ℝ) = d*(r i-r j) by unfold r; ring,
        abs_mul,abs_of_nonneg (sub_nonneg.mpr hm),mul_assoc (2*Real.pi)]
    have h₁ := summation hB (by positivity : 0 ≤ 2*Real.pi*|d|) f g r s t (hi' t ht)
      (fun i hi => ⟨ht' _ hi,hi' _ hi⟩) hg hf
    have h₂ := hf t ht
    rw [filter_true_of_mem ht'] at h₂
    have h₃ : (∑ i ∈ s, f i * E (d/i)) =
        (∑ i ∈ s, f i * (g i - g t)) + (∑ i ∈ s, f i) * g t := by
      rw [sum_mul,← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by unfold g; ring)
    rw [h₃]
    apply (norm_add_le ..).trans
    rw [norm_mul,show ‖g t‖=1 from norm_E _,mul_one]
    apply (add_le_add h₁ h₂).trans
    have h₄ : 0 ≤ B * (2*Real.pi*|d| * r t) := by unfold r; positivity
    rw [div_eq_mul_one_div (2*Real.pi*|d|)]
    linarith only [h₄]
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero]
  positivity

theorem prefixes {p j : ℕ} {b c : ℝ} (hp : 0 < p) (hb : 0 < b)
    (hj : j ∈ primes b c p) :
    (primes b c p).filter (· ≤ j) = primes b (j/(p:ℝ)) p := by
  have hd := (prime_mem hb hj).2.2
  unfold primes
  rw [div_mul_cancel₀ _ (by positivity),Nat.floor_natCast]
  ext i
  have h₁ : j ≤ ⌊c*p⌋₊ := Nat.le_floor hd
  simp only [Finset.mem_filter,Finset.mem_sdiff,Nat.mem_primesLE]
  grind

end A211384Shift
