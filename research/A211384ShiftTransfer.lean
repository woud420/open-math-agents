import A211384ShiftAbel

/-!
# Cancellation with an arbitrary numerator M near p²

Apply summation by parts with the perturbation E(h(M−p²)/t). Its
variation on the band is at most a constant times x³, which the
prefix estimate absorbs uniformly over all M and all frequencies.
-/
noncomputable section
namespace A211384Shift
open Filter Finset A211384Box
set_option maxHeartbeats 1800000

def waveAt (b c : ℝ) (p M : ℕ) (h : ℤ) : ℂ :=
  ∑ t ∈ primes b c p, (weight p t:ℂ)*E (h*((M:ℝ)/t))

theorem transfer {b c ε : ℝ} {A : ℕ} (hb : 0 < b) (hc : b < c) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ M : ℕ, M ≤ p^2 → p^2 ≤ M+2*p → ∀ h : ℤ,
      h ≠ 0 → |h| ≤ (A:ℤ)*(x p:ℤ)^4 →
      (x p:ℝ)^3 * ‖waveAt (b*x p) (c*x p) p M h‖ ≤ ε := by
  let C := 1 + 4*Real.pi*A/b
  have hC : 0 < C := by unfold C; positivity
  have h₀ : 0 < ε/C := by positivity
  filter_upwards [prime_prefix (A:=A) hb hc h₀,x_pos,eventually_gt_atTop 0]
    with p hw hx hp M hM hM' h hn hf
  let f := fun t : ℕ => (weight p t:ℂ)*E (h*phase p t)
  let d : ℝ := h*((M:ℝ)-(p:ℝ)^2)
  have hx' : (0:ℝ) < x p := by positivity
  have hp' : (0:ℝ) < p := by positivity
  have hr (i : ℕ) (hi : i ∈ primes (b*x p) (c*x p) p) :=
    (prime_mem (mul_pos hb hx') hi).2.1
  have hf' (j : ℕ) (hj : j ∈ primes (b*x p) (c*x p) p) :
      ‖∑ i ∈ (primes (b*x p) (c*x p) p).filter (· ≤ j), f i‖ ≤ ε/C/(x p:ℝ)^7 := by
    let y := (j:ℝ)/p/x p
    have hy : y*(x p:ℝ) = j/(p:ℝ) := div_mul_cancel₀ _ hx'.ne'
    obtain ⟨hl,hu⟩ := (prime_mem (mul_pos hb hx') hj).2
    have hy₁ : b < y := by apply (lt_div_iff₀ hx').mpr; exact (lt_div_iff₀ hp').mpr hl
    have hy₂ : y ≤ c := by apply (div_le_iff₀ hx').mpr; exact (div_le_iff₀ hp').mpr hu
    rw [prefixes hp (mul_pos hb hx') hj,← hy,le_div_iff₀ (by positivity),mul_comm]
    exact hw y hy₁ hy₂ h hn hf
  have he : waveAt (b*x p) (c*x p) p M h =
      ∑ t ∈ primes (b*x p) (c*x p) p, f t * E (d/t) := by
    apply sum_congr rfl
    intro t _
    unfold f phase d
    rw [mul_assoc,← E_add]
    congr 2
    ring
  have h₁ : |d| ≤ A*(x p:ℝ)^4 * (2*p) := by
    unfold d
    rw [abs_mul]
    have hm₁ : (M:ℝ) ≤ (p:ℝ)^2 := by exact_mod_cast hM
    have hm₂ : (p:ℝ)^2 ≤ (M:ℝ)+2*p := by exact_mod_cast hM'
    apply mul_le_mul _ (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) (by positivity)
    exact_mod_cast hf
  have h₂ : 1 + 2*Real.pi*|d|/(b*x p*p) ≤ C*(x p:ℝ)^4 := by
    have ht : (1:ℝ) ≤ x p := by exact_mod_cast hx
    calc
      _ ≤ 1 + 2*Real.pi*(A*(x p:ℝ)^4 * (2*p))/(b*1*p) := by gcongr
      _ = 1 + (4*Real.pi*A/b)*(x p:ℝ)^4 := by field_simp; ring
      _ ≤ C*(x p:ℝ)^4 := by
        unfold C
        rw [add_mul,one_mul]
        exact add_le_add_left (one_le_pow₀ ht) _
  rw [he]
  apply (mul_le_mul_of_nonneg_left (reciprocal (d:=d) (by positivity : 0 ≤ ε/C/(x p:ℝ)^7)
    (by positivity) _ f hr hf') (by positivity : 0 ≤ (x p:ℝ)^3)).trans
  calc
    _ ≤ (x p:ℝ)^3 * (ε/C/(x p:ℝ)^7 * (C*(x p:ℝ)^4)) := by gcongr
    _ = ε := by field_simp

end A211384Shift
