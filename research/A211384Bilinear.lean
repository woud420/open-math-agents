import A211384Vaughan
import A211384BoxSequence

/-!
# Three bilinear sums suffice for the strict square inequality

Write a weighted convolution as a sum over a finite product region.
In the two short sums only the first index is restricted. Both indices
of the long sum exceed U. The analytic estimates remain hypotheses.
-/

noncomputable section
namespace A211384Vaughan
open Finset Filter Topology ArithmeticFunction A211384Box
open scoped ArithmeticFunction.zeta

set_option maxHeartbeats 1500000

def region (b c : ℝ) (p : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc 0 ⌊c*p⌋₊) ×ˢ (Ioc 0 ⌊c*p⌋₊)).filter fun z => z.1*z.2 ∈ band b c p

theorem band_mem {b c : ℝ} {p t : ℕ} :
    t ∈ band b c p ↔ ⌊b*p⌋₊ < t ∧ t ≤ ⌊c*p⌋₊ := by
  rw [band,Finset.mem_sdiff,mem_Icc,mem_Icc]
  omega

theorem region_mem {b c : ℝ} {p m n : ℕ} :
    (m,n) ∈ region b c p ↔ ⌊b*p⌋₊ < m*n ∧ m*n ≤ ⌊c*p⌋₊ := by
  rw [region,mem_filter,mem_product,mem_Ioc,mem_Ioc,band_mem]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  have h₀ : 0 < m*n := lt_of_le_of_lt (Nat.zero_le _) h.1
  have hm := Nat.pos_of_mul_pos_right h₀
  have hn := Nat.pos_of_mul_pos_left h₀
  exact ⟨⟨hm,(Nat.le_mul_of_pos_right _ hn).trans h.2⟩,
    hn,(Nat.le_mul_of_pos_left _ hm).trans h.2⟩

theorem fibers {b c : ℝ} {p t : ℕ} (ht : t ∈ band b c p) :
    ((region b c p).filter fun z => z.1*z.2 = t) = t.divisorsAntidiagonal := by
  apply Finset.ext
  rintro ⟨m,n⟩
  rw [mem_filter,region_mem,Nat.mem_divisorsAntidiagonal]
  simp only
  rw [band_mem] at ht
  omega

def bilinear (b c : ℝ) (h : ℤ) (p : ℕ) (f g : ArithmeticFunction ℝ) : ℂ :=
  ∑ z ∈ region b c p,
    ((f z.1*g z.2 / p : ℝ) : ℂ) * E (h * phase p (z.1*z.2))

theorem wave_mul (b c : ℝ) (h : ℤ) (p : ℕ) (f g : ArithmeticFunction ℝ) :
    wave b c h p (f*g) = bilinear b c h p f g := by
  have hmap : ∀ z ∈ region b c p, z.1*z.2 ∈ band b c p := fun _ hz =>
    (mem_filter.mp hz).2
  unfold wave bilinear
  rw [← sum_fiberwise_of_maps_to (s:=region b c p) (t:=band b c p) (g:=fun z => z.1*z.2) hmap]
  refine sum_congr rfl fun t ht => ?_
  rw [fibers ht,ArithmeticFunction.mul_apply,Finset.sum_div,Complex.ofReal_sum,Finset.sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [(Nat.mem_divisorsAntidiagonal.mp hz).1]

def Vanishes (U : ℕ → ℕ) (f g : ℕ → ArithmeticFunction ℝ) : Prop :=
  ∀ b c : ℝ, 0 < b → b < c → ∀ h : ℤ, h ≠ 0 →
    Tendsto (fun p : ℕ => bilinear b c h p (f (U p)) (g (U p))) atTop (𝓝 0)

structure Estimates (U : ℕ → ℕ) : Prop where
  cutoff : ∀ b : ℝ, 0 < b → ∀ᶠ p : ℕ in atTop, U p ≤ ⌊b*p⌋₊
  typeI_log : Vanishes U smallMu (fun _ => log)
  typeI_pair : Vanishes U smallPair (fun _ => ζ)
  typeII : Vanishes U longMu (fun u => high u Λ)

theorem toMangoldt {U : ℕ → ℕ} (hU : Estimates U) : VonMangoldtCancellation := by
  intro b c hb hc h hh
  have ht := ((hU.typeI_log b c hb hc h hh).sub
    (hU.typeI_pair b c hb hc h hh)).add (hU.typeII b c hb hc h hh)
  rw [sub_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [hU.cutoff b hb] with p hp
  rw [wave_split c h hp,wave_mul,wave_mul,wave_mul]

theorem toCancellation {U : ℕ → ℕ} (hU : Estimates U) : Cancellation :=
  cancellation (toMangoldt hU)

open OMA.S_oeis_a211384 in
theorem strict {U : ℕ → ℕ} (hU : Estimates U) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a p ^ 2 < a (p^2) :=
  eventual_strict (toCancellation hU)

end A211384Vaughan
