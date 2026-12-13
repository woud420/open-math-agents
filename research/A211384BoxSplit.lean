import A211384BoxTriangle

/-!
# Reassembling the bilinear region from the two triangles
-/

noncomputable section
namespace A211384Vaughan
open Finset ArithmeticFunction A211384Box

private theorem regroup (b c : ℝ) (h : ℤ) (p K δ : ℕ) (f g : ℕ → ℝ) :
    triangle b c h p K δ f g =
      ∑ m ∈ Ioc 0 ⌊c*p⌋₊, ∑ d ∈ Ioc 0 ⌊c*p⌋₊,
        (f m:ℂ)*F b c h p K δ g d m / (p:ℂ) := by
  unfold triangle X S
  rw [sum_comm, Finset.sum_div]
  have hmap (d : ℕ) (hd : d ∈ Ioc 0 ⌊c*p⌋₊) : d/K ∈ range (⌊c*p⌋₊+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self ..).trans (mem_Ioc.mp hd).2))
  apply sum_congr rfl
  intro m _
  rw [← mul_sum, sum_fiberwise_of_maps_to (g:=fun d => d/K) hmap, mul_sum, Finset.sum_div]

private theorem point {b c : ℝ} {h : ℤ} {p K m d : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ n ≤ K^2, f n = 0) (hg : ∀ n ≤ K^2, g n = 0)
    (hm : 0 < m) (hd : 0 < d) :
    (if m*d ∈ band b c p then
      ((f m*g d/p:ℝ):ℂ) * E (h*phase p (m*d)) else 0) =
    (f m:ℂ)*F b c h p K 0 g d m / (p:ℂ) +
      (g d:ℂ)*F b c h p K 1 f m d / (p:ℂ) := by
  unfold F
  simp only [mem_J hd, mem_J hm, mul_comm d m]
  by_cases ht : m*d ∈ band b c p
  · rcases le_or_gt d m with hdm|hdm
    · have hn : ¬ m+1 ≤ d := by omega
      by_cases hk : K^2 < d
      · simp only [ht, hk, add_zero, hdm, hn, and_true, and_false, ite_true, ite_false]
        push_cast
        ring
      · simp [hk,hg d (by omega),hn]
    · have hn : m+1 ≤ d := by omega
      by_cases hk : K^2 < m
      · simp only [ht, hk, add_zero, hdm.not_ge, hn, and_true, and_false, ite_true, ite_false]
        push_cast
        ring
      · simp [hk,hf m (by omega),hdm.not_ge]
  · simp [ht]

theorem triangle_split (b c : ℝ) (h : ℤ) (p K : ℕ) (f g : ArithmeticFunction ℝ)
    (hf : ∀ n ≤ K^2, f n = 0) (hg : ∀ n ≤ K^2, g n = 0) :
    bilinear b c h p f g =
      triangle b c h p K 0 f g + triangle b c h p K 1 g f := by
  rw [regroup, regroup, sum_comm (f := fun d m =>
    (g d:ℂ) * F b c h p K 1 f m d / (p:ℂ)), ← sum_add_distrib]
  unfold bilinear region
  rw [sum_filter, sum_product]
  apply sum_congr rfl
  intro m hm
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  exact point hf hg (mem_Ioc.mp hm).1 (mem_Ioc.mp hd).1

theorem long_split (b c : ℝ) (h : ℤ) (p K : ℕ) :
    bilinear b c h p (longMu (K^2)) (high (K^2) Λ) =
      triangle b c h p K 0 (longMu (K^2)) (high (K^2) Λ) +
      triangle b c h p K 1 (high (K^2) Λ) (longMu (K^2)) :=
  triangle_split b c h p K _ _ (fun _ hn => longMu_zero hn) (fun _ hn => high_zero _ hn)

end A211384Vaughan
