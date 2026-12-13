import A211384WidePrimeRadical

/-!
# Nearly half the final terms require sources beyond a power cutoff

For each ε>0 there is a fixed integer J such that, assuming the
radical condition or a sufficiently high power endpoint, at least
(1/2−ε)p of the final p terms have simple-prime mass greater
than A^(1/4) missing all terms at divisor indices ≤p⌊p^(1/J)⌋.
More precisely, the allowable cutoff is pR for any integer R
with R^J≤p. A choice depending only on ε works simultaneously
for all sufficiently large p satisfying the condition and all such R.
-/

namespace A211384Wide
open A211384ABC A211384Box Filter Finset A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 1000

theorem power_cut {m : ℕ} :
    ∀ᶠ p : ℕ in atTop, ∀ R : ℕ, R^(800*(m+1))≤p → R^(m+1)≤k p := by
  filter_upwards [k_atTop.eventually (eventually_ge_atTop 4),
    A211384Vaughan.scale_pos] with p hk hs R hR
  have h₀ : p≤(4*k p)^400 := by exact_mod_cast k_upper (by omega) hs
  have h₁ : 4*k p≤k p^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hk
  have h₂ := hR.trans (h₀.trans (Nat.pow_le_pow_left h₁ 400))
  rw [mul_comm 800,pow_mul,←pow_mul (k p)] at h₂
  exact (Nat.pow_le_pow_iff_left (by decide : 800≠0)).mp h₂

theorem concentrated_distance (ε : ℝ) (hε : 0<ε) :
    ∃ J : ℕ, 0<J ∧ ∀ᶠ p : ℕ in atTop,
      concentrated p → ∀ R : ℕ, 1<R → R^J≤p →
        ∃ S⊆targets p, (1/2-ε)*(p:ℝ)≤#S ∧
          ∀ n∈S, a (p^2)<lateCharge n (p*R)^4 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (8/ε)
  have hm' : 0<(m:ℝ) := lt_trans (by positivity) hm
  rw [div_lt_iff₀ hε] at hm
  refine ⟨800*(m+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3,power_cut (m:=m),concentrated_retained,
    big_prime_many (ε/2) (by positivity),variable_scale A211384Vaughan.uniform]
    with p hp hcut hr hm'₀ hs hc R hR hR'
  have h₀ : R≤p := (Nat.le_self_pow (by positivity : 800*(m+1)≠0) _).trans hR'
  have h₁ : 0<p*(p-1) := Nat.mul_pos (by omega) (by omega)
  let T := thick (p*(p-1)) p R m
  have h₂ := thick_card (m:=m) h₁ hR h₀
  have h₃ : (#T:ℝ)*m ≤ 4*p := by exact_mod_cast h₂
  have h₄ : (#T:ℝ) ≤ ε/2*p := by
    apply le_of_mul_le_mul_right _ hm'
    linarith only [h₃,mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg p)]
  refine ⟨targets p \ T,sdiff_subset,?_,?_⟩
  · rw [←targets_card (by omega)] at hm'₀
    have h₅ : #(targets p) ≤ #(targets p \ T)+#T := by
      apply le_trans _ (card_union_le ..)
      apply card_le_card
      intro n hn
      by_cases h : n∈T
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hn,h⟩)
    have h₆ : (#(targets p):ℝ)≤#(targets p \ T)+(#T:ℝ) := by exact_mod_cast h₅
    linarith only [hm'₀,h₄,h₆]
  intro n hn
  obtain ⟨hn,hn'⟩ := mem_sdiff.mp hn
  obtain ⟨hl,hu,q,t,hq,hq',ht,ht',rfl⟩ := target_prime (by omega) hn
  have h₅ : smoothPart (q*t) R≤R^m := by
    by_contra! h
    apply hn'
    have h₆ : p*(p-1)+p=p^2 := by
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),sq]
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,by omega⟩,h⟩
  obtain ⟨hw,hr⟩ := hr hc
  have h₇ := hr q t hq hq' ht hl hu
  by_cases h : a (k p*p)^2≤a (p^2)
  · exact far_large (by omega) hq hq' ht ht' (hcut R hR') h₅ h h₇
  have h₆ := hs.resolve_left (not_lt.mpr (le_of_not_ge h))
  have h₈ : a (k p*p)<window p := h₆
  exact False.elim (h ((Nat.pow_le_pow_left h₈.le 2).trans hw))

theorem distance (ε : ℝ) (hε : 0<ε) :
    ∃ J : ℕ, 0<J ∧ ∀ᶠ p : ℕ in atTop,
      ∀ e R : ℕ, 21≤e → a (p^2)=a p^e → window p≤a p → 1<R → R^J≤p →
        ∃ S⊆targets p, (1/2-ε)*(p:ℝ)≤#S ∧
          ∀ n∈S, a (p^2)<lateCharge n (p*R)^4 := by
  obtain ⟨J,hJ,h⟩ := concentrated_distance ε hε
  refine ⟨J,hJ,?_⟩
  filter_upwards [eventually_ge_atTop 1,h] with p hp h e R he ha hw hR hR'
  exact h (concentration_power hp he ha hw) R hR hR'

#print axioms concentrated_distance
#print axioms distance
end A211384Wide
