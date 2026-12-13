import A211384BoxFejer
import A211384BoxSequence

/-!
# Prime witnesses at a growing scale

The hypothesis Uniform supplies the frequencies for the shrinking
fractional arcs. The corresponding normalized remainders lie inside
the same fixed rectangles as in the fixed-scale proof.
-/

namespace A211384Box
open Filter Topology

theorem variable_box (hcanc : Uniform) {b c l u : ℝ}
    (hb : 0 < b) (hc : b < c) (hl : 0 < l) (hu : l < u) (hu' : u < 1) :
    ∀ᶠ p : ℕ in atTop, ∃ t : ℕ, t.Prime ∧ b * (k p*p : ℕ) < t ∧ (t:ℝ) ≤ c * (k p*p : ℕ) ∧
      (b*l)*p < (k p*(p^2 % t) : ℕ) ∧ ((k p*(p^2 % t) : ℕ) : ℝ) < (c*u)*p := by
  filter_upwards [k_pos,hit_variable hcanc hb hc hl hu hu'] with p hk hp
  obtain ⟨t,ht,hr,hs⟩ := hp
  have hk' : (0:ℝ) < k p := by positivity
  obtain ⟨htp,hb',hc'⟩ := prime_mem (mul_pos hb hk') ht
  have ht0 : (0:ℝ) < t := by exact_mod_cast htp.pos
  have hl' : 0 < l/(k p:ℝ)^2 := by positivity
  have hu' : 0 < u/(k p:ℝ)^2 := div_pos (hl.trans hu) (by positivity)
  refine ⟨t,htp,?_,?_,?_,?_⟩
  · rwa [Nat.cast_mul, ← mul_assoc]
  · rwa [Nat.cast_mul, ← mul_assoc]
  · have h := (mul_lt_mul_of_pos_left hb' hl').trans ((lt_div_iff₀ ht0).mp hr)
    rw [Nat.cast_mul]
    apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left h hk')
    field_simp
  · have h := ((div_lt_iff₀ ht0).mp hs).trans_le (mul_le_mul_of_nonneg_left hc' hu'.le)
    rw [Nat.cast_mul]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left h hk')
    field_simp

theorem variable_row (hcanc : Uniform) (B C L U : ℕ) (l u : ℝ)
    (hb : 0 < B) (hc : B < C) (hl : 0 < l) (hu : l < u) (hu' : u < 1)
    (hL : (L:ℝ) ≤ 10 * B * l) (hU : 10 * C * u ≤ (U:ℝ)) :
    ∀ᶠ p : ℕ in atTop, ∃ t : ℕ, t.Prime ∧ B*(k p*p) < 10*t ∧ 10*t ≤ C*(k p*p) ∧
      L*p ≤ 100*(k p*(p^2 % t)) ∧ 100*(k p*(p^2 % t)) ≤ U*p := by
  have h := variable_box hcanc (show 0 < (B:ℝ)/10 by positivity)
    (show (B:ℝ)/10 < (C:ℝ)/10 by gcongr) hl hu hu'
  filter_upwards [h] with p hp
  obtain ⟨t,ht,h₁,h₂,h₃,h₄⟩ := hp
  have h₅ := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) p)
  have h₆ := mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg (α:=ℝ) p)
  refine ⟨t,ht,?_,?_,?_,?_⟩
  · exact_mod_cast (show (B:ℝ)*(k p*p : ℕ) < 10*t by linarith)
  · exact_mod_cast (show 10*(t:ℝ) ≤ (C:ℝ)*(k p*p : ℕ) by linarith)
  · exact_mod_cast (show (L:ℝ)*p ≤ 100*((k p*(p^2%t) : ℕ):ℝ) by linarith)
  · exact_mod_cast (show 100*((k p*(p^2%t) : ℕ):ℝ) ≤ (U:ℝ)*p by linarith)

theorem variable_four (hcanc : Uniform) :
    ∀ᶠ p : ℕ in atTop, ∃ t u v w : ℕ, Boxes p (k p) t u v w := by
  have ht := variable_row hcanc 10 11 4 9 (5/100) (8/100) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hu := variable_row hcanc 22 23 70 75 (32/100) (325/1000) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv := variable_row hcanc 22 23 33 40 (15/100) (17/100) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hw := variable_row hcanc 22 23 1 3 (5/1000) (1/100) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [ht,hu,hv,hw] with p ht hu hv hw
  obtain ⟨t,pt,ht₁,ht₂,ht₃,ht₄⟩ := ht
  obtain ⟨u,pu,hu₁,hu₂,hu₃,hu₄⟩ := hu
  obtain ⟨v,pv,hv₁,hv₂,hv₃,hv₄⟩ := hv
  obtain ⟨w,pw,hw₁,hw₂,hw₃,hw₄⟩ := hw
  exact ⟨t,u,v,w,pt,pu,pv,pw,by omega,ht₂,ht₃,ht₄,hu₁.le,hu₂,hu₃,hu₄,
    hv₁.le,hv₂,hv₃,hv₄,hw₁.le,hw₂,by simpa using hw₃,hw₄⟩

theorem k_large : ∀ᶠ p : ℕ in atTop, 2 ≤ k p ∧ 100*k p ≤ p := by
  filter_upwards [k_atTop.eventually (eventually_ge_atTop 100)] with p hp
  have h₁ : 100*k p ≤ k p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hp
  have hkp : 0 < k p := by omega
  have hs := k_le p
  exact ⟨by omega,h₁.trans ((Nat.pow_le_pow_right hkp (by decide : 2 ≤ 20)).trans
    (hs.trans ((Nat.le_self_pow (by decide : 20 ≠ 0) _).trans (A211384Vaughan.scale_le p))))⟩

open OMA.S_oeis_a211384 in
theorem variable_scale (hcanc : Uniform) :
    ∀ᶠ p : ℕ in atTop, (a (k p*p))^2 < a (p^2) ∨
      a (k p*p) < a (p^2)-a (p*(p-1)) := by
  filter_upwards [variable_four hcanc,k_large] with p hp hk
  obtain ⟨t,u,v,w,h⟩ := hp
  exact boxes hk.1 hk.2 h (le_refl _)

end A211384Box
