import A211384Box

/-!
# Four prescribed prime boxes for each fixed scale

The structure Boxes agrees field by field with A211384ExactScale.Boxes.
-/
namespace A211384Box
open Filter Topology

theorem scaled (hcanc : Cancellation) {k : ℕ} (hk : 0 < k) {b c l u : ℝ}
    (hb : 0 < b) (hc : b < c) (hl : 0 < l) (hu : l < u) (hu' : u < 1) :
    ∀ᶠ p : ℕ in atTop, ∃ t : ℕ, t.Prime ∧ b * (k*p : ℕ) < t ∧ (t:ℝ) ≤ c * (k*p : ℕ) ∧
      (b*l)*p < (k*(p^2 % t) : ℕ) ∧ ((k*(p^2 % t) : ℕ) : ℝ) < (c*u)*p := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h := box hcanc (mul_pos hb hk') (mul_lt_mul_of_pos_right hc hk')
    (div_pos hl (sq_pos_of_pos hk')) (div_lt_div_of_pos_right hu (sq_pos_of_pos hk'))
    (by rw [div_lt_one (sq_pos_of_pos hk')]; nlinarith)
  filter_upwards [h] with p hp
  obtain ⟨t,ht,h₁,h₂,h₃,h₄⟩ := hp
  refine ⟨t,ht,?_,?_,?_,?_⟩
  · rwa [Nat.cast_mul, ← mul_assoc]
  · rwa [Nat.cast_mul, ← mul_assoc]
  · rw [Nat.cast_mul]
    apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left h₃ hk')
    field_simp
  · rw [Nat.cast_mul]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left h₄ hk')
    field_simp

theorem row (hcanc : Cancellation) {k : ℕ} (hk : 0 < k) (B C L U : ℕ) (l u : ℝ)
    (hb : 0 < B) (hc : B < C) (hl : 0 < l) (hu : l < u) (hu' : u < 1)
    (hL : (L:ℝ) ≤ 10 * B * l) (hU : 10 * C * u ≤ (U:ℝ)) :
    ∀ᶠ p : ℕ in atTop, ∃ t : ℕ, t.Prime ∧ B*(k*p) < 10*t ∧ 10*t ≤ C*(k*p) ∧
      L*p ≤ 100*(k*(p^2 % t)) ∧ 100*(k*(p^2 % t)) ≤ U*p := by
  have h := scaled hcanc hk (show 0 < (B:ℝ)/10 by positivity)
    (show (B:ℝ)/10 < (C:ℝ)/10 by gcongr) hl hu hu'
  filter_upwards [h] with p hp
  obtain ⟨t,ht,h₁,h₂,h₃,h₄⟩ := hp
  have h₅ := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) p)
  have h₆ := mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg (α:=ℝ) p)
  refine ⟨t,ht,?_,?_,?_,?_⟩
  · exact_mod_cast (show (B:ℝ)*(k*p : ℕ) < 10*t by linarith)
  · exact_mod_cast (show 10*(t:ℝ) ≤ (C:ℝ)*(k*p : ℕ) by linarith)
  · exact_mod_cast (show (L:ℝ)*p ≤ 100*((k*(p^2%t) : ℕ):ℝ) by linarith)
  · exact_mod_cast (show 100*((k*(p^2%t) : ℕ):ℝ) ≤ (U:ℝ)*p by linarith)

structure Boxes (p k t u v w : ℕ) : Prop where
  pt : t.Prime
  pu : u.Prime
  pv : v.Prime
  pw : w.Prime
  tl : k*p < t
  th : 10*t ≤ 11*(k*p)
  trl : 4*p ≤ 100*(k*(p^2%t))
  trh : 100*(k*(p^2%t)) ≤ 9*p
  ul : 22*(k*p) ≤ 10*u
  uh : 10*u ≤ 23*(k*p)
  url : 70*p ≤ 100*(k*(p^2%u))
  urh : 100*(k*(p^2%u)) ≤ 75*p
  vl : 22*(k*p) ≤ 10*v
  vh : 10*v ≤ 23*(k*p)
  vrl : 33*p ≤ 100*(k*(p^2%v))
  vrh : 100*(k*(p^2%v)) ≤ 40*p
  wl : 22*(k*p) ≤ 10*w
  wh : 10*w ≤ 23*(k*p)
  wrl : p ≤ 100*(k*(p^2%w))
  wrh : 100*(k*(p^2%w)) ≤ 3*p

theorem four (hcanc : Cancellation) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ p : ℕ in atTop, ∃ t u v w : ℕ, Boxes p k t u v w := by
  have ht := row hcanc hk 10 11 4 9 (5/100) (8/100) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hu := row hcanc hk 22 23 70 75 (32/100) (325/1000) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv := row hcanc hk 22 23 33 40 (15/100) (17/100) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hw := row hcanc hk 22 23 1 3 (5/1000) (1/100) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [ht,hu,hv,hw] with p ht hu hv hw
  obtain ⟨t,pt,ht₁,ht₂,ht₃,ht₄⟩ := ht
  obtain ⟨u,pu,hu₁,hu₂,hu₃,hu₄⟩ := hu
  obtain ⟨v,pv,hv₁,hv₂,hv₃,hv₄⟩ := hv
  obtain ⟨w,pw,hw₁,hw₂,hw₃,hw₄⟩ := hw
  exact ⟨t,u,v,w,pt,pu,pv,pw,by omega,ht₂,ht₃,ht₄,hu₁.le,hu₂,hu₃,hu₄,
    hv₁.le,hv₂,hv₃,hv₄,hw₁.le,hw₂,by simpa using hw₃,hw₄⟩

end A211384Box
