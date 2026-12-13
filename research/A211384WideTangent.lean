import A211384WideTwist

/-!
# Refinement of the equal-slope case

For a genuine drop in the integer quotients, the first gap times
the first drop is at most the width. The two-term square identity
then gives either a nonzero approximation or two exact squares.
-/

namespace A211384Wide
set_option maxHeartbeats 2200000

private theorem cap {x y z t d f A W D F P Q : ℤ}
    (hx : 0<x) (hy : x<y) (hz : y<z) (ht : z<t)
    (hd : d=y-x) (hf : 0<f) (hF : 0≤F)
    (h₀ : A*d=x*y*D+P) (h₁ : A*f=z*t*F+Q)
    (hp : P≤y*W) (hq : 0≤Q) (h : D*f=F*d) :
    D*d≤W := by
  have h₂ : f*D*(z*t-x*y) + d*Q=f*P := by
    linear_combination f*h₀ - d*h₁ + z*t*h
  have h₃ : y*d ≤ z*t-x*y := by
    rw [hd]
    nlinarith [mul_le_mul hz.le (show y≤t by omega) (show 0≤y by omega) (show 0≤z by omega)]
  have h₄ : 0<d := by omega
  have h₅ : 0≤f*D := by rw [mul_comm,h];exact mul_nonneg hF h₄.le
  apply le_of_mul_le_mul_left _ (show 0<f*y from mul_pos hf (by omega))
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ h₅,mul_le_mul_of_nonneg_left hp hf.le,
    mul_nonneg h₄.le hq]

private theorem choice_int {x y z t u v s r A W Z : ℤ}
    (hx : 0<x) (hy : x<y) (hz : y<z) (ht : z<t)
    (hr : 0<r) (hW : 0<W)
    (h₀ : A≤x*u+W) (h₁ : x*u≤y*v) (h₂ : y*v≤z*s)
    (h₃ : z*s≤t*r) (h₄ : t*r≤A)
    (hd : y-x≤Z) (hf : t-z≤Z) :
    x≤4*Z*W ∨ A≤(y+1)*W ∨ (0<u-v ∧ (u-v)*(y-x)≤W) ∨
      x^3 ≤ 4*A*Z^2*(t-x) := by
  by_cases hw : x≤4*Z*W
  · exact Or.inl hw
  right
  have hW' : 4*Z*W<x := lt_of_not_ge hw
  have hF : 0≤s-r := by
    by_contra! h
    have h₅ := mul_le_mul_of_nonneg_left (show s+1≤r by omega) (show 0≤z by omega)
    have h₆ := mul_lt_mul_of_pos_right ht hr
    have h₇ := mul_le_mul_of_nonneg_right (show 1≤4*Z by omega) hW.le
    linarith only [h₀,h₁,h₂,h₄,h₅,h₆,h₇,hW',hy,hz]
  have h₅ : 0<A := (mul_pos (show 0<t by omega) hr).trans_le h₄
  have h₆ := errors hx hy h₀ h₁ (h₂.trans (h₃.trans h₄))
  have h₇ := errors (by omega : 0<z) ht (show A≤z*s+W by omega) h₃ h₄
  by_cases h : (u-v)*(t-z)=(s-r)*(y-x)
  · have h₈ := cap (A:=A) (W:=W) (D:=u-v) hx hy hz ht rfl (sub_pos.mpr ht) hF
      (by ring) (by ring) h₆.2 h₇.1 h
    by_cases hv : 0<u-v
    · exact .inr (.inl ⟨hv,h₈⟩)
    have hv' : v≤W := by
      have h₉ := mul_le_mul_of_nonneg_left (show u≤v by omega) hx.le
      by_contra! h'
      have h₁₀ := mul_le_mul_of_nonneg_right (show x+1≤y by omega)
        (show 0≤v by omega)
      linarith only [h₀,h₂,h₃,h₄,h₉,h₁₀,h']
    have h₉ := mul_le_mul_of_nonneg_left (show u≤W by omega) hx.le
    exact .inl (by linarith only [h₀,h₉,mul_le_mul_of_nonneg_right hy.le hW.le])
  exact .inr (.inr (distinct_drops hx hy hz ht (sub_pos.mpr hy) (sub_pos.mpr ht) hW h₅ hF
    (by ring) (by ring) h₆.1 h₆.2 h₇.1 h₇.2 hd hf hW' h))

theorem tangent {x y z t u v s r A W Z : ℕ}
    (hx : 0<x) (hy : x<y) (hz : y<z) (ht : z<t)
    (hr : 0<r) (hW : 0<W)
    (h₀ : A≤x*u+W) (h₁ : x*u<y*v) (h₂ : y*v≤z*s)
    (h₃ : z*s≤t*r) (h₄ : t*r≤A)
    (hd : y≤x+Z) (hf : t≤z+Z) :
    x≤4*Z*W ∨ A≤(y+1)*W ∨ NearSquare A W ∨
      (IsSquare (A*(A-x*u)) ∧ IsSquare (A*(A-y*v))) ∨
      x^3 ≤ 4*A*Z^2*(t-x) := by
  have h := choice_int (x:=↑x) (y:=↑y) (z:=↑z) (t:=↑t) (u:=↑u) (v:=↑v)
    (s:=↑s) (r:=↑r) (A:=↑A) (W:=↑W) (Z:=↑Z)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast h₀) (by exact_mod_cast h₁.le) (by exact_mod_cast h₂)
    (by exact_mod_cast h₃) (by exact_mod_cast h₄) (by omega) (by omega)
  rw [←Int.ofNat_sub (show x≤t by omega),←Int.ofNat_sub hy.le] at h
  rcases h with h|h|⟨h₅,h₆⟩|h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (Or.inl (by exact_mod_cast h))
  · right;right
    rw [←Int.ofNat_sub (show v≤u by omega)] at h₆
    have hv : 0<v := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) h₁)
    have h₇ : (y-x)*(u-v)≤W := by rw [mul_comm];exact_mod_cast h₆
    exact (twist (A:=A) (u:=u) (d:=y-x) (D:=u-v) (P:=A-x*u) (Q:=A-y*v) hx (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by rw [Nat.add_sub_of_le hy.le,Nat.sub_sub_self (by omega : v≤u)];omega)
      h₇).imp_right Or.inl
  exact Or.inr (Or.inr (Or.inr (Or.inr (by exact_mod_cast h))))

#print axioms tangent
end A211384Wide
