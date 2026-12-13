import A211384WideTwist

/-!
# Refinement of the equal-slope case

For a genuine drop in the integer quotients, the full span times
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
    D*(t-x)≤W := by
  have h₂ : f*D*(z*t-x*y) + d*Q=f*P := by
    linear_combination f*h₀ - d*h₁ + z*t*h
  have h₃ : y*(t-x) ≤ z*t-x*y := by
    linarith only [mul_le_mul_of_nonneg_right hz.le (show 0≤t by omega)]
  have h₄ : 0<d := by omega
  have h₅ : 0≤f*D := by rw [mul_comm,h];exact mul_nonneg hF h₄.le
  apply le_of_mul_le_mul_left _ (show 0<f*y from mul_pos hf (by omega))
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ h₅,mul_le_mul_of_nonneg_left hp hf.le,
    mul_nonneg h₄.le hq]

private theorem choice_int {x y z t u v s r A W Z I : ℤ}
    (hx : 0<x) (hy : x<y) (hz : y<z) (ht : z<t)
    (hr : 0<r) (hW : 0<W)
    (h₀ : A≤x*u+W) (h₁ : x*u≤y*v) (h₂ : y*v≤z*s)
    (h₃ : z*s≤t*r) (h₄ : t*r≤A)
    (hd : y-x≤Z) (hf : t-z≤I) (hI : I≤Z) :
    x≤4*Z*W ∨ A≤(y+1)*W ∨ (0<u-v ∧ (u-v)*(t-x)≤W ∧ x^2 ≤ A*W ∧ A ≤ (x+1)^2*W) ∨
      x^3 ≤ 4*A*Z*I*(t-x) := by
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
    · have hd₁ : u-v≤W := by
        have h₉ := mul_le_mul_of_nonneg_left (show 1≤t-x by omega) hv.le
        linarith only [h₉,h₈]
      have hd₂ : y-x≤W := by
        have h₉ := mul_le_mul_of_nonneg_right (show 1≤u-v by omega) (show 0≤t-x by omega)
        linarith only [h₉,h₈,hz,ht]
      have h₉ : x^2 ≤ A*W := by
        have hm := mul_le_mul (show x≤y by omega) (show 1≤u-v by omega) zero_le_one
          (show 0≤y by omega)
        linarith only [h₆.1,mul_le_mul_of_nonneg_left hm hx.le,
          mul_le_mul_of_nonneg_left hd₂ h₅.le]
      have h₁₀ : A ≤ (x+1)^2*W := by
        apply le_of_mul_le_mul_right _ (show 0<y-x by omega)
        have hm : y≤(x+1)*(y-x) := by
          nlinarith only [mul_le_mul_of_nonneg_left (show 1≤y-x by omega) hx.le]
        have hm' := mul_le_mul_of_nonneg_right hm (show 0≤(x+1)*W by positivity)
        linarith only [hm',h₆.2,mul_le_mul_of_nonneg_left hd₁
          (mul_nonneg hx.le (show 0≤y by omega))]
      exact .inr (.inl ⟨hv,h₈,h₉,h₁₀⟩)
    have hv' : v≤W := by
      have h₉ := mul_le_mul_of_nonneg_left (show u≤v by omega) hx.le
      by_contra! h'
      have h₁₀ := mul_le_mul_of_nonneg_right (show x+1≤y by omega)
        (show 0≤v by omega)
      linarith only [h₀,h₂,h₃,h₄,h₉,h₁₀,h']
    have h₉ := mul_le_mul_of_nonneg_left (show u≤W by omega) hx.le
    exact .inl (by linarith only [h₀,h₉,mul_le_mul_of_nonneg_right hy.le hW.le])
  exact .inr (.inr (distinct_pair hx hy hz ht (sub_pos.mpr hy) (sub_pos.mpr ht) hW h₅ hF
    (by ring) (by ring) h₆.1 h₆.2 h₇.1 h₇.2 hd hf hI hW' h))

theorem alternatives_pair {x y z t u v s r A W Z I : ℕ}
    (hx : 0<x) (hy : x<y) (hz : y<z) (ht : z<t)
    (hr : 0<r) (hW : 0<W)
    (h₀ : A≤x*u+W) (h₁ : x*u<y*v) (h₂ : y*v≤z*s)
    (h₃ : z*s≤t*r) (h₄ : t*r≤A)
    (hd : y≤x+Z) (hf : t≤z+I) (hI : I≤Z) :
    x≤4*Z*W ∨ A≤(y+1)*W ∨ (v<u ∧ (u-v)*(t-x)≤W ∧ x^2 ≤ A*W ∧ A ≤ (x+1)^2*W) ∨
      x^3 ≤ 4*A*Z*I*(t-x) := by
  have h := choice_int (x:=↑x) (y:=↑y) (z:=↑z) (t:=↑t) (u:=↑u) (v:=↑v)
    (s:=↑s) (r:=↑r) (A:=↑A) (W:=↑W) (Z:=↑Z) (I:=↑I)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast h₀) (by exact_mod_cast h₁.le) (by exact_mod_cast h₂)
    (by exact_mod_cast h₃) (by exact_mod_cast h₄) (by omega) (by omega) (by omega)
  rw [←Int.ofNat_sub (show x≤t by omega)] at h
  rcases h with h|h|⟨h₅,h₆⟩|h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (Or.inl (by exact_mod_cast h))
  · rw [←Int.ofNat_sub (show v≤u by omega)] at h₆
    exact Or.inr (Or.inr (Or.inl ⟨by omega,by exact_mod_cast h₆⟩))
  exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h)))

theorem alternatives {x y z t u v s r A W Z : ℕ}
    (hx : 0<x) (hy : x<y) (hz : y<z) (ht : z<t)
    (hr : 0<r) (hW : 0<W)
    (h₀ : A≤x*u+W) (h₁ : x*u<y*v) (h₂ : y*v≤z*s)
    (h₃ : z*s≤t*r) (h₄ : t*r≤A)
    (hd : y≤x+Z) (hf : t≤z+Z) :
    x≤4*Z*W ∨ A≤(y+1)*W ∨ (v<u ∧ (u-v)*(t-x)≤W ∧ x^2 ≤ A*W ∧ A ≤ (x+1)^2*W) ∨
      x^3 ≤ 4*A*Z^2*(t-x) := by
  rw [sq Z,←mul_assoc (4*A)]
  exact alternatives_pair hx hy hz ht hr hW h₀ h₁ h₂ h₃ h₄ hd hf le_rfl

theorem tangent {x y z t u v s r A W Z : ℕ}
    (hx : 0<x) (hy : x<y) (hz : y<z) (ht : z<t)
    (hr : 0<r) (hW : 0<W)
    (h₀ : A≤x*u+W) (h₁ : x*u<y*v) (h₂ : y*v≤z*s)
    (h₃ : z*s≤t*r) (h₄ : t*r≤A)
    (hd : y≤x+Z) (hf : t≤z+Z) :
    x≤4*Z*W ∨ A≤(y+1)*W ∨ NearSquare A W ∨
      (IsSquare (A*(A-x*u)) ∧ IsSquare (A*(A-y*v))) ∨
      x^3 ≤ 4*A*Z^2*(t-x) := by
  rcases alternatives hx hy hz ht hr hW h₀ h₁ h₂ h₃ h₄ hd hf with h|h|⟨h₅,h₆,_⟩|h
  · exact .inl h
  · exact .inr (.inl h)
  · right;right
    have hv : 0<v := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) h₁)
    have h₇ : (y-x)*(u-v)≤W := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (by omega : y-x≤t-x)).trans h₆
    exact (twist (A:=A) (u:=u) (d:=y-x) (D:=u-v) (P:=A-x*u) (Q:=A-y*v) hx (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by rw [Nat.add_sub_of_le hy.le,Nat.sub_sub_self (by omega : v≤u)];omega)
      h₇).imp_right Or.inl
  exact Or.inr (Or.inr (Or.inr (Or.inr h)))

#print axioms tangent
end A211384Wide
