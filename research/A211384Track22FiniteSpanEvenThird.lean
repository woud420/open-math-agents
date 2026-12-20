import A211384Track22FiniteSpanEvenCover

/-!
# A pairing available at every least prime above seven
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_even_third (h : Prior n) {i : Nat}
    (hn : 2*x≤n) (hi : x=p*i) (hk : x=s*k)
    (hp : 11≤p) (hs' : 17≤s) (hv : 1<k) (hv' : 0< i) :
    a (4*i)*a (4*k)≤a (2*x-1)*a k := by
  obtain ⟨m,hm,ho,hl,hu⟩ := offset_odd_ceil (by omega : 0<4*i) (by omega : 0<k)
  have h₁ := Nat.mul_le_mul_right i hp
  have h₂ := Nat.mul_le_mul_right k hs'
  have h₃ : 4*(m*k)≤2*x-1 := by omega
  have h₄ := h.product hm (by decide : 0<4) hv (.inl ho)
    (by rw [Nat.mul_left_comm];omega)
  exact Nat.le_trans (Nat.mul_le_mul (term_mono hl) (Nat.le_refl _))
    (Nat.le_trans h₄ (Nat.mul_le_mul_right _ (term_mono (by rw [Nat.mul_left_comm];exact h₃))))

theorem Prior.span_even_partial (h : Prior n) {j e : Nat}
    (hn : 2*x≤n) (hj : x=r*j) (hm : x=t*m)
    (hr : 13≤r) (ht : r<t) (hj' : 100≤j) (hm' : 0<m)
    (hc : e=12 ∧ 4*r≤3*t ∨ e=18 ∧ 9*r≤8*t ∨ e=20) :
    a (4*j)*a (4*m)≤a (e*j)*a j := by
  have hv := Nat.mul_le_mul_right j hr
  have ho : m≤j := Nat.le_of_mul_le_mul_left (Nat.le_trans
    (Nat.mul_le_mul_right m (Nat.le_of_lt ht)) (by omega)) (by omega : 0<r)
  rcases hc with ⟨rfl,h₁⟩|⟨rfl,h₁⟩|rfl
  · have h₂ := Nat.mul_le_mul_right m h₁
    rw [Nat.mul_assoc,Nat.mul_assoc,←hm,hj,Nat.mul_left_comm 4 r,Nat.mul_left_comm 3 r] at h₂
    have h₃ := Nat.le_of_mul_le_mul_left h₂ (by omega : 0<r)
    have h₄ := h.product (by decide : 0<4) (by decide : 0<3) (by omega : 1<j) (.inr (by decide)) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₃))
      (by rwa [←Nat.mul_assoc 4] at h₄)
  · have h₂ := Nat.mul_le_mul_right m h₁
    rw [Nat.mul_assoc,Nat.mul_assoc,←hm,hj,Nat.mul_left_comm 9 r,Nat.mul_left_comm 8 r] at h₂
    have h₃ := Nat.le_of_mul_le_mul_left h₂ (by omega : 0<r)
    have h₆ := h.span_cover (by decide : 0<5) (by decide : 0<4)
      (.inl (by decide)) (by omega : 5<4*j) (by omega : 0<4*m)
      (by omega : 4*j≤5*j) (by omega) (by omega : 4*(4*j)+5*4≤18*j+1)
      (by omega) (by omega)
    simpa only [Nat.add_sub_cancel] using h₆
  have h₁ := h.product (by decide : 0<5) (by decide : 0<4) (by omega : 1<j) (.inl (by decide)) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 4*j≤5*j))
    (term_mono (by omega : 4*m≤4*j))) (by rwa [←Nat.mul_assoc 5] at h₁)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_even_third
#print axioms A211384Rounding.Prior.span_even_partial
