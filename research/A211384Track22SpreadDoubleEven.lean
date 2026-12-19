import A211384Track22SpreadDouble

/-!
# Ruling out residue one at even indices with two jump bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.double_even_limit (hg : AboveTwo) (b t C D : Nat) (hC : 2≤C) (hD : 2≤D) :
    ∃ w, ∀ n x, NoOneRise n b t C → NoOneRise n (C*b) t D → ManyEven n b x → x<w := by
  obtain ⟨v,hv⟩ := hg.two_power_bound b
  obtain ⟨m,hm,ho,hh⟩ := hg.rise_double b t C D (2^v) hC hD
  obtain ⟨w,hw⟩ := hg.rise_ratio b t C m hm
  refine ⟨w,?_⟩
  intro n x hs hs' h
  apply Nat.lt_of_not_ge
  intro hx
  obtain ⟨d,hd,he,hr⟩ := hw n x hs h hx
  obtain ⟨i,y,h₀,hy⟩ := strip_power h.1.1.pos twoPrime
  have h₁ := Nat.dvd_trans ho hr
  have h₂ := h.1.1.project he (by omega) h₀ hy
  have hi := hv n _ i h.1.1.before (by have := h.1.1.pos;omega) (by have := h.1.1.below;omega)
    h.1.1.low (Nat.dvd_mul_left_of_dvd (show 2^i∣x from ⟨y,h₀⟩) _)
  exact hh n d i hs hs' h₂ hd (Nat.pow_le_pow_of_le (by decide) (by omega)) hr

theorem AboveTwo.double_even_back (hg : AboveTwo) (b t C D : Nat) (hC : 2≤C) (hD : 2≤D) :
    ∃ w, ∀ n x, NoOneRise n b t C → NoOneRise n (C*b) t D → Prior n → w≤x → 2*x<n → 2∣x →
      ¬3∣x → Q 2 x≤b → Q 2 (x-1)≤b := by
  obtain ⟨v,hv⟩ := hg.double_even_limit b t C D hC hD
  refine ⟨2*v+4,?_⟩
  rintro n _ hs hs' h hx hn ⟨x,rfl⟩ ho hc
  apply Nat.le_of_not_lt
  intro he
  have ht := step_small (by omega) hc he
  have := hv n x hs hs' ⟨⟨⟨h,by omega,by omega,hc⟩,ht⟩,by omega⟩
  omega

theorem AboveTwo.double_even_two (hg : AboveTwo) (b t C D : Nat) (hC : 2≤C) (hD : 2≤D) :
    ∃ w, ∀ n x, NoOneRise n b t C → NoOneRise n (C*b) t D → Prior n → w≤x → 2*x<n → 2∣x →
      x%3=1 → Q 2 x≤b → False := by
  obtain ⟨u,hu⟩ := hg.double_even_back b t C D hC hD
  obtain ⟨v,hv⟩ := hg.odd_predecessor b
  obtain ⟨w,hw⟩ := hg.triples.isolated (C*b)
  refine ⟨u+v+w+t+10,?_⟩
  intro n x hs hs' h hx hn ho hr hc
  have h₀ := Nat.le_mul_of_pos_left b (by omega : 0<C)
  have h₁ := hu n _ hs hs' h (by omega) hn ho (by omega) hc
  have h₂ := Nat.le_trans (hv n _ h (by omega) (by omega) (by omega) (by omega) h₁) h₁
  have h₃ := hu n _ hs hs' h (by omega) (by omega) (by omega) (by omega) h₂
  have h₄ : a (x-3)≤C*a (x-3-1) := by
    apply Nat.le_of_not_lt
    intro ha
    exact hs _ (by omega) (by omega) (by omega) (by omega) (by
      rw [show x-3=x-1-1-1 by omega];exact h₃)
      (high_reset (by omega) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hC) ha)) ha
  have h₅ := offset_back_large (by omega : 3≤x-3)
    (by rw [show x-3=x-1-1-1 by omega];exact h₃ : Q 2 (x-3)≤b) h₄
  exact hw n _ _ h (by omega) (by omega) (by omega) hn h₅ (Nat.le_trans hc h₀)


end A211384Rounding
#print axioms A211384Rounding.AboveTwo.double_even_limit
#print axioms A211384Rounding.AboveTwo.double_even_back
#print axioms A211384Rounding.AboveTwo.double_even_two
