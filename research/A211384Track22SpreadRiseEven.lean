import A211384Track22SpreadRisePower

/-!
# Even indices congruent to one modulo three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.rise_even_limit (hg : AboveTwo) (b t C : Nat) (hC : 2≤C) :
    ∃ w, ∀ n x, NoOneRise n (C*b) t C → ManyEven n b x → x<w := by
  obtain ⟨v,hv⟩ := hg.two_power_bound b
  obtain ⟨m,hm,ho,hh⟩ := hg.rise_power_one b t C (2^v) hC
  obtain ⟨w,hw⟩ := hg.rise_ratio b t C m hm
  refine ⟨w,?_⟩
  intro n x hs h
  apply Nat.lt_of_not_ge
  intro hx
  obtain ⟨d,hd,he,hr⟩ := hw n x (hs.weaken (Nat.le_mul_of_pos_left b (by omega))) h hx
  obtain ⟨i,y,h₀,hy⟩ := strip_power h.1.1.pos twoPrime
  have h₁ := Nat.dvd_trans ho hr
  have h₂ := h.1.1.project he (by omega) h₀ hy
  have hi := hv n _ i h.1.1.before (by have := h.1.1.pos;omega) (by have := h.1.1.below;omega)
    h.1.1.low (Nat.dvd_mul_left_of_dvd (show 2^i∣x from ⟨y,h₀⟩) _)
  exact hh n d i hs h₂ hd (Nat.pow_le_pow_of_le (by decide) (by omega)) hr

theorem AboveTwo.rise_even_back (hg : AboveTwo) (b t C : Nat) (hC : 2≤C) :
    ∃ w, ∀ n x, NoOneRise n (C*b) t C → Prior n → w≤x → 2*x<n → 2∣x →
      ¬3∣x → Q 2 x≤b → Q 2 (x-1)≤b := by
  obtain ⟨v,hv⟩ := hg.rise_even_limit b t C hC
  refine ⟨2*v+4,?_⟩
  rintro n _ hs h hx hn ⟨x,rfl⟩ ho hc
  apply Nat.le_of_not_lt
  intro he
  have ht := step_small (by omega) hc he
  have := hv n x hs ⟨⟨⟨h,by omega,by omega,hc⟩,ht⟩,by omega⟩
  omega

theorem AboveTwo.rise_even_two (hg : AboveTwo) (b t C : Nat) (hC : 2≤C) :
    ∃ w, ∀ n x, NoOneRise n (C*b) t C → Prior n → w≤x → 2*x<n → 2∣x →
      x%3=1 → Q 2 x≤b → False := by
  obtain ⟨u,hu⟩ := hg.rise_even_back b t C hC
  obtain ⟨v,hv⟩ := hg.odd_predecessor b
  obtain ⟨w,hw⟩ := hg.triples.isolated (C*b)
  refine ⟨u+v+w+t+10,?_⟩
  intro n x hs h hx hn ho hr hc
  have h₀ := Nat.le_mul_of_pos_left b (by omega : 0<C)
  have h₁ := hu n _ hs h (by omega) hn ho (by omega) hc
  have h₂ := Nat.le_trans (hv n _ h (by omega) (by omega) (by omega) (by omega) h₁) h₁
  have h₃ := hu n _ hs h (by omega) (by omega) (by omega) (by omega) h₂
  have h₄ : a (x-3)≤C*a (x-3-1) := by
    apply Nat.le_of_not_lt
    intro ha
    exact hs _ (by omega) (by omega) (by omega) (by omega) (by
      rw [show x-3=x-1-1-1 by omega];exact Nat.le_trans h₃ h₀)
      (high_reset (by omega) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hC) ha)) ha
  have h₅ := offset_back_large (by omega : 3≤x-3)
    (by rw [show x-3=x-1-1-1 by omega];exact h₃ : Q 2 (x-3)≤b) h₄
  exact hw n _ _ h (by omega) (by omega) (by omega) hn h₅ (Nat.le_trans hc h₀)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.rise_even_limit
#print axioms A211384Rounding.AboveTwo.rise_even_back
#print axioms A211384Rounding.AboveTwo.rise_even_two
