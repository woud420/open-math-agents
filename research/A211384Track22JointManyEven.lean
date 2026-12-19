import A211384Track22JointManyMod

/-!
# All sufficiently large even low indices prime to three step back at unchanged cost
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.many_even_limit (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x, ManyNoOne n b t → ManyEven n b x → x<w := by
  obtain ⟨v,hv⟩ := hg.two_power_bound b
  obtain ⟨m,hm,ho,hh⟩ := hg.many_power_one b t (2^v)
  obtain ⟨w,hw⟩ := hg.many_ratio b t m hm
  refine ⟨w,?_⟩
  intro n x hs h
  apply Nat.lt_of_not_ge
  intro hx
  obtain ⟨d,hd,he,hr⟩ := hw n x hs h hx
  obtain ⟨i,y,h₀,hy⟩ := strip_power h.1.1.pos twoPrime
  have h₁ := Nat.dvd_trans ho hr
  have h₂ := h.1.1.project he (by omega) h₀ hy
  have hi := hv n _ i h.1.1.before (by have := h.1.1.pos;omega) (by have := h.1.1.below;omega)
    h.1.1.low (Nat.dvd_mul_left_of_dvd (show 2^i∣x from ⟨y,h₀⟩) _)
  exact hh n d i hs h₂ hd (Nat.pow_le_pow_of_le (by decide) (by omega)) hr

theorem AboveTwo.many_even_back (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x, ManyNoOne n b t → Prior n → w≤x → 2*x<n → 2∣x →
      ¬3∣x → Q 2 x≤b → Q 2 (x-1)≤b := by
  obtain ⟨v,hv⟩ := hg.many_even_limit b t
  refine ⟨2*v+4,?_⟩
  rintro n _ hs h hx hn ⟨x,rfl⟩ ho hc
  apply Nat.le_of_not_lt
  intro he
  have ht := step_small (by omega) hc he
  have := hv n x hs ⟨⟨⟨h,by omega,by omega,hc⟩,ht⟩,by omega⟩
  omega

theorem AboveTwo.many_even_two (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x, ManyNoOne n b t → Prior n → w≤x → 2*x<n → 2∣x →
      x%3=1 → Q 2 x≤b → False := by
  obtain ⟨u,hu⟩ := hg.many_even_back b t
  obtain ⟨v,hv⟩ := hg.many_odd_back b t
  obtain ⟨w,hw⟩ := hg.triples.isolated b
  refine ⟨u+v+w+10,?_⟩
  intro n x hs h hx hn ho hr hc
  have h₁ := hu n _ hs h (by omega) hn ho (by omega) hc
  have h₂ := hv n _ hs h (by omega) (by omega) (by omega) (by omega) h₁
  have h₃ := hu n _ hs h (by omega) (by omega) (by omega) (by omega) h₂
  have h₄ := hv n _ hs h (by omega) (by omega) (by omega) (by omega) h₃
  exact hw n _ _ h (by omega) (by omega) (by omega) hn h₄ hc

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.many_even_limit
#print axioms A211384Rounding.AboveTwo.many_even_back
#print axioms A211384Rounding.AboveTwo.many_even_two
