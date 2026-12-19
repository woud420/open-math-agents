import A211384Track22JointManyFactors

/-!
# All low doubling intervals force an earlier odd reset congruent to one modulo three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.many_odd_total (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x, ManyNoOne n b t → OddBand n b x → w≤x → b<Q 2 (x-1) → b*modulus x<a x := by
  obtain ⟨u,hu⟩ := hg.many_odd_rule b t
  obtain ⟨v,hv⟩ := hg.odd_small b b
  refine ⟨u+v+t,?_⟩
  intro n x hs h hx hf
  have := hu _ _ hs h (by omega)
  by_cases he : 3∣x
  · exact hv _ _ h.before (by omega) h.low.2.1 h.odd (.inl he) h.low.2.2
  exact Nat.lt_of_not_ge (hs _ (by omega) h.low.2.1 h.odd (by omega) h.low.2.2 hf)

theorem AboveTwo.many_even_total (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x, ManyNoOne n b t → OffsetEvenReset n b x → x<w := by
  obtain ⟨s,hs⟩ := hg.many_odd_total b t
  obtain ⟨v,hv⟩ := hg.two_power_bound b
  obtain ⟨m,hm,ho,hh⟩ := hg.many_power_one b t (2^v)
  obtain ⟨w,hw⟩ := hg.offset_reset_ratio b b (s+3) m hm
  refine ⟨w,?_⟩
  intro n x hf h
  have ht : OffsetNoOdd n b b (s+3) := by
    intro y hy hn he hc hl hj
    have hh : b<Q 2 (y-1) := by
      apply Nat.lt_of_not_ge
      intro hm
      have ht := Nat.mul_le_mul_right (a (y-1)) hm
      rw [quot] at ht
      have := term_mono (by omega : y≤2*(y-1))
      omega
    have hi := hs n y hf ⟨h.1.before,⟨by omega,hn,hc⟩,he⟩ (by omega) hh
    have hb := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega : 0<y)) hc
    rw [hl] at hi
    exact Nat.not_le_of_lt hi (Nat.le_mul_of_pos_left _ hb)
  apply Nat.lt_of_not_ge
  intro hx
  obtain ⟨d,hd,he,hr⟩ := hw n x ht h hx
  obtain ⟨i,y,h₀,hy⟩ := strip_power h.1.pos twoPrime
  have h₁ := Nat.dvd_trans ho hr
  have h₂ := h.1.project he (by omega) h₀ hy
  have hi := hv n _ i h.1.before (by have := h.1.pos;omega) (by have := h.1.below;omega)
    h.1.low (Nat.dvd_mul_left_of_dvd (show 2^i∣x from ⟨y,h₀⟩) _)
  exact hh n d i hf h₂ hd (Nat.pow_le_pow_of_le (by decide) (by omega)) hr

theorem AboveTwo.many_one (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b → ¬ManyNoOne n b t := by
  obtain ⟨u,hu⟩ := hg.many_odd_total b t
  obtain ⟨v,hv⟩ := hg.many_even_total b t
  obtain ⟨s,hs⟩ := hg.triples ((b*b)*(b*b))
  refine ⟨44+u+2*v+5*s,?_⟩
  intro n x h hx hn hc hf
  obtain ⟨y,hy,hi,hj,hl,_,hm⟩ := h.near (by omega) hn hc (hs _ (by omega))
  by_cases ho : 2∣y
  · obtain ⟨d,hd⟩ := ho
    subst y
    have := hv _ d hf ⟨⟨h,by omega,by omega,hl⟩,hm⟩
    omega
  exact Nat.not_lt_of_ge hm (hu _ _ hf ⟨h,⟨by omega,by omega,hl⟩,ho⟩ (by omega) hj)

theorem AboveTwo.many_early (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, t≤y ∧ y≤x ∧ ¬2∣y ∧ y%3=1 ∧ Q 2 y≤b ∧ b<Q 2 (y-1) ∧ a y≤b*modulus y := by
  obtain ⟨w,hw⟩ := hg.many_one b t
  refine ⟨w,?_⟩
  intro n x h hx hn hc
  have hi : Prior (2*x+1) := fun p q z hp hz hh => h p q z hp hz (by omega)
  apply Classical.byContradiction
  intro he
  exact hw _ _ hi hx (by omega) hc (fun y hy hl ho hr hf hj hm => he ⟨y,hy,by omega,ho,hr,hf,hj,hm⟩)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.many_odd_total
#print axioms A211384Rounding.AboveTwo.many_even_total
#print axioms A211384Rounding.AboveTwo.many_one
#print axioms A211384Rounding.AboveTwo.many_early
