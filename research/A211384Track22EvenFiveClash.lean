import A211384Track22OffsetLEvenSize

/-!
# The two-step rise at a low multiple of ten
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.even_five_clash (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x, OffsetEven n b x → 12*x<n → 5∣x → w≤x → ¬OffsetRise b x := by
  obtain ⟨u,hu⟩ := hg.offset_even_far b
  refine ⟨5*u+20,?_⟩
  intro n x h hn hd hx hs
  obtain ⟨y,rfl⟩ := hd
  have hl := h.part rfl (by decide : ¬2∣5)
  have := hu n y (5*y) hl h hn (by omega) (by omega) (.inl (by omega)) hs
  omega

theorem AboveTwo.even_five_delete (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x d, OffsetEven n b x → Removed 2 x d → 5∣d → w≤d → ¬OffsetRise b d := by
  obtain ⟨u,hu⟩ := hg.even_five_clash b
  refine ⟨u,?_⟩
  intro n x d h hd
  obtain ⟨hh,hn⟩ := h.removed hd
  exact hu n d hh hn


theorem five_aux (hx : x=5*y) (hd : Removed 2 x d) (he : d≠y) : 5∣d := by
  obtain ⟨p,hp,_,h⟩ := hd
  have he' : ¬5∣p := by
    intro hh
    have h₀ := (hp.factors 5 hh).resolve_left (by decide)
    rw [←h₀,hx] at h
    exact he (Nat.eq_of_mul_eq_mul_left (by decide) h.symm)
  exact (fivePrime.coprime_of_not_dvd he').dvd_of_dvd_mul_left (by rw [←h,hx];exact Nat.dvd_mul_right ..)

theorem single_extra_fee (hx : 0<x) (hh : t*t<x)
    (hy : Removed 2 x y) (hd : ∀ d, Removed 2 x d → d≠y → d≤t)
    (hm : a (2*x)≤b*modulus (2*x)) :
    Q 2 x≤(b*a (2*t))*Q 2 y ∨ Q 2 x≤b*Q 2 y := by
  by_cases he : ∃ i, Removed 2 x i ∧ i≠y
  · left
    obtain ⟨i,hi,h₀⟩ := he
    have hi' := hd i hi h₀
    have hl : ∀ d, d∈[i,y] ↔ Removed 2 x d := by
      intro d
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro (rfl|rfl) <;> assumption
      intro hf
      by_cases h : d=y
      · exact .inr h
      have hv := hd d hf h
      left
      rcases Nat.lt_trichotomy d i with h₁|h₁|h₁
      · exact False.elim (Nat.not_le_of_lt hh
          (Nat.le_trans (hf.product hi hx h₁) (Nat.mul_le_mul hv hi')))
      · exact h₁
      exact False.elim (Nat.not_le_of_lt hh
        (Nat.le_trans (hi.product hf hx h₁) (Nat.mul_le_mul hi' hv)))
    have := deletion_bound twoPrime hx hl hm
    rw [fee_cons,fee_cons,fee_nil,Nat.mul_one,←Nat.mul_assoc] at this
    exact Nat.le_trans this (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (bounded_transfer (Nat.pos_of_dvd_of_pos hi.dvd hx) hi')))
  right
  have hl : ∀ d, d∈[y] ↔ Removed 2 x d := by
    intro d
    rw [List.mem_singleton]
    exact ⟨fun h => h ▸ hy,fun h => Classical.byContradiction (fun hf => he ⟨d,h,hf⟩)⟩
  simpa only [fee_cons,fee_nil,Nat.mul_one] using deletion_bound twoPrime hx hl hm


theorem AboveTwo.offset_five_jump (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x, OffsetEven n b x → w≤x → 5∣x → a (2*x)≤b*modulus (2*x) →
      ∃ d, Removed 2 x d ∧ 20≤d ∧ b*a (2*d-2)<a (2*d) := by
  obtain ⟨u,hu⟩ := hg.even_five_delete b
  let t := u+20
  let D := b*a (2*t)+b
  obtain ⟨v,hv⟩ := hg.even_cost (b*D)
  refine ⟨t*t+v+1,?_⟩
  intro n x h hx hd hm
  obtain ⟨y,hy⟩ := hd
  apply Classical.byContradiction
  intro he
  have hf : ∀ d, Removed 2 x d → d≠y → d≤t := by
    intro d hh h₁
    apply Nat.le_of_not_lt
    intro hh'
    unfold t at hh'
    exact he ⟨d,hh,by omega,Nat.lt_of_not_ge (hu n x d h hh
      (five_aux hy hh h₁) (by omega))⟩
  have hl : D*Q 2 y<Q 2 x := h.factor_step hy fivePrime (by decide)
    (fun _ _ => hv n _ _ h.before) (by omega)
  rcases single_extra_fee h.pos (by omega : t*t<x) ⟨_,fivePrime,by decide,hy⟩ hf hm with ha|ha
  · exact Nat.not_le_of_lt hl (Nat.le_trans ha (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
  exact Nat.not_le_of_lt hl (Nat.le_trans ha (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.even_five_clash
#print axioms A211384Rounding.AboveTwo.even_five_delete
#print axioms A211384Rounding.five_aux
#print axioms A211384Rounding.single_extra_fee
#print axioms A211384Rounding.AboveTwo.offset_five_jump
