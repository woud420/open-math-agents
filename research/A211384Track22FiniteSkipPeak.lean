import A211384Track22FiniteSkip

/-!
# A common least prime at least thirty-one for the repeated earlier jumps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem skip_through_twenty_nine (p : Nat) (hp : FixedRange p ∧ p<31) : Skip p := by
  have he : Nat.Prime p := prime_iff.mp hp.1.1
  have := hp.1.2.1
  have := hp.2
  have h : p=19 ∨ p=23 ∨ p=29 := by
    interval_cases p <;> first | decide | exact False.elim (by revert he;decide)
  rcases h with rfl|rfl|rfl
  · exact fixed_step_19
  · exact fixed_step_23
  exact fixed_step_29

theorem finite_skip_repeat {S : Nat → Prop} (hs : ∀ p, S p → Skip p) (f g : Nat → Nat) (b t k : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ p d y, FixedRange p ∧ ¬S p ∧ d≤oddPrice (riseCost f) b 7 ∧ y≤x ∧
        Spaced g (Tall f p d) t k y := by
  obtain ⟨u,hu⟩ := spaced_uniform g (Tall f) t k (oddPrice (riseCost f) b 7)
  obtain ⟨w,hw⟩ := finite_skip hs f b u
  refine ⟨w,?_⟩
  intro n x h hx hn he
  obtain ⟨y,hi,hy,hd,p,hp,hs',hh⟩ := hw n x h hx hn he
  exact ⟨p,Q 2 y,y,hp,hs',hd,hi,hu p _ y hp hd hy hh⟩

theorem finite_skip_binary {S : Nat → Prop} (hs : ∀ p, S p → Skip p) (f g : Nat → Nat) (b t k : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → w≤q*z →
      ∃ p d y, FixedRange p ∧ ¬S p ∧ d≤oddPrice (riseCost f) b 7 ∧ y<q*z ∧
        Spaced g (Tall f p d) t k y := by
  obtain ⟨u,hu⟩ := finite_skip_repeat hs f g b t k
  rcases above_or_bounded with hg|⟨v,hv⟩
  · obtain ⟨w,hw⟩ := hg.triples.offset_binary_early b u
    refine ⟨w,?_⟩
    intro q z h hb hn
    obtain ⟨x,hx,hl,he⟩ := hw q z h hb hn
    obtain ⟨p,d,y,hp,hs',hd,hi,hr⟩ := hu _ _ h.before hx (by rw [Nat.mul_assoc];omega) he
    exact ⟨p,d,y,hp,hs',hd,by omega,hr⟩
  refine ⟨v+1,?_⟩
  intro q z h _ hn
  have := hv _ h.before
  rw [Nat.mul_assoc] at this
  omega

theorem finite_skip_31 (f g : Nat → Nat) (b t k : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → w≤q*z →
      ∃ p d y, FixedRange p ∧ 31≤p ∧ d≤oddPrice (riseCost f) b 7 ∧ y<q*z ∧
        Spaced g (Tall f p d) t k y := by
  obtain ⟨w,hw⟩ := finite_skip_binary skip_through_twenty_nine f g b t k
  refine ⟨w,?_⟩
  intro q z h hb hn
  obtain ⟨p,d,y,hp,hs,hh⟩ := hw q z h hb hn
  exact ⟨p,d,y,hp,Nat.le_of_not_lt (fun he=>hs ⟨hp,he⟩),hh⟩

end A211384Rounding
#print axioms A211384Rounding.skip_through_twenty_nine
#print axioms A211384Rounding.finite_skip_repeat
#print axioms A211384Rounding.finite_skip_binary
#print axioms A211384Rounding.finite_skip_31
