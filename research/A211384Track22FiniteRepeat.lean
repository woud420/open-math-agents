import A211384Track22FiniteInside

/-!
# Repeated large jumps with one least prime and one exact quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- The separation of the jumps can grow arbitrarily fast. -/
def Spaced (g : Nat → Nat) (P : Nat → Prop) (t : Nat) : Nat → Nat → Prop
  | 0, y => t≤y ∧ P y
  | i+1, y => P y ∧ ∃ z, z<y ∧ g z≤y ∧ Spaced g P t i z

theorem spaced_step (g : Nat → Nat) (P : Nat → Prop) (t k : Nat) :
    ∃ w, ∀ y, w≤y → P y → Spaced g P t k y := by
  induction k with
  | zero => exact ⟨t,fun _ h hp=>⟨h,hp⟩⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    by_cases he : ∃ z, u≤z ∧ P z
    · obtain ⟨z,hz,hp⟩ := he
      exact ⟨z+g z+1,fun y hy h=>⟨h,z,by omega,by omega,hu z hz hp⟩⟩
    exact ⟨u,fun y hy h=>False.elim (he ⟨y,hy,h⟩)⟩

theorem spaced_uniform (g : Nat → Nat) (P : Nat → Nat → Nat → Prop) (t k b : Nat) :
    ∃ w, ∀ p d y, FixedRange p → d≤b → w≤y → P p d y → Spaced g (P p d) t k y := by
  let W p d := Classical.choose (spaced_step g (P p d) t k)
  let T p := Classical.choose (offset_finite_max (W p) b)
  obtain ⟨m,hm⟩ := fixed_bounded 100000000000
  obtain ⟨w,hw⟩ := offset_finite_max T m
  refine ⟨w,?_⟩
  intro p d y hp hd hy
  have h₁ : W p d ≤ T p := Classical.choose_spec (offset_finite_max (W p) b) d hd
  have h₂ := hw p (hm p hp.2.2)
  exact Classical.choose_spec (spaced_step g (P p d) t k) y
    (Nat.le_trans h₁ (Nat.le_trans h₂ hy))

def Tall (f : Nat → Nat) (p d y : Nat) : Prop :=
  FixedJump p d y ∧ f d*a (y-1)<a y

theorem finite_repeat (f g : Nat → Nat) (b t k : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ p d y, FixedRange p ∧ d≤oddPrice (riseCost f) b 7 ∧ y≤x ∧
        Spaced g (Tall f p d) t k y := by
  obtain ⟨u,hu⟩ := spaced_uniform g (Tall f) t k (oddPrice (riseCost f) b 7)
  obtain ⟨w,hw⟩ := finite_inside f b u
  refine ⟨w,?_⟩
  intro n x h hx hn he
  obtain ⟨p,d,y,hp,hd,hy,hi,he⟩ := hw n x h hx hn he
  exact ⟨p,d,y,hp,hd,hi,hu p d y hp hd hy he⟩

theorem finite_repeat_binary (f g : Nat → Nat) (b t k : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → w≤q*z →
      ∃ p d y, FixedRange p ∧ d≤oddPrice (riseCost f) b 7 ∧ y<q*z ∧
        Spaced g (Tall f p d) t k y := by
  obtain ⟨u,hu⟩ := finite_repeat f g b t k
  rcases above_or_bounded with hg|⟨v,hv⟩
  · obtain ⟨w,hw⟩ := hg.triples.offset_binary_early b u
    refine ⟨w,?_⟩
    intro q z h hb hn
    obtain ⟨x,hx,hl,he⟩ := hw q z h hb hn
    obtain ⟨p,d,y,hp,hd,hi,hr⟩ := hu _ _ h.before hx (by rw [Nat.mul_assoc];omega) he
    exact ⟨p,d,y,hp,hd,by omega,hr⟩
  refine ⟨v+1,?_⟩
  intro q z h _ hn
  have := hv _ h.before
  rw [Nat.mul_assoc] at this
  omega

end A211384Rounding
#print axioms A211384Rounding.spaced_step
#print axioms A211384Rounding.spaced_uniform
#print axioms A211384Rounding.finite_repeat
#print axioms A211384Rounding.finite_repeat_binary
