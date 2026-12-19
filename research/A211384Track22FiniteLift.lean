import A211384Track22OffsetLNineStep
import A211384Track22JointFixedPlan29
import A211384Track22FiniteRidge

/-!
# Passing large jumps to a divisor with controlled predecessors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- P can be restricted to the exact resets under consideration.
The predecessor bound B can depend arbitrarily on b. -/
def JumpStep (b B : Nat) (f : Nat → Nat) (P : Nat → Prop) :=
  ∀ t, ∃ w, ∀ n y, OddBand n b y → w≤y → y%3=1 → a y=modulus y →
    f (Q 2 y)*a (y-1)<a y →
    (∀ d, d∣y → t≤d → d<y → d%3=1 → Q 2 (d-1)≤B) → P y

theorem JumpStep.lift_length {P : Nat → Prop} {f : Nat → Nat} {B : Nat}
    (hs : JumpStep b B f P) (hc : riseCost f b*b≤B) (k : Nat) :
    ∃ w, ∀ n y l, OddBand n b y → w≤y → y%3=1 → a y=modulus y →
      f (Q 2 y)*a (y-1)<a y → PrimesOver l 0 → l.prod=y → l.length≤k →
      ∃ d, d∣y ∧ P d := by
  induction k with
  | zero =>
    refine ⟨2,?_⟩
    intro n y l _ hy _ _ _ _ he hk
    have := List.length_eq_zero_iff.mp (by omega : l.length=0)
    subst l
    rw [List.prod_nil] at he
    omega
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨w,hw⟩ := hs (t+3)
    refine ⟨w,?_⟩
    intro n y l h hy hr hm hj hl he hk
    apply Classical.byContradiction
    intro hf
    apply hf
    refine ⟨y,Nat.dvd_refl _,hw n y h hy hr hm hj ?_⟩
    intro d hd h₁ h₂ h₃
    apply Nat.le_of_not_lt
    intro ha
    have h₄ : OddBand n b d :=
      ⟨h.before,h.part hd (by omega),fun hh=>h.odd (Nat.dvd_trans hh hd)⟩
    have h₅ : riseCost f b*a (d-1)<a d := by
      apply Nat.lt_of_not_ge
      intro hh
      exact Nat.not_le_of_lt ha (Nat.le_trans (offset_back_large (by omega) h₄.low.2.2 hh) hc)
    have h₆ := high_reset (by omega : 3≤d)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (riseCost_ge f b)) h₅)
    have h₇ := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (riseCost_dominates f h₄.low.2.2)) h₅
    obtain ⟨s,hq,hf',_⟩ := short_factorization (by omega : 0<d)
    have hi : PrimesOver s 0 := fun p hv=>⟨hq p hv,Nat.zero_le _⟩
    have h₈ := hl.shorter hi (by rwa [hf',he]) (by rwa [hf',he])
    obtain ⟨u,hu,hp⟩ := ht n d s h₄ (by omega) h₃ h₆ h₇ hi hf' (by omega)
    exact hf ⟨u,Nat.dvd_trans hu hd,hp⟩

theorem JumpStep.lift {P : Nat → Prop} {f : Nat → Nat} {B : Nat}
    (hs : JumpStep b B f P) (hc : riseCost f b*b≤B) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → y%3=1 → a y=modulus y →
      f (Q 2 y)*a (y-1)<a y → ∃ d, d∣y ∧ P d := by
  rcases above_or_bounded with hg|⟨v,hv⟩
  case inr =>
    refine ⟨v,?_⟩
    intro n y h hy
    have := hv _ h.before
    have := h.low.2.1
    omega
  obtain ⟨_,v,hv⟩ := hg.short_part b
  obtain ⟨w,hw⟩ := hs.lift_length hc (v+39)
  refine ⟨w,?_⟩
  intro n y h hy hr hm hj
  obtain ⟨l,hl,he,hk⟩ := (hv _ _ h).bound (by have := h.low.1;omega)
  exact hw n y l h hy hr hm hj (fun p hp=>⟨hl p hp,Nat.zero_le _⟩) he hk

end A211384Rounding
#print axioms A211384Rounding.JumpStep.lift_length
#print axioms A211384Rounding.JumpStep.lift
