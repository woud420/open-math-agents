import A211384Track22FourBoundOneTwinFinal
import A211384Track22FiniteSpans

/-!
# An interior prime of residue two in every large residue-one reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

def InteriorColor (y : Nat) : Prop :=
  ∃ p q r, Factor y p ∧ Factor y q ∧ Factor y r ∧ p<q ∧ q<r ∧ q%3=2

theorem interior_step (b c : Nat) : SpreadStep b c InteriorColor := by
  intro t
  obtain ⟨u,hu⟩ := finite_absolute b c
  obtain ⟨v,hv⟩ := finite_twin_color b c
  obtain ⟨s,hs⟩ := fixed_step_19 b c t
  obtain ⟨i,hi⟩ := fixed_step_23 b c t
  obtain ⟨j,hj⟩ := fixed_step_29 b c t
  refine ⟨i+j+s+u+v,?_⟩
  intro n y h hy hr ha hb
  rcases hv n y h (by omega) hr ha with ⟨q,hq,_,hh⟩|h₁
  · obtain ⟨p,hp,hf,hl,hm⟩ := hu n y h (by omega) hr ha
    have h₂ := hf _ hq
    unfold TwinSmall at hh
    have h₃ : Nat.Prime p := prime_iff.mp hp.prime
    have h₄ : p=19 ∨ p=23 ∨ p=29 := by
      have : p≤30 := by omega
      interval_cases p <;> first | decide | exact False.elim (by revert h₃;decide)
    rcases h₄ with rfl|rfl|rfl
    · exact (hs n y h (by omega) hr ha hb hp hf).elim
    · exact (hi n y h (by omega) hr ha hb hp hf).elim
    exact (hj n y h (by omega) hr ha hb hp hf).elim
  exact h₁

theorem finite_interior_color (b c : Nat) :
    ∃ u, ∀ n y, OddBand n b y → u≤y → y%3=1 → a y≤c*modulus y → InteriorColor y := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · have hu (d y) (hd : d∣y) (hs : InteriorColor d) : InteriorColor y := by
      have ext (q) (hq : Factor d q) : Factor y q := ⟨hq.prime,Nat.dvd_trans hq.dvd hd⟩
      obtain ⟨p,q,r,hp,hq,hr,hh,hi,hj⟩ := hs
      exact ⟨p,q,r,ext p hp,ext q hq,ext r hr,hh,hi,hj⟩
    obtain ⟨u,h⟩ := (interior_step b (b+c)).lift hg (by omega) hu
    exact ⟨u,fun n y hy ht hr ha=>h n y hy ht hr
      (Nat.le_trans ha (Nat.mul_le_mul_right _ (by omega)))⟩
  refine ⟨u,?_⟩
  intro n y h hy
  have := hu n h.before
  have := h.low.2.1
  omega

theorem finite_interior_shaped (f g : Nat → Nat) (b t k w : Nat) :
    ∃ v, ∀ q z, Peak 2 q z → Q 2 z≤b → v≤q*z →
      ∃ p d y, FixedRange p ∧ 31≤p ∧ d≤oddPrice (riseCost f) b 7 ∧ y<q*z ∧
        Spaced g (fun j => Shaped f w p d j ∧ InteriorColor j) t k y := by
  obtain ⟨s,hs⟩ := finite_interior_color (oddPrice (riseCost f) b 7) 1
  obtain ⟨v,hv⟩ := finite_shaped f g b (s+t+2) k w
  refine ⟨v,?_⟩
  intro q z h hb hn
  obtain ⟨p,d,y,hp,hl,hd,hy,he⟩ := hv _ _ h hb hn
  refine ⟨p,d,y,hp,hl,hd,hy,(spaced_map he (by omega : t≤s+t+2) ?_).2⟩
  intro j hj hi ht
  obtain ⟨ho,hr,_,_,h₂,h₃⟩ := ht.1.1
  refine ⟨ht,hs (2*q*z) j ⟨h.before,⟨by omega,?_,by omega⟩,ho⟩ (by omega) hr ?_⟩
  · rw [Nat.mul_assoc];omega
  rw [Nat.one_mul,h₃]

end A211384Rounding
#print axioms A211384Rounding.interior_step
#print axioms A211384Rounding.finite_interior_color
#print axioms A211384Rounding.finite_interior_shaped
