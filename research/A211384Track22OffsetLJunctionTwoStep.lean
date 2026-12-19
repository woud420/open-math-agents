import A211384Track22OffsetLJunctionTwoBound
import A211384Track22JointFixedStep

/-!
# All least primes congruent to two above seventy
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A s : Nat} {l : List Nat}


theorem fixed_step_two (hp : IsPrime p) (hl : 73≤p) (hr : p%3=2) (b c : Nat) :
    FixedStep p b c := by
  intro t
  rcases above_or_bounded with hg|⟨u,hu⟩
  · obtain ⟨i,hi⟩ := hg.triples.isolated b
    obtain ⟨v,hv⟩ := hg.mixed_spread b
    obtain ⟨m,hm⟩ := hg.single_avoid b c
    obtain ⟨s,hs⟩ := finite_inter_color b c
    let w := 2*i+2*t+p+100000
    obtain ⟨u,hu⟩ := hg.junction_two_threshold hp hl b c w
    refine ⟨v+m+s+p*u,?_⟩
    rintro n y h hy he ha hb ⟨_,x,rfl⟩ hf
    have hx : u≤x := Nat.le_of_mul_le_mul_left (by omega : p*u≤p*x) (by omega)
    apply Nat.not_lt_of_ge hx
    apply hu n _ _ (hs n _ h (by omega) he ha) ha
    have h₀ : SingleSet n b p x :=
      ⟨h,hp,by omega,hf,hm n p x h (by omega) ha hp (by omega) hf,hv n _ h (by omega)⟩
    have h₁ : SpreadTrial n b (p*x) (w/2) 0 := by
      refine ⟨h,by unfold w;omega,he,h₀.spread,?_,?_,?_,?_⟩
      · intro a₀ z hz
        exact hi n a₀ z h.before (by unfold w at hz;omega)
      · intro d h₂ h₃
        exact hb d h₂ (by unfold w at h₃;omega)
      · exact fun r h₂=>Nat.le_trans (by omega) (hf r h₂)
      · intro r z _ _
        rw [Nat.mul_zero]
        exact Nat.zero_le _
    exact ⟨h₀,h₁,by unfold w;omega,by unfold w;omega,hr⟩
  refine ⟨u,?_⟩
  intro n y h hy
  have := hu n h.before
  have := h.low.2.1
  omega

end A211384Rounding
#print axioms A211384Rounding.fixed_step_two
