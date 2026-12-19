import A211384Track22JointFixedFortyThreshold

/-!
# Eliminating least primes 41 and 47 under predecessor bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem fixed_step_forty (hp' : IsPrime p) (hpr : p=41 ∨ p=47) (b c : Nat) : FixedStep p b c := by
  have hp : 41≤p := by omega
  have hr' : p%3=2 := by omega
  intro t
  rcases above_or_bounded with hg|⟨u,hu⟩
  · obtain ⟨i,hi⟩ := hg.triples.isolated b
    obtain ⟨j,hj⟩ := hg.mixed_spread b
    obtain ⟨m,hm⟩ := hg.fixed_avoid b c
    obtain ⟨s,hs⟩ := hg.mixed_spare b c
    let w := i+t+100
    obtain ⟨u,hu⟩ := hg.forty_threshold hp hp' b c w
    refine ⟨j+m+s+p*u,?_⟩
    rintro n y h hy hr ha hb ⟨_,x,rfl⟩ hf
    have hx : u≤x := Nat.le_of_mul_le_mul_left (by omega : p*u≤p*x) (by omega)
    apply Nat.not_lt_of_ge hx
    apply hu n _ _ ha
    refine ⟨⟨h,by unfold w;omega,hr,hj _ _ h (by omega),?_,?_,?_,?_⟩,hp',hp,by omega,
      hr',hpr,hf,?_,hm n p x h (by omega) ha hp' (by omega) hf hr⟩
    · intro x z hx
      exact hi n x z h.before (by unfold w at hx;omega)
    · intro d h₁ h₂
      exact hb d h₁ (by unfold w at h₂;omega)
    · exact fun r h₁=>Nat.le_trans (by omega) (hf r h₁)
    · intro r z _ _
      rw [Nat.mul_zero]
      exact Nat.zero_le _
    intro i j
    obtain ⟨r,h₁,h₂,h₃,h₄⟩ := hs _ _ h (by omega) ha p i j
    exact ⟨r,⟨h₁.prime,factor_of_other h₁ rfl hp' h₂⟩,h₂,h₃,h₄⟩
  refine ⟨u,?_⟩
  intro n y h hy
  have := hu n h.before
  have := h.low.2.1
  omega


theorem fortyOnePrime : IsPrime 41 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0<41) hd
  revert hd
  interval_cases d <;> decide

theorem fortySevenPrime : IsPrime 47 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0<47) hd
  revert hd
  interval_cases d <;> decide

theorem fixed_step_41 (b c : Nat) : FixedStep 41 b c :=
  fixed_step_forty fortyOnePrime (.inl rfl) b c

theorem fixed_step_47 (b c : Nat) : FixedStep 47 b c :=
  fixed_step_forty fortySevenPrime (.inr rfl) b c

end A211384Rounding
#print axioms A211384Rounding.fixed_step_forty
#print axioms A211384Rounding.fixed_step_41
#print axioms A211384Rounding.fixed_step_47
