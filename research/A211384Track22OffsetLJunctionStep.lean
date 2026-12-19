import A211384Track22OffsetLJunctionBound
import A211384Track22FourBoundOneJunctionRate
import A211384Track22FourBoundOneInterFinal
import A211384Track22JointFixedStep

/-!
# All least primes congruent to one above seventy
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A s : Nat} {l : List Nat}


theorem fixed_step_one (hp : IsPrime p) (hl : 73≤p) (hr : p%3=1) (b c : Nat) :
    FixedStep p b c := by
  obtain ⟨k,j,g,hg'⟩ := junction_rate hp hl
  have H : JunctionRate p k j p.log2 :=
    ⟨g,hg'.imp_right (fun he=>⟨he.1,he.2,rfl⟩)⟩
  intro t
  rcases above_or_bounded with hg|⟨u,hu⟩
  · obtain ⟨i,hi⟩ := hg.triples.isolated b
    obtain ⟨v,hv⟩ := hg.mixed_spread b
    obtain ⟨m,hm⟩ := hg.single_avoid b c
    obtain ⟨s,hs⟩ := finite_inter_color b c
    let w := i+t+p+10000
    obtain ⟨u,hu⟩ := hg.junction_threshold hp (by omega) H b c w
    refine ⟨v+m+s+p*u,?_⟩
    rintro n y h hy he ha hb ⟨_,x,rfl⟩ hf
    have hx : u≤x := Nat.le_of_mul_le_mul_left (by omega : p*u≤p*x) (by omega)
    apply Nat.not_lt_of_ge hx
    apply hu n _ _ ha
    have h₀ : SingleSet n b p x :=
      ⟨h,hp,by omega,hf,hm n p x h (by omega) ha hp (by omega) hf,hv n _ h (by omega)⟩
    have h₁ : SpreadTrial n b (p*x) w 0 := by
      refine ⟨h,by unfold w;omega,he,h₀.spread,?_,?_,?_,?_⟩
      · intro a₀ z hz
        exact hi n a₀ z h.before (by unfold w at hz;omega)
      · intro d h₂ h₃
        exact hb d h₂ (by unfold w at h₃;omega)
      · exact fun r h₂=>Nat.le_trans (by omega) (hf r h₂)
      · intro r z _ _
        rw [Nat.mul_zero]
        exact Nat.zero_le _
    obtain ⟨a₀,q,r,s,hq₀,hq,hr',hs',hq₁,hq₂,hq₃,hq₄,hq₅⟩ := hs _ _ h (by omega) he ha
    have hq₆ := hf _ hq₀
    exact ⟨h₀,h₁,by unfold w;omega,by unfold w;omega,hr,q,r,s,
      ⟨hq.prime,factor_of_other hq rfl hp (by omega)⟩,
      ⟨hr'.prime,factor_of_other hr' rfl hp (by omega)⟩,
      ⟨hs'.prime,factor_of_other hs' rfl hp (by omega)⟩,by omega,hq₂,hq₃,hq₄,hq₅⟩
  refine ⟨u,?_⟩
  intro n y h hy
  have := hu n h.before
  have := h.low.2.1
  omega

end A211384Rounding
#print axioms A211384Rounding.fixed_step_one
