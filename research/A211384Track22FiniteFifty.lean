import A211384Track22FiniteObstruction
import A211384Track22OffsetLWideStep

/-!
# Large least prime at the selected binary jumps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem skip_fifty (h : FixedRange p) (hn : ¬Skip p) : 53≤p := by
  obtain ⟨hl,ha,hb⟩ := skip_range h hn
  have hp := prime_iff.mp h.1
  have hr : p≠37 := fun he=>hn (by rw [he];exact fixed_step_37)
  have hs : p≠43 := fun he=>hn (by rw [he];exact fixed_step_43)
  by_contra he
  have hu : p<53 := by omega
  interval_cases p <;> first | omega | exact False.elim (by revert hp;decide)

theorem finite_fifty (f g : Nat → Nat) (b t k w : Nat) :
    ∃ v, ∀ q z, Peak 2 q z → Q 2 z≤b → v≤q*z →
      ∃ p d y, FixedRange p ∧ ¬Skip p ∧ 53≤p ∧ d≤oddPrice (riseCost f) b 7 ∧ y<q*z ∧
        Spaced g (fun j => Shaped f w p d j ∧ OmniColor j) t k y := by
  obtain ⟨v,hv⟩ := finite_obstruction_shaped f g b t k w
  refine ⟨v,?_⟩
  intro q z h hb hn
  obtain ⟨p,d,y,hp,hl,_,hd,hy,he⟩ := hv _ _ h hb hn
  exact ⟨p,d,y,hp,hl,skip_fifty hp hl,hd,hy,he⟩

end A211384Rounding
#print axioms A211384Rounding.skip_fifty
#print axioms A211384Rounding.finite_fifty
