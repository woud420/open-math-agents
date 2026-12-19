import A211384Track22FiniteFifty
import A211384Track22FourBoundOneInterFinal
import A211384Track22JointFixedRangeStep

/-!
# Two interior prime factors and a shared least prime at least 61
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem skip_sixty (h : FixedRange p) (hn : ¬Skip p) : 61≤p := by
  have hl := skip_fifty h hn
  have hp := prime_iff.mp h.1
  have hr : p≠53 := fun he=>hn (by rw [he];exact fixed_step_53)
  have hs : p≠59 := fun he=>hn (by rw [he];exact fixed_step_59)
  by_contra he
  have hu : p<61 := by omega
  interval_cases p <;> first | omega | exact False.elim (by revert hp;decide)

theorem finite_sixty (f g : Nat → Nat) (b t k w : Nat) :
    ∃ v, ∀ q z, Peak 2 q z → Q 2 z≤b → v≤q*z →
      ∃ p d y, FixedRange p ∧ ¬Skip p ∧ 61≤p ∧ d≤oddPrice (riseCost f) b 7 ∧ y<q*z ∧
        Spaced g (fun j => Shaped f w p d j ∧ InterColor j) t k y := by
  obtain ⟨s,hs⟩ := finite_inter_color (oddPrice (riseCost f) b 7) 1
  obtain ⟨v,hv⟩ := finite_obstruction f g b (s+t+2) k w
  refine ⟨v,?_⟩
  intro q z h hb hn
  obtain ⟨p,d,y,hp,hl,hd,hy,he⟩ := hv _ _ h hb hn
  refine ⟨p,d,y,hp,hl,skip_sixty hp hl,hd,hy,(spaced_map he (by omega : t≤s+t+2) ?_).2⟩
  intro j hj hi ht
  obtain ⟨ho,hr,_,_,h₂,h₃⟩ := ht.1.1
  refine ⟨ht,hs (2*q*z) j ⟨h.before,⟨by omega,?_,by omega⟩,ho⟩ (by omega) hr ?_⟩
  · rw [Nat.mul_assoc];omega
  rw [Nat.one_mul,h₃]

end A211384Rounding
#print axioms A211384Rounding.skip_sixty
#print axioms A211384Rounding.finite_sixty
