import A211384Track22FourBoundOneOmniFinal
import A211384Track22JointFixedFortyStep
import A211384Track22OffsetLThirtyStep

/-!
# Choosing a least prime that evades every proved fixed-prime exclusion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_obstruction (f g : Nat → Nat) (b t k w : Nat) :
    ∃ u, ∀ q z, Peak 2 q z → Q 2 z≤b → u≤q*z →
      ∃ p d y, FixedRange p ∧ ¬Skip p ∧ d≤oddPrice (riseCost f) b 7 ∧ y<q*z ∧
        Spaced g (Shaped f w p d) t k y := by
  rcases above_or_bounded with hg|⟨v,hv⟩
  · obtain ⟨v,hv⟩ := hg.single_prime (oddPrice (riseCost f) b 7) 1 w
    obtain ⟨u,hu⟩ := finite_skip_binary (S:=Skip) (fun _ he=>he) f g b (t+v+2) k
    refine ⟨u,?_⟩
    intro q z h hb hn
    obtain ⟨p,d,y,hp,hl,hd,hy,he⟩ := hu _ _ h hb hn
    refine ⟨p,d,y,hp,hl,hd,hy,(spaced_map he (by omega : t≤t+v+2) ?_).2⟩
    intro j hj hi ht
    refine ⟨ht,?_⟩
    obtain ⟨ho,_,hf,h₁,h₂,h₃⟩ := ht.1
    obtain ⟨A,hA⟩ := hf.dvd
    subst j
    have hu : OddBand (2*q*z) (oddPrice (riseCost f) b 7) (p*A) :=
      ⟨h.before,⟨by omega,by rw [Nat.mul_assoc];omega,by omega⟩,ho⟩
    have := hp.2.1
    obtain ⟨a₁,r,s,x,hq,hr,hs,hx,hw,hb⟩ := hv _ _ _ hu hp.1 (by omega) h₁
      (by rw [Nat.one_mul,h₃]) (by omega)
    have expand {i} (h : Factor A i) : Factor (p*A) i :=
      ⟨h.prime,Nat.dvd_trans h.dvd (Nat.dvd_mul_left ..)⟩
    exact ⟨a₁,r,s,x,expand hq,expand hr,expand hs,by rw [hx],hw,hb⟩
  refine ⟨v+1,?_⟩
  intro q z h _ hn
  have := hv _ h.before
  rw [Nat.mul_assoc] at this
  omega

theorem skip_range (h : FixedRange p) (hn : ¬Skip p) :
    37≤p ∧ p≠41 ∧ p≠47 := by
  have hh : 31≤p := Nat.le_of_not_lt fun he=>hn (skip_through_twenty_nine _ ⟨h,he⟩)
  have hp := prime_iff.mp h.1
  have hr : p≠31 := fun he=>hn (by rw [he];exact fixed_step_31)
  refine ⟨?_,fun he=>hn (by rw [he];exact fixed_step_41),fun he=>hn (by rw [he];exact fixed_step_47)⟩
  by_contra he
  have ha : p<37 := by omega
  interval_cases p <;> first | omega | exact False.elim (by revert hp;decide)

theorem finite_obstruction_shaped (f g : Nat → Nat) (b t k w : Nat) :
    ∃ v, ∀ q z, Peak 2 q z → Q 2 z≤b → v≤q*z →
      ∃ p d y, FixedRange p ∧ ¬Skip p ∧ (37≤p ∧ p≠41 ∧ p≠47) ∧ d≤oddPrice (riseCost f) b 7 ∧ y<q*z ∧
        Spaced g (fun j => Shaped f w p d j ∧ OmniColor j) t k y := by
  obtain ⟨s,hs⟩ := finite_omni_color (oddPrice (riseCost f) b 7) 1
  obtain ⟨v,hv⟩ := finite_obstruction f g b (s+t+2) k w
  refine ⟨v,?_⟩
  intro q z h hb hn
  obtain ⟨p,d,y,hp,hl,hd,hy,he⟩ := hv _ _ h hb hn
  refine ⟨p,d,y,hp,hl,skip_range hp hl,hd,hy,(spaced_map he (by omega : t≤s+t+2) ?_).2⟩
  intro j hj hi ht
  obtain ⟨ho,hr,_,_,h₂,h₃⟩ := ht.1.1
  refine ⟨ht,hs (2*q*z) j ⟨h.before,⟨by omega,?_,by omega⟩,ho⟩ (by omega) hr ?_⟩
  · rw [Nat.mul_assoc];omega
  rw [Nat.one_mul,h₃]


end A211384Rounding
#print axioms A211384Rounding.finite_obstruction
#print axioms A211384Rounding.skip_range
#print axioms A211384Rounding.finite_obstruction_shaped
