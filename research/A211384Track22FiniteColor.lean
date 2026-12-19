import A211384Track22FourBoundOnePureFinal
import A211384Track22StepColor
import A211384Track22FiniteSpans

/-!
# Prime factors in the second residue class at all selected jumps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def TwoOccurrences (u y : Nat) :=
  ∃ q r s, Factor y q ∧ Factor y r ∧ Factor y s ∧ q<r ∧ q%3=2 ∧ s%3=2 ∧
    q*s∣y ∧ (s=q → q<u)

theorem finite_two_occurrences (b c : Nat) :
    ∃ t u, ∀ n y, OddBand n b y → t≤y → y%3=1 → a y≤c*modulus y →
      TwoOccurrences u y := by
  obtain ⟨t,ht⟩ := finite_single_color b c
  rcases above_or_bounded with hg|⟨u,hu⟩
  · obtain ⟨u,hu⟩ := hg.triples.square_sixtyfour b
    refine ⟨t,u,?_⟩
    intro n y h hy hr ha
    obtain ⟨q,r,hq,hr',hl,hq'⟩ := ht n y h hy hr ha
    obtain ⟨s,hs,he,hd⟩ := second_factor hr hq hq'
    refine ⟨q,r,s,hq,hr',⟨hs,Nat.dvd_trans (Nat.dvd_mul_left ..) hd⟩,hl,hq',he,hd,?_⟩
    rintro rfl
    apply Nat.lt_of_not_ge
    intro hh
    have := hu n y _ h.before hh hq.prime h.odd (by rw [Nat.pow_two];exact hd)
      h.low.2.1 h.low.2.2
    omega
  refine ⟨u,0,?_⟩
  intro n y h hy
  have := hu n h.before
  have := h.low.2.1
  omega

theorem finite_colored (f g : Nat → Nat) (b t k w : Nat) :
    ∃ v u, ∀ q z, Peak 2 q z → Q 2 z≤b → v≤q*z →
      ∃ p d y, FixedRange p ∧ 31≤p ∧ d≤oddPrice (riseCost f) b 7 ∧ y<q*z ∧
        Spaced g (fun j => Shaped f w p d j ∧ TwoOccurrences u j) t k y := by
  obtain ⟨s,u,hs⟩ := finite_two_occurrences (oddPrice (riseCost f) b 7) 1
  obtain ⟨v,hv⟩ := finite_shaped f g b (s+t+2) k w
  refine ⟨v,u,?_⟩
  intro q z h hb hn
  obtain ⟨p,d,y,hp,hl,hd,hy,he⟩ := hv _ _ h hb hn
  refine ⟨p,d,y,hp,hl,hd,hy,(spaced_map he (by omega : t≤s+t+2) ?_).2⟩
  intro j hj hi ht
  obtain ⟨ho,hr,_,_,h₂,h₃⟩ := ht.1.1
  refine ⟨ht,hs (2*q*z) j ⟨h.before,⟨by omega,?_,by omega⟩,ho⟩ (by omega) hr ?_⟩
  · rw [Nat.mul_assoc];omega
  rw [Nat.one_mul,h₃]

end A211384Rounding
#print axioms A211384Rounding.finite_two_occurrences
#print axioms A211384Rounding.finite_colored
