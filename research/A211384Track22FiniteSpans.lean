import A211384Track22FourBoundOneSmall
import A211384Track22FiniteStrict

/-!
# Three separated primes at every member of a sequence of earlier jumps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def Shaped (f : Nat → Nat) (w p d y : Nat) :=
  Tall f p d y ∧ ∃ q r s x, Factor y q ∧ Factor y r ∧ Factor y s ∧
    y=p*(s*x) ∧ w≤x ∧ SingleWindow p q r s

theorem spaced_map {P R : Nat → Prop} {g : Nat → Nat}
    (h : Spaced g P t k y) (hu : u≤t) (hh : ∀ x, t≤x → x≤y → P x → R x) :
    t≤y ∧ Spaced g R u k y := by
  induction k generalizing y with
  | zero =>
    rw [Spaced] at h ⊢
    exact ⟨h.1,Nat.le_trans hu h.1,hh y h.1 (Nat.le_refl _) h.2⟩
  | succ k ih =>
    rw [Spaced] at h ⊢
    obtain ⟨hy,z,hz,hg,h₁⟩ := h
    obtain ⟨ht,h₂⟩ := ih h₁ (fun x hx hl=>hh x hx (by omega))
    exact ⟨by omega,hh y (by omega) (Nat.le_refl _) hy,z,hz,hg,h₂⟩

theorem finite_shaped (f g : Nat → Nat) (b t k w : Nat) :
    ∃ u, ∀ q z, Peak 2 q z → Q 2 z≤b → u≤q*z →
      ∃ p d y, FixedRange p ∧ 31≤p ∧ d≤oddPrice (riseCost f) b 7 ∧ y<q*z ∧
        Spaced g (Shaped f w p d) t k y := by
  rcases above_or_bounded with hg|⟨v,hv⟩
  · obtain ⟨v,hv⟩ := hg.single_prime (oddPrice (riseCost f) b 7) 1 w
    obtain ⟨u,hu⟩ := finite_skip_31 f g b (t+v+2) k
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

end A211384Rounding
#print axioms A211384Rounding.spaced_map
#print axioms A211384Rounding.finite_shaped
