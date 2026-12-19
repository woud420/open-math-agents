import A211384Track22FiniteLift

/-!
# Excluding any finite list of least primes at a selected earlier jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def Skip (p : Nat) := ∀ b c, FixedStep p b c

def SomeJump (f : Nat → Nat) (S : Nat → Prop) (t b y : Nat) :=
  t≤y ∧ Q 2 y≤b ∧ ∃ p, FixedRange p ∧ ¬S p ∧ Tall f p (Q 2 y) y

theorem skip_uniform {S : Nat → Prop} (hs : ∀ p, S p → Skip p) (b t : Nat) :
    ∃ w, ∀ n y p, OddBand n b y → w≤y → y%3=1 → a y=modulus y →
      (∀ d, d∣y → t≤d → d<y → d%3=1 → Q 2 (d-1)≤b) →
      FixedRange p → Factor y p → (∀ q, Factor y q → p≤q) → ¬S p := by
  have h (p) : ∃ u, S p → ∀ n y, OddBand n b y → u≤y → y%3=1 → a y≤1*modulus y →
      (∀ d, d∣y → t≤d → d<y → d%3=1 → Q 2 (d-1)≤b) →
      Factor y p → (∀ q, Factor y q → p≤q) → False := by
    by_cases hp : S p
    · obtain ⟨u,hu⟩ := hs p hp b 1 t
      exact ⟨u,fun _=>hu⟩
    exact ⟨0,fun hh=>False.elim (hp hh)⟩
  obtain ⟨m,hm⟩ := fixed_bounded 100000000000
  obtain ⟨w,hw⟩ := offset_finite_max (fun p=>Classical.choose (h p)) m
  refine ⟨w,?_⟩
  intro n y p hy hl hr ha hb hp hd hi hs'
  exact Classical.choose_spec (h p) hs' n y hy (Nat.le_trans (hw p (hm p hp.2.2)) hl)
    hr (by omega) hb hd hi

theorem skip_step {S : Nat → Prop} (hs : ∀ p, S p → Skip p) (f : Nat → Nat)
    (b t : Nat) : JumpStep b (riseCost f b*b) f (SomeJump f S t b) := by
  intro i
  obtain ⟨v,hv⟩ := finite_absolute b 1
  obtain ⟨w,hw⟩ := skip_uniform hs (riseCost f b*b) i
  refine ⟨t+v+w,?_⟩
  intro n y h hy hr hm hj hb
  obtain ⟨p,hp,ha,h₁,h₂⟩ := hv _ _ h (by omega) hr (by omega)
  have hh : FixedRange p := ⟨hp.prime,h₁,h₂⟩
  refine ⟨by omega,h.low.2.2,p,hh,?_,⟨h.odd,hr,hp,ha,rfl,hm⟩,hj⟩
  have hc := Nat.le_mul_of_pos_left b (by have := riseCost_ge f b;omega : 0<riseCost f b)
  exact hw n y p ⟨h.before,⟨h.low.1,h.low.2.1,Nat.le_trans h.low.2.2 hc⟩,h.odd⟩
    (by omega) hr hm hb hh hp ha

theorem finite_skip {S : Nat → Prop} (hs : ∀ p, S p → Skip p) (f : Nat → Nat) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, y≤x ∧ SomeJump f S t (oddPrice (riseCost f) b 7) y := by
  obtain ⟨u,hu⟩ := (skip_step hs f (oddPrice (riseCost f) b 7) t).lift (Nat.le_refl _)
  obtain ⟨w,hw⟩ := finite_inside f b (u+2)
  refine ⟨w,?_⟩
  intro n x h hx hn he
  obtain ⟨p,d,y,_,hd,hy,hi,⟨ho,hr,_,_,rfl,hm⟩,hj⟩ := hw n x h hx hn he
  obtain ⟨z,hz,hh⟩ := hu n y ⟨h,⟨by omega,by omega,hd⟩,ho⟩ (by omega) hr hm hj
  exact ⟨z,Nat.le_trans (Nat.le_of_dvd (by omega : 0<y) hz) hi,hh⟩

end A211384Rounding
#print axioms A211384Rounding.skip_uniform
#print axioms A211384Rounding.skip_step
#print axioms A211384Rounding.finite_skip
