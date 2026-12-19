import A211384Track22SpaceFive

/-!
# Spacing after adjoining a sufficiently large prime to both sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


structure LowFive (n b x : Nat) : Prop where
  prior : Prior n
  odd : ¬2∣x
  third : ¬3∣x
  below : 2*(5*x)<n
  low : Q 2 (5*x)≤b

theorem LowFive.pos (h : LowFive n b x) : 0<x := by have := h.odd;omega

theorem LowFive.part (h : LowFive n b x) (hd : d∣x) : LowFive n b d := by
  have ho : ¬2∣d := fun e => h.odd (Nat.dvd_trans e hd)
  have hh := Nat.le_of_dvd h.pos hd
  have hn := h.below
  refine ⟨h.prior,ho,fun e => h.third (Nat.dvd_trans e hd),by omega,
    Nat.le_trans (h.prior.odd_divisor
      (by omega : 1<5*d) ?_ (Nat.mul_dvd_mul_left 5 hd) hn) h.low⟩
  have := h.odd
  omega

theorem LowFive.base_low (h : LowFive n b x) (hx : 1<x) : Q 2 x≤b :=
  Nat.le_trans (h.prior.scale twoPrime hx (by decide : 0<5)
    (.inr (by decide)) h.below) h.low

theorem AboveTwo.five_scale (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x q r t, LowFive n b x → IsPrime q → IsPrime r → IsPrime t → 7≤q →
      q<r → r<t → w≤t → q*t∣x → r*t∣x → 5*q<2*r := by
  obtain ⟨u,hu⟩ := hg.space_from_previous b
  obtain ⟨v,hv⟩ := hg.low_previous b
  obtain ⟨w,hw⟩ := hg.no_large_five b
  refine ⟨u+v+w+7,?_⟩
  intro n x q r t h _hq hr ht hq hl hh he hd hd'
  have h₁ := h.part hd
  have h₂ := h.part hd'
  have hi := Nat.le_mul_of_pos_left t (by omega : 0<q)
  have hj := Nat.mul_lt_mul_of_pos_right hl (by omega : 0<t)
  have hn := h₂.below
  have ho := h₂.base_low (by omega)
  have hp := hv n (r*t) h.prior (by omega) (by omega) ho (no_three_pair hr ht)
  have hm : Q 2 (5*(r*t)-1)≤b := by
    apply Nat.le_of_not_lt
    intro hc
    have := hw n r t h.prior hr ht (by omega) hh hn h₂.low
      (step_small (by omega) h₂.low hc)
    omega
  have hs := hu n _ _ h.prior (by omega : u≤q*t) hj h₂.third hn
    (h₁.base_low (by omega)) ho h₁.low h₂.low hp hm
  rw [←Nat.mul_assoc,←Nat.mul_assoc 2] at hs
  exact Nat.lt_of_mul_lt_mul_right hs

end A211384Rounding
#print axioms A211384Rounding.LowFive.part
#print axioms A211384Rounding.AboveTwo.five_scale
