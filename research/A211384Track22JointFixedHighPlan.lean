import A211384Track22JointFixedSeventyShort

/-!
# Paired quotient estimates for least prime 71
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

structure HighPlan (p : Nat) : Prop where
  prime : IsPrime p
  lower : 53≤p
  upper : p≤71
  residue : p%3=2
  wide : ∀ {n x t b}, Prior n → 10000≤x → 2*(p*x)+100≤t → 2*(p*t)<n →
    Q 2 x≤b → Q 2 (p*x)≤b → Q 2 t≤b → Q 2 (p*t)≤b → Q p x^8≤b^45*Q p t^3
  short : ∀ {n y z b}, Prior n → 10000≤y → 6*y≤z → 2*z≤p*y →
    2*(p*z)<n → Q 2 y≤b → Q 2 (p*y)≤b → Q 2 z≤b → Q 2 (p*z)≤b →
    Q p y^3≤b^10*Q p z^2

theorem seventyOnePrime : IsPrime 71 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0<71) hd
  revert hd
  interval_cases d <;> decide

theorem high_plan_71 : HighPlan 71 := by
  refine ⟨seventyOnePrime,by decide,by decide,by decide,?_,?_⟩
  · intro n x t b h
    exact h.fixed_seventy_wide
  intro n y z b h
  exact h.fixed_seventy_short

theorem RangeTrial.high_short (f : RangeTrial n b p x w) (g : HighPlan p) (hy : FixedEntry p x w y)
    (hz : FixedEntry p x w z) (hf : y<z) (h₁ : 2*z≤p*y) :
    Q p y^3≤b^10*Q p z^2 := by
  obtain ⟨hc,hg,_⟩ := f.pair hy
  obtain ⟨hh,hi,hn⟩ := f.pair hz
  have hv := (hy.room f.large).1
  have h₂ := (f.class_two hy hz hf).1
  exact g.short f.before hv (by omega) h₁ hn hc hg hh hi

theorem RangeTrial.high_wide (f : RangeTrial n b p x w) (g : HighPlan p)
    (hd : FixedEntry p x w d) (ht : FixedEntry p x w t ∨ t=x)
    (h₁ : 2*(p*d)+100≤t) : Q p d^8≤b^45*Q p t^3 := by
  obtain ⟨ha,hb,_⟩ := f.pair hd
  have h₂ : Q 2 t≤b ∧ Q 2 (p*t)≤b ∧ 2*(p*t)<n := by
    rcases ht with ht|rfl
    · exact f.pair ht
    exact f.endpoint hd
  exact g.wide f.before (hd.room f.large).1 h₁ h₂.2.2 ha hb h₂.1 h₂.2.1

end A211384Rounding
#print axioms A211384Rounding.high_plan_71
#print axioms A211384Rounding.RangeTrial.high_short
#print axioms A211384Rounding.RangeTrial.high_wide
