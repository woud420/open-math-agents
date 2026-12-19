import A211384Track22JointFixedRangeGap

/-!
# Three quotient estimates for the row of large deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

structure RangePlan (p : Nat) : Prop where
  prime : IsPrime p
  lower : 53≤p
  upper : p≤71
  residue : p%3=2
  wide : ∀ {n x t b}, Prior n → 10000≤x → 2*(p*x)+100≤t → 2*(p*t)<n →
    Q 2 x≤b → Q 2 (p*x)≤b → Q 2 t≤b → Q 2 (p*t)≤b → Q p x^5≤b^26*Q p t^2
  short : ∀ {n y z b}, Prior n → 10000≤y → 6*y≤z → 6*z≤p*y →
    2*(p*z)<n → Q 2 y≤b → Q 2 (p*y)≤b → Q 2 z≤b → Q 2 (p*z)≤b →
    Q p y^8≤b^31*Q p z^5
  middle : ∀ {n y z b}, Prior n → 10000≤y → p*y≤6*z → 2*z≤p*y →
    2*(p*z)<n → Q 2 y≤b → Q 2 (p*y)≤b → Q 2 z≤b → Q 2 (p*z)≤b →
    Q p y^3≤b^10*Q p z^2

theorem fifty_range_plan (hp : IsPrime p) (hpr : p=53 ∨ p=59) : RangePlan p := by
  refine ⟨hp,by omega,by omega,by omega,?_,?_,?_⟩
  · intro n x t b h
    exact h.off_six_bound (by omega) (by omega)
  · intro n y z b h
    exact h.off_six_eight (by omega) (by omega)
  intro n y z b h
  exact h.fixed_fifty_middle hpr

theorem range_weaken (hb : 0<b) (hy : 0<y)
    (hh : y^8≤b^31*z^5) : y^3≤b^19*z^2 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 5≠0)).mp
  rw [←Nat.pow_mul,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
  apply Nat.le_trans (Nat.pow_le_pow_right hy (by decide : 3*5≤8*2))
  rw [Nat.pow_mul y]
  apply Nat.le_trans (Nat.pow_le_pow_left hh 2)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by decide))

theorem RangeTrial.short (f : RangeTrial n b p x w) (g : RangePlan p) (hy : FixedEntry p x w y)
    (hz : FixedEntry p x w z) (hf : y<z) (h₁ : 2*z≤p*y) :
    Q p y^3≤b^19*Q p z^2 := by
  obtain ⟨hc,hg,_⟩ := f.pair hy
  obtain ⟨hh,hi,hn⟩ := f.pair hz
  have hv := (hy.room f.large).1
  have h₂ := (f.class_two hy hz hf).1
  by_cases h₃ : 6*z≤p*y
  · exact range_weaken f.posb (q_pos (by have := f.lo;omega) (by omega))
      (g.short f.before hv (by omega) h₃ hn hc hg hh hi)
  exact Nat.le_trans (g.middle f.before hv (by omega) h₁ hn hc hg hh hi)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right f.posb (by decide)))

theorem RangeTrial.double (f : RangeTrial n b p x w) (g : RangePlan p)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y)
    (hz : FixedEntry p x w z) (ht : FixedEntry p x w t)
    (he : d<y) (hf : y<z) (hg : z<t)
    (h₁ : 2*z≤p*y) (h₂ : 2*t≤p*z) :
    Q p z^8≤b^31*Q p t^5 := by
  obtain ⟨hc,hj,_⟩ := f.pair hz
  obtain ⟨hh,hi,hn⟩ := f.pair ht
  exact g.short f.before (hz.room f.large).1
    (Nat.le_of_lt (f.class_two hz ht hg).1) (Nat.le_of_lt (f.inner hd hy hz ht he hf hg h₁ h₂))
    hn hc hj hh hi

theorem RangeTrial.wide (f : RangeTrial n b p x w) (g : RangePlan p)
    (hd : FixedEntry p x w d) (ht : FixedEntry p x w t ∨ t=x)
    (h₁ : 2*(p*d)+100≤t) : Q p d^5≤b^26*Q p t^2 := by
  obtain ⟨ha,hb,_⟩ := f.pair hd
  have h₂ : Q 2 t≤b ∧ Q 2 (p*t)≤b ∧ 2*(p*t)<n := by
    rcases ht with ht|rfl
    · exact f.pair ht
    exact f.endpoint hd
  exact g.wide f.before (hd.room f.large).1 h₁ h₂.2.2 ha hb h₂.1 h₂.2.1

end A211384Rounding
#print axioms A211384Rounding.fifty_range_plan
#print axioms A211384Rounding.RangeTrial.short
#print axioms A211384Rounding.RangeTrial.wide
#print axioms A211384Rounding.RangeTrial.double
