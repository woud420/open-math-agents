import A211384Track22JointFixedInner

/-!
# Every third gap is wide after two short gaps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem FortyTrial.outer (f : FortyTrial n b p x w)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y)
    (hz : FixedEntry p x w z) (ht : FixedEntry p x w t)
    (hu : FixedEntry p x w u) (he : d<y) (hf : y<z) (hg : z<t)
    (hr : t<u) (h₁ : 2*z≤p*y) (h₂ : 2*t≤p*z) : 2*(p*t)+100≤u := by
  have h₃ := f.inner hd hy hz ht he hf hg h₁ h₂
  have h₄ := (f.class_two hz ht hg).1
  have h₅ := (f.class_two ht hu hr).1
  have h₆ := Nat.mul_le_mul_right z f.hi
  have h₇ := Nat.mul_le_mul_right t f.hi
  have h₈ := f.class_two hz hu (by omega)
  have h₉ := Nat.mul_le_mul_right z f.lo
  rcases (f.class_two ht hu hr).2 with h|h
  · exact h
  have := f.inner hy hz ht hu hf hg hr h₂ h
  omega

theorem FortyTrial.short (f : FortyTrial n b p x w) (hy : FixedEntry p x w y)
    (hz : FixedEntry p x w z) (hf : y<z) (h₁ : 2*z≤p*y) :
    Q p y^3≤b^10*Q p z^2 := by
  obtain ⟨hc,hg,_⟩ := f.pair hy
  obtain ⟨hh,hi,hn⟩ := f.pair hz
  have hv := (hy.room f.large).1
  have h₂ := (f.class_two hy hz hf).1
  by_cases h₃ : z≤8*y
  · exact f.before.fixed_short_cube f.lo f.hi hv (by omega) h₃ hn hc hg hh hi
  exact f.before.fixed_medium_cube f.shape hv (by omega) h₁ hn hc hg hh hi

theorem FortyTrial.double (f : FortyTrial n b p x w)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y)
    (hz : FixedEntry p x w z) (ht : FixedEntry p x w t)
    (he : d<y) (hf : y<z) (hg : z<t)
    (h₁ : 2*z≤p*y) (h₂ : 2*t≤p*z) :
    Q p z^8≤b^31*Q p t^5 := by
  obtain ⟨hc,hj,_⟩ := f.pair hz
  obtain ⟨hh,hi,hn⟩ := f.pair ht
  exact f.before.fixed_short_eight f.lo f.hi (hz.room f.large).1
    (Nat.le_of_lt (f.class_two hz ht hg).1) (Nat.le_of_lt (f.inner hd hy hz ht he hf hg h₁ h₂))
    hn hc hj hh hi

theorem FortyTrial.wide (f : FortyTrial n b p x w)
    (hd : FixedEntry p x w d) (ht : FixedEntry p x w t ∨ t=x)
    (h₁ : 2*(p*d)+100≤t) : Q p d^5≤b^23*Q p t^2 := by
  obtain ⟨ha,hb,_⟩ := f.pair hd
  have h₂ : Q 2 t≤b ∧ Q 2 (p*t)≤b ∧ 2*(p*t)<n := by
    rcases ht with ht|rfl
    · exact f.pair ht
    exact f.endpoint hd
  exact f.before.fixed_wider_gap f.lo f.hi (hd.room f.large).1 h₁ h₂.2.2 ha hb h₂.1 h₂.2.1

end A211384Rounding
#print axioms A211384Rounding.FortyTrial.outer
#print axioms A211384Rounding.FortyTrial.short
#print axioms A211384Rounding.FortyTrial.double
#print axioms A211384Rounding.FortyTrial.wide
