import A211384Track22OffsetLNineResidue

/-!
# Consecutive short gaps cannot occur for least primes below seventy two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem NineTrial.far (f : NineTrial n b p x w)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y) (hz : FixedEntry p x w z)
    (ht : FixedEntry p x w t ∨ t=x) (hi : d<y) (hj : y<z) (hk : z<t)
    (hu : 2*z+100≤p*y) : 2*(p*z)+100≤t := by
  rcases ht with ht|rfl
  case inr => exact f.top hz
  obtain ⟨h₁,_,h₂,h₃⟩ := f.split hy hz hj
  obtain ⟨h₄,hv|h₅,h₆,h₇⟩ := f.split hz ht hk
  · exact hv
  exfalso
  have h₈ := Nat.mul_le_mul_right y f.hi
  have h₉ := Nat.mul_le_mul_right z f.hi
  have ha := f.after hd hy hz (.inl ht) hi hj hk hu
  have hb := f.before_pair hd hy hz ht hi hj hk h₅
  have hc : p*z≤6*t → z%3=2 := fun e => h₇ e (by omega)
  have he : p*y≤6*z → y%3=2 := fun e => h₃ e (by omega)
  have hf := Nat.mul_le_mul_left p hu
  rw [Nat.mul_add,Nat.mul_left_comm p 2] at hf
  obtain ⟨_,h₁₀|h₁₀,_,h₁₁⟩ := f.split hy ht (by omega)
  · by_cases hh : t≤6*(p*y)
    · have h₁₂ := f.between_outer hd hy hz ht hi hj hk (by omega) hh
      have h₁₃ : t%3≠1 := fun e => Nat.not_lt_of_ge hh (f.one_gap hy (.inl ht) (by omega) e)
      have h₁₄ : z<12*y := by omega
      have := Nat.mul_le_mul_left p (by omega : z≤12*y)
      rw [Nat.mul_left_comm p 12] at this
      omega
    have h₁₂ : 12*y<z := by
      apply Nat.lt_of_not_ge
      intro hh'
      have := Nat.mul_le_mul_left p hh'
      rw [Nat.mul_left_comm p 12] at this
      omega
    have h₁₃ : 12*z<t := by omega
    omega
  by_cases hh : p*y≤6*t
  · have h₁₂ := f.between hd hy hz ht hi hj hk h₁₀ hh
    have h₁₃ := h₁₁ hh (by omega)
    omega
  omega

theorem NineTrial.terminate (f : NineTrial n b p x w)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y) (hz : FixedEntry p x w z)
    (ht : FixedEntry p x w t ∨ t=x) (hi : d<y) (hj : y<z) (hk : z<t)
    (hu : 2*z+100≤p*y) (hbnd : z≤6*y ∨ p*y≤6*z) : 6*(p*z)+100≤t := by
  have hr := f.after hd hy hz ht hi hj hk hu hbnd
  have := f.far hd hy hz ht hi hj hk hu
  have hv := f.one_gap hz ht (by omega) hr
  have hw : ∃ u, 100≤u ∧ u∣z ∧ u∣t := by
    rcases ht with ht|rfl
    case inr => exact ⟨z, by have := (hz.room f.large).1;omega, Nat.dvd_refl _,hz.1.dvd⟩
    obtain ⟨q,r,u,hq,hr,hq',hr',_,h₁,h₂,h₃⟩ := hz.1.common ht.1 f.pos (by omega)
    have h₄ := Nat.lt_of_mul_lt_mul_right (by rw [←h₁,←h₂];omega : q*u<r*u)
    have := f.avoid q r u hq hr hq' hr' h₄ (by rw [h₃,h₁,Nat.mul_comm])
    exact ⟨u,by omega,by rw [h₁];exact Nat.dvd_mul_left ..,by rw [h₂];exact Nat.dvd_mul_left ..⟩
  obtain ⟨u,hu',ha,hb⟩ := hw
  have hc := Nat.dvd_sub hb (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd ha p) 6)
  have hd := Nat.le_of_dvd (show 0<t-6*(p*z) by omega) hc
  omega

end A211384Rounding
#print axioms A211384Rounding.NineTrial.far
#print axioms A211384Rounding.NineTrial.terminate
