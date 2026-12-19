import A211384Track22JointFixedTrial

/-!
# The residue forced by a short gap
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem FixedTrial.block_pair (f : FixedTrial n b p x w)
    (hi : i∣p*x) (hj : j∣p*x) (hh : j < p*x) (hw : 2*w ≤ i)
    (he : 14≤u) (h₁ : u∣i) (h₂ : u∣j)
    (hl : i<j) (hf : j≤6*i) : j%3=2 := by
  obtain ⟨r,rfl⟩ := h₁
  obtain ⟨s,rfl⟩ := h₂
  rw [Nat.mul_left_comm] at hf
  exact f.multiple hi hj hh hw he (Nat.lt_of_mul_lt_mul_left hl)
    (Nat.le_of_mul_le_mul_left hf (by omega))

theorem FixedTrial.class_two (f : FixedTrial n b p x w) (hd : FixedEntry p x w d)
    (hy : FixedEntry p x w y) (hl : d<y) :
    6*d<y ∧ (2*(p*d)+100≤y ∨ (2*y≤p*d ∧ (p*d)%3=2)) := by
  have hp := f.lo
  have ha := f.hi
  have hw' := f.large
  have hw := (hd.room f.large).2
  obtain ⟨q,r,t,hq,hr,hq',hr',ht,he,hf,hg⟩ := hd.1.common hy.1 f.pos hl
  have h₀ : x=r*(q*t) := by rw [hg,he,Nat.mul_comm]
  have hi := Nat.lt_of_mul_lt_mul_right (by rw [←he,←hf];exact hl : q*t<r*t)
  have hv := f.avoid q r t hq hr hq' hr' hi h₀
  have hh : t∣d := by rw [he];exact Nat.dvd_mul_left ..
  have hh' : t∣y := by rw [hf];exact Nat.dvd_mul_left ..
  have hd' := Nat.dvd_mul_left_of_dvd hd.1.dvd p
  have hy' := Nat.dvd_mul_left_of_dvd hy.1.dvd p
  have h₁ := Nat.mul_dvd_mul_left p hd.1.dvd
  have h₂ := Nat.mul_dvd_mul_left p hy.1.dvd
  have h₃ := Nat.mul_lt_mul_of_pos_left (hd.1.lt f.pos) (by omega : 0<p)
  have h₄ := Nat.mul_lt_mul_of_pos_left (hy.1.lt f.pos) (by omega : 0<p)
  have h₅ := Nat.le_mul_of_pos_left d (by omega : 0<p)
  have h₆ := Nat.le_mul_of_pos_left y (by omega : 0<p)
  have h₇ := Nat.dvd_mul_left_of_dvd hh p
  have h₈ := Nat.dvd_mul_left_of_dvd hh' p
  have hs : 6*d<y := by
    apply Nat.lt_of_not_ge
    intro hu
    have hs := f.block_pair hd' hy' (by omega) hw (by omega) hh hh' hl hu
    have ht := f.block_pair h₁ h₂ h₄ (by omega) (by omega) h₇ h₈
      (Nat.mul_lt_mul_of_pos_left hl (by omega))
      (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ hu)
    rw [Nat.mul_mod,f.res,hs] at ht
    omega
  refine ⟨hs,?_⟩
  have hne : r≠p*q := by
    intro hv
    have := hr.factors p (by rw [hv];exact Nat.dvd_mul_right ..)
    omega
  have hs' := Nat.mul_le_mul_right d ha
  by_cases h₉ : p*q<r
  · have := Nat.mul_le_mul_right t (show p*q+1≤r from h₉)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←he,←hf] at this
    have hu := f.spread _ _ h₁ hy' (by omega) (by omega)
    have hu' : 2*(p*q)<r := Nat.lt_of_mul_lt_mul_right (by
      rw [Nat.mul_assoc,Nat.mul_assoc,←he,←hf];exact hu : 2*(p*q)*t<r*t)
    have := Nat.mul_le_mul_right t (show 2*(p*q)+1≤r from hu')
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc,←he,←hf] at this
    exact .inl (by omega)
  have := Nat.mul_le_mul_right t (by omega : r+1≤p*q)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←he,←hf] at this
  exact .inr ⟨Nat.le_of_lt (f.spread _ _ hy' h₁ (by omega) (by omega)),
    f.block_pair hy' h₁ h₃ (by omega) (by omega) hh' h₇ (by omega) (by omega)⟩

end A211384Rounding
#print axioms A211384Rounding.FixedTrial.block_pair
#print axioms A211384Rounding.FixedTrial.class_two
