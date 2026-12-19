import A211384Track22OffsetLNineTrial

/-!
# Spacing and forced residues for the two orientations of a close pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem NineTrial.block_pair (f : NineTrial n b p x w)
    (hi : i∣p*x) (hj : j∣p*x) (hh : j < p*x) (hw : 2*w ≤ i)
    (he : 14≤u) (h₁ : u∣i) (h₂ : u∣j)
    (hl : i<j) (hf : j≤6*i) : j%3=2 := by
  obtain ⟨r,rfl⟩ := h₁
  obtain ⟨s,rfl⟩ := h₂
  rw [Nat.mul_left_comm] at hf
  exact f.multiple hi hj hh hw he (Nat.lt_of_mul_lt_mul_left hl)
    (Nat.le_of_mul_le_mul_left hf (by omega))

theorem NineTrial.split (f : NineTrial n b p x w) (hd : FixedEntry p x w d)
    (hy : FixedEntry p x w y) (hl : d<y) :
    2*d+100≤y ∧ (2*(p*d)+100≤y ∨ 2*y+100≤p*d) ∧
      (6*d+100≤y ∨ (y≤6*d ∧ y%3=2)) ∧ (p*d≤6*y → y<p*d → d%3=2) := by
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
  have := hq.large
  have h₉ := f.spread.cancel (by omega : 0<q)
    (show q∣x from ⟨y,by rw [h₀,hf];ac_rfl⟩) (show r∣x from ⟨_,h₀⟩)
    hi (by omega : 4≤p) (Nat.dvd_refl _)
  have h₁₀ := Nat.mul_le_mul_right t (show 2*q+1≤r from h₉)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←he,←hf] at h₁₀
  refine ⟨by omega,?_,?_,?_⟩
  · have hne : r≠p*q := by
      intro hq'
      have := hr.factors p (by rw [hq'];exact Nat.dvd_mul_right ..)
      omega
    by_cases h₁₁ : p*q<r
    · have := Nat.mul_le_mul_right t (show p*q+1≤r from h₁₁)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←he,←hf] at this
      have hu := f.spread _ _ h₁ hy' (by omega) (by omega)
      have hu' : 2*(p*q)<r := Nat.lt_of_mul_lt_mul_right (by
        rw [Nat.mul_assoc,Nat.mul_assoc,←he,←hf];exact hu : 2*(p*q)*t<r*t)
      have := Nat.mul_le_mul_right t (show 2*(p*q)+1≤r from hu')
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc,←he,←hf] at this
      exact .inl (by omega)
    have := Nat.mul_le_mul_right t (by omega : r+1≤p*q)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←he,←hf] at this
    have hu := f.spread _ _ hy' h₁ (by omega) (by omega)
    have hu' : 2*r<p*q := Nat.lt_of_mul_lt_mul_right (by
      rw [Nat.mul_assoc,Nat.mul_assoc p,←he,←hf];exact hu : 2*r*t<p*q*t)
    have := Nat.mul_le_mul_right t (show 2*r+1≤p*q from hu')
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc p,←he,←hf] at this
    exact .inr (by omega)
  · by_cases hh₁ : 6*d<y
    · have hv' : 6*q<r := Nat.lt_of_mul_lt_mul_right (by
        rw [Nat.mul_assoc,←he,←hf];omega : 6*q*t<r*t)
      have := Nat.mul_le_mul_right t (show 6*q+1≤r from hv')
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←he,←hf] at this
      exact .inl (by omega)
    exact .inr ⟨by omega,f.block_pair hd' hy' (by omega) hw (by omega) hh hh' hl (by omega)⟩
  intro h₁₁ h₁₂
  have := f.block_pair hy' h₁ h₃ (by omega) (by omega) hh' h₇ h₁₂ h₁₁
  rw [Nat.mul_mod,f.res,Nat.one_mul,Nat.mod_mod] at this
  exact this

end A211384Rounding
#print axioms A211384Rounding.NineTrial.block_pair
#print axioms A211384Rounding.NineTrial.split
