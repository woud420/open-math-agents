import A211384Track22OffsetLSevUnique

/-!
# Spacing and explicit margins for each seventeenfold deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem SeventeenTrial.room (h : SeventeenTrial n b x w) (hd : Removed 17 x d) : 10000≤d := by
  obtain ⟨r,hr,hn,he⟩ := id hd
  obtain ⟨i,hi,h₁,h₂,_,_⟩ := h.spare r r r
  obtain ⟨j,hj,h₃,h₄,h₅,_⟩ := h.spare r i i
  obtain ⟨k,hk,h₆,h₇,h₈,h₉⟩ := h.spare r i j
  have h₁₀ := factor_of_other hi he hr h₂
  have h₁₁ := factor_of_other hj he hr h₄
  have h₁₂ := factor_of_other hk he hr h₇
  have hl := (hi.coprime hj (by omega)).mul_dvd_of_dvd_of_dvd h₁₀ h₁₁
  have hh := ((hk.coprime hi h₈).mul_right (hk.coprime hj h₉)).mul_dvd_of_dvd_of_dvd h₁₂ hl
  have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd.dvd h.pos) hh
  have := Nat.mul_le_mul (h.big k hk h₆) (Nat.mul_le_mul (h.big i hi h₁) (h.big j hj h₃))
  omega

theorem SeventeenTrial.split (h : SeventeenTrial n b x w) (hd : Removed 17 x d) (hy : Removed 17 x y)
    (hl : d<y) : 6*d+100≤y ∧ (2*y+100≤17*d ∨ 34*d+100≤y) := by
  obtain ⟨q,r,t,hq,hr,hq',hr',ht,he,hf,hg⟩ := hd.common hy h.pos hl
  have h₁ : x=q*y := by rw [hg,he,hf];ac_rfl
  have h₂ : x=r*d := by rw [hg,Nat.mul_comm]
  have hi : Factor x q := ⟨hq,_,h₁⟩
  have hj : Factor x r := ⟨hr,_,h₂⟩
  have ha := h.big q hi hq'
  have hb := h.big r hj hr'
  obtain ⟨i,hh,hi',hk,hl',_⟩ := h.spare q r r
  obtain ⟨j,hj',hj₀,hj₁,hj₂,hj₃⟩ := h.spare q r i
  have hd' := factor_of_other hh h₂ hr hl'
  have hd'' := factor_of_other hj' h₂ hr hj₂
  rw [he] at hd' hd''
  have hh' := (hh.coprime hi hk).dvd_of_dvd_mul_left hd'
  have hh'' := (hj'.coprime hi hj₁).dvd_of_dvd_mul_left hd''
  have hd₀ := (hj'.coprime hh hj₃).mul_dvd_of_dvd_of_dvd hh'' hh'
  have := Nat.le_of_dvd ht hd₀
  have := Nat.mul_le_mul (h.big j hj' hj₀) (h.big i hh hi')
  have huu : 100≤t := by omega
  have hi₀ := Nat.lt_of_mul_lt_mul_right (by rw [←he,←hf];exact hl : q*t<r*t)
  have ht₀ := h.spread.cancel (by omega : 0<q) hi.dvd hj.dvd hi₀ (by decide : 4≤17)
    (Nat.dvd_refl _)
  have hu₀ := Nat.mul_le_mul_right t (show 6*q+1≤r from h.six hi hj hq' hr' hi₀)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←he,←hf] at hu₀
  refine ⟨by omega,?_⟩
  have hne : r≠17*q := by
    intro hr'
    have := hr.factors 17 (by rw [hr'];exact Nat.dvd_mul_right ..)
    omega
  have hi₁ := Nat.dvd_trans hy.dvd (Nat.dvd_mul_left x 17)
  have hi₂ := Nat.mul_dvd_mul_left 17 hd.dvd
  by_cases hh : 17*q<r
  · have := Nat.mul_le_mul_right t (by omega : 17*q+1≤r)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←he,←hf] at this
    have ht' := h.room hd
    have ht'' := h.spread _ _ hi₂ hi₁ (by omega) (by omega)
    have hx : 34*q<r := Nat.lt_of_mul_lt_mul_right (by
      rw [Nat.mul_assoc,←he,←hf];omega : 34*q*t<r*t)
    have := Nat.mul_le_mul_right t (by omega : 34*q+1≤r)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←he,←hf] at this
    exact .inr (by omega)
  have := Nat.mul_le_mul_right t (by omega : r+1≤17*q)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←he,←hf] at this
  have := h.spread _ _ hi₁ hi₂ (by omega) (by omega)
  have hx : 2*r<17*q := Nat.lt_of_mul_lt_mul_right (by
    rw [Nat.mul_assoc,Nat.mul_assoc 17,←he,←hf];omega : 2*r*t<17*q*t)
  have := Nat.mul_le_mul_right t (by omega : 2*r+1≤17*q)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc,←he,←hf] at this
  exact .inl (by omega)

theorem SeventeenTrial.cmp (f : SeventeenTrial n b x w)
    (h₁ : x=p*d) (h₂ : x=q*y) (hl : d<y) : q<p := by
  have hv : 0<q := Nat.pos_of_mul_pos_right (by rw [←h₂];exact f.pos : 0<q*y)
  have := Nat.mul_lt_mul_of_pos_left hl hv
  exact Nat.lt_of_mul_lt_mul_right (by omega : q*d<p*d)

theorem SeventeenTrial.ratio (f : SeventeenTrial n b x w)
    (h₁ : x=p*d) (h₂ : x=q*y) (hl : i*y≤j*d) : i*p≤j*q := by
  have hv : 0<d := Nat.pos_of_mul_pos_left (by rw [←h₁];exact f.pos : 0<p*d)
  have := Nat.mul_le_mul_left q hl
  rw [Nat.mul_left_comm,Nat.mul_left_comm q j] at this
  apply Nat.le_of_mul_le_mul_right _ hv
  rw [Nat.mul_assoc,Nat.mul_assoc j,←h₁,h₂]
  exact this

theorem SeventeenTrial.top (f : SeventeenTrial n b x w) (hd : Removed 17 x d) :
    34*d+100≤x := by
  have ht := f.room hd
  obtain ⟨r,hr,hn,he⟩ := hd
  have := Nat.mul_le_mul_right d (f.big r ⟨hr,_,he⟩ hn)
  omega

end A211384Rounding
#print axioms A211384Rounding.SeventeenTrial.room
#print axioms A211384Rounding.SeventeenTrial.split
#print axioms A211384Rounding.SeventeenTrial.cmp
#print axioms A211384Rounding.SeventeenTrial.ratio
#print axioms A211384Rounding.SeventeenTrial.top
