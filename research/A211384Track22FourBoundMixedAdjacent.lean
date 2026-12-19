import A211384Track22FourBoundMixedAcross

/-!
# A close ratio is separated from every other close ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem ThirteenTrial.top (f : ThirteenTrial n b x w) (hd : Removed 13 x d) :
    26*d+100≤x := by
  have ht := f.room hd
  obtain ⟨r,hr,hn,he⟩ := hd
  have := Nat.mul_le_mul_right d (f.big r ⟨hr,_,he⟩ hn)
  omega

theorem ThirteenTrial.adjacent (f : ThirteenTrial n b x w) (hd : Removed 13 x d)
    (hy : Removed 13 x y) (hz : Removed 13 x z) (hi : d<y) (hj : y<z) :
    26*d+100≤y ∨ 26*y+100≤z := by
  apply Classical.byContradiction
  intro hn
  have hl : ¬26*d+100≤y := fun he => hn (.inl he)
  have hh : ¬26*y+100≤z := fun he => hn (.inr he)
  obtain ⟨he,hu⟩ := f.split hd hy hi
  obtain ⟨he',hu'⟩ := f.split hy hz hj
  have h₀ := (f.split hd hz (Nat.lt_trans hi hj)).2
  obtain ⟨r,hr,hr',h₁⟩ := hd
  obtain ⟨q,hq,hq',h₂⟩ := hy
  obtain ⟨p,hp,hp',h₃⟩ := hz
  have hr₀ : Factor x r := ⟨hr,_,h₁⟩
  have hq₀ : Factor x q := ⟨hq,_,h₂⟩
  have hp₀ : Factor x p := ⟨hp,_,h₃⟩
  have := f.cmp h₁ h₂ hi
  have := f.cmp h₂ h₃ hj
  by_cases hs : y≤6*d
  · have := f.ratio h₁ h₂ (by omega : 1*y≤6*d)
    have ha : ThirteenClose r q := .inl ⟨by omega,by omega⟩
    by_cases hs' : 6*y<z
    · have := f.ratio h₁ h₂ (by omega : 2*y≤13*d)
      have := f.ratio h₂ h₁ (by omega : 13*d≤6*y)
      have := f.ratio h₂ h₃ (by omega : 2*z≤13*y)
      have := f.ratio h₃ h₂ (by omega : 13*y≤6*z)
      have ha : ThirteenClose q r := .inr (.inl ⟨by omega,by omega⟩)
      have hb : ThirteenClose p q := .inr (.inl ⟨by omega,by omega⟩)
      exact f.apart hq₀ hr₀ hp₀ hq₀ hq' hr' hp' hq' ha hb (by omega) (.inr (by omega)) (by omega)
    have := f.ratio h₂ h₃ (by omega : 1*z≤6*y)
    have hb : ThirteenClose q p := .inl ⟨by omega,by omega⟩
    exact f.apart hr₀ hq₀ hq₀ hp₀ hr' hq' hq' hp' ha hb (by omega) (.inl (by omega)) (by omega)
  have := f.ratio h₁ h₂ (by omega : 2*y≤13*d)
  have := f.ratio h₂ h₁ (by omega : 13*d≤6*y)
  have := f.ratio h₂ h₃ (by omega : 2*z≤13*y)
  have := f.ratio h₃ h₂ (by omega : 13*y≤6*z)
  have ha : ThirteenClose q r := .inr (.inl ⟨by omega,by omega⟩)
  have hb : ThirteenClose p q := .inr (.inl ⟨by omega,by omega⟩)
  exact f.apart hq₀ hr₀ hp₀ hq₀ hq' hr' hp' hq' ha hb (by omega) (.inr (by omega)) (by omega)

theorem ThirteenTrial.next (f : ThirteenTrial n b x w)
    (hy : Removed 13 x y) (hz : Removed 13 x z) (ht : Removed 13 x t)
    (hi : y<z) (hj : z<t) (hk : 26*z+100≤t) : 6*y≤z ∨ 78*z≤t := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,hr,hr',h₁⟩ := hy
  obtain ⟨q,hq,hq',h₂⟩ := hz
  obtain ⟨p,hp,hp',h₃⟩ := ht
  have := f.cmp h₁ h₂ hi
  have := f.cmp h₂ h₃ hj
  have := f.ratio h₁ h₂ (by omega : 1*z≤6*y)
  have := f.ratio h₃ h₂ (by omega : 26*z≤1*t)
  have := f.ratio h₂ h₃ (by omega : 1*t≤78*z)
  have ha : ThirteenClose r q := .inl ⟨by omega,by omega⟩
  have hb : ThirteenClose q p := .inr (.inr ⟨by omega,by omega⟩)
  exact f.apart ⟨hr,_,h₁⟩ ⟨hq,_,h₂⟩ ⟨hq,_,h₂⟩ ⟨hp,_,h₃⟩ hr' hq' hq' hp'
    ha hb (by omega) (.inl (by omega)) (by omega)

end A211384Rounding
#print axioms A211384Rounding.ThirteenTrial.top
#print axioms A211384Rounding.ThirteenTrial.adjacent
#print axioms A211384Rounding.ThirteenTrial.next
