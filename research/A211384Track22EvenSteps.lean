import A211384Track22Space

/-!
# Every pair of even indices has an extra unit of growth per two steps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem even_growth (hx : 2∣x) (hy : 2∣y) (hl : x≤y) :
    a x+3*((y-x)/2)≤a y := by
  obtain ⟨w,hw⟩ := Nat.dvd_sub hy hx
  have hh : x+2*w=y := by omega
  rw [←hh]
  clear hh hw hy hl
  induction w with
  | zero => simp
  | succ w ih =>
    have h₁ : 3∣a (x+2*w) := by
      rw [←show a 2=3 by decide]
      exact divides (Nat.dvd_add hx (Nat.dvd_mul_right ..))
    have h₂ : 3∣a (x+2*(w+1)) := by
      rw [←show a 2=3 by decide]
      exact divides (Nat.dvd_add hx (Nat.dvd_mul_right ..))
    have := gap (show x+2*w≤x+2*(w+1) by omega)
    have := Nat.le_of_dvd (show 0<a (x+2*(w+1))-a (x+2*w) by omega) (Nat.dvd_sub h₂ h₁)
    omega

theorem even_inside (hi : 1<i) (hl : i≤z) :
    a (i-1)+(z-(i-1))+(z/2-i/2)≤a z := by
  have h₁ := gap (by omega : i-1≤2*(i/2))
  have h₂ := gap (by omega : 2*(z/2)≤z)
  have h₃ := even_growth (Nat.dvd_mul_right 2 (i/2)) (Nat.dvd_mul_right 2 (z/2))
    (by omega)
  omega

theorem Crossing.distance (h : Crossing p q z) (hi : 1<i) (hl : i≤z)
    (hd : d∣a i) (hf : ¬(test p q z).fits (proposal a i d z)) :
    z/2-i/2<d := by
  obtain ⟨_,hu,hs⟩ := h.witness hi hl hd hf
  have := even_inside hi hl
  omega

theorem Crossing.one_only (h : Crossing p q z) (hi : 1<i) (hl : i≤z)
    (hf : ¬(test p q z).fits (proposal a i 1 z)) :
    i=z ∨ (2∣i ∧ i+1=z ∧ a z=a i+1) := by
  have hh := h.distance hi hl (Nat.one_dvd _) hf
  have ht := (h.witness hi hl (Nat.one_dvd _) hf).2.2
  have := gap hl
  omega

theorem Crossing.unit_grid (h : Crossing p q z) (hi : 1<i) (hl : i≤z)
    (h₁ : spaceAt p z (G p q z) i (2+(z-i)))
    (h₂ : spaceAt q z (G p q z) i (2+(z-i)))
    (h₃ : T p q z*a z≤G p q z*a (z-1)) :
    a i=a (i-1)+1 ∧ (i=z ∨ (2∣i ∧ i+1=z ∧ a z=a i+1)) := by
  obtain ⟨hf,hu⟩ := h.at_index hi hl h₁ h₂ h₃ (by decide : 0<1)
  exact ⟨hu,h.one_only hi hl hf⟩

end A211384Rounding
#print axioms A211384Rounding.even_growth
#print axioms A211384Rounding.even_inside
#print axioms A211384Rounding.Crossing.distance
#print axioms A211384Rounding.Crossing.one_only
#print axioms A211384Rounding.Crossing.unit_grid
