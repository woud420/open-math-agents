import A211384Track22OriginScale

/-!
# Reaching a full square for arbitrary prime pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem price_scale_square {X R : Nat} (hy : 20≤y) (hh : y<2*(j+1))
    (ha : 4*j*k*y*(y+2)^2 < (y*(y+2)+(2*y+3)*j)*R*X) :
    k*y^2<R*X := by
  have hm : 2*j+1≥y := by omega
  have hv := Nat.mul_le_mul_left y hm
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm y 2,Nat.mul_comm y j] at hv
  have hs : y*(y*(y+2)+(2*y+3)*j)≤4*j*(y+2)^2 := by
    have he := Nat.mul_le_mul_left y hv
    rw [Nat.mul_add y (2*_)] at he
    have hp := Nat.mul_le_mul_left y (by omega : 3≤j)
    rw [Nat.mul_comm y j] at hp
    have h₁ : y*(y*(y+2)+(2*y+3)*j)=y*(y*y)+2*(y*y)+y*(2*(j*y))+3*(j*y) := by grind
    have h₂ : 4*j*(y+2)^2=2*(y*(2*(j*y)))+16*(j*y)+16*j := by grind
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=(y*(y+2)+(2*y+3)*j))
  rw [show (y*(y+2)+(2*y+3)*j)*(k*y^2)=
    y*(y*(y+2)+(2*y+3)*j)*(k*y) by rw [Nat.pow_two];ac_rfl]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hs)
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_lt_of_le ha
      (Nat.le_of_eq (by ac_rfl))))

theorem Peak.price_square_left (h : Peak p q z) (hz : 27≤z)
    (hs : ridgeBound (a (p*z-1)) (a (q*z-1)) (K p z) (K q z)
      ((test p q z).first (a (z-1)+2)) (T p q z) ((test p q z).left))
    (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) (hh : a (z-1)<2*(slots p q z+1)) :
    Q p z*a (z-1)^2<Q p (q*z)*a z := by
  have hc := h.crossing (by omega)
  have hb : 0<a (z-1)+2 := by omega
  have hp := pitch_pos hc.hp (by omega : 0<z)
  obtain ⟨hl,hr,_⟩ := hc.ridge_reset hb (.inl hs) hf
  have hg : G p q z∣K p z := by rw [←reset_quotient hl];exact Nat.gcd_dvd_left ..
  let U := (test p q z).first (a (z-1)+2)
  have hu : 2*K p z≤U := by
    apply Nat.le_of_not_lt
    intro ht
    have := (h.step_first (by omega) (.inl hs) hf ht).1
    omega
  have ha : T p q z*ridgePrice (a (p*z-1)) (a (q*z-1)) (K p z) (K q z) U <
      G p q z*previousRow p q z*(U-K p z) := hs.2.1 hu
  have hx : a (p*z-1)<U*(a (z-1)+2) := step_side_above hp hb hg
  have ht : previousRow p q z≤Q p (q*z)*K q z*a z := by
    rw [←reset_quotient hr,Nat.mul_assoc (Q p (q*z)),quot,quot,←Nat.mul_assoc p q]
    exact hc.previous_bound
  rw [Nat.mul_assoc (G ..)] at ha
  have hy := step_base_size (by omega : 26≤z)
  rw [reset_quotient hl]
  exact price_scale_square (by omega) hh (price_shift_bound (positive (by
    have := lt_index hc.hp (by omega : 0<z);omega : 0<p*z-1)) (by omega) hj hx hu
    (h.row_scaled hz (.inl hs) hf hh) (area_scale hc.gpos hc.available ha) ht)

end A211384Rounding
#print axioms A211384Rounding.price_scale_square
#print axioms A211384Rounding.Peak.price_square_left
