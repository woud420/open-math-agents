import A211384Track22RowScale

/-!
# Constant quotient rows with coprime starting values
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem FixedRow.iterate (h : FixedRow k x b d) (hk : 0<k) (hx : x≤d)
    (hi : k^j*x≤d) : a (k^(j+1)*x)=b^(j+1)*a x := by
  induction j with
  | zero =>
    have hh := h 1 (by decide) (by rwa [Nat.one_mul])
    rw [Nat.one_mul] at hh
    rw [Nat.pow_one,Nat.pow_one,←quot k x,hh]
  | succ j ih =>
    have hh := h (k^(j+1)) (Nat.pow_pos hk) hi
    have he := Nat.le_trans (Nat.mul_le_mul_right x
      (Nat.pow_le_pow_right hk (Nat.le_succ j))) hi
    rw [Nat.pow_succ' (m:=k) (n:=j+1),Nat.mul_assoc,←quot k _,hh,ih he,
      Nat.pow_succ' (m:=b) (n:=j+1),Nat.mul_assoc]

theorem FixedRow.factors (h : FixedRow k x b d) (hh : FixedRow k y b d)
    (hk : 0<k) (hc : Nat.Coprime (a x) (a y)) (hj : k^j*x≤d) (hi : k^j*y≤d) :
    a (k^(j+1))∣b^(j+1) := by
  have aux (u : Nat) (hu : FixedRow k u b d) (hm : k^j*u≤d) :
      a (k^(j+1))∣b^(j+1)*a u := by
    rw [←hu.iterate hk (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hk)) hm) hm]
    exact divides (Nat.dvd_mul_right ..)
  have ha := Nat.dvd_gcd (aux x h hj) (aux y hh hi)
  rwa [Nat.gcd_mul_left,hc.gcd_eq_one,Nat.mul_one] at ha

theorem offset_coprime (ht : t=k*z+1) (hr : IsPrime t) (hz : 1<z) (hk : 1<k) :
    Nat.Coprime (a z) (a t) := by
  have hv := lt_index hk (by omega : 0<z)
  have he := prime_step hr (by omega)
  rw [show t-1=k*z by omega,←quot k z,Nat.add_comm] at he
  rw [Nat.Coprime,he,Nat.gcd_add_mul_right_right]
  exact Nat.coprime_one_right _

theorem Peak.power_divides (h : Peak p q z) (hk : 1<k) (ho : ¬2∣k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*((k^j*t)*t)≤q) (hr : IsPrime t) :
    a (k^(j+1))∣(Q k z)^(j+1) := by
  have hz := h.base
  have hv := lt_index hk (by omega : 0<z)
  have ha := Nat.le_mul_of_pos_left t (Nat.pow_pos (by omega : 0<k) (n:=j))
  obtain ⟨hu,hw⟩ := h.fixed_rows hk ho ht hp hq hr ha
  exact hu.factors hw (by omega) (offset_coprime ht hr hz hk)
    (Nat.mul_le_mul_left _ (by omega)) (Nat.le_refl _)

theorem Peak.power_prime (h : Peak p q z) (hk : 1<k) (ho : ¬2∣k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*((k^j*t)*t)≤q) (hr : IsPrime t)
    (hu : IsPrime u) (hd : u∣a (k^(j+1))) : u∣Q k z := by
  have he := Nat.dvd_trans hd (h.power_divides hk ho ht hp hq hr)
  apply Classical.byContradiction
  intro hn
  have hh := (hu.coprime_of_not_dvd hn).pow_right (j+1)
  have := Nat.eq_one_of_dvd_one (hh.dvd_of_dvd_mul_left
    (by rw [Nat.mul_one];exact he : u∣Q k z^(j+1)*1))
  have := hu.large
  omega

end A211384Rounding
#print axioms A211384Rounding.FixedRow.iterate
#print axioms A211384Rounding.FixedRow.factors
#print axioms A211384Rounding.offset_coprime
#print axioms A211384Rounding.Peak.power_divides
#print axioms A211384Rounding.Peak.power_prime
