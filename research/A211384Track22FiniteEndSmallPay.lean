import A211384Track22FiniteEndSmallTable

/-!
# Lower estimates used to bound a single modulus
-/
namespace A211384Rounding

variable {p q r s x y n d f m u v w : Nat}

theorem small_large (hd : 30≤d) (he : d≤2*u) (hf : 5*d≤6*v)
    (hu : a u*a v<d*modulus d) : 2869≤d := by
  apply Nat.le_of_not_lt
  intro hh
  have ht := of_decide_eq_true (List.all_eq_true.mp small_table_values.1 d
    (List.mem_range.mpr hh))
  have hm : modulus d∣a d := by
    rw [←multiplier_eq (by omega : 0<d)]
    exact Nat.dvd_mul_left ..
  exact Nat.not_lt_of_ge (Nat.le_trans
    (Nat.mul_le_mul_left d (Nat.le_of_dvd (positive (by omega)) hm))
    (Nat.le_trans (ht hd) (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega))))) hu

theorem Prior.small_21 (h : Prior n) (hd : 40≤d) (hn : d<n) :
    21*d≤a d := by
  by_cases hh : d<324
  · exact of_decide_eq_true (List.all_eq_true.mp small_table_values.2.1 d
      (List.mem_range.mpr hh)) hd
  have ht := Nat.mul_le_mul_right d (by omega : 21≤d)
  have := Nat.le_mul_of_pos_right (d*d) (by omega : 0<d)
  have := h.small_cube (by omega : 324≤d) hn
  omega

theorem Prior.small_7 (h : Prior n) (hd : 14≤d) (hn : d<n) :
    7*d*d≤37*a d := by
  by_cases hh : d<324
  · exact of_decide_eq_true (List.all_eq_true.mp small_table_values.2.2.1 d
      (List.mem_range.mpr hh)) hd
  have ht := Nat.mul_le_mul_right (d*d) (by omega : 7≤d)
  rw [←Nat.mul_assoc,←Nat.mul_assoc] at ht
  have := h.small_cube (by omega : 324≤d) hn
  omega

theorem Prior.small_13 (h : Prior n) (hd : 18≤d) (he : d≠20) (hn : d<n) :
    13*((d-2)*d)≤37*a d := by
  by_cases hh : d<324
  · exact of_decide_eq_true (List.all_eq_true.mp small_table_values.2.2.2 d
      (List.mem_range.mpr hh)) hd he
  have ht := Nat.mul_le_mul (by omega : 13≤d) (Nat.mul_le_mul_right d
    (Nat.sub_le d 2))
  rw [←Nat.mul_assoc d] at ht
  have := h.small_cube (by omega : 324≤d) hn
  omega

theorem Prior.small_pay (h : Prior n) (hy : 0<y) (hi : 2*(m*y)≤u)
    (ht : 192≤u) (hn : u<n) : 37*m*a y≤a u := by
  have hh := h.pack_thirtySeven (by omega : 96≤u/2) (by omega)
  have hw := Nat.mul_le_mul_right (a (u/2)) hh
  rw [quot] at hw
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (growth.scale hy m)
    (term_mono (by omega : m*y≤u/2))))
    (Nat.le_trans hw (term_mono (by omega)))

theorem small_cut (he : modulus d*a y≤a u*a v)
    (hf : f*(a u*a v)<d*modulus d) : f*a y<d := by
  have hd := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ he) hf
  rw [Nat.mul_left_comm,Nat.mul_comm d] at hd
  exact Nat.lt_of_mul_lt_mul_left hd

end A211384Rounding
#print axioms A211384Rounding.small_large
#print axioms A211384Rounding.Prior.small_21
#print axioms A211384Rounding.Prior.small_7
#print axioms A211384Rounding.Prior.small_13
#print axioms A211384Rounding.Prior.small_pay
#print axioms A211384Rounding.small_cut
