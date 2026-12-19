import A211384Track22InterpShiftTwelve

/-!
# Growth at scale three from a short table and proper-divisor bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
theorem shift_three_data :
    29*a 27≤a 72 ∧ 29*a 37≤a 84 ∧ 29*a 55≤a 114 ∧
    29*a 89≤a 168 ∧ 29*a 141≤a 270 ∧
    29*(a 14*a 23)<a 142 ∧ 29*(a 23*a 23)<a 198 := by decide +kernel

theorem shift_three_table (hl : 24≤x) (hu : x<142) : 29≤Q 3 x := by
  obtain ⟨g1,g2,g3,g4,g5,_⟩ := shift_three_data
  have f {i j : Nat} (h : 29*a i≤a j) (hi : x≤i) (hj : j≤3*x) : 29≤Q 3 x := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    rw [quot]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hi)) (Nat.le_trans h (term_mono hj))
  by_cases hh : x≤27
  · exact f g1 hh (by omega)
  by_cases hh : x≤37
  · exact f g2 hh (by omega)
  by_cases hh : x≤55
  · exact f g3 hh (by omega)
  by_cases hh : x≤89
  · exact f g4 hh (by omega)
  exact f g5 (by omega) (by omega)

theorem shift_three_price (hx : 142≤x)
    (hd : ∀ d y, 1<d → x=d*y → y≤23) (hc : ¬IsPrime x) :
    29*modulus x<a x := by
  obtain ⟨r,y,hr,he,hy,hv⟩ := big_factor (by omega : 1<x) hc
  have h₁ := hd r y hr.large he
  have h₂ := hd y r hy (by rwa [Nat.mul_comm])
  have h₃ : IsPrime y := by
    apply Classical.byContradiction
    intro hf
    obtain ⟨s,z,hs,hz,hz',hm⟩ := big_factor hy hf
    have h₄ : x=s*(r*z) := by rw [he,hz,Nat.mul_left_comm]
    have h₅ := hd s (r*z) hs.large h₄
    have h₇ := Nat.le_of_mul_le_mul_right (by rwa [←hz] : s*z≤z*z) (by omega : 0<z)
    have h₈ := Nat.mul_le_mul (Nat.le_refl s) h₇
    have h₉ : s≤4 := Nat.le_of_not_lt fun ht=>by
      have := Nat.mul_le_mul ht ht
      omega
    have := Nat.mul_le_mul h₉ h₅
    omega
  have hm := semi_mod hr h₃
  rw [←he] at hm
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hm)
  by_cases hh : 198≤x
  · obtain ⟨_,_,_,_,_,_,hb⟩ := shift_three_data
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (term_mono h₂) (term_mono h₁))) (Nat.lt_of_lt_of_le hb (term_mono hh))
  have hs : r≤14 := by
    have := Nat.le_of_mul_le_mul_right (by rw [←he];exact hv : r*y≤y*y) (by omega : 0<y)
    apply Nat.le_of_not_lt
    intro ht
    have := Nat.mul_le_mul ht (by omega : 15≤y)
    omega
  obtain ⟨_,_,_,_,_,ha,_⟩ := shift_three_data
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (term_mono hs) (term_mono h₁))) (Nat.lt_of_lt_of_le ha (term_mono hx))

end A211384Rounding
#print axioms A211384Rounding.shift_three_data
#print axioms A211384Rounding.shift_three_table
#print axioms A211384Rounding.shift_three_price
