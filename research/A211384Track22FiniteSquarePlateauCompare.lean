import A211384Track22FiniteSquarePlateauGrid

/-!
# Multiplicative comparisons at a tripling record
-/
namespace A211384Rounding

variable {D i j t m M k B b z r w n : ℕ}

theorem TripleCap.grid_power (h : TripleCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 3 z=r) (ht : 3^t≤b) (hw : 576*b^5*z≤w)
    (hl : w<n) : a (3^t*z)=r^t*a z := by
  have h₀ := Nat.pow_pos (n:=t) (by decide : 0<3)
  have h₁ := Nat.le_pow (a:=b) (by decide : 0<5)
  have h₂ : 3^t*z≤w := Nat.le_trans (Nat.mul_le_mul_right z
    (by omega : 3^t≤576*b^5)) hw
  exact Nat.le_antisymm (h.power hz h₂)
    (hn.offset_scale_self hz (by omega) hr)

noncomputable def gridRatio (z : ℕ) (s : ℝ) (i : ℕ) := (a (i*z):ℝ)/(i:ℝ)^s

private theorem grid_compare {s : ℝ} (hz : 1<z) (hi : 0< i)
    (hj : 0<j) (hr : (3:ℝ)^s=r) :
    (a (m*z)*a (i*z)<r^t*a z*a (j*z) ∧ gridRatio z s j≤gridRatio z s i → (Q m z : ℝ)≤((3^t*j:ℕ):ℝ)^s/(i:ℝ)^s) ∧
    (r^t*a z*a (j*z)<a (m*z)*a (i*z) ∧ gridRatio z s i≤gridRatio z s j → ((3^t*j:ℕ):ℝ)^s/(i:ℝ)^s≤(Q m z : ℝ)) := by
  have h₀ : (0:ℝ)<a z := by exact_mod_cast positive (by omega : 0<z)
  have h₁ : (0:ℝ)<a (i*z) := by exact_mod_cast positive (Nat.mul_pos hi (by omega : 0<z))
  have h₂ : (0:ℝ)<(i:ℝ)^s := Real.rpow_pos_of_pos (by positivity) _
  have h₃ : (0:ℝ)<(j:ℝ)^s := Real.rpow_pos_of_pos (by positivity) _
  have h₄ : (((3^t*j:ℕ):ℝ)^s)= (r:ℝ)^t * (j:ℝ)^s := by
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity),
      ←Real.rpow_natCast_mul (by norm_num),mul_comm (t:ℝ),
      Real.rpow_mul_natCast (by norm_num),hr]
  have h₅ : (0:ℝ)<a z * (a (i*z):ℝ) := mul_pos h₀ h₁
  rw [h₄]
  constructor
  · rintro ⟨ha,hb⟩
    rw [←quot m] at ha
    have ht : ((Q m z : ℝ)*a z*a (i*z)) < (r:ℝ)^t*a z*a (j*z) := by exact_mod_cast ha
    unfold gridRatio at hb
    rw [div_le_div_iff₀ h₃ h₂] at hb
    apply (le_div_iff₀ h₂).mpr
    apply le_of_mul_le_mul_right _ h₅
    have hu := mul_le_mul_of_nonneg_left hb (show 0≤(r:ℝ)^t*a z by positivity)
    have hv := mul_le_mul_of_nonneg_right ht.le h₂.le
    linarith
  · rintro ⟨ha,hb⟩
    rw [←quot m] at ha
    have ht : (r:ℝ)^t*a z*a (j*z) < ((Q m z : ℝ)*a z*a (i*z)) := by exact_mod_cast ha
    unfold gridRatio at hb
    rw [div_le_div_iff₀ h₂ h₃] at hb
    apply (div_le_iff₀ h₂).mpr
    apply le_of_mul_le_mul_right _ h₅
    have hu := mul_le_mul_of_nonneg_left hb (show 0≤(r:ℝ)^t*a z by positivity)
    have hv := mul_le_mul_of_nonneg_right ht.le h₂.le
    linarith

end A211384Rounding
#print axioms A211384Rounding.TripleCap.grid_power
#print axioms A211384Rounding.grid_compare
