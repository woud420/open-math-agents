import A211384Track22OffsetLSpread

/-!
# Exponential lower bounds for the two quotients from relative growth at the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem OffsetFlat.spread_strict (h : OffsetFlat z w) (hn : Prior n) (hz : 3≤z)
    (hi : 0<i) (hj : 0<j) (hs : i+j+2≤z) (hw : 576*(z*z)^5≤w) (hl : w*z<n) :
    a z^j * a (i*z) < a (z-1)^j * a ((i+j)*z) := by
  cases j with
  | zero => contradiction
  | succ j =>
    have hh := h.spread hn hz (by omega : 0<i+j) (by omega) hw hl
    have hu := Nat.mul_le_mul_left (a z) (h.spread_many hn hz hi
      (by omega : i+j+2≤z) hw hl)
    have hv := Nat.mul_lt_mul_of_pos_left hh
      (Nat.pow_pos (positive (by omega : 0<z-1)) (n:=j))
    rw [Nat.pow_succ',Nat.mul_assoc, Nat.pow_succ,Nat.mul_assoc]
    rw [Nat.mul_left_comm (a z) (a (z-1)^j)] at hu
    exact Nat.lt_of_le_of_lt hu hv

theorem offset_large_range (hz : 3≤z) (hw : 576*(z*z)^5≤w) : z≤w := by
  have h₀ := Nat.le_mul_of_pos_left z (by omega : 0<z)
  have h₁ := Nat.pow_le_pow_right (by omega : 0<z*z) (by decide : 1≤5)
  rw [Nat.pow_one] at h₁
  omega

theorem OffsetFlat.spread_exponential (h : OffsetFlat z w) (hn : Prior n)
    (hz : 3≤z) (hi : 0<i) (ho : ¬2∣i) (hs : k*i+2≤z)
    (hk : k=2 ∨ k=3) (hw : 576*(z*z)^5≤w) (hl : w*z<n) :
    a z^((k-1)*i) < a (z-1)^((k-1)*i) * Q k z := by
  have hu : i+(k-1)*i=k*i := by rw [Nat.sub_mul,Nat.one_mul];rcases hk with rfl|rfl <;> omega
  have hh := h.spread_strict hn hz hi (by rcases hk with rfl|rfl <;> omega : 0<(k-1)*i)
    (by omega) hw hl
  have hx := offset_large_range hz hw
  have he := h i hi ho (by omega)
  have hr : Q k (i*z)=Q k z := by
    rcases hk with rfl|rfl
    · exact he.1
    exact he.2
  apply Nat.lt_of_mul_lt_mul_right (a:=a (i*z))
  rw [Nat.mul_assoc,←hr,quot,←Nat.mul_assoc k,←hu]
  exact hh

theorem OffsetFlat.spread_lower (h : OffsetFlat z w) (hn : Prior n)
    (hz : 3≤z) (hi : 0<i) (ho : ¬2∣i) (hs : k*i+2≤z)
    (hk : k=2 ∨ k=3) (hw : 576*(z*z)^5≤w) (hl : w*z<n)
    (ha : r*a (z-1)≤a z) : r^((k-1)*i)<Q k z := by
  have hh := h.spread_exponential hn hz hi ho hs hk hw hl
  have hu := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left ha _) hh
  rw [Nat.mul_pow,Nat.mul_comm (a (z-1)^_)] at hu
  exact Nat.lt_of_mul_lt_mul_right hu

end A211384Rounding
#print axioms A211384Rounding.OffsetFlat.spread_strict
#print axioms A211384Rounding.offset_large_range
#print axioms A211384Rounding.OffsetFlat.spread_exponential
#print axioms A211384Rounding.OffsetFlat.spread_lower
