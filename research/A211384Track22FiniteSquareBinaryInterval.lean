import A211384Track22FiniteSquareBinaryOrder

/-!
# Filling the interval between the multiples of a record index

The cost of forcing Q₂(x)=r in a window of size b·z is O(b⁵z).
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

private theorem binary_grid_bound (hw : 576*b^5≤w) : b≤w := by
  have := Nat.le_pow (a:=b) (by decide : 0<5)
  omega

theorem BinaryGrid.grid_propagate (h : BinaryGrid r z w) (hn : Prior n)
    (hz : 1<z) (hr : Q 2 z=r) (hi : 0< i) (hb : i+1≤b)
    (hw : 576*b^5≤w) (hl : w*z<n)
    (hk : a (i*z)≤r*(a ((i+1)*z)-a (i*z))) (hj : 0<j) (hu : j≤ i) :
    a (j*z)≤r*(a ((j+1)*z)-a (j*z)) := by
  by_cases he : j=i
  · exact he.symm ▸ hk
  have hp : (i+1)*j<(j+1)*i := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul,Nat.mul_comm i j]
    omega
  have hg := h.grid_order hn hz (by omega) hj (by omega) hi
    hb (by omega) (by omega) (by omega) hp hw hl
  have hh := Nat.mul_le_mul_right (a (j*z)) hk
  have hr' := q_pos (by decide : 0<2) (by omega : 0<z)
  have hv := Nat.mul_lt_mul_of_pos_left hg (by omega : 0<r)
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hi (by omega : 0<z)))
  rw [Nat.mul_sub,Nat.sub_mul]
  rw [Nat.mul_sub,Nat.sub_mul] at hh
  rw [←Nat.mul_assoc,←Nat.mul_assoc r] at hv
  rw [Nat.mul_right_comm r (a (i*z)),Nat.mul_comm (a (i*z)) (a (j*z))] at hh
  omega

theorem BinaryGrid.grid_summation (h : BinaryGrid r z w) (hn : Prior n)
    (hz : 1<z) (hr : Q 2 z=r) (hi : 0< i) (hb : i+1≤b)
    (hw : 576*b^5≤w) (hl : w*z<n) (hk : a (i*z)≤r*(a ((i+1)*z)-a (i*z)))
    (hj : 0<j) (hu : j+k≤ i+1) :
    k*a (j*z) ≤ r*(a ((j+k)*z)-a (j*z)) := by
  induction k with
  | zero => rw [Nat.zero_mul];exact Nat.zero_le _
  | succ k ih =>
    have ha := h.grid_propagate hn hz hr hi hb hw hl hk (by omega : 0<j+k) (by omega)
    have hx := ih (by omega)
    have ht := term_mono (Nat.mul_le_mul_right z (by omega : j≤j+k))
    have hm := Nat.mul_le_mul_left r ht
    have hv := Nat.mul_le_mul_left r
      (term_mono (Nat.mul_le_mul_right z (by omega : j+k≤j+k+1)))
    rw [Nat.mul_sub] at ha hx
    rw [Nat.mul_sub,Nat.succ_mul,show j+(k+1)=j+k+1 by omega]
    omega

theorem BinaryGrid.grid_small_gap (h : BinaryGrid r z w) (hn : Prior n)
    (hz : 1<z) (hr : Q 2 z=r) (hi : 2*(r*r+1)≤ i) (hb : i+1≤b)
    (hw : 576*b^5≤w) (hl : w*z<n) :
    r*(a ((i+1)*z)-a (i*z))<a (i*z) := by
  apply Nat.lt_of_not_ge
  intro hk
  let j := r*r+1
  have hj : 0<j := by unfold j;omega
  have hu : j+j≤ i+1 := by unfold j;omega
  have hs := h.grid_summation hn hz hr (by omega) hb hw hl hk hj hu
  have he := h j hj (Nat.le_trans (by omega : j≤b) (binary_grid_bound hw))
  have h₂ := Nat.mul_le_mul_right z (by omega : j+j≤2*j)
  rw [Nat.mul_assoc] at h₂
  have hv := term_mono h₂
  rw [←quot 2,he] at hv
  have hp := positive (Nat.mul_pos hj (by omega : 0<z))
  have hx := Nat.le_trans hs (Nat.mul_le_mul_left r
    (Nat.le_trans (Nat.sub_le _ _) hv))
  rw [←Nat.mul_assoc r r] at hx
  have := Nat.le_of_mul_le_mul_right hx hp
  unfold j at this
  omega

theorem BinaryGrid.grid_tail (h : BinaryGrid r z w) (hn : Prior n)
    (hz : 1<z) (hr : Q 2 z=r) (hx : 2*(r*r+1)*z≤x) (hb : x<b*z)
    (hw : 576*b^5≤w) (hl : w*z<n) : Q 2 x=r := by
  let i := x/z
  have hi : 2*(r*r+1)≤ i := (Nat.le_div_iff_mul_le (by omega : 0<z)).mpr hx
  have h₀ : i*z≤x := Nat.div_mul_le_self _ _
  have h₁ : x≤(i+1)*z := Nat.le_of_lt (by rw [Nat.mul_comm];exact Nat.lt_mul_div_succ x (by omega))
  have h₂ : i+1≤b := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h₀ hb)
  exact offset_squeeze h₀ h₁
    (h i (by omega) (Nat.le_trans (by omega : i≤b) (binary_grid_bound hw)))
    (h (i+1) (by omega) (Nat.le_trans h₂ (binary_grid_bound hw)))
    (h.grid_small_gap hn hz hr hi h₂ hw hl)

end A211384Rounding
#print axioms A211384Rounding.BinaryGrid.grid_small_gap
#print axioms A211384Rounding.BinaryGrid.grid_tail
