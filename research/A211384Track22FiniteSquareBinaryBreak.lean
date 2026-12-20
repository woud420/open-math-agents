import A211384Track22FiniteSquareBinaryTwo

/-!
# An interval of exact doubling is incompatible with greedy prime steps
-/
namespace A211384Rounding

variable {z r w n k : ℕ}

def binaryGridSize (r k : ℕ) := 576*(4*(r*r+1)+1)^5 + gridCost k

def binaryGridFactor (r k : ℕ) :=
  2*(binaryGridSize r k*(r*r)+1)*binaryGridSize r k

theorem BinaryGrid.impossible (h : BinaryGrid r z w) (hn : Prior n)
    (hz : 1<z) (hk : 1≤k) (hs : r≤2^k)
    (hw : binaryGridSize r k≤w) (hl : w*z<n) : False := by
  let b := 4*(r*r+1)+1
  have hb : 2*(2*(r*r+1))*z<b*z := Nat.mul_lt_mul_of_pos_right
    (by unfold b;omega) (by omega)
  have h₀ : 576*b^5+gridCost k≤w := hw
  have hu : 1≤w := by
    have := Nat.pow_pos (by unfold b;omega : 0<b) (n:=5)
    omega
  have hr := h 1 (by decide) hu
  rw [Nat.one_mul] at hr
  have h₁ := Nat.le_mul_of_pos_left z (by omega : 0<2*(r*r+1))
  obtain ⟨p,hp,ha,hc⟩ := Nat.exists_prime_lt_and_le_two_mul (2*(r*r+1)*z) (by omega)
  rw [←Nat.mul_assoc] at hc
  have hd := h.grid_tail hn hz hr ha.le (by omega : p<b*z) (by omega) hl
  have hr' : 1≤r := by
    have := q_pos (by decide : 0<2) (by omega : 0<z)
    omega
  have hr₁ : (1:ℝ)≤r := by exact_mod_cast hr'
  have hr₀ : (0:ℝ)<r := by linarith
  have hs₀ := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hr₁
  have hs₁ : Real.logb 2 r≤k := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hr₀,Real.rpow_natCast]
    exact_mod_cast hs
  have hm := Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) hr₀
  obtain ⟨j,hj⟩ := h.grid_two hn hz hk hs₀ hs₁ hm (by omega) hl
  exact prime_not_binary_power hp (by omega) (hd.trans hj)

theorem BinaryCap.grid_break (h : BinaryCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 2 z=r) (hk : 1≤k) (hs : r≤2^k)
    (hw : binaryGridFactor r k*z≤w) (hl : 2*w<n) : False := by
  let L := binaryGridSize r k
  have h₀ : 2*(L*(r*r)+1)*(L*z)≤w := by rw [←Nat.mul_assoc];exact hw
  obtain ⟨y,hy,hh,hg⟩ := h.select hn hz hr (by omega : L*(r*r)<L*(r*r)+1) h₀ hl
  exact hg.impossible hn hy hk hs le_rfl (by omega)

end A211384Rounding
#print axioms A211384Rounding.BinaryGrid.impossible
#print axioms A211384Rounding.BinaryCap.grid_break
