import A211384Track22FiniteSquareBinaryHeight

/-!
# A lower bound for every term of an ordered prefix
-/
namespace A211384Rounding

variable {k t m r n x y b p : ℕ}

def binaryHeight (r : ℕ) :=
  let k := Nat.log 2 r+1
  let t := Nat.log 2 k+1
  1+512*(k*t)*r

theorem binaryGridBox_height (r : ℕ) :
    binaryGridBox r≤2^binaryHeight r := by
  let k := Nat.log 2 r+1
  let t := Nat.log 2 k+1
  have hk : 1≤k := by unfold k;omega
  have ht : 1≤t := by unfold t;omega
  have h₁ := Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) r)
  have h₂ := Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) k)
  have h₃ := Nat.pow_le_pow_left (binaryGridFactor_height hk ht h₂ h₁) r
  rw [←Nat.pow_mul] at h₃
  unfold binaryHeight binaryGridBox
  dsimp only
  rw [Nat.pow_add,Nat.pow_one]
  exact Nat.mul_le_mul_left _ h₃

theorem Prior.height_lower (h : Prior n)
    (hx : 2^(binaryHeight r+1+m)≤x) (hn : x<n) : (r+1)^m≤a x := by
  have h₀ := binaryGridBox_height r
  have h₁ := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.le_add_right (binaryHeight r+1) m)) hx
  rw [Nat.pow_succ] at h₁
  obtain ⟨d,hd,hh,hv⟩ := h.binary_grid_record (r:=r) (by omega)
  have h₂ := Nat.mul_le_mul_left (2^m) (Nat.mul_le_mul_left 2 (Nat.le_trans hh h₀))
  rw [Nat.mul_comm 2 (2^binaryHeight r),←Nat.pow_succ,←Nat.pow_add,
    Nat.add_comm m] at h₂
  have h₃ := h.repeat_odd hd (by decide : 0<1) (by decide)
    (Nat.le_trans h₂ (Nat.le_trans hx (Nat.le_add_right _ d))) hn
  exact Nat.le_trans (Nat.pow_le_pow_left hv m)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega))) h₃)

theorem Prior.height_log (h : Prior n) (hx : 0<x) (hn : x<n) (r : ℕ) :
    (r+1)^(Nat.log 2 x-(binaryHeight r+1))≤a x := by
  by_cases hh : binaryHeight r+1≤Nat.log 2 x
  · exact h.height_lower (by rw [Nat.add_sub_of_le hh];exact Nat.pow_log_le_self _ hx.ne') hn
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.pow_zero]
  exact positive hx

theorem Prior.height_quotient (h : Prior n) (hp : 3≤p)
    (hx : 2^(binaryHeight r+2)≤x) (hn : p*x≤n) : r<Q p x := by
  apply h.binary_boundary hp hn
  rw [Nat.pow_add,Nat.mul_comm] at hx
  exact Nat.le_trans (Nat.mul_le_mul_left _ (binaryGridBox_height r)) hx

end A211384Rounding
#print axioms A211384Rounding.binaryGridBox_height
#print axioms A211384Rounding.Prior.height_lower
#print axioms A211384Rounding.Prior.height_log
#print axioms A211384Rounding.Prior.height_quotient
