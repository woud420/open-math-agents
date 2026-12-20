import A211384Track22FiniteSquareDilationHeight

/-!
# A square logarithm lower bound up to one iterated logarithm
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


private theorem dilation_room (hh : 12≤H) (hl : 2^(H-1)≤l) :
    140*H≤l := by
  suffices 140*H≤2^(H-1) by omega
  clear hl
  induction H,hh using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [show i+1-1=i-1+1 by omega,Nat.pow_succ]
    omega

theorem Prior.dilation_growth (h : Prior n)
    (hn : x<n) (hl : 2^(H-1)≤l) (hu : l<2^H) (hh : 12≤H) (hx : 2^l≤x) :
    2^(l^2)≤a x^(352*H) := by
  have hi := dilation_room (by omega : 12≤H) hl
  let k := l/2
  let m := l/3
  have hk : 24*H≤k ∧ k<2^H ∧ k+20*H+2+m≤l ∧
      l≤4*(k-24*H) ∧ l≤4*m := by unfold k m;omega
  have h₁ := h.dilation_height hn (by omega : 10≤H) hk.2.1 hk.1
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) hk.2.2.1) hx)
  have h₂ := Nat.pow_le_pow_left h₁ 16
  rw [←Nat.pow_mul,←Nat.pow_mul] at h₂
  have h₃ : l^2≤(k-24*H)*m*16 := by
    have := Nat.mul_le_mul hk.2.2.2.1 hk.2.2.2.2
    linarith
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h₃)
    (Nat.le_trans h₂ (Nat.pow_le_pow_right (positive
      (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hx)) (by omega)))

theorem Prior.dilation_log (h : Prior n) (hn : x<n)
    (hl : l=Nat.log 2 x) (hh : H=Nat.log 2 l+1) (hu : 12≤H) :
    2^(l^2)≤a x^(352*H) := by
  have hi : 0<l := by
    by_contra! he
    rw [show l=0 by omega,Nat.log_zero_right] at hh
    omega
  have hv : 0<x := by
    by_contra! he
    rw [show x=0 by omega,Nat.log_zero_right] at hl
    omega
  exact h.dilation_growth hn (by rw [hh,Nat.add_sub_cancel];exact Nat.pow_log_le_self _ hi.ne')
    (by rw [hh];exact Nat.lt_pow_succ_log_self (by decide) _) hu (by
      rw [hl];exact Nat.pow_log_le_self _ hv.ne')

end A211384Rounding
#print axioms A211384Rounding.Prior.dilation_growth
#print axioms A211384Rounding.Prior.dilation_log
