import A211384Track22FiniteSquareDilationBands

/-!
# Paying for changes after a short rational dilation
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


def ratioHeavy (N W M k R : ℕ) :=
  (Icc 3 N).filter fun p=>
    2*a (k*p/M-1)^R≤a (k*p/M)^R ∧ k*p/M≤W

theorem ratio_count (hm : 0<M) (hk : M≤k) :
    #(ratioHeavy N W M k R)≤R*Nat.log 2 (a W)+R := by
  apply dilation_count (f:=fun p=>k*p/M-1) (g:=fun p=>k*p/M)
  · intro p hp
    obtain ⟨hp,hh,hk'⟩ := mem_filter.mp hp
    have := (Nat.le_div_iff_mul_le hm).mpr (Nat.le_trans
      (Nat.le_of_eq (Nat.mul_comm p M)) (Nat.mul_le_mul_right _ hk))
    have := (mem_Icc.mp hp).1
    exact ⟨by omega,hk',hh⟩
  intro p _ q _ hh
  have ha := Nat.mul_le_mul_left k (show p+1≤q from hh)
  have hb := Nat.div_mul_le_self (k*p) M
  rw [Nat.mul_succ] at ha
  have hc : k*p/M+1≤k*q/M :=
    (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.succ_mul];omega)
  exact Nat.le_sub_one_of_lt hc

def ratioUnion (N W M R : ℕ) :=
  (Icc M (2*M)).biUnion fun k=>ratioHeavy N W M k R

theorem ratio_union_count (hm : 0<M) :
    #(ratioUnion N W M R)≤2*M*(R*Nat.log 2 (a W)+R) := by
  have := card_biUnion_le_card_mul (Icc M (2*M)) (fun k=>ratioHeavy N W M k R)
    (R*Nat.log 2 (a W)+R) (fun k hk=>ratio_count hm (mem_Icc.mp hk).1)
  refine Nat.le_trans this (Nat.mul_le_mul_right _ ?_)
  rw [Nat.card_Icc]
  omega

theorem match_index (hm : 0<M) (hj : 37≤J) (hp : p≤N)
    (hk : J*k≤J*M+36*M) (hd : 36*N≤J*d)
    (ht : t%12=9) (hy : k*(p-1)≤M*(t-1)) (hx : M*t≤k*p) :
    k<2*M ∧ t=k*p/M ∧ t≤p+d := by
  have hk' : k<2*M := by
    apply Nat.lt_of_mul_lt_mul_left (a:=J)
    have := Nat.mul_le_mul_right M hj
    linarith
  refine ⟨hk',Nat.le_antisymm ((Nat.le_div_iff_mul_le hm).mpr (by rwa [Nat.mul_comm])) ?_,?_⟩
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one] at hy
    have := Nat.le_mul_of_pos_right M (by omega : 0<t)
    rw [Nat.succ_mul,Nat.mul_comm t M]
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0<J) hm)
  have := Nat.mul_le_mul_right p hk
  have := Nat.mul_le_mul_left J hx
  have := Nat.mul_le_mul_left M (Nat.le_trans (Nat.mul_le_mul_left 36 hp) hd)
  linarith

end A211384Rounding
#print axioms A211384Rounding.ratio_union_count
#print axioms A211384Rounding.match_index
