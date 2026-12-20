import A211384Track22FiniteSquareDilationShift

/-!
# Direct power growth of shifted doubling and every higher quotient
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


private theorem dilation_scale (hl : l=Nat.log 2 x) (hh : H=Nat.log 2 l+1) (hu : 12≤H) :
    ∃ k, k<2^H ∧ 24*H≤k ∧ 2^(k+20*H+6)≤x ∧ x<2^(k-24*H)*2^(k-24*H) := by
  have hi : 0<l := by
    by_contra! he
    rw [show l=0 by omega,Nat.log_zero_right] at hh
    omega
  have hv : 0<x := by
    by_contra! he
    rw [show x=0 by omega,Nat.log_zero_right] at hl
    omega
  have h₀ : 100*H≤2^(H-1) := by
    clear hh
    induction H,hu using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [show i+1-1=i-1+1 by omega,Nat.pow_succ]
      omega
  have h₁ : 2^(H-1)≤l := by rw [hh,Nat.add_sub_cancel];exact Nat.pow_log_le_self _ hi.ne'
  have h₂ : l<2^H := by rw [hh];exact Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨l-(20*H+6),by omega,by omega,?_,?_⟩
  · rw [show l-(20*H+6)+20*H+6=l by omega,hl]
    exact Nat.pow_log_le_self _ hv.ne'
  rw [←Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

def dilationDepth (x : ℕ) := Nat.log 2 (Nat.log 2 x)+1

theorem Prior.dilation_direct (h : Prior n)
    (hh : 12≤dilationDepth x) (hy : 2*x+8≤y) (hn : y<n) :
    x*a x^(8*(20*dilationDepth x+1))<a y^(8*(20*dilationDepth x+1)) := by
  obtain ⟨k,hk,hu,hx,hr⟩ := dilation_scale rfl rfl hh
  have h₁ := h.dilation_shift (by omega : 10≤dilationDepth x) hk hu hx hy hn
  have h₂ := Nat.mul_self_le_mul_self h₁.le
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add (a x),←Nat.pow_add (a y),show
    4*(20*dilationDepth x+1)+4*(20*dilationDepth x+1)=8*(20*dilationDepth x+1) by omega] at h₂
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hr
    (Nat.pow_pos (positive (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hx)))) h₂

theorem Prior.dilation_higher (h : Prior n) (hp : 3≤p)
    (hh : 12≤dilationDepth x) (hn : p*x≤n) :
    x<Q p x^(2*(20*dilationDepth x+1)) := by
  obtain ⟨k,hk,hu,hx,hr⟩ := dilation_scale rfl rfl hh
  have h₁ := h.dilation_quot hp hn (by omega : 10≤dilationDepth x) hk hu
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : k+20*dilationDepth x+3≤k+20*dilationDepth x+6)) hx)
  rw [Nat.mul_comm 2 (20*dilationDepth x+1),Nat.pow_mul,Nat.pow_two]
  exact Nat.lt_of_lt_of_le hr (Nat.mul_self_le_mul_self h₁.le)

end A211384Rounding
#print axioms A211384Rounding.Prior.dilation_direct
#print axioms A211384Rounding.Prior.dilation_higher
