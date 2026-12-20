import A211384Track22Dyadic
import A211384Track22CofaceTallDeleted

/-!
# Saving the last skipped doubling interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.pair_binary_iter (h : Prior n) (hx : 1<x)
    (hn : r*x≤n) (hk : 2^(k+1)-2<r) (hr : 1<r) :
    Q 2 x^k*a x≤a (r*x-1) := by
  cases k with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    exact term_mono (by have := lt_index hr (by omega : 0<x);omega)
  | succ k =>
    have hw := Nat.pow_pos (n:=k) (by decide : 0<2)
    rw [Nat.pow_succ,Nat.pow_succ] at hk
    let i := 2^k*2-1
    have hi : 0<i := by unfold i;omega
    have ho : ¬2∣i := by unfold i;omega
    have hr := Nat.mul_lt_mul_of_pos_right (show 2*i<r by unfold i;omega) (by omega : 0<x)
    rw [Nat.mul_assoc] at hr
    have hn' := Nat.lt_of_lt_of_le hr hn
    have hv := lt_index (by decide : 1<2) (Nat.mul_pos hi (by omega : 0<x))
    have h₁ := h.repeat_odd hx (by decide : 0<1) (by decide) (m:=k)
      (by rw [←Nat.mul_assoc,←Nat.succ_mul, show i.succ=2^k*(1+1) by unfold i;omega];exact Nat.le_refl _) (Nat.lt_trans hv hn')
    rw [Nat.one_mul] at h₁
    have h₂ := Nat.mul_le_mul_right (a (i*x)) (h.scale twoPrime hx hi (.inr ho) hn')
    rw [quot] at h₂
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h₁)
      (Nat.le_trans h₂ (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.pair_binary_iter
