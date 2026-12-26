import A211384Track22RecoverMarkExplicit

/-!
# An unconditional square bound at the smaller indices of a slow loss
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem SlowLoss.square (h : SlowLoss n z q) (hi : 2 < i)
    (hs : 3*i ≤ (2*z+2)/3) :
    Q 2 i ^ 2 < 4*Q 2 z := by
  have hz := h.high
  have hu := h.wide
  have hn := h.first.binary.1
  have ha := h.first.slow_short h.prime (by omega) h.wide h.drop le_rfl (by omega)
  have hb := h.first.lower (by decide : 2 ≤ 2) hi hs (by omega)
  have hc := h.first.lower (by decide : 2 ≤ 2) hi
    (by omega : 3*i ≤ 2*((2*z+2)/3)) (by omega)
  rw [sq]
  exact (Nat.mul_le_mul (Nat.le_of_succ_le hb) (Nat.le_of_succ_le hc)).trans_lt ha

theorem SlowLoss.root (h : SlowLoss n z q) (hi : 2 < i)
    (hs : 3*i ≤ (2*z+2)/3) :
    Q 2 i ≤ Nat.sqrt (4*Q 2 z) :=
  Nat.le_sqrt.mpr (by rw [←sq]; exact (h.square hi hs).le)

theorem SlowLoss.root_rises (h : SlowLoss n z q) :
    #((Ioc 2 (((2*z+2)/3)/3)).filter fun i => Q 2 (i-1) < Q 2 i) ≤
      markExp (3*z) (Nat.sqrt (4*Q 2 z)) := by
  refine mark_rises (f:=fun i => i-1) (g:=id) (k:=2) (by decide) ?_ ?_
  · intro i hi
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
    exact ⟨by omega,by change i-1 < i;omega,by change 2*i ≤ 3*z;omega,h.root (i:=i) hl (by omega)⟩
  · intro i _ j _ hij
    change i ≤ j-1
    omega

theorem jump_transfer (ht : 2 ≤ t) (hs : 2*t-1 ≤ s) (hl : s ≤ 2*t)
    (hf : Q 2 t ≤ Q 2 (t-1)) (hu : a (s-1) < u*(a s-a (s-1))) :
    a (t-1) < u*(a t-a (t-1)) := by
  have hh := Nat.mul_le_mul_right (a (t-1)) hf
  rw [quot] at hh
  have hv := term_mono hl
  have hg := term_mono (by omega : 2*(t-1) ≤ s-1)
  have he : a s-a (s-1) ≤ Q 2 t*(a t-a (t-1)) := by
    rw [Nat.mul_sub,quot];omega
  have hh' := (hh.trans hg).trans_lt (hu.trans_le (Nat.mul_le_mul_left u he))
  rw [Nat.mul_left_comm u] at hh'
  exact Nat.lt_of_mul_lt_mul_left hh'

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.SlowLoss.square
#print axioms A211384Rounding.LastFall.SlowLoss.root
#print axioms A211384Rounding.LastFall.SlowLoss.root_rises
#print axioms A211384Rounding.LastFall.jump_transfer
