import A211384Track22InterpTieScale
import A211384Track22Near
import A211384Track22Six

/-!
# A short interval of possible composite jumps ending at every even deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieWindow (u t x : Nat) :=
  ∃ y, x-2*t<y ∧ y≤x ∧ ¬IsPrime y ∧ Q 2 y<u ∧ u≤Q 2 (y-1) ∧
    a y<u*(a y-a (y-1)) ∧ a y≤(u-1)*modulus y

theorem Prior.tie_window (h : Prior n) (ht : 1<t) (hu : u≤Q 2 t)
    (hb : 1<u) (ha : u≤a (x-2*t)) (hx : 3*t≤x) (hn : 2*x<n) (hl : Q 2 x<u) :
    TieWindow u t x := by
  obtain ⟨k,hk,ho,hi,hj⟩ := odd_above (by omega : 0<t) (by omega : 0<x-2*t)
  have hv := Nat.le_trans hu (h.scale twoPrime ht hk (.inr ho) (by omega))
  obtain ⟨y,hy,hy',h₁,h₂⟩ := first_low (by omega : u-1<Q 2 (k*t))
    (by omega : k*t≤x) (by omega)
  have hw := Nat.le_mul_of_pos_left t hk
  have hg := low_step (by omega : 3≤y) h₂ h₁
  rw [Nat.sub_add_cancel (by omega : 1≤u)] at hg
  refine ⟨y,by omega,hy',?_,by omega,by omega,hg,step_small (by omega) h₂ h₁⟩
  intro hp
  have := term_mono (by omega : x-2*t≤y)
  have := prime_step hp (by omega)
  rw [show a y-a (y-1)=1 by omega,Nat.mul_one] at hg
  omega

theorem Peak.tie_windows (h : Peak 2 q z) (wh : Widest 2 q z)
    (hz : 26≤z) (hq : 4*z≤q) (he : Q 2 z≤Q 2 (z-1))
    (hd : 1<d) (ho : ¬2∣d) (hr : z=d*x) :
    TieWindow (Q 2 z) (z-1) (q*x) := by
  have hy := Nat.pos_of_mul_pos_left (by omega : 0<d*x)
  have hh := Nat.le_mul_of_pos_right q hy
  have hv := h.tie_scale wh (by omega) hd ho hr
  have hu : 1<Q 2 z := Nat.lt_of_le_of_lt
    (q_pos (by decide : 0<2) (by omega : 0<q*x)) hv
  have hn : 2*(q*x)<2*q*z := by
    rw [Nat.mul_assoc 2 q z]
    have : x<z := by rw [hr];exact lt_index hd hy
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left this (by omega)) (by omega)
  have ha := Nat.le_mul_of_pos_right (Q 2 z) (positive (by omega : 0<z))
  rw [quot] at ha
  exact h.before.tie_window (by omega) he hu
    (Nat.le_trans ha (term_mono (by omega))) (by omega) hn hv

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_window
#print axioms A211384Rounding.Peak.tie_windows
