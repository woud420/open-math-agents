import A211384Track22FiniteReturnLogProject

/-!
# Charging a mixture of doublings and triplings at a tie
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_log_both (h : Peak 2 q z) (hz : 26≤z)
    (hq : z^4≤q) (he : Q 2 (z-1)=Q 2 z) (hm : 4*2^m*3^t≤z^3) :
    Q 2 z^(m+1)*packCeiling z^t ≤ a q := by
  have hq' := h.pair.right.large
  have hu := Nat.le_mul_of_pos_right (2*q) (by omega : 0<z)
  have ht := Nat.mul_le_mul hm (by omega : z-1≤z)
  rw [←Nat.pow_succ] at ht
  have hl : 2^(m+1)*((3^t+1)*(z-1))≤q := by
    have hx : 0<3^t := Nat.pow_pos (by decide)
    refine Nat.le_trans ?_ (Nat.le_trans ht hq)
    rw [←Nat.mul_assoc, Nat.pow_succ',Nat.mul_comm 2 (2^m),Nat.mul_assoc (2^m)]
    apply Nat.mul_le_mul_right
    rw [Nat.mul_comm 4,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hv : 3^t*(1*(z-1))<2*q*z := by
    have hw := Nat.le_mul_of_pos_left ((3^t+1)*(z-1)) (Nat.two_pow_pos (m+1))
    rw [Nat.add_mul,Nat.one_mul] at hw hl
    rw [Nat.one_mul]
    omega
  have hp := h.before.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<z-1)
    (by decide : 0<1) hv
  rw [Nat.one_mul] at hp
  have hr := h.before.repeat_odd (by omega : 1<z-1)
    (Nat.pow_pos (by decide : 0<3) (n:=t))
    (fun hh=>(by decide : ¬2∣3) <| Nat.prime_two.dvd_of_dvd_pow hh)
    (by omega : 2^(m+1)*((3^t+1)*(z-1))≤q+(z-1)) (by omega : q<2*q*z)
  rw [he] at hr
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans ?_ hp)) hr
  exact Nat.le_trans (Nat.pow_le_pow_left (by have := (return_log_tri hz).1;omega) _)
    (Nat.le_mul_of_pos_right _ (positive (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Peak.return_log_both
