import A211384Track22FiniteTieBoostMass

/-!
# Any power arbitrarily close to one for a dense family of projected divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_power_reduce (hy : 0<y) (hx : 0<x)
    (hk : (2*s+1)*t≤k) (ht : 0<t) (hs : 0<s)
    (he : x^k≤y^k*(y*x)^t) : x^s ≤ y^(s+1) := by
  have hh : (2*s+1)*t=2*s*t+t := by rw [Nat.add_mul,Nat.one_mul]
  have hu : t<k := by have := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hs) ht;omega
  by_contra! hb
  have hv := Nat.pow_lt_pow_left hb (by omega : k-t≠0)
  rw [←Nat.pow_mul,←Nat.pow_mul] at hv
  have hc : x^(k-t)≤y^(k+t) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=t) hx)
    rw [←Nat.pow_add,Nat.sub_add_cancel (by omega : t≤k),Nat.pow_add, Nat.mul_assoc,←Nat.mul_pow]
    exact he
  have hw := Nat.pow_le_pow_left hc s
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm (k-t),Nat.mul_comm (k+t)] at hw
  apply Nat.not_le_of_lt hv
  exact Nat.le_trans hw (Nat.pow_le_pow_right hy (by
    rw [Nat.succ_mul,Nat.mul_sub,Nat.mul_add]
    rw [Nat.mul_assoc 2 s t] at hh
    omega))

theorem Peak.tie_close (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c) (hq : z<q)
    (hl : 0<s) (hm : (2*s+1)*(3*Nat.log 2 z-1)≤(tieCharged z).card)
    (hd : 1<d) (hh : 2*d≤q ∨ d=q ∧ 2∣z) (hh' : 2*(z-1)≤q ∨ Q 2 (z-1)≤Q 2 d) :
    Q 2 d^s ≤ Q 2 z^(s+1) := by
  have ht := Nat.log_mono_right (b:=2) hz
  rw [show Nat.log 2 26=4 by decide] at ht
  have hp := q_pos (by decide : 0<2) (by omega : 0<z)
  have hv := h.tie_weight hz hc hs hf hq
  have hw := h.tie_pay_all hd hh
  rcases Nat.le_total (Q 2 (z-1)) (Q 2 d) with ha|ha
  · exact tie_power_reduce hp (q_pos (by decide) (by omega)) hm (by omega) hl
      (Nat.le_trans hw (Nat.mul_le_mul_left _ (Nat.le_trans hv
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) _))))
  have hb : 2*(z-1)≤q ∨ Q 2 (z-1)=Q 2 d := by omega
  rcases hb with hb|hb
  · have hw' := h.tie_pay_all (by omega : 1<z-1) (.inl hb)
    exact Nat.le_trans (Nat.pow_le_pow_left ha _) (tie_power_reduce hp
      (q_pos (by decide) (by omega)) hm (by omega) hl (Nat.le_trans hw' (Nat.mul_le_mul_left _ hv)))
  rw [hb] at hv
  exact tie_power_reduce hp (q_pos (by decide) (by omega)) hm (by omega) hl
    (Nat.le_trans hw (Nat.mul_le_mul_left _ hv))

end A211384Rounding
#print axioms A211384Rounding.tie_power_reduce
#print axioms A211384Rounding.Peak.tie_close
