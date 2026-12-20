import A211384Track22FiniteJointLossResult

/-!
# Removing all small rows and columns at a combined polynomial cost
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointWeak (p q z b d : Nat) :=
  ∏ r∈jointFront p z,jointLow (jointRow p q z b) (·^d) 1 r

theorem joint_weak_pos (hp : 0<p) (hq : 0<q) : 0<jointWeak p q z b d :=
  Finset.prod_pos fun _ hr=>joint_low_pos (joint_row_pos hp hq hr)

theorem joint_weak_limit (hz : 0<z) : jointWeak p q z b d≤z^d := by
  apply le_trans _ (Nat.pow_le_pow_left (joint_front_bound (p:=p) hz) _)
  rw [←Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro r hr
  have hi := (Nat.mem_primeFactors.mp (joint_front_mem hr).1).1.pos
  have h := joint_low_bound (f:=jointRow p q z b) (r:=r) (g:=(·^d)) (k:=1)
    (Nat.pow_pos hi)
  rwa [Nat.pow_one] at h

theorem joint_net_mono (hp : 0<p) (hq : 0<q) (hr : r∈jointFront p z)
    (hs : s∈jointFront q z) (hb : b∣c) :
    jointNet p q z c r s∣jointNet p q z b r s := by
  have hv := joint_cell_pos hp hq (joint_front_mem hr).1 (joint_front_mem hs).1
  exact corner_restrict hv hv (Nat.dvd_refl _) hb

theorem joint_row_mono (hp : 0<p) (hq : 0<q) (hr : r∈jointFront p z) (hb : b∣c) :
    jointRow p q z c r∣jointRow p q z b r :=
  Finset.lcm_dvd fun _ hs=>Nat.dvd_trans (joint_net_mono hp hq hr hs hb) (joint_net_row hs)

theorem joint_weak_kill (hp : 0<p) (hq : 0<q) (hr : r∈jointFront p z)
    (hb : b*jointWeak p q z b d∣c) (hh : jointRow p q z b r≤r^d) :
    jointRow p q z c r=1 := by
  have hd : jointRow p q z b r∣jointWeak p q z b d :=
    Nat.dvd_trans (joint_low_dvd (g:=(·^d)) (k:=1) (r:=r) (f:=jointRow p q z b)
      (by rwa [Nat.pow_one]))
      (Finset.dvd_prod_of_mem (jointLow (jointRow p q z b) (·^d) 1) hr)
  apply Nat.eq_one_of_dvd_one
  apply Finset.lcm_dvd
  intro s hs
  have hv := joint_cell_pos hp hq (joint_front_mem hr).1 (joint_front_mem hs).1
  apply (residual_spec hv).mpr
  rw [Nat.one_mul]
  apply Nat.dvd_trans _ hb
  rw [Nat.mul_comm]
  exact (residual_spec hv).mp (Nat.dvd_trans (joint_net_row hs) hd)

theorem joint_transfer (hp : 0<p) (hq : 0<q) (hr : r∈jointFront p z)
    (hz : 1<z) (hb : b*jointWeak p q z b d∣c) (hv : z<jointRow p q z c r^k) :
    z<jointRow p q z b r^k ∧ r^d<jointRow p q z b r := by
  refine ⟨lt_of_lt_of_le hv (Nat.pow_le_pow_left (Nat.le_of_dvd (joint_row_pos hp hq hr)
    (joint_row_mono hp hq hr (Nat.dvd_trans (Nat.dvd_mul_right ..) hb))) _),?_⟩
  apply Nat.lt_of_not_ge
  intro h
  have ht := joint_weak_kill hp hq hr hb h
  rw [ht,Nat.one_pow] at hv
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_weak_limit
#print axioms A211384Rounding.joint_net_mono
#print axioms A211384Rounding.joint_row_mono
#print axioms A211384Rounding.joint_weak_kill
#print axioms A211384Rounding.joint_transfer
