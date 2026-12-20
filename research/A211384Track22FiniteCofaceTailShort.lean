import A211384Track22FiniteCofaceTailRateDescent
import A211384Track22FiniteCofaceSlowGCD

/-!
# A square-root exponent for every prime on the smaller side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tail_cut_power (hp : 1<p) (hk : 0<k) (hl : 16*k^2≤Nat.log p z)
    (hr : r∈tailFront p z) : r^k<z := by
  let n := Nat.log p z
  have hh : 4*k≤Nat.sqrt n := Nat.le_sqrt.mpr (by
    rw [show 4*k*(4*k)=16*k^2 by ring]
    exact hl)
  have hv : Nat.sqrt (4*n)≤2*Nat.sqrt n+1 := by
    have ht : n<(Nat.sqrt n+1)*(Nat.sqrt n+1) := Nat.lt_succ_sqrt n
    have hu := Nat.sqrt_le (4*n)
    by_contra! hn
    have hc := Nat.mul_self_le_mul_self (by omega : 2*(Nat.sqrt n+1)≤Nat.sqrt (4*n))
    rw [show 2*(Nat.sqrt n+1)*(2*(Nat.sqrt n+1))=
      4*((Nat.sqrt n+1)*(Nat.sqrt n+1)) by ring] at hc
    omega
  obtain ⟨hz,h₁,_⟩ := Finset.mem_filter.mp hr
  have hu : (tailCut p z 4+1)*k<n := by
    have ha : tailCut p z 4+1≤3*Nat.sqrt n := by
      change Nat.sqrt (4*n)+1+1≤_
      omega
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ ha)
    rw [Nat.mul_comm 3,Nat.mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : 3*k<Nat.sqrt n)
      (by omega)) (Nat.sqrt_le n)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left h₁ _)
  rw [←Nat.pow_mul]
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right hp hu)
    (Nat.pow_log_le_self p (Nat.mem_primeFactors.mp hz).2.2)

theorem tail_cut_length (hp : 1<p) (hu : p≤2^i) (hl : i*(16*k^2)≤z.log2)
    (hz : 0<z) : 16*k^2≤Nat.log p z := by
  apply Nat.le_log_of_pow_le hp
  apply le_trans (Nat.pow_le_pow_left hu _)
  rw [←Nat.pow_mul]
  exact le_trans (Nat.pow_le_pow_right (by decide) hl) (Nat.log2_self_le hz.ne')

end A211384Rounding
#print axioms A211384Rounding.tail_cut_power
#print axioms A211384Rounding.tail_cut_length
