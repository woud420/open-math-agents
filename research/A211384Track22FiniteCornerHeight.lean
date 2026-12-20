import A211384Track22FiniteCornerLive
import A211384Track22FiniteSquareBinaryHeightAsymptotic

/-!
# A variable allowance for small prime powers and polynomial cancellation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def cornerLog (z : Nat) := Nat.log 2 (z-1)
def cornerWidth (z : Nat) := Nat.log 2 (cornerLog z)+1
def cornerBits (z : Nat) := Nat.log 2 (cornerWidth z)+1
def CornerRoom (z b d : Nat) :=
  128≤cornerWidth z ∧ 4*cornerBits z+15+20*b+d≤cornerWidth z

theorem corner_log_le (hz : 3≤z) : 1≤cornerLog z ∧ cornerWidth z≤cornerLog z ∧
    z.log2≤cornerLog z+1 ∧ z≤2^(cornerLog z+1) := by
  have hh : z≤2^(cornerLog z+1) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1<2) (z-1)
    unfold cornerLog
    omega
  have hv := Nat.log2_self_le (by omega : z≠0)
  have hw := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_trans hv hh)
  have hl : 1≤cornerLog z := by
    unfold cornerLog
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  exact ⟨hl,Nat.log_lt_self 2 (by omega),hw,hh⟩

theorem Prior.corner_height (h : Prior n) (hz : 3≤z) (hn : z≤n)
    (hc : CornerRoom z b d) :
    2*(2^(10*b*(2*z.log2-1))*z^d)≤a (z-1) := by
  obtain ⟨hl,hw,hz',hx⟩ := corner_log_le hz
  obtain ⟨ht,hk⟩ := hc
  have hh := h.height_asymptotic (by omega : z-1<n) (rfl : cornerLog z=Nat.log 2 (z-1))
    (rfl : cornerWidth z=Nat.log 2 (cornerLog z)+1)
    (rfl : cornerBits z=Nat.log 2 (cornerWidth z)+1) ht
  apply Nat.le_trans _ hh
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx d)))
  rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have hv := Nat.mul_le_mul_left (10*b) (by omega : 2*z.log2-1≤2*cornerLog z+1)
  have hu := Nat.mul_le_mul_right (cornerLog z)
    (by omega : 20*b+d+2≤cornerWidth z-4*cornerBits z-13)
  apply Nat.le_trans _ hu
  nlinarith

end A211384Rounding
#print axioms A211384Rounding.corner_log_le
#print axioms A211384Rounding.Prior.corner_height
