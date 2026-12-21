import A211384Track22FiniteOrbitCenterLcm

/-!
# The unweighted product estimate alone cannot force a meeting
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem Peak.orbit_center_obstruction (h : Peak p q z)
    (hd : ∀ r∈l, ¬2∣r ∧ r∣z) (hm : m=l.lcm id)
    (hk : 0<k) (hq : (∏ r∈l,r)^k<q) :
    Q p z^k<cofaceFree p z (z/m)^k*Q q z := by
  obtain ⟨hv,ho,hl⟩ := orbit_center_lcm_index (Nat.zero_lt_of_lt h.base) hd hm
  exact h.orbit_center_lcm_term hv ho hk (lt_of_le_of_lt (Nat.pow_le_pow_left hl k) hq)

/-- The sufficient condition in orbit_center_meeting is impossible.
The lcm of the deleted divisors already satisfies the same product budget. -/
theorem Peak.orbit_center_blocked (h : Peak p p z)
    (hd : ∀ r∈l, ¬2∣r ∧ r∣z) (hm : m=l.lcm id)
    (hp : (∏ r∈l,r)^(k+1)<p) (b : Nat) :
    Q p z^k<(cofaceFree p z (z/m)*mirrorAllowance b (p*z))^(k+1) := by
  have hh := h.orbit_center_obstruction hd hm (Nat.succ_pos k) hp
  rw [Nat.pow_succ (Q ..)] at hh
  exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right hh)
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (origin_quad_positive b (p*z))) _)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_center_obstruction
#print axioms A211384Rounding.Peak.orbit_center_blocked
