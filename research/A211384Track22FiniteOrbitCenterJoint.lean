import A211384Track22FiniteOrbitCenterProduct
import A211384Track22OrbitCenterStack

/-!
# The whole product fits below the loss at the opposite side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem Peak.orbit_center_joint (h : Peak p q z)
    (hl : ∀ r∈l, ¬2∣r ∧ r∣z) (hk : 0<k) (hq : (∏ r∈l,r)^k<q) :
    (∏ r∈l,Q r (p*(z/r)))^k<Q q z := by
  have hp := h.pair.left.large
  have hz := h.base
  have hu := Nat.mul_pos (by omega : 0<p) (by omega : 0<z)
  have hn := Nat.mul_lt_mul_of_pos_right hq hu
  rw [Nat.mul_left_comm q,←Nat.mul_assoc p q] at hn
  have hi : ¬2∣(∏ r∈l,r) := by
    intro hd
    obtain ⟨r,hr,hv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun r : Nat=>r)).mp hd
    exact (hl r hr).1 hv
  have h₀ := Nat.le_mul_of_pos_left z (by omega : 0<p)
  have ha := h.before.orbit_center_product hp (by omega : 0<z) hl
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_self_pow hk.ne' _)) hn)
  have hb := h.before.orbit_center_stack hi (by omega : 1<p*z) hn
  exact lt_of_le_of_lt (le_trans (Nat.pow_le_pow_left ha k)
    (le_trans hb (many_q_mono hu hq.le))) h.symm.loss

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_center_joint
