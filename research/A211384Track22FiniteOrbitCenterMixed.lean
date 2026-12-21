import A211384Track22FiniteOrbitCenterDescent
import A211384Track22OrbitCenterBinary

/-!
# Adding the half deletion to every family of odd divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem Peak.orbit_center_mixed (h : Peak p q (2*x))
    (hl : ∀ r∈l, ¬2∣r ∧ r∣2*x) (hk : 0<k)
    (hq : 2^k*((∏ r∈l,r)^k+1)<q) :
    (Q 2 (p*x)*(∏ r∈l,Q r (p*(2*x/r))))^k<Q q (2*x) := by
  let R := ∏ r∈l,r
  let v := 2^k*(R^k+1)
  change v<q at hq
  have hp := h.pair.left.large
  have hz := h.base
  have hu := Nat.mul_pos (by omega : 0<p) (by omega : 0<2*x)
  have hn := Nat.mul_lt_mul_of_pos_right hq hu
  rw [Nat.mul_left_comm q,←Nat.mul_assoc p q] at hn
  have hi : ¬2∣R := by
    intro hd
    obtain ⟨r,hr,hv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun r : Nat=>r)).mp hd
    exact (hl r hr).1 hv
  have hr : 0<R := by omega
  have h₀ := Nat.le_mul_of_pos_left (2*x) (by omega : 0<p)
  have hc : R^k≤v := le_trans (by omega : R^k≤R^k+1)
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have hv := lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hn
  have ha := h.before.orbit_center_product hp (by omega : 0<2*x) hl
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_self_pow hk.ne' _)) hv)
  have hb := h.before.orbit_center_stack hi (by omega : 1<p*(2*x)) hv
  have he := le_trans (Nat.pow_le_pow_left ha k) hb
  rw [Nat.mul_pow]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ he)
  have hx := lt_index hp (by omega : 0<x)
  have ht := h.before.orbit_center_binary (by omega : 1<p*x) (Nat.pow_pos (n:=k) hr)
    (show 2^k*(R^k+1)≤v from le_rfl) (by rwa [Nat.mul_left_comm 2 p])
  rw [Nat.mul_left_comm 2 p] at ht
  exact lt_of_le_of_lt (le_trans ht (many_q_mono hu hq.le)) h.symm.loss

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_center_mixed
