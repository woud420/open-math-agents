import A211384Track22FiniteGreedyOriginQuadAllowance

/-!
# The full family of prime deletions violates the weighted four-term inequality
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originQuadBill (p q z b d k : Nat) :=
  d^(primeRows z).card*z^k*originQuadCost b p q z

theorem origin_quad_positive (b x : Nat) : 0<originQuadD b x := Nat.pow_pos (Nat.lcmUpto_pos _)

theorem origin_quad_old (hp : IsPrime p) (hz : 1<z)
    (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z)) (b : Nat) :
    a (p*z)≤(primeRows z).lcm (originLeafD p b)*originQuadD b (p*z) := by
  rw [origin_term_recover hp hz ha hb]
  exact Nat.le_of_dvd (Nat.mul_pos (origin_leaf_positive (Nat.zero_lt_of_lt hp.large)
    (Nat.zero_lt_of_lt hz) (Finset.Subset.refl _) _) (origin_quad_positive ..))
    (origin_quad_total (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hz) b)

theorem origin_quad_base (hz : 0<z) (b : Nat) :
    (primeRows z).lcm (originLeafD 1 b) ≤ a z := by
  apply Nat.le_of_dvd (positive hz)
  apply Finset.lcm_dvd
  intro i hi
  have hv := ((prime_rows_iff hz).mp hi).1
  apply Nat.dvd_trans (origin_leaf_dvd (by decide) hv.1)
  rw [originLeaf,Nat.one_mul]
  exact divides hv.2.2

theorem origin_quad_top (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z)) (hc : a (q*z)=modulus (q*z)) (b : Nat) :
    (primeRows z).lcm (originLeafD (p*q) b) ≤ K p (q*z)*a (q*z) := by
  have hz' := Nat.zero_lt_of_lt hz
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hx : 0<K p (q*z) := by
    rw [face_new_exact hp hq hz ha hb hc]
    exact face_new_pos hp.large hq' hz' (Finset.Subset.refl _)
  apply Nat.le_of_dvd (Nat.mul_pos hx (positive (Nat.mul_pos hq' hz')))
  apply Nat.dvd_trans _ (origin_crown_bound hp hq hz ha hb hc)
  exact Finset.lcm_mono_fun (fun _ hi=>origin_leaf_dvd (Nat.mul_pos hp' hq')
    ((prime_rows_iff hz').mp hi).1.1)

theorem origin_quad_cover (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z)) (hc : a (q*z)=modulus (q*z)) (b : Nat) :
    slots p q z * ((primeRows z).lcm (originLeafD (p*q) b)*(primeRows z).lcm (originLeafD 1 b)) <
      ((primeRows z).lcm (originLeafD p b)*(primeRows z).lcm (originLeafD q b))*
        (originQuadD b (p*z)*originQuadD b (q*z)) := by
  have hz' := Nat.zero_lt_of_lt hz
  have hu := Nat.mul_lt_mul_of_pos_right (coface_price hq.large hp.large hz').1
    (Nat.mul_pos (positive hz') (positive (Nat.mul_pos (Nat.zero_lt_of_lt hq.large) hz')))
  rw [slots_swap,←Nat.mul_assoc (Q p z),quot] at hu
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (origin_quad_top hp hq hz ha hb hc b) (origin_quad_base hz' b)))
  rw [Nat.mul_right_comm (K p (q*z)),←Nat.mul_assoc,Nat.mul_assoc (slots p q z)]
  apply lt_of_lt_of_le _ (by
    convert Nat.mul_le_mul (origin_quad_old hp hz ha hb b) (origin_quad_old hq hz ha hc b) using 1 <;> ac_rfl)
  convert hu using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.origin_quad_cover
