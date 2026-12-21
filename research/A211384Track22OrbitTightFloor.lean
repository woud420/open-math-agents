import A211384Track22OrbitTightResidual

/-!
# Two exact floor identities at every scaled unit step in a short block
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OrbitBand.floor (h : OrbitBand k n b)
    (hl : k ≤ s*x) (hr : s*x < n) (hb : b ≤ a x) :
    (a n - 1)/a x = Q s x := by
  have hp := h.pos
  have hs := h.small
  have := term_mono hl
  have hg := gap (Nat.le_of_lt hr)
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, quot]
    omega
  rw [Nat.le_div_iff_mul_le (by omega), quot]
  omega

theorem OrbitBand.floors (h : OrbitBand k n b)
    (hl : k ≤ t*(q-1)) (hr : t*q < n) (hb : b ≤ a (q-1))
    (hq : a q = a (q-1) + 1) (hp : 1 < q) :
    ∃ d z, t ≤ z ∧ z < b ∧ a t ∣ z ∧ a t ∣ d*a (q-1)*a q ∧
      (a n-1)/(a (q-1)*a q) = d ∧ (a n-1)/a q % a (q-1) = z ∧
      (a n-1)/a (q-1) % a q = z ∧ a (t*(q-1)) + z = a (t*q) := by
  obtain ⟨d,z,hz,hw,he,ha,hf,hu,hv⟩ := h.split hl hr hb hq hp
  have ht := Nat.mul_le_mul_left t (show q-1 ≤ q by omega)
  have hx := h.floor hl (Nat.lt_of_le_of_lt ht hr) hb
  have hy := h.floor (Nat.le_trans hl ht) hr (by omega)
  have hi : z < a (q-1) := by omega
  have hj : z < a q := by omega
  refine ⟨d,z,hz,hw,he,ha,?_,?_,?_,hf⟩
  · rw [← Nat.div_div_eq_div_mul, hx, hv, Nat.add_comm, Nat.add_mul_div_right _
      _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [hy, hu, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [hx, hv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

end A211384Rounding
#print axioms A211384Rounding.OrbitBand.floor
#print axioms A211384Rounding.OrbitBand.floors
