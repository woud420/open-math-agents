import A211384Track22OrbitTightFree

/-!
# A scaled step splits into full copies of the adjacent product and a short remainder
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_step_split (hu : a q = a (q-1)+1) (hp : 1 < q)
    (hd : Q t (q-1) = Q t q + d) :
    ∃ z, t ≤ z ∧ a t ∣ z ∧ a t ∣ d*a (q-1)*a q ∧
      a (t*(q-1)) + z = a (t*q) ∧
      Q t q = d*a (q-1) + z ∧ Q t (q-1) = d*a q + z := by
  have hv := gap (Nat.mul_le_mul_left t (show q-1 ≤ q by omega))
  have he : t*q = t*(q-1)+t := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le (by omega : a (t*(q-1)) ≤ a (t*q))
  have hb : a t ∣ z := by
    apply (Nat.dvd_add_iff_right (divides (Nat.dvd_mul_right t (q-1)))).mpr
    rw [← hz]
    exact divides (Nat.dvd_mul_right ..)
  have hg := hz
  rw [← quot t q, ← quot t (q-1), hd, hu, Nat.mul_add, Nat.mul_one, Nat.add_mul] at hg
  have hw : Q t q = d*a (q-1)+z := by omega
  refine ⟨z, by omega, hb, ?_, hz.symm, hw, ?_⟩
  · have hi := divides (Nat.dvd_mul_right t q)
    rw [← quot t q, hw, Nat.add_mul] at hi
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd hb _)).mpr hi
  rw [hu, Nat.mul_add, Nat.mul_one]
  omega

theorem OrbitBand.split (h : OrbitBand k n b)
    (hl : k ≤ t*(q-1)) (hr : t*q < n) (hb : b ≤ a (q-1))
    (hq : a q = a (q-1) + 1) (hp : 1 < q) :
    ∃ d z, t ≤ z ∧ z < b ∧ a t ∣ z ∧ a t ∣ d*a (q-1)*a q ∧
      a (t*(q-1)) + z = a (t*q) ∧
      Q t q = d*a (q-1) + z ∧ Q t (q-1) = d*a q + z := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (h.transfer (by omega) hl hr hb)
  obtain ⟨z, hz, he, ha, ht, hu, hv⟩ := orbit_step_split hq hp hd
  have := h.budget hl hr
  exact ⟨d,z,hz,by omega,he,ha,ht,hu,hv⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_step_split
#print axioms A211384Rounding.OrbitBand.split
