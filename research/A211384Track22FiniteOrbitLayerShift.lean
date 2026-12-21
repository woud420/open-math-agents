import A211384Track22FiniteOrbitLayerEnd

/-!
# A finite divisor cannot supply the full exceptional factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_layer_shift (b r d : ℕ) (hr : 0<r) (hd : 0<d) :
    ∃ w, ∀ n x q, Prior n → w ≤ r*x → 2*r ≤ q →
      q*x < n → b*a (q*d) < cofaceFree q (r*x) x := by
  obtain ⟨w,hw⟩ := orbit_layer_free_limit b (r*d) (Nat.mul_pos hr hd)
  refine ⟨w,?_⟩
  intro n x q h hx hq hn
  apply hw n x q (r*x) (q*d) h hx _ _ hn
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right d hq
  · exact le_of_eq (by ac_rfl)

theorem orbit_layer_excess (b r d : ℕ) (hr : 0<r) (hd : 0<d) :
    ∃ w, ∀ n x q, Prior n → w ≤ r*x → 2*r ≤ q → q*x < n →
      b < residual (cofaceFree q (r*x) x) (cofaceFree q (r*x) d) := by
  obtain ⟨w,hw⟩ := orbit_layer_shift b r d hr hd
  refine ⟨w+1,?_⟩
  intro n x q h hx hq hn
  have ht := hw n x q h (by omega) hq hn
  have hp : 0<q := by omega
  have hv := coface_free_pos (z:=r*x) hp (Nat.pos_of_mul_pos_left (by omega : 0<r*x))
  have hu : Nat.gcd (cofaceFree q (r*x) x) (cofaceFree q (r*x) d) ≤ a (q*d) :=
    Nat.le_of_dvd (positive (Nat.mul_pos hp hd)) (Nat.dvd_trans
      (Nat.gcd_dvd_right _ _) (residual_dvd _ _))
  by_contra! hl
  have he := Nat.mul_le_mul hl hu
  rw [residual_mul] at he
  exact Nat.not_lt_of_le he ht

end A211384Rounding
#print axioms A211384Rounding.orbit_layer_shift
#print axioms A211384Rounding.orbit_layer_excess
