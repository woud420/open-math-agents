import A211384Track22OrbitInsetShift
import A211384Track22Placement
import A211384Track22FivePlace

/-!
# Placing two arbitrary factors below a strict product cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_inset_box (hd : 1 < d) (hx : 4*d ≤ x) (hy : 4*d ≤ y) :
    ∃ u v, 0 < u ∧ 0 < v ∧ ¬2 ∣ u ∧ x ≤ u*d ∧ y ≤ v*d ∧
      d*(u*(v*d)) < 2*(x*y) := by
  obtain ⟨u,hu,ho,ha,hb⟩ := odd_above (by omega : 0 < d) (by omega : 0 < x)
  obtain ⟨v,hv,hc,he⟩ := ceil_mul (by omega : 0 < d) (by omega : 0 < y)
  have ht := Nat.mul_le_mul (by omega : 2*(u*d) ≤ 3*x) (by omega : 4*(v*d) ≤ 5*y)
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm 3,
    show u*d*(v*d) = d*(u*(v*d)) by ac_rfl] at ht
  have := Nat.mul_pos (by omega : 0 < x) (by omega : 0 < y)
  exact ⟨u,v,hu,hv,ho,ha,hc,by omega⟩

theorem Prior.orbit_inset_box (h : Prior n) (hd : 1 < d) (hx : 4*d ≤ x)
    (hy : 4*d ≤ y) (hn : 2*(x*y) ≤ d*n) :
    ∃ t, x ≤ t ∧ y ≤ t ∧ x*y ≤ d*t ∧ d*t < 2*(x*y) ∧
      a x*a y ≤ a t*a d := by
  obtain ⟨u,v,hu,hv,ho,ha,hc,ht⟩ := A211384Rounding.orbit_inset_box hd hx hy
  have hz := Nat.mul_le_mul ha hc
  rw [show u*d*(v*d) = d*(u*(v*d)) by ac_rfl] at hz
  have ht' : u*(v*d) < n := by
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    exact Nat.lt_of_lt_of_le ht (by omega)
  refine ⟨_,?_,?_,hz,ht,?_⟩
  · rw [Nat.mul_left_comm]
    exact Nat.le_trans ha (Nat.le_mul_of_pos_left _ hv)
  · exact Nat.le_trans hc (Nat.le_mul_of_pos_left _ hu)
  exact Nat.le_trans (Nat.mul_le_mul (term_mono ha) (term_mono hc))
    (h.product hu hv hd (.inl ho) ht')

end A211384Rounding
#print axioms A211384Rounding.orbit_inset_box
#print axioms A211384Rounding.Prior.orbit_inset_box
