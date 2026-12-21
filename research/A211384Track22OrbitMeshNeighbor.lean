import A211384Track22OrbitMeshJump
import A211384Track22StepFive
import A211384Track22PowerBack

/-!
# A product estimate from the even member of a consecutive pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_mesh_even (h : Prior n) (hu : 0 < u) (hv : 1 < v)
    (ho : ¬2 ∣ v) (ht : 2*(u*v) < n) (hb : b ≤ Q 2 v) :
    b*(a (2*u)*a v) ≤ 3*a (2*(u*v)) := by
  have hm := h.product hu (by omega : 0 < v) (by decide : 1 < 2)
    (.inr ho) (by rw [Nat.mul_comm v, Nat.mul_left_comm]; exact ht)
  rw [Nat.mul_comm v, Nat.mul_left_comm u 2, Nat.mul_comm u 2,
    show a 2 = 3 by decide, Nat.mul_comm _ 3] at hm
  have hg := Nat.mul_le_mul_right (a v) hb
  rw [quot] at hg
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hg) hm

theorem Prior.orbit_mesh_neighbor (h : Prior n) (hx : 3 ≤ x)
    (ht : x*(x-1) < n) (hb : ∀ v, x-1 ≤ v → v ≤ x → ¬2 ∣ v → b ≤ Q 2 v) :
    b*(a x*a (x-1)) ≤ 3*a (x*(x-1)) := by
  by_cases he : 2 ∣ x
  · obtain ⟨u,hu⟩ := he
    have ho : ¬2 ∣ x-1 := by omega
    have hm := h.orbit_mesh_even (by omega : 0 < u) (by omega) ho
      (by rw [← Nat.mul_assoc, ← hu]; exact ht) (hb _ (by omega) (by omega) ho)
    rwa [← Nat.mul_assoc 2 u, ← hu] at hm
  have he' : 2 ∣ x-1 := by omega
  obtain ⟨u,hu⟩ := he'
  have hm := h.orbit_mesh_even (by omega : 0 < u) (by omega) he
    (by rw [← Nat.mul_assoc, ← hu,Nat.mul_comm]; exact ht) (hb _ (by omega) (by omega) he)
  rwa [← Nat.mul_assoc 2 u, ← hu, Nat.mul_comm (a (x-1)), Nat.mul_comm (x-1)] at hm

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_mesh_even
#print axioms A211384Rounding.Prior.orbit_mesh_neighbor
