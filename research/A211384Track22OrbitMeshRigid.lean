import A211384Track22OrbitMeshBase
import A211384Track22Row

/-!
# At an exact square, each divisor of the predecessor forces a product or a strict decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OrbitTight.top_mesh (h : OrbitTight p) : orbitMesh p (p-1) = 1 := by
  have := h.large
  apply Nat.eq_of_mul_eq_mul_right (positive (by omega : 0 < p-1))
  rw [orbit_mesh_eq h.prime h.large (Nat.dvd_refl _), h.base, Nat.one_mul]

theorem orbit_mesh_side (hp : IsPrime p) (hl : 3 ≤ p) (hd : d ∣ p-1) :
    Q p d = orbitMesh p d*a p := by
  apply Nat.eq_of_mul_eq_mul_right (positive (Nat.pos_of_dvd_of_pos hd (by omega)))
  rw [quot,Nat.mul_right_comm,orbit_mesh_eq hp hl hd,quot,Nat.mul_comm p]

theorem OrbitTight.rigid_mesh (h : OrbitTight p) (hr : Prior (p*p))
    (hd : d ∣ p-1) (hs : 1 < d) : orbitMesh p d = 1 := by
  have hp := h.large
  obtain ⟨m, hm⟩ := hd
  have hv := Nat.pos_of_mul_pos_left (show 0 < d*m by omega)
  have hh : m*d = p-1 := by rw [Nat.mul_comm, ← hm]
  have hq := hr.scale h.prime hs hv (.inl (by omega)) (by
    rw [hh]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  rw [hh,orbit_mesh_side h.prime hp (Nat.dvd_refl _),h.top_mesh,
    orbit_mesh_side h.prime hp (show d ∣ p-1 from ⟨m,hm⟩)] at hq
  have := Nat.le_of_mul_le_mul_right hq (positive (by omega : 0 < p))
  have := orbit_mesh_pos h.prime hp (show d ∣ p-1 from ⟨m,hm⟩)
  omega

theorem OrbitTight.all_products (h : OrbitTight p) (hr : Prior (p*p))
    (hd : d ∣ p-1) (hs : 1 < d) : a (d*p) = a d * a p := by
  rw [← quot, ← orbit_mesh_eq h.prime h.large hd, h.rigid_mesh hr hd hs, Nat.one_mul]

end A211384Rounding
#print axioms A211384Rounding.OrbitTight.top_mesh
#print axioms A211384Rounding.orbit_mesh_side
#print axioms A211384Rounding.OrbitTight.rigid_mesh
#print axioms A211384Rounding.OrbitTight.all_products
