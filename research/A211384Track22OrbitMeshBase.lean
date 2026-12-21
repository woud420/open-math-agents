import A211384Track22OrbitTightSpill

/-!
# Normalizing a row at every divisor of the predecessor of a prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_mesh_left (hp : IsPrime p) (hl : 3 ≤ p) (hd : d ∣ p-1) :
    a d ∣ Q d p := by
  have hh := divides (Nat.dvd_mul_right d p)
  rw [← quot, prime_step hp hl, Nat.mul_add, Nat.mul_one] at hh
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd (divides hd) _)).mpr hh

def orbitMesh (p d : Nat) := Q d p / a d

theorem orbit_mesh_eq (hp : IsPrime p) (hl : 3 ≤ p) (hd : d ∣ p-1) :
    orbitMesh p d * a d = Q d p :=
  Nat.div_mul_cancel (orbit_mesh_left hp hl hd)

theorem orbit_mesh_pos (hp : IsPrime p) (hl : 3 ≤ p) (hd : d ∣ p-1) :
    0 < orbitMesh p d := by
  have := Nat.pos_of_dvd_of_pos hd (by omega : 0 < p-1)
  apply Nat.pos_of_mul_pos_right (b := a d)
  rw [orbit_mesh_eq hp hl hd]
  exact q_pos (by omega) (by omega)

theorem OrbitTight.base (h : OrbitTight p) : Q (p-1) p = a (p-1) := by
  have he := h.window
  have hm := prime_step h.prime h.large
  apply Nat.eq_of_mul_eq_mul_right (positive (by have := h.large; omega : 0 < p))
  rw [quot]
  rw [h.eq] at he
  have ht := Nat.succ_mul (a (p-1)) (a p)
  rw [show (a (p-1)).succ = a p by omega] at ht
  omega

theorem OrbitTight.chain (h : OrbitTight p) (hd : d ∣ p-1) :
    Q d p ∣ a (p-1) := by
  have := h.large
  rw [← h.base]
  apply Nat.dvd_of_mul_dvd_mul_right (positive (by omega : 0 < p))
  rw [quot,quot]
  exact divides (Nat.mul_dvd_mul_right hd p)

end A211384Rounding
#print axioms A211384Rounding.orbit_mesh_eq
#print axioms A211384Rounding.orbit_mesh_pos
#print axioms A211384Rounding.OrbitTight.base
#print axioms A211384Rounding.OrbitTight.chain
