import A211384Track22OrbitMeshOpposite

/-!
# The base value and the larger prime row cannot both be small at a predecessor loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_mesh_compare (hp : IsPrime p) (hl : 3 ≤ p)
    (he : r*x ∣ p-1) (hr : 1 < r) (hx : 0 < x) (hd : Q p (r*x) < Q p x) :
    orbitMesh p (r*x)*Q r x = Q r (p*x)*orbitMesh p x ∧
    orbitMesh p (r*x) < orbitMesh p x ∧ Q r (p*x) < Q r x := by
  have hi := Nat.dvd_trans (Nat.dvd_mul_left x r) he
  rw [orbit_mesh_side hp hl he, orbit_mesh_side hp hl hi] at hd
  have ht := Nat.lt_of_mul_lt_mul_right hd
  have ha := ratio_swap (p:=p) (r:=r) hx
  rw [orbit_mesh_side hp hl he, orbit_mesh_side hp hl hi,
    Nat.mul_right_comm (orbitMesh p (r*x)), ← Nat.mul_assoc] at ha
  have hf := Nat.eq_of_mul_eq_mul_right (positive (by omega : 0 < p)) ha
  refine ⟨hf,ht,?_⟩
  have hg := Nat.mul_lt_mul_of_pos_right ht (q_pos (by omega : 0 < r) hx)
  rw [hf, Nat.mul_comm (orbitMesh p x)] at hg
  exact Nat.lt_of_mul_lt_mul_right hg

theorem orbit_mesh_strict (hp : IsPrime p) (hl : 3 ≤ p)
    (he : r*x ∣ p-1) (hr : 1 < r) (hx : 0 < x) (hd : Q p (r*x) < Q p x)
    (ht : orbitMesh p (r*x) = 1) :
    2*Q r (p*x) ≤ Q r x ∧ orbitMesh p x ∣ Q r x := by
  obtain ⟨ha,hb,_⟩ := orbit_mesh_compare hp hl he hr hx hd
  rw [ht, Nat.one_mul] at ha
  rw [ha, Nat.mul_comm (Q r (p*x))]
  exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.dvd_mul_right ..⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_mesh_compare
#print axioms A211384Rounding.orbit_mesh_strict
