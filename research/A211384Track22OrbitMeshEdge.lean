import A211384Track22OrbitMeshDrop

/-!
# Finding the loss on a prescribed divisor chain, with a prescribed threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_mesh_edge (f : Nat → Nat) (hd : d ∣ z) (hh : b ≤ f d) (hl : f z < b)
    (hz : 0 < z) :
    ∃ r x, IsPrime r ∧ d ∣ x ∧ r*x ∣ z ∧ b ≤ f x ∧ f (r*x) < b := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    obtain ⟨m, hm⟩ := hd
    have ht := Nat.pos_of_mul_pos_left (show 0 < d*m by omega)
    have hg : 1 < m := by
      by_cases he : m=1
      · rw [he,Nat.mul_one] at hm
        subst z
        omega
      omega
    obtain ⟨r,hr,v,hv⟩ := prime_factor hg
    have hy : z = r*(d*v) := by rw [hm,hv,Nat.mul_left_comm]
    have hi := Nat.pos_of_mul_pos_left (show 0 < r*(d*v) by omega)
    by_cases hs : b ≤ f (d*v)
    · exact ⟨r,d*v,hr,Nat.dvd_mul_right ..,hy ▸ Nat.dvd_refl _,hs,by rw [← hy];exact hl⟩
    have hn : d*v < z := by rw [hy];exact lt_index hr.large hi
    obtain ⟨s,x,hs',he,hu,hw,ha⟩ := ih _ hn (Nat.dvd_mul_right ..) (by omega) hi
    exact ⟨s,x,hs',he,Nat.dvd_trans hu (by rw [hy];exact Nat.dvd_mul_left ..),hw,ha⟩

theorem orbit_mesh_loss (hp : IsPrime p) (hl : 3 ≤ p)
    (hd : d ∣ p-1) (hh : b ≤ orbitMesh p d) (hu : orbitMesh p (p-1) < b) :
    ∃ r x, IsPrime r ∧ d ∣ x ∧ r*x ∣ p-1 ∧
      Q p (r*x) < b*a p ∧ b*a p ≤ Q p x ∧ Q p (r*x)+a p ≤ Q p x := by
  obtain ⟨r,x,hr,hx,he,hg,hs⟩ :=
    orbit_mesh_edge _ hd hh hu (by omega)
  have hi := Nat.dvd_trans (Nat.dvd_mul_left x r) he
  refine ⟨r,x,hr,hx,he,?_⟩
  rw [orbit_mesh_side hp hl he,orbit_mesh_side hp hl hi, ← Nat.succ_mul]
  exact ⟨Nat.mul_lt_mul_of_pos_right hs (positive (by omega)),Nat.mul_le_mul_right _ hg,
    Nat.mul_le_mul_right _ (by omega)⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_mesh_edge
#print axioms A211384Rounding.orbit_mesh_loss
