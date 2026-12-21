import A211384Track22OrbitMeshRigid
import A211384Track22InterpPackThirtySeven

/-!
# The half-scale already forces a large rise at the penultimate product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_even_pred (hp : IsPrime p) (hl : 3 ≤ p) : 2 ∣ p-1 := by
  by_cases hh : 2 ∣ p
  · rcases hp.factors _ hh with he | he <;> omega
  omega

theorem Prior.mesh_lower (hr : Prior n) (hp : IsPrime p) (hl : 3 ≤ p)
    (hn : p*(p-1) < n) (hd : d ∣ p-1) (hs : 1 < d) :
    orbitMesh p d ≤ orbitMesh p (p-1) := by
  obtain ⟨m, hm⟩ := hd
  have hv := Nat.pos_of_mul_pos_left (show 0 < d*m by omega)
  have hh : m*d = p-1 := by rw [Nat.mul_comm, ← hm]
  have hq := hr.scale hp hs hv (.inl (by omega)) (by rw [hh];exact hn)
  rw [hh,orbit_mesh_side hp hl (Nat.dvd_refl _),
    orbit_mesh_side hp hl (show d ∣ p-1 from ⟨m,hm⟩)] at hq
  exact Nat.le_of_mul_le_mul_right hq (positive (by omega : 0 < p))

theorem Prior.mesh_thirteen (hr : Prior n) (hp : IsPrime p) (hl : 96 ≤ p)
    (hn : p*(p-1) < n) : 13 ≤ orbitMesh p (p-1) := by
  have hh := Nat.mul_le_mul_left p (show 2 ≤ p-1 by omega)
  rw [Nat.mul_comm p 2] at hh
  have ht := hr.pack_thirtySeven hl (Nat.lt_of_le_of_lt hh hn)
  have hd := orbit_even_pred hp (by omega)
  have hs := orbit_mesh_eq hp (by omega) hd
  rw [show a 2 = 3 by decide] at hs
  have := hr.mesh_lower hp (by omega) hn hd (by decide)
  omega

theorem OrbitTight.earlier_loss (h : OrbitTight p) (hl : 96 ≤ p) :
    ¬Prior (p*(p-1)+1) := by
  intro hr
  have := hr.mesh_thirteen h.prime hl (Nat.lt_succ_self _)
  rw [h.top_mesh] at this
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.mesh_thirteen
#print axioms A211384Rounding.OrbitTight.earlier_loss
