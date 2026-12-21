import A211384Track22OrbitMeshEdge

/-!
# Choosing the even neighbor whose half is odd
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_mesh_flank (hp : IsPrime p) (hl : 5 ≤ p) :
    ∃ j, 1 < j ∧ ¬2 ∣ j ∧ (2*j = p-1 ∨ 2*j = p+1) := by
  have := orbit_even_pred hp (by omega)
  by_cases hs : p % 4 = 3
  · exact ⟨(p-1)/2,by omega,by omega,Or.inl (by omega)⟩
  exact ⟨(p+1)/2,by omega,by omega,Or.inr (by omega)⟩

theorem orbit_mesh_flank_top (hl : 3 ≤ p) (he : 2*j = p-1 ∨ 2*j = p+1) :
    (p-1)*(2*j) < p*p := by
  have hv := Nat.mul_le_mul_left (p-1) (show 2*j ≤ p+1 by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul p 1 p,Nat.one_mul] at hv
  have := Nat.le_mul_of_pos_right p (by omega : 0 < p)
  omega

theorem OrbitTight.flank_bound (h : OrbitTight p) (he : 2*j = p-1 ∨ 2*j = p+1) :
    Q (p-1) (2*j) ≤ a (p-1)+2 := by
  have hp := h.large
  have hg := gap (Nat.le_of_lt (orbit_mesh_flank_top hp he))
  have hu := prime_step h.prime hp
  have hx : a p*a p = (a (p-1)+2)*a (p-1)+1 := by
    rw [hu,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.add_mul]
    omega
  rw [h.eq,hx,← quot] at hg
  have hv := Nat.mul_le_mul_left (Q (p-1) (2*j)) (term_mono (by omega : p-1 ≤ 2*j))
  have := orbit_mesh_flank_top hp he
  exact Nat.le_of_mul_le_mul_right (by omega)
    (positive (by omega : 0 < p-1))

end A211384Rounding
#print axioms A211384Rounding.orbit_mesh_flank
#print axioms A211384Rounding.orbit_mesh_flank_top
#print axioms A211384Rounding.OrbitTight.flank_bound
