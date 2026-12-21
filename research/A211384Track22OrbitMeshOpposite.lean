import A211384Track22OrbitMeshLocal

/-!
# A loss confined to divisors of one of the two neighboring products
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OrbitTight.flank_doubling (h : OrbitTight p) (hj : 1 < j)
    (ho : ¬2 ∣ j) (he : 2*j = p-1 ∨ 2*j = p+1)
    (hn : OrbitPriorAt ((p-1)*(2*j))) : Q 2 (p-1) ≤ 3 := by
  have hp := h.large
  have hm := hn.row (by omega : 0 < p-1) (by omega : 0 < j) (by decide : 1 < 2)
    (.inr ho) (by rw [Nat.mul_comm j];exact Nat.dvd_refl _)
  rw [Nat.mul_comm j] at hm
  have hs := Nat.mul_le_mul_right (a 2) (Nat.le_trans hm (h.flank_bound he))
  rw [quot, Nat.mul_comm (p-1) 2, show a 2 = 3 by decide, ← quot 2 (p-1)] at hs
  have := above (by omega : 1 < p-1)
  by_cases hx : 6 < a (p-1)
  · apply Nat.le_of_not_lt
    intro hd
    have := Nat.mul_le_mul_right (a (p-1)) (show 4 ≤ Q 2 (p-1) from hd)
    omega
  have hl : p ≤ 7 := by omega
  have hh : 2 ∣ p-1 := orbit_even_pred h.prime hp
  have hh' : p=3 ∨ p=5 ∨ p=7 := by omega
  rcases hh' with hh'|hh'|hh' <;> subst p <;> decide

theorem OrbitTight.flank_loss (h : OrbitTight p) (hl : 97 ≤ p)
    (hn : Prior (2*(p-1)+1)) :
    ∃ j, 1 < j ∧ ¬2 ∣ j ∧ (2*j = p-1 ∨ 2*j = p+1) ∧
      ¬OrbitPriorAt ((p-1)*(2*j)) := by
  obtain ⟨j,hj,ho,he⟩ := orbit_mesh_flank h.prime (by omega)
  refine ⟨j,hj,ho,he,?_⟩
  intro hp
  have := hn.pack_thirtySeven (by omega : 96 ≤ p-1) (Nat.lt_succ_self _)
  have := h.flank_doubling hj ho he hp
  omega

end A211384Rounding
#print axioms A211384Rounding.OrbitTight.flank_doubling
#print axioms A211384Rounding.OrbitTight.flank_loss
