import A211384Track22FiniteOrbitTightSquare
import A211384Track22OrbitMeshSquare

/-!
# Every failure of strict square growth contains a quotient decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_mesh_square_witness (hx : 3 ≤ x)
    (hs : OMA.S_oeis_a211384.a (x*x) ≤ OMA.S_oeis_a211384.a x * OMA.S_oeis_a211384.a x) :
    ∃ p q z : ℕ, p.Prime ∧ q.Prime ∧ (p≠2 ∨ q≠2) ∧
      1<z ∧ p*q*z ≤ x*x ∧
      OMA.S_oeis_a211384.a (p*(q*z))/OMA.S_oeis_a211384.a (q*z) <
        OMA.S_oeis_a211384.a (p*z)/OMA.S_oeis_a211384.a z := by
  rw [← a_eq,← a_eq] at hs
  have hn : ¬Prior (x*x+1) := fun h =>
    Nat.not_lt_of_le hs (h.orbit_mesh_square hx (Nat.lt_succ_self _))
  obtain ⟨p,q,z,hp,hq,ho,hz,hl,hd⟩ := prior_iff.mp hn
  exact ⟨p,q,z,hp,hq,ho,hz,by omega,hd⟩

theorem orbit_mesh_prime_square_witness (hp : p.Prime) (hl : 96 ≤ p)
    (he : OMA.S_oeis_a211384.a (p*p) = OMA.S_oeis_a211384.a p * OMA.S_oeis_a211384.a p) :
    ∃ r q z : ℕ, r.Prime ∧ q.Prime ∧ (r≠2 ∨ q≠2) ∧
      1<z ∧ r*q*z ≤ p*(p-1) ∧
      OMA.S_oeis_a211384.a (r*(q*z))/OMA.S_oeis_a211384.a (q*z) <
        OMA.S_oeis_a211384.a (r*z)/OMA.S_oeis_a211384.a z := by
  rw [← a_eq,← a_eq] at he
  have ht : OrbitTight p := ⟨prime_iff.mpr hp,by omega,he⟩
  obtain ⟨r,q,z,hr,hq,ho,hz,hs,hd⟩ := prior_iff.mp (ht.earlier_loss hl)
  exact ⟨r,q,z,hr,hq,ho,hz,by omega,hd⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_mesh_square_witness
#print axioms A211384Rounding.orbit_mesh_prime_square_witness
