import A211384Track22FiniteOrbitPrefixDescent
import A211384Track22FiniteCofacePrefix

/-!
# The exact part of an exceptional factor left after all other prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitOther (p z i : Nat) := faceOld p z ((primeRows z).erase i)

def orbitUnique (p z i : Nat) := residual (cofaceFree p z i) (orbitOther p z i)

theorem orbit_unique_mod (hp : IsPrime p) (hz : 1<z) (hi : i∈primeRows z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) :
    modulus (p*z)=orbitUnique p z i*(orbitOther p z i*a z) := by
  have hu := (prime_rows_iff (Nat.zero_lt_of_lt hz)).mp hi
  have hv := coface_free_pos (z:=z) (Nat.zero_lt_of_lt hp.large) hu.1.1
  rw [←ha,←quot p z,face_old_exact hp hz he ha,←Nat.mul_assoc,orbitUnique,
    rise_residual_lcm hv,orbitOther,faceOld,faceOld]
  exact congrArg (fun t=>t*a z)
    ((congrArg (fun l : Finset Nat=>l.lcm (cofaceFree p z))
      (Finset.insert_erase hi)).symm.trans (Finset.lcm_insert ..))

theorem orbit_unique_greedy (hp : IsPrime p) (hz : 1<z) (hi : i∈primeRows z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) :
    orbitUnique p z i∣cofaceFree p z i ∧
    orbitUnique p z i=residual (a (p*i)) (orbitOther p z i*a z) ∧
    a (p*z)=orbitUnique p z i*(orbitOther p z i*a z) := by
  have hu := (prime_rows_iff (Nat.zero_lt_of_lt hz)).mp hi
  refine ⟨residual_dvd ..,?_,ha.trans (orbit_unique_mod hp hz hi he ha)⟩
  rw [Nat.mul_comm (orbitOther ..),residual_cancel
    (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hu.1.1))]
  rfl

end A211384Rounding
#print axioms A211384Rounding.orbit_unique_mod
#print axioms A211384Rounding.orbit_unique_greedy
