import A211384Track22FiniteGreedyOriginElevenResult

/-!
# Packing the last three quotients by spending a term saved in the first four
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginTailRoom (p t u v w : Nat) :=
  ∃ k m j, 0<k ∧ 0<m ∧ 0<j ∧ (¬2∣k ∨ ¬2∣m) ∧ j<u ∧
    p*t≤k*v ∧ p*t≤m*w ∧ m*p*u<j*v ∧ k*p*u<j*w ∧ k≤p ∧ m≤p

set_option maxHeartbeats 500000 in
theorem origin_five_room (ht : IsPrime t) (hu : IsPrime u) (hv : IsPrime v) (hw : IsPrime w)
    (hl : 13≤t) (hi : t<u) (hj : u<v) (hk : v<w) (he : u≤25) :
    OriginTailRoom 5 t u v w := by
  have h₁ := joint_orbit_primes ht (by omega)
  have h₂ := joint_orbit_primes hu (by omega)
  have h₃ := joint_orbit_primes hv (by omega)
  have h₄ := joint_orbit_primes hw (by omega)
  by_cases ha : u=23
  · subst u
    exact ⟨5,4,22,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by omega,by omega,by decide,by decide⟩
  by_cases hb : 17≤u
  · by_cases hc : u=19
    · subst u
      exact ⟨4,3,18,by decide,by decide,by decide,by decide,by decide,
        by omega,by omega,by omega,by omega,by decide,by decide⟩
    obtain rfl : u=17 := by omega
    exact ⟨4,3,16,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by omega,by omega,by decide,by decide⟩
  omega

theorem origin_tail_region (he : m*p*u<j*v)
    (hl : k*m≤x) :
    m*(p*(u*x))+k*m≤j*(v*x) := by
  have h₁ := Nat.mul_le_mul_right x (show m*p*u+1≤j*v from he)
  rw [Nat.succ_mul,Nat.mul_assoc j,Nat.mul_assoc (m*p),Nat.mul_assoc m] at h₁
  exact le_trans (Nat.add_le_add_left hl _) h₁

end A211384Rounding
#print axioms A211384Rounding.origin_five_room
#print axioms A211384Rounding.origin_tail_region
