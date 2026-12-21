import A211384Track22FiniteJointLossMildBind

/-!
# The two required pairs of deletions when the smallest prime is five or seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointMildPair (p i j d : Nat) :=
  ∃ k m, 0<k ∧ 0<m ∧ (¬2∣k ∨ ¬2∣m) ∧ k≤p ∧ m≤p ∧ 3*m< i ∧ 3*k<j ∧ p*d≤k*i ∧ p*d≤m*j

set_option maxHeartbeats 900000 in
theorem joint_mild_first (hp : p=5 ∨ p=7)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (hv : Nat.Prime v)
    (hi : p<r) (hj : r<s) (hk : s+6≤v)
    (hu : p=7 → 23≤v) (ht : 19≤s → 31≤v) :
    JointMildPair p s v r := by
  have h₁ := joint_orbit_primes (prime_iff.mpr hr) (by omega)
  have h₂ := joint_orbit_primes (prime_iff.mpr hs) (by omega)
  have h₃ := joint_orbit_primes (prime_iff.mpr hv) (by omega)
  rcases hp with rfl|rfl
  · by_cases hh : 15<s
    · exact ⟨5,5,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
    exact ⟨5,3,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  by_cases hh : 21<s
  · exact ⟨7,7,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  exact ⟨7,4,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 900000 in
theorem joint_mild_second (hp : p=5 ∨ p=7)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (ht : Nat.Prime t) (hu : Nat.Prime u)
    (hi : p<r) (hj : r<s) (hk : s<t) (hl : t<u) :
    JointMildPair p t u s := by
  have h₀ := joint_orbit_primes (prime_iff.mpr hr) (by omega)
  have h₁ := joint_orbit_primes (prime_iff.mpr hs) (by omega)
  have h₂ := joint_orbit_primes (prime_iff.mpr ht) (by omega)
  have h₃ := joint_orbit_primes (prime_iff.mpr hu) (by omega)
  rcases hp with rfl|rfl
  · by_cases hh : 15<t
    · exact ⟨5,5,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
    exact ⟨5,4,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  by_cases hh : 21<t
  · exact ⟨7,7,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  by_cases hm : 19≤t
  · exact ⟨7,6,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  by_cases hn : 23≤u
  · exact ⟨7,5,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  exact ⟨6,5,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.joint_mild_first
#print axioms A211384Rounding.joint_mild_second
