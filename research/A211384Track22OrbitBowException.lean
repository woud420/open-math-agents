import A211384Track22OrbitBowMultiple

/-!
# Characterizing both signs for any trial multiplier below the modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_exception {X Y K F E T : Nat}
    (hx : X=Y+1) (hy : Y=K*F) (hd : b ∣ E)
    (hb : b ∣ X*T+1) (hm : u*T%b=v) (hf : F < E)
    (hk : 1 < K) (hu : 0 < u) (hl : u < b)
    (hs : v*(K*(E-F)-1) < b+u) :
    0 < v ∧ u=v*(K*(E-F)-1) := by
  obtain ⟨ha,hc⟩ := orbit_bow_multiple hx hy hd hb hm hf hk
  have he : u=v*(K*(E-F)-1) := by
    rcases Nat.lt_trichotomy u (v*(K*(E-F)-1)) with h|h|h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ha
      omega
    · exact h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hc
    omega
  exact ⟨Nat.pos_of_mul_pos_right (he ▸ hu),he⟩

theorem orbit_bow_force {X Y K F E T : Nat}
    (hx : X=Y+1) (hy : Y=K*F) (hd : b ∣ E)
    (hb : b ∣ X*T+1) (hm : u*T%b=v) (hf : F < E)
    (hk : 1 < K) (hu : 0 < u) (hl : u < b)
    (hs : v*(K*(E-F)-1) < b+u) (hw : u < v*(2*K-1)) :
    E=F+1 ∧ u=v*(K-1) := by
  obtain ⟨hv,he⟩ := orbit_bow_exception hx hy hd hb hm hf hk hu hl hs
  have h₀ := Nat.lt_of_mul_lt_mul_left (by rw [←he];exact hw : v*(K*(E-F)-1) < v*(2*K-1))
  have h₁ : E-F=1 := by
    by_cases ht : 2 ≤ E-F
    · have := Nat.mul_le_mul_left K ht
      rw [Nat.mul_comm K 2] at this
      omega
    omega
  rw [h₁,Nat.mul_one] at he
  exact ⟨by omega,he⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_exception
#print axioms A211384Rounding.orbit_bow_force
