import A211384Track22OrbitBowThreshold

/-!
# Removing an arbitrary multiple of the earlier divisor before testing the greedy increment
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_modulus {X Y K T F E : Nat}
    (hx : X=Y+1) (hy : Y=K*F) (hd : b ∣ E)
    (hb : b ∣ X*T+1) :
    b ∣ K*(T%b)*(E-F)-(T%b+1) := by
  have hh : b ∣ X*(T%b)+1 := by
    have ht := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right b (T/b)) X
    have hf := Nat.dvd_sub hb ht
    rwa [show X*T+1-X*(b*(T/b))=X*(T%b)+1 by
      have he := Nat.mod_add_div T b
      have hu := congrArg (fun x => X*x) he
      change X*(T%b+b*(T/b))=X*T at hu
      rw [Nat.mul_add] at hu
      omega] at hf
  exact orbit_bow_mod hx hy hd hh

theorem orbit_bow_nonzero {X T : Nat} (hb : b ∣ X*T+1) (hl : 1 < b) :
    0 < T%b := by
  by_cases ht : T%b=0
  · have hd := Nat.dvd_of_mod_eq_zero ht
    have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd hd X)).mpr hb)
    omega
  omega

theorem orbit_bow_large {X Y K T F E : Nat}
    (hx : X=Y+1) (hy : Y=K*F) (hd : b ∣ E)
    (hb : b ∣ X*T+1) (hl : 1 < b) (hk : 2 ≤ K) (hf : F < E) :
    (K=2 ∧ T%b=1 ∧ E=F+1) ∨ b+(T%b+1) ≤ K*(T%b)*(E-F) := by
  have hs := orbit_bow_nonzero hb hl
  have hu := Nat.mul_le_mul_right (T%b) hk
  have hh := orbit_bow_modulus hx hy hd hb
  by_cases hv : K*(T%b)*(E-F)<b+(T%b+1)
  · obtain ⟨he,hv'⟩ := orbit_bow_test hf (Nat.mul_pos (by omega : 0 < K) hs)
      (by omega : T%b+1 ≤ K*(T%b)) hh hv
    have ht := Nat.le_mul_of_pos_right K hs
    exact .inl ⟨by omega,by omega,he⟩
  exact .inr (by omega)

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_modulus
#print axioms A211384Rounding.orbit_bow_nonzero
#print axioms A211384Rounding.orbit_bow_large
