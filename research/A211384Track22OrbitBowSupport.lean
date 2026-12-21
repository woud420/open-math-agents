import A211384Track22OrbitBowDetect

/-!
# Combining all factors of an earlier term that survive division by the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_support {X K T F E : Nat}
    (hx : X=K*F+1) (hd : b ∣ E) (hb : b ∣ X*T+1)
    (hf : F < E) (hk : 1 < K) (hl : 1 < b)
    (hm : (K-1)*T%b=1) :
    residual b K ∣ residual E F := by
  have h₁ := orbit_bow_disjoint hx hd hb hf hk hl hm
  have h₂ := Nat.dvd_trans (residual_dvd b K) hd
  have h₃ := coprime_sub (Nat.gcd_dvd_right E F) h₁.symm
  exact h₃.symm.dvd_of_dvd_mul_right (by rw [residual_mul];exact h₂)

theorem orbit_bow_uplift {X K T F E : Nat}
    (hx : X=K*F+1) (hd : b ∣ E) (hb : b ∣ X*T+1)
    (hf : F < E) (hk : 1 < K) (hl : 1 < b)
    (hm : (K-1)*T%b=1) :
    b ∣ K*residual E F := by
  have h₁ := orbit_bow_support hx hd hb hf hk hl hm
  rw [Nat.mul_comm]
  exact (residual_spec (by omega)).mp h₁

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_support
#print axioms A211384Rounding.orbit_bow_uplift
