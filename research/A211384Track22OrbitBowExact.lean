import A211384Track22OrbitBowRecover

/-!
# The first possible residue determines the earlier greedy step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_exact {X Y K F E T : Nat}
    (hx : X=Y+1) (hy : Y=K*F) (hd : b ∣ E)
    (hb : b ∣ X*T+1) (hf : F < E)
    (hk : 1 < K) (hl : 1 < b) :
    (K-1)*T%b=1 ↔ residual b K ∣ E-F-1 := by
  rw [orbit_bow_recover hx hy hd hb hf hk hl,residual_spec (by omega : 0 < b),Nat.mul_comm K]

theorem orbit_bow_exact_step {X Y K F E T : Nat}
    (hx : X=Y+1) (hy : Y=K*F) (hd : b ∣ E)
    (hb : b ∣ X*T+1) (hf : F < E)
    (hk : 1 < K) (hl : 1 < b) (hm : E ≤ F+residual b K) :
    (K-1)*T%b=1 ↔ E=F+1 := by
  rw [orbit_bow_exact hx hy hd hb hf hk hl]
  constructor
  · intro hv
    by_cases hh : 0 < E-F-1
    · have := Nat.le_of_dvd hh hv
      omega
    omega
  intro hv
  rw [hv,Nat.add_sub_cancel_left,Nat.sub_self]
  exact Nat.dvd_zero _

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_exact
#print axioms A211384Rounding.orbit_bow_exact_step
