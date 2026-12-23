import A211384Track22RecoverScaleNormal

/-!
# The modulus cannot exhaust a term with two distinct prime divisors and a nontrivial cofactor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.reset_cover (h : FirstTie n z x y)
    (hp : p.Prime) (hq : 3 ≤ q) (hb : 1 < b)
    (hn : p*q*b < n) (hl : 12 < p*q*b) (he : a (p*q*b)=modulus (p*q*b)) :
    ¬cover p q (q*b) := by
  intro hc
  have ha := hp.two_le
  have hd : modulus (p*q*b) ∣ L p q b := by
    rw [Nat.mul_assoc]
    apply (part_spec _ _ _).mpr
    intro d _ hh ht
    rcases covered_divisors (prime_iff.mpr hp) (by omega) hc hh ht with hu|hu
    · exact (divides hu).trans (Nat.dvd_lcm_right ..)
    exact (divides hu).trans (Nat.dvd_lcm_left ..)
  have hm := (h.previous hb (Nat.mul_le_mul_right b ha)
    (Nat.mul_le_mul_right b hq) hn (by
      rw [Nat.mul_mul_mul_comm,←Nat.mul_assoc,Nat.add_mul,Nat.one_mul];omega)).resolve_right
        (by omega)
  have hv : L p q b ≤ Q p b*a (q*b) := by
    apply Nat.le_of_dvd (Nat.mul_pos (q_pos hp.pos (by omega)) (positive
      (Nat.mul_pos (by omega) (by omega))))
    apply Nat.lcm_dvd
    · rw [←quot p b];exact Nat.mul_dvd_mul_left _ (divides (Nat.dvd_mul_left ..))
    exact Nat.dvd_mul_left ..
  have hi := Nat.le_of_dvd (pair_pos hp.pos (by omega) (by omega)) hd
  rw [←quot p b,Nat.mul_right_comm (Q p b)] at hm
  exact hm.not_ge (Nat.mul_le_mul_right _ (he.le.trans (hi.trans hv)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.reset_cover
