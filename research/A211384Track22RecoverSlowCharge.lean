import A211384Track22RecoverHalfResult

/-!
# Two units of final descent force an even upper bound at the prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.slow_charge (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 4*z ≤ 3*q)
    (hd : Q 2 (3*q) < Q 2 z) :
    ¬2 ∣ a q ∧ 4 ∣ Q 3 q ∧
    2*a q < a (3*q)-a (3*q-1) ∧ a (3*q-1) < 2*Q 2 (3*q)*a q ∧
      Q 3 q ≤ 2*Q 2 z := by
  obtain ⟨_,_,hj,_⟩ := h.tri_chain (by omega)
  have hf := h.tri_direct hp hz hu
  have hs := step_le (by omega : 3 ≤ 3*q)
  have hc := old_cost (by decide : 1 < 2) (by omega) (hd.trans hj)
  have hab := positive (by decide : 0 < 2)
  have hg := Nat.mul_le_mul_right (a (3*q-1))
    (show 2 ≤ Q 2 (3*q-1)-Q 2 (3*q) by omega)
  have ha := Nat.mul_le_mul_right (a q) hd.le
  have hb : 2*a q < a (3*q)-a (3*q-1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=Q 2 (3*q))
    rw [Nat.mul_left_comm]
    omega
  have hm : modulus (3*q) ≤ 4*a q := semi_mod threePrime (prime_iff.mpr hp)
  have ho : ¬2 ∣ a q := by
    intro he
    have hh := Nat.mul_le_mul_right (a q) (half_price hp he)
    rw [pitch (by decide) hp.pos] at hh
    omega
  have ht := divides (Nat.dvd_mul_right 3 q)
  rw [show a 3=4 by decide,←quot 3 q] at ht
  have hj' : Nat.Coprime 4 (a q) := by
    rw [show 4=2^2 by decide,Nat.coprime_pow_left_iff (by decide),
      Nat.prime_two.coprime_iff_not_dvd]
    exact ho
  have hh := hj'.dvd_of_dvd_mul_right ht
  have hl := Nat.mul_le_mul_left (Q 2 (3*q)) (by omega : a (3*q)-a (3*q-1) ≤ 4*a q)
  rw [Nat.mul_left_comm] at hl
  rw [Nat.mul_assoc 2 (Q 2 (3*q))]
  refine ⟨ho,hh,hb,by omega,?_⟩
  have hu' := Nat.mul_le_mul_right (a q) (show Q 2 (3*q)+1 ≤ Q 2 z by omega)
  rw [Nat.add_mul,Nat.one_mul] at hu'
  have hv : Q 3 q < 2*Q 2 z+2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a q)
    rw [quot,Nat.add_mul,Nat.mul_assoc 2]
    omega
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.slow_charge
