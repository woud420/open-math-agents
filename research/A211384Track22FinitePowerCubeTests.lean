import A211384Track22FinitePowerCubeGcd

/-!
# A constraint at Φ with arbitrary term values

At the smallest possible cube multiplier for a least counterexample,
set S=a(p²)/X. Then a(p³−p)=X²(S−1).
Both v=a(p³−p)/a(Φ−1) and b=a(p³−1)/a(Φ) are positive,
and 1 ≤ b ≤ v < X. The difference v−b measures the jump
through the identity bD+1 = X²+(v−b)a(Φ−1).
-/

namespace A211384Rounding.PowerLoss

variable {p X Z b v D U : ℕ}

theorem cube_exact_unit (hp : p.Prime) (hp₇ : 7 ≤ p)
    (ht : a (p^3) = a p*a (p^2)) (hu : a (p^3) = a (p^3-1)+1)
    (hn : ¬Earlier (p^3)) :
    a (p^2) = a (p^2-1)+a p ∧ a (p^3) = a (p*(p^2-1))+a p^2 ∧
    ∃ u, 0 < u ∧ u ∣ a p ∧ a p*u ∣ a (p^2) ∧
      a (p*(p-1)) = a p * a (p-1) * u := by
  have hc := prev_coprime hu (Nat.pow_dvd_pow p (by decide : 2 ≤ 3))
    (show p-1 ∣ p^3-1 by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (Nat.one_dvd 3))
  have he := (cube_square_jump hp (by omega) ht hu).resolve_left
    (fun h => hn (earlier_square hp₇ (Nat.pow_lt_pow_right hp.one_lt (by decide)) h))
  obtain ⟨u,h₁,h₂,h₃,_,h₄⟩ := cube_overlap hp (by omega) ht hc
  rw [he,Nat.add_sub_cancel_left] at h₄
  refine ⟨he,?_,u,h₁,h₄,h₃,h₂⟩
  rw [ht,he,Nat.mul_add,(cube_neighbors hp (by omega) ht hc).2,sq (a p)]

theorem cube_pair (hp : p.Prime) (hp₇ : 7 ≤ p)
    (ht : a (p^3) = a p*a (p^2)) (hu : a (p^3) = a (p^3-1)+1)
    (hn : ¬Earlier (p^3)) (hj : a (cyclo p) = a (p*(p+1))+D) :
    ∃ b v, 0 < b ∧ b ≤ v ∧ v < a p ∧
      a (p^3-1) = b*a (cyclo p) ∧ a (p*(p^2-1)) = v*a (p*(p+1)) ∧
      b*D + 1 = a p^2+(v-b)*a (p*(p+1)) := by
  have ha := (cube_exact_unit hp hp₇ ht hu hn).2.1
  have hl := (square_bounds hp (by omega)).1
  have h₁ := strict_index (show p^2 < p*(p+1) by rw [sq,Nat.mul_succ];omega)
  obtain ⟨v,hv⟩ := divides (Nat.mul_dvd_mul_left p
    (show p+1 ∣ p^2-1 from ⟨p-1,by rw [←Nat.pow_two_sub_pow_two,one_pow]⟩))
  obtain ⟨b,hb⟩ := divides (cyclo_div p)
  rw [Nat.mul_comm _ b] at hb
  rw [Nat.mul_comm _ v] at hv
  have hi := positive (Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt (by decide : 3 ≠ 0)))
  rw [hb] at hi
  have hb₀ := Nat.pos_of_mul_pos_right hi
  have hx := prime_step (prime_iff.mpr hp) (by omega)
  have h₂ : a p^2 ≤ a (p^2) := by
    obtain ⟨c,hc⟩ := divides (dvd_pow_self p (by decide : 2 ≠ 0))
    have hh := strict_index (Nat.sub_lt (Nat.pow_pos (n:=2) hp.pos) (by decide : 0 < 1))
    have := Nat.lt_of_mul_lt_mul_left ((hl.trans hh).trans_eq hc)
    rw [sq,hc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [hv] at ha
  rw [hb,hj,Nat.mul_add] at hu
  have h₃ : v < a p := Nat.lt_of_mul_lt_mul_right
    (lt_of_le_of_lt (show v*a (p*(p+1)) ≤ a p*a (p^2) by omega)
      (Nat.mul_lt_mul_of_pos_left h₁ (positive hp.pos)))
  have h₄ : b ≤ v := by
    by_contra! h
    have := Nat.mul_le_mul_right (a (p*(p+1))) h
    rw [Nat.succ_mul] at this
    omega
  refine ⟨b,v,hb₀,h₄,h₃,hb,hv,?_⟩
  have := Nat.mul_le_mul_right (a (p*(p+1))) h₄
  rw [Nat.sub_mul];omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_exact_unit
#print axioms A211384Rounding.PowerLoss.cube_pair
