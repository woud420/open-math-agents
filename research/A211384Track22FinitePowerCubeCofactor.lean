import A211384Track22FinitePowerCubeIdentity

/-!
# A whole interval at the minimum cube multiplier

The total increase at scale p−1 from p² to Φ equals a(p²)−1.
Thus Q_(p−1) is nonincreasing. When the last quotient is X−1,
the whole interval has exact multiplication.
-/

namespace A211384Rounding.PowerLoss

variable {p i j d v D : ℕ}

theorem cube_strip (hp : p.Prime) (hp₇ : 7 ≤ p)
    (ht : a (p^3) = a p*a (p^2)) (hu : a (p^3) = a (p^3-1)+1) :
    Q (p-1) (p^2) = a (p-1) ∧
      ∀ i j, p^2 ≤ i → i < j → j ≤ cyclo p → Q (p-1) j ≤ Q (p-1) i := by
  have hc := prev_coprime hu (Nat.pow_dvd_pow p (by decide : 2 ≤ 3))
    (show p-1 ∣ p^3-1 by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (Nat.one_dvd 3))
  have h := (cube_neighbors hp (by omega) ht hc).1
  have hb : (p-1)*cyclo p = p^3-1 := by
    rw [Nat.mul_comm,cyclo,Nat.mul_sub,Nat.mul_one,
      show (p*(p+1)+1)*p=p^3+p*(p+1) by ring]
    omega
  have hw : a ((p-1)*cyclo p) ≤ a ((p-1)*p^2)+a (p^2) := by
    rw [hb,h]
    rw [prime_step (prime_iff.mpr hp) (by omega),Nat.add_mul,Nat.one_mul] at ht
    omega
  refine ⟨Nat.eq_of_mul_eq_mul_right (positive (Nat.pow_pos hp.pos)) (by rw [quot,h]),
    fun i j hi hj hk => band_antitone hw hi hj hk⟩

theorem cube_constant (hp : p.Prime) (hp₇ : 7 ≤ p)
    (ht : a (p^3) = a p*a (p^2)) (hu : a (p^3) = a (p^3-1)+1)
    (hn : ¬Earlier (p^3)) (hj : a (cyclo p) = a (p*(p+1))+(a p+1))
    (hi : p^2 ≤ i) (hl : i ≤ cyclo p) :
    Q (p-1) i = a (p-1) ∧ a ((p-1)*i) = a (p-1)*a i ∧
      (∀ d, d ∣ p-1 → Q d i ∣ a (p-1)) ∧
      (∀ d, d ∣ i → Q d (p-1) ∣ a i) := by
  obtain ⟨h₀,h⟩ := cube_strip hp hp₇ ht hu
  have h₁ := (cube_one_more hp hp₇ ht hu hn hj).1
  have hb : (p-1)*cyclo p = p^3-1 := by
    rw [Nat.mul_comm,cyclo,Nat.mul_sub,Nat.mul_one,
      show (p*(p+1)+1)*p=p^3+p*(p+1) by ring]
    omega
  have h₂ : Q (p-1) (cyclo p) = a (p-1) := by
    apply Nat.eq_of_mul_eq_mul_right (positive (by unfold cyclo;omega : 0 < cyclo p))
    rw [quot,hb,h₁,prime_step (prime_iff.mpr hp) (by omega),Nat.add_sub_cancel]
  have h₃ : Q (p-1) i = a (p-1) := by
    rcases hi.eq_or_lt with rfl|h₄
    · exact h₀
    rcases hl.eq_or_lt with rfl|h₅
    · exact h₂
    exact le_antisymm ((h _ _ le_rfl h₄ hl).trans_eq h₀) (h₂.symm.trans_le (h _ _ hi h₅ le_rfl))
  have he := quot (p-1) i
  rw [h₃] at he
  refine ⟨h₃,he.symm,?_,?_⟩
  · intro d hd
    have hv := divides (Nat.mul_dvd_mul hd (Nat.dvd_refl i))
    rw [←quot d i,←he] at hv
    exact Nat.dvd_of_mul_dvd_mul_right
      (positive ((Nat.pow_pos hp.pos).trans_le hi)) hv
  · intro d hd
    have hv := divides (Nat.mul_dvd_mul_left (p-1) hd)
    rw [Nat.mul_comm (p-1) d,←quot d (p-1),←he,Nat.mul_comm (a (p-1))] at hv
    exact Nat.dvd_of_mul_dvd_mul_right (positive (by omega : 0 < p-1)) hv

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_constant
