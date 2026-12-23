import A211384Track22ActualShiftRoots
import A211384Track22Power

/-!
# The price of an isolated fall at twice a prime times a power of two
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem binary_pitch_cost (hs : 1 < s)
    (hu : c ≤ Q 2 (2*s-1)) (hd : Q 2 (2*s) < c) (hh : c ≤ Q 2 s) :
    c-Q 2 (2*s) < K 2 s ∧ (c-Q 2 (2*s))*Q 2 s < c*K 2 s := by
  have hi : 3 ≤ 2*s := by omega
  have ht := drop_relative (by decide : 0 < 2) hi hu hd
  have hg := Nat.mul_le_mul_left c (show a (2*s)-a (2*s-1) ≤ modulus (2*s) by
    have := step_le hi;omega)
  rw [←pitch (by decide) (by omega)] at hg
  have hf := ht.trans_le hg
  rw [←quot 2 s,←Nat.mul_assoc,←Nat.mul_assoc] at hf
  have he := Nat.lt_of_mul_lt_mul_right hf
  refine ⟨?_,he⟩
  by_contra! ha
  rw [Nat.mul_comm c] at he
  exact he.not_ge (Nat.mul_le_mul ha hh)

theorem binary_pitch_power (hr : r.Prime) (k : ℕ) :
    K 2 (r*2^k) ∣ residual (Q 2 (2^k)) (Q r (2^k)) := by
  apply pitch_cover twoPrime hr.pos (Nat.pow_pos (by decide))
  intro d hd he
  by_cases ho : 2 ∣ d
  · exact .inl ho
  have hm := (twoPrime.coprime_of_not_dvd ho).symm.pow_right k
  have hh := hm.dvd_of_dvd_mul_right he
  rcases (prime_iff.mpr hr).factors _ hh with hl|hl
  · omega
  exact .inr (by rw [hl])

theorem isolated_power (h : Peak 2 q z) (hp : z.Prime) (hz : 313 ≤ z)
    (hq : 8*z < q) (hd : Q 2 (q*z) < c) (hc : c ≤ Q 2 z)
    (hw : ¬repeatJump 2 z c ((q*z-1)/2)) :
    ∃ k r : ℕ, q*z=2*(r*2^k)+1 ∧ r.Prime ∧ ¬2 ∣ r ∧ 2^k < 2*z ∧
      c ≤ Q 2 (r*2^k) ∧ Q 2 (2*(r*2^k)) ≤ Q 2 (q*z) ∧
      c-Q 2 (q*z) < residual (Q 2 (2^k)) (Q r (2^k)) := by
  obtain ⟨s,hy,hs,_,hh,_,hu,hg,hd',ha⟩ := binary_middle_or_even h hp hz (by omega) hd hc hw
  have hl := Nat.mul_lt_mul_of_pos_right hq hp.pos
  rw [show 8*z*z=2*(4*z*z) by rw [←Nat.mul_assoc 2,←Nat.mul_assoc]] at hl
  obtain ⟨k,r,he,hr⟩ := one_odd (by omega : 0 < s) (by omega) ha
  have hn := (binary_pitch_cost (by omega : 1 < s) hu hd' hh).1
  subst s
  rcases hr with rfl|⟨hr,ho,hk⟩
  · rw [Nat.one_mul,modulus_repeated twoPrime (Nat.pow_pos (by decide)) (twoPrime.power_cover 2 k)] at hn
    rw [Nat.one_mul] at hd'
    omega
  have hf := binary_pitch_power hr k
  have hm := q_pos (by decide : 0 < 2) (Nat.pow_pos (n:=k) (by decide : 0 < 2))
  have hj := residual_mul (Q 2 (2^k)) (Q r (2^k))
  have hx := Nat.le_of_dvd (Nat.pos_of_mul_pos_right
    (show 0 < residual (Q 2 (2^k)) (Q r (2^k))*Nat.gcd (Q 2 (2^k)) (Q r (2^k)) by omega)) hf
  exact ⟨k,r,hy,hr,ho,hk,hh,hg,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.binary_pitch_cost
#print axioms A211384Rounding.LastFall.binary_pitch_power
#print axioms A211384Rounding.LastFall.isolated_power
