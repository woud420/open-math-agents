import A211384Track22FinitePowerPacking

/-!
# The last multiple of p-1 before a short prime block ends

Write x = pq and suppose a(x) = a(p)a(q), a(p) = r^e, a(q) = r^f
with p < q primes. The interval ending at x has width p and
its terms span a(p). At x - (q mod (p-1)), divisibility by a(p)-1
determines the remaining increase up to a single boundary case.
-/

namespace A211384Rounding.PowerLoss

variable {p q r n x y z e f u v j k b m w t : ℕ}

theorem tail_determines (hl : x < y) (hu : y < z)
    (h₀ : a z = a x + (w+1)) (h₁ : w ∣ a y) (ht : 0 < t)
    (ht' : t < w) (hz : w ∣ a z-t) : a z = a y + t := by
  have h₂ := strict_index hl
  have h₃ := strict_index hu
  have hd := (Nat.modEq_iff_dvd' (by omega : t ≤ a z)).mpr hz
  have he : a z - a y ≡ a z [MOD w] :=
    (Nat.modEq_iff_dvd' (by omega)).mpr (by rwa [show a z-(a z-a y) = a y by omega])
  have hres := he.trans hd.symm
  have ht₀ := Nat.mod_eq_of_lt ht'
  change (a z - a y)%w = t%w at hres
  rw [ht₀] at hres
  rcases (show a z - a y ≤ w by omega).eq_or_lt with hh|hh
  · rw [hh,Nat.mod_self] at hres;omega
  rw [Nat.mod_eq_of_lt hh] at hres
  omega

theorem power_remainder (hr : 1 < r) (he : 0 < e)
    (hf : ¬e ∣ f) (hz : a z = r^e * r^f) :
    0 < r^(f%e) ∧ r^(f%e) < r^e-1 ∧ r^e-1 ∣ a z - r^(f%e) := by
  have hm : 0 < f%e := Nat.pos_of_ne_zero (fun h => hf (Nat.dvd_of_mod_eq_zero h))
  have hl := Nat.mod_lt f he
  have h₁ := one_lt_pow₀ hr hm.ne'
  have h₂ := Nat.pow_le_pow_right (by omega : 0 < r) (show f%e+1 ≤ e by omega)
  rw [pow_succ] at h₂
  have h₃ := Nat.mul_le_mul_left (r^(f%e)) hr
  refine ⟨by omega,by omega,?_⟩
  have hd := Nat.pow_sub_one_dvd_pow_sub_one r (Nat.dvd_mul_right e (f/e+1))
  have hh := Nat.mod_add_div f e
  have h' : a z = r^(f%e) * r^(e*(f/e+1)) := by
    rw [hz,← pow_add,← pow_add,Nat.mul_add,Nat.mul_one]
    congr 1
    omega
  rw [h',← Nat.mul_sub_one]
  exact Nat.dvd_trans hd (Nat.dvd_mul_left ..)

theorem pair_remainder (hp : p.Prime) (hp₃ : 3 ≤ p) (hq : q.Prime)
    (hl : p < q) : 0 < q%(p-1) ∧ q%(p-1) < p ∧ p-1 ∣ p*q-q%(p-1) := by
  have hk := Nat.mod_lt q (show 0 < p-1 by omega)
  have hh := Nat.le_mul_of_pos_left q hp.pos
  refine ⟨Nat.pos_of_ne_zero (fun hm => ?_),by omega,?_⟩
  · rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hm) with h|h <;> omega
  have hd := Nat.dvd_add (Nat.dvd_mul_right (p-1) q) (Nat.dvd_sub_mod q (n:=p-1))
  rwa [Nat.sub_mul,Nat.one_mul,show p*q-q+(q-q%(p-1)) = p*q-q%(p-1) by omega] at hd

theorem pair_location (hp : p.Prime) (hp₃ : 3 ≤ p) (hq : q.Prime)
    (hl : p < q) (hc : (a p).Coprime (a (q-1))) (h : a (p*q) = a p*a q)
    (hr : 1 < r) (he : a p = r^e) (hf : a q = r^f) (hn : ¬e ∣ f) :
    a (p*q) = a (p*q - q%(p-1)) + r^(f%e) := by
  have ha := prime_step (prime_iff.mpr hp) hp₃
  have ha' := prime_step (prime_iff.mpr hq) (by omega)
  have ht : 0 < e := by
    have := above hp.one_lt
    by_contra! hh
    rw [show e = 0 by omega,pow_zero] at he
    omega
  obtain ⟨h₁,h₂,h₃⟩ := power_remainder (z:=p*q) hr ht hn (by rwa [← he,← hf])
  have hb : r^e-1 = a (p-1) := by omega
  rw [hb] at h₂ h₃
  obtain ⟨hs,hs',hd⟩ := pair_remainder hp hp₃ hq hl
  have hu := Nat.le_mul_of_pos_right p hq.pos
  apply tail_determines (x:=(q-1)*p)
    (by rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm q];omega) (by omega) _
    (divides hd) h₁ h₂ h₃
  rw [prev_exact hq (by omega) hp.pos hc (by rw [Nat.mul_comm,h,Nat.mul_comm]),h,
    ← ha,ha',Nat.mul_add,Nat.mul_one,Nat.mul_comm (a (q-1))]

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.pair_location
