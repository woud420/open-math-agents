import A211384ScaleCofactor

/-!
# Multipliers forced earlier at a drop

For n=h d and each prime q≠h dividing d, write Q(k,x)=a(kx)/a(x).
The reduced numerator R(q) of Q(h,d/q)/Q(q,d/q) is exactly the
extra factor required to accommodate a(n/q) once a(d) is included.
At a fall, Q(h,d) is the lcm T of the R(q), or twice that lcm.

The bounds below apply to every prime h dividing n simultaneously.
The number of other primes dividing n may be arbitrarily large.
-/

namespace A211384Scale
open Filter Finset OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

def reduced (h d q : ℕ) : ℕ :=
  missing (mult h (d/q)) (mult q (d/q))

def extra (h d : ℕ) : ℕ :=
  (d.primeFactors.erase h).lcm (reduced h d)

private theorem lift_reduced {h d q z : ℕ} (hh : 0<h) (hd : 0<d)
    (hq : q∈d.primeFactors) :
    a (h*d/q) ∣ z * a d ↔ reduced h d q ∣ z := by
  obtain ⟨hpr,hqd,_⟩ := Nat.mem_primeFactors.mp hq
  have h₁ := Nat.div_pos (Nat.le_of_dvd hd hqd) hpr.pos
  have h₂ := mult_eq q (d/q)
  rw [Nat.mul_div_cancel' hqd] at h₂
  rw [Nat.mul_div_assoc _ hqd, mult_eq h, h₂, ← mul_assoc,
    Nat.mul_dvd_mul_iff_right (pos _ h₁), mul_comm z, lift_iff (hh.trans_le (mult_lower h₁ _))]
  rfl

theorem modulus_of_product {h d : ℕ} (hh : h.Prime) (hd : 0<d) :
    M (h*d)=extra h d * a d := by
  have hn := Nat.mul_pos hh.pos hd
  have hd' : a d ∣ M (h*d) := dvd_lcm (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_left d h,by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hh.one_lt hd⟩)
  apply Nat.dvd_antisymm
  · apply A211384BoxUpper.lcm_dvd_of_cofactors _ hn
    intro q hq
    obtain ⟨hpr,hqn,_⟩ := Nat.mem_primeFactors.mp hq
    rcases hpr.dvd_mul.mp hqn with he|he
    · rw [((Nat.dvd_prime hh).mp he).resolve_left hpr.ne_one,Nat.mul_div_cancel_left _ hh.pos]
      exact dvd_mul_left ..
    by_cases he' : q=h
    · rw [he',Nat.mul_div_cancel_left _ hh.pos]
      exact dvd_mul_left ..
    have h₀ := Nat.mem_primeFactors.mpr ⟨hpr,he,hd.ne'⟩
    exact (lift_reduced hh.pos hd h₀).mpr (dvd_lcm (mem_erase.mpr ⟨he',h₀⟩))
  obtain ⟨z,hz⟩ := hd'
  rw [hz,mul_comm (a d)]
  apply Nat.mul_dvd_mul_right
  apply Finset.lcm_dvd
  intro q hq
  obtain ⟨_,h₀⟩ := mem_erase.mp hq
  obtain ⟨hpr,hqd,_⟩ := Nat.mem_primeFactors.mp h₀
  apply (lift_reduced hh.pos hd h₀).mp
  rw [mul_comm z,←hz]
  exact dvd_lcm (Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd (dvd_mul_of_dvd_right hqd _),
    Nat.div_lt_self hn hpr.one_lt⟩)

theorem quotient_of_drop {h d : ℕ} (hh : h.Prime) (hn : 8≤h*d) (hf : Fall (h*d)) :
    mult h d=extra h d ∨ mult h d=2*extra h d := by
  have hd := Nat.pos_of_mul_pos_left (show 0<h*d by omega)
  have he := (at_start hn hf).2.1
  rw [modulus_of_product hh hd,mult_eq h,←mul_assoc] at he
  exact he.imp (Nat.eq_of_mul_eq_mul_right (pos d hd))
    (Nat.eq_of_mul_eq_mul_right (pos d hd))

theorem two_primes {h q i j : ℕ} (hh : h.Prime) (hq : q.Prime) (he : h≠q) :
    extra h (q*(h^i*q^j))=missing (mult h (h^i*q^j)) (mult q (h^i*q^j)) := by
  let m := h^i*q^j
  have hm := Nat.mul_pos (pow_pos hh.pos i) (pow_pos hq.pos j)
  have h₀ : (q*m).primeFactors.erase h = {q} := by
    ext t
    rw [mem_erase, Nat.mem_primeFactors, mem_singleton]
    constructor
    · rintro ⟨hne,ht,ht',_⟩
      rcases ht.dvd_mul.mp ht' with h|h
      · exact ((Nat.dvd_prime hq).mp h).resolve_left ht.ne_one
      rcases ht.dvd_mul.mp h with h'|h'
      · exact (hne (((Nat.dvd_prime hh).mp (ht.dvd_of_dvd_pow h')).resolve_left ht.ne_one)).elim
      exact ((Nat.dvd_prime hq).mp (ht.dvd_of_dvd_pow h')).resolve_left ht.ne_one
    rintro rfl
    exact ⟨he.symm,hq,dvd_mul_right ..,(Nat.mul_pos hq.pos hm).ne'⟩
  unfold extra
  rw [h₀]
  simp [reduced,Nat.mul_div_cancel_left _ hq.pos]

end A211384Scale
#print axioms A211384Scale.modulus_of_product
#print axioms A211384Scale.quotient_of_drop
#print axioms A211384Scale.two_primes
