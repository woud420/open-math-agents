import A211384SplitPower

/-!
# The two-adic constraint at a prime pair

Since F is even, X is odd. If V=XH+1 is a prime power, then H
is even. When H is small the base prime divides E and cannot be 3.
-/

namespace A211384Split
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2400000

theorem power_parity {p q H r e : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₅ : 5≤q)
    (he : p+1=2*q) (hv : a (p^2-1)=a (p-1)*(a p*H+1))
    (hr : r.Prime) (h : a p*H+1=r^e) : 2∣H ∧ r≠2 := by
  have h₂ : r≠2 := by
    intro ha
    rw [h,ha] at hv
    exact no_two_power hp hq hq₅ he hv
  have h₃ : ¬ 2∣r^e := fun hd =>
    h₂ (((Nat.dvd_prime hr).mp (Nat.prime_two.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
  rw [←h] at h₃
  exact ⟨(Nat.prime_two.dvd_mul.mp (show 2∣a p*H by omega)).resolve_left (by
    have hx := OMA.A211384.prime_increment p (by omega) hp
    have ht := (pair_six hp hq hq₅ he).1.trans
      (term_dvd (show q-1∣p-1 from ⟨2,by omega⟩))
    omega),h₂⟩

#print axioms power_parity
end A211384Split
