import A211384Signs

/-!
# Splitting an odd exponent across the multiplier and the earlier term

For a prime pair b, p = 2b+1 with a(p) = 4^j, write k = a(2b)/a(b).
When 8 divides a(b−1), k has nontrivial contributions from both signs
even after removing the factor 3. If either signed factor is prime
after that removal, the whole factor must be on the multiplier side.
-/

namespace A211384SignedFactors
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

private theorem lower {p b j k : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j) (ho : Odd j)
    (hk : a (p-1) = k*a b) (h8 : 8 ∣ a (b-1)) :
    ∃ x z : ℕ, k=3*x*z ∧ x ∣ 2^j-1 ∧ z ∣ (2^j+1)/3 ∧
      3*((2^j+1)/3) = 2^j+1 ∧ x%8=7 ∧ z%8=3 := by
  have hr := (A211384Research.candidate hp (by omega) he hj).2.1
  have hl := A211384Floor.exponent hp hr hj
  have hu := OMA.A211384.prime_increment p (by omega) hp
  have hv := OMA.A211384.prime_increment b hb3 hb
  have hd : k ∣ 4^j-1 := by rw [← hj,hu,Nat.add_sub_cancel,hk]; exact dvd_mul_right ..
  have h2 : 2 ∣ b-1 := by obtain ⟨i,hi⟩ := hb.odd_of_ne_two (by omega); omega
  have h3b := (show 3 ∣ a 2 by decide).trans (term_dvd h2)
  have h3 : 3 ∣ k := by
    have h := (show 3 ∣ a 2 by decide).trans (term_dvd (show 2 ∣ p-1 by omega))
    rw [hk] at h
    exact (Nat.prime_three.dvd_mul.mp h).resolve_right (by omega)
  have h7 : k%8=7 := by
    have h16 : 16 ∣ 4^j := Nat.pow_dvd_pow 4 (show 2 ≤ j by omega)
    rw [← hj,hu,hk,hv,mul_add,mul_one] at h16
    have := dvd_mul_of_dvd_right h8 k
    omega
  obtain ⟨x,z,heq,hx,hz,h7',h3'⟩ := A211384Signs.split ho hd h7 h3
  obtain ⟨w,hw⟩ := hz
  rw [mul_assoc] at hw
  have hz' : (2^j+1)/3 = z*w := by omega
  exact ⟨x,z,heq,hx,⟨w,hz'⟩,by omega,h7',h3'⟩

theorem prime_factor {p b j k : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j) (ho : Odd j)
    (hk : a (p-1) = k*a b) (h8 : 8 ∣ a (b-1)) :
    (Nat.Prime (2^j-1) → 9*(2^j-1) ≤ k) ∧
    (Nat.Prime ((2^j+1)/3) → 7*(2^j+1) ≤ k) := by
  obtain ⟨x,z,rfl,hx,hz,hw,h7,h3⟩ := lower hp hb hb3 he hj ho hk h8
  constructor
  · intro h
    rw [((Nat.dvd_prime h).mp hx).resolve_left (by omega)]
    have := Nat.mul_le_mul_left (3*(2^j-1)) (show 3 ≤ z by omega)
    omega
  · intro h
    have hv := ((Nat.dvd_prime h).mp hz).resolve_left (by omega)
    rw [mul_right_comm, mul_comm 7]
    exact Nat.mul_le_mul (by omega) (by omega)

theorem both_composite {p b j k : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j) (ho : Odd j)
    (hk : a (p-1) = k*a b) (h8 : 8 ∣ a (b-1)) (hs : k ≤ 7*2^j) :
    ¬ Nat.Prime (2^j-1) ∧ ¬ Nat.Prime ((2^j+1)/3) := by
  have hr := (A211384Research.candidate hp (by omega) he hj).2.1
  have hl := A211384Floor.exponent hp hr hj
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ j by omega)
  obtain ⟨hm,hp'⟩ := prime_factor hp hb hb3 he hj ho hk h8
  constructor
  · intro h
    have := hm h
    omega
  · intro h
    have := hp' h
    omega

end A211384SignedFactors
