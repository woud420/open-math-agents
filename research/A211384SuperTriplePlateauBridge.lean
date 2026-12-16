import A211384SuperTriplePlateauSize

/-!
# Adjacent terms linked by two common multiples

Use c, d, e with u,c ∣ d and v,c ∣ e, where e < d. The two
intersections with a(c) cannot have a product larger than
a(c) gcd(a(u),a(v)). Since a(c) also divides a(d)-a(e),
there is a useful additive saving.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

variable {u v c b z : ℕ}

theorem overlap (x y z : ℕ) :
    x.gcd z * y.gcd z ∣ x.gcd y * z := by
  rw [← Nat.gcd_mul_lcm (x.gcd z) (y.gcd z)]
  exact Nat.mul_dvd_mul (Nat.dvd_gcd
    ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..))
    ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..)))
    (Nat.lcm_dvd (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))

theorem bridge (hc : 0 < c) (hb : 0 < b) (hbd : b < d)
    (hud : u ∣ d) (hcd : c ∣ d) (hvb : v ∣ b) (hcb : c ∣ b) (hu : 0 < u) :
    a u * a v * a c ≤ (a u).gcd (a v) * a d * (a d - a c) := by
  have hd := hb.trans hbd
  have hd' := Nat.le_of_dvd (apos hd) (Nat.lcm_dvd (term_dvd hud) (term_dvd hcd))
  have hb' := Nat.le_of_dvd (apos hb) (Nat.lcm_dvd (term_dvd hvb) (term_dvd hcb))
  have ha := Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing hbd))
    (Nat.dvd_sub (term_dvd hcd) (term_dvd hcb))
  have := increasing hbd
  have hl : a b ≤ a d - a c := by omega
  have hg := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left (a v) (apos hu)) (apos hc))
    (overlap (a u) (a v) (a c))
  have h := Nat.mul_le_mul hg (Nat.mul_le_mul hd' (hb'.trans hl))
  rw [mul_mul_mul_comm, Nat.gcd_mul_lcm, Nat.gcd_mul_lcm] at h
  apply Nat.le_of_mul_le_mul_right _ (apos hc)
  convert h using 1 <;> ring

theorem gap (hp : p.Prime) (hp₃ : 3 ≤ p) :
    (a (p^2)).gcd (a (p^2-1)) ≤ a (p^2) - a (p^2-1) ∧
    a (p^2) - a (p^2-1) ≤ a p := by
  have hpp : 3 ≤ p^2 := by nlinarith
  constructor
  · exact Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing (by omega : p^2-1 < p^2)))
      (Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
  have he : (p^2).properDivisors.lcm a = a p := by
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro d hd
      obtain ⟨j,hj,rfl⟩ := (Nat.mem_properDivisors_prime_pow hp _).mp hd
      exact term_dvd (show p^j ∣ p by simpa using pow_dvd_pow p (show j≤1 by omega))
    apply Finset.dvd_lcm
    exact (Nat.mem_properDivisors_prime_pow hp _).mpr ⟨1,by decide,pow_one _|>.symm⟩
  rw [recurrence (p^2) hpp,he,add_mul,one_mul]
  have := Nat.div_mul_le_self (a (p^2-1)) (a p)
  omega

theorem square (hp : 3 ≤ p) (ht : p.Prime) :
    a p ^ 2 ≤ a (p^2) := by
  have hu := OMA.A211384.prime_increment p hp ht
  have hc : (a p).Coprime (a (p-1)) := by
    rw [hu, Nat.coprime_self_add_left]; exact Nat.coprime_one_left _
  have hl := Nat.mul_lt_mul_of_pos_left (by omega : p-1 < p) ht.pos
  rw [← sq] at hl
  have hd : a p ∣ a (p^2) - a (p*(p-1)) :=
    Nat.dvd_sub (term_dvd (dvd_pow_self _ (by decide))) (term_dvd (dvd_mul_right ..))
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing hl)) hd
  have h₂ := Nat.le_of_dvd (apos (Nat.mul_pos ht.pos (by omega : 0 < p-1)))
    (hc.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  rw [sq, hu, Nat.mul_add, mul_one]
  rw [hu] at h₂
  omega


end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.bridge
#print axioms SuperGrowth.Triple.Plateau.square
