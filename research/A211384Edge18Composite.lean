import A211384Edge18InteriorPair

/-!
# A divisor deletion of size at least three has a composite quotient
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Dual18

theorem no_semi (hl : FirstLow (p*q)) (hv : mult 2 (p*q)=2)
    (hp : p.Prime) (hq : q.Prime) : False := by
  have hh := first_semiprime hl hp hq
  have hh' := first_semiprime (show FirstLow (q*p) by rwa [mul_comm]) hq hp
  have h₀ := (by decide : 3∣a 2).trans (term_dvd (dvd_mul_right 2 (p*q)))
  rw [mult_eq 2 (p*q),hv,first_exact hl hv] at h₀
  have h₁ := (Nat.prime_three.dvd_mul.mp h₀).resolve_left (by decide)
  exact (Nat.prime_three.dvd_mul.mp ((h₁.trans (semi_upper hp hq)).trans
    (Nat.lcm_dvd_mul ..))).elim (three_not_prime_term hp (by omega))
      (three_not_prime_term hq (by omega))

theorem deletion_composite (hl : FirstLow (p*m)) (hv : mult 2 (p*m)=2)
    (hp : 3≤p) (hm : 8≤ m) : ¬(mult p m).Prime := by
  have h₀ := Nat.mul_le_mul_right m hp
  have h₁ := before_low hl hm (by omega : m<p*m)
  have h₂ : mult p (2*m)*mult 2 m = 2*mult p m := by
    apply Nat.eq_of_mul_eq_mul_right (pos m (by omega))
    rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq,←mult_eq,mul_left_comm p,mult_eq 2 (p*m),hv]
  have h₃ := mult_lower (by omega : 0<2*m) p
  intro h
  have h₄ : mult p m ∣ mult p (2*m)*mult 2 m := by rw [h₂];exact dvd_mul_left ..
  rcases h.dvd_mul.mp h₄ with ht|ht
  · have h₅ := Nat.le_of_dvd (by omega : 0< mult p (2*m)) ht
    have h₆ := Nat.mul_le_mul h₅ h₁
    have := h.pos
    omega
  have h₅ := Nat.le_of_dvd (by omega : 0< mult 2 m) ht
  have h₆ := Nat.mul_le_mul (hp.trans h₃) h₅
  have := h.pos
  omega

theorem first169 (hl : FirstLow (169*q)) (hq : q.Prime) (hv : mult 2 (169*q)=2) :
    False := by
  have hd := hl.large
  have ha := first_exact hl hv
  have hc : Cut 13 2 (13^1*q) 1 2 3851 := by
    apply Cut.at_power (t:=1) (by decide) hq
    unfold missing mult
    rw [←table_eq (13*(13^1)) (by decide) (by decide),←table_eq (13^1) (by decide) (by decide),
      ←table_eq (2*(13*(13^1))) (by decide) (by decide)]
    decide +kernel
  have h₀ := hc.dvd (by decide) (by omega) (by omega) (by decide) (by decide)
    (by rw [one_mul,show 13*(13^1*q)=169*q by omega];exact ha)
    (by rwa [show 13*(13^1*q)=169*q by omega])
  rw [pow_one,one_mul] at h₀
  have hy := mult_lower (by omega : 0<13*q) 13
  have hp : Nat.Prime 3851 := by decide +kernel
  have hz : mult 13 (13*q)=3851 := ((Nat.dvd_prime hp).mp h₀).resolve_left (by omega)
  rw [show 169*q=13*(13*q) by omega] at hl hv
  exact deletion_composite hl hv (by decide) (by omega) (by rwa [hz])

end A211384Edge18
#print axioms A211384Edge18.no_semi
#print axioms A211384Edge18.deletion_composite
#print axioms A211384Edge18.first169
