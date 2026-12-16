import A211384ShortBinary

/-!
# An additional overlap test at powers of two
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

open A211384Universal.Budget A211384GreedyTable.Fifth
variable {q t u i k : ℕ}

private theorem table_64 : mult 2 64=18 ∧ mult 3 64=216 := by
  unfold mult
  rw [←table_eq (2*64) (by decide) (by decide),←table_eq 64 (by decide) (by decide),
    ←table_eq (3*64) (by decide) (by decide)]
  decide +kernel

private theorem overlap (hd : Nat.gcd 18 u=2 ∨ Nat.gcd 18 u=1 ∨ Nat.gcd 18 u=3)
    (hb : 216∣i*u) (hi : 0 < i) (hl : i < 4*(18 / Nat.gcd 18 u)) :
    Nat.gcd 18 u=2 ∧ i=27 := by
  rcases hd with hd|hd|hd
  · have ha : Nat.Coprime 3 u := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by
      intro h
      have hx := Nat.dvd_gcd (by decide : 3∣18) h
      omega)
    have hx : 27∣i := (ha.pow_left 3).dvd_of_dvd_mul_right
      ((by decide : 27∣216).trans hb)
    rw [hd] at hl
    omega
  · have ha : Nat.Coprime 18 u := hd
    have hx : 216∣i := ((ha.pow_left 3).of_dvd_left (by decide : 216∣18^3)).dvd_of_dvd_mul_right hb
    rw [hd] at hl
    omega
  have ha : Nat.Coprime 2 u := (by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr (by
    intro h
    have hx := Nat.dvd_gcd (by decide : 2∣18) h
    omega)
  have hx : 8∣i := (ha.pow_left 3).dvd_of_dvd_mul_right ((by decide : 8∣216).trans hb)
  have hy : 9∣i*(u/3) := by
    have hh : 3∣u := by rw [←hd];exact Nat.gcd_dvd_right _ _
    have hh' := Nat.mul_div_cancel' hh
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)
    rw [mul_left_comm,hh']
    exact (by decide : 3*9∣216).trans hb
  have hz : Nat.Coprime 3 (u/3) := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by
    intro h
    have hh : 3∣u := by rw [←hd];exact Nat.gcd_dvd_right _ _
    have hh' := Nat.mul_div_cancel' hh
    have hy' := Nat.mul_dvd_mul_left 3 h
    rw [hh'] at hy'
    have := Nat.dvd_gcd (by decide : 3*3∣18) hy'
    omega)
  have hh : 9∣i := (hz.pow_left 2).dvd_of_dvd_mul_right hy
  rw [hd] at hl
  omega


theorem high_128 (hq : q.Prime) (hv : mult 2 (128*q)=2)
    (hw : 2 < mult 2 (128*q-1)) (he : ¬Earlier (256*q)) :
    M (128*q)=9*a (64*q) ∧ a (128*q)=18*a (64*q) ∧
    mult 2 (128*q-1)=3 ∧ mult 3 (64*q)=27 ∧ 8∣mult q 64 := by
  have := hq.two_le
  obtain ⟨h₂,h₃⟩ := table_64
  have ht : TwoBases 2 q 64 := raised Nat.prime_two hq 6
  have hg := top_eq ht
  rw [show 2*q*64=128*q by omega,show q*64=64*q by omega] at hg
  unfold top missing at hg
  rw [h₂] at hg
  have hh := half_modulus (m:=64*q) (by omega)
    (by rwa [show 2*(64*q)=128*q by omega]) (by rwa [show 2*(64*q)=128*q by omega])
    (by rwa [show 4*(64*q)=256*q by omega])
  rw [show 2*(64*q)=128*q by omega,hg] at hh
  have h₀ := Nat.le_of_mul_le_mul_right hh.1 (pos _ (by omega : 0<64*q))
  have h₁ := Nat.gcd_dvd_left 18 (mult q 64)
  have h₄ := Nat.gcd_pos_of_pos_left (mult q 64) (by decide : 0<18)
  have hd : Nat.gcd 18 (mult q 64)=2 ∨ Nat.gcd 18 (mult q 64)=1 ∨
      Nat.gcd 18 (mult q 64)=3 := by
    have := Nat.mul_div_cancel' h₁
    have := Nat.mul_le_mul_left (Nat.gcd 18 (mult q 64)) h₀
    omega
  have hz := term_dvd (Nat.mul_dvd_mul_left 3 (dvd_mul_right 64 q))
  rw [mult_eq 3 64,h₃,mult_eq 3 (64*q),mul_comm 64 q,mult_eq q 64,←mul_assoc] at hz
  have hx := Nat.dvd_of_mul_dvd_mul_right (pos _ (by decide : 0<64)) hz
  rw [show q*64=64*q by omega] at hx
  have hu := increasing (show 3*(64*q)<2*(128*q) by omega)
  rw [mult_eq 3 (64*q),mult_eq 2 (128*q),hv] at hu
  have hu' : a (128*q) ≤ 2*M (128*q) := by
    rcases (sharp_drop (by omega) hv hw).2 with h|h <;> omega
  have hl := hu.trans_le (Nat.mul_le_mul_left 2 hu')
  rw [hg,←mul_assoc,←mul_assoc] at hl
  have hl' := Nat.lt_of_mul_lt_mul_right hl
  have h₅ := mult_lower (by omega : 0<64*q) 3
  obtain ⟨h₆,h₇⟩ := overlap hd hx (by omega) hl'
  rw [h₆,show 18/2=9 by decide] at hg
  rw [h₇] at hu
  rw [h₇] at hx
  have h₈ := (sharp_drop (by omega) hv hw).2.resolve_left (by omega)
  exact ⟨hg,by omega,h₈.2.1,h₇,by omega⟩

end A211384Short
#print axioms A211384Short.high_128
