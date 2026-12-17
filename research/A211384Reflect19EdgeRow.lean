import A211384Reflect19EdgeModulus

/-!
# Consequences at an arbitrary cofactor of the predecessor

Suppose 2d−1=pq, where p alone must be prime. Set U=a(pq)/a(p).
For each r|gcd(p−1,q−1), the exceptional case forces a(r)|3(U−1).
If r|d−1, it forces a(r)|U−1. Taking r=q−1 gives U>4a(q−1)/3.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


theorem edge_row (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1)
    (hp : p.Prime) (he : 2*d-1=p*q)
    (h₁ : r∣p-1) (h₂ : r∣q-1) :
    let U := mult q p
    a r∣3*(U-1) ∧ (r∣d-1 → a r∣U-1) := by
  intro U
  obtain ⟨_,_,hw,_,hz,hz',_⟩ := exact_before hd hu hv ha
  have h₃ : ¬2∣p*q := by omega
  have hp₀ : 3≤p := by
    have := hp.two_le
    have h₄ : ¬2∣p := fun h => h₃ (dvd_mul_of_dvd_left h q)
    omega
  have hq₀ : 0<q := by by_contra! h;rw [show q=0 by omega,mul_zero] at he;omega
  have h₄ : r∣2*d-2 := by
    have h := Nat.dvd_add (dvd_mul_of_dvd_left h₁ q) h₂
    rwa [Nat.sub_mul,one_mul,show p*q-q+(q-1)=2*d-2 by
      have := Nat.le_mul_of_pos_left q hp.pos;omega] at h
  have h₅ := term_dvd h₄
  rw [show 2*d-2=2*(d-1) by omega,mult_eq,hw] at h₅
  have h₇ := (term_dvd h₁).modEq_zero_nat.add_right 1
  rw [←OMA.A211384.prime_increment p hp₀ hp,zero_add] at h₇
  have h₈ := h₇.mul_left (mult q p)
  rw [←mult_eq,mul_comm q,←he,hz,hz',mul_one] at h₈
  have h₉ : 0<U := hq₀.trans_le (mult_lower hp.pos q)
  have aux {z : ℕ} (hw : a r∣z*a (d-1)) : a r∣z*(U-1) := by
    have h₀ := (hw.modEq_zero_nat.mul_left 4).add_right z
    rw [show 4*(z*a (d-1))+z=z*(4*a (d-1)+1) by ring,mul_zero,zero_add] at h₀
    have h := (Nat.modEq_iff_dvd' (show z≤z*U from Nat.le_mul_of_pos_right z h₉)).mp
      (h₀.symm.trans (h₈.mul_left z))
    rwa [Nat.mul_sub,mul_one]
  exact ⟨aux h₅,fun hh => by simpa using aux (z:=1) (by simpa using term_dvd hh)⟩

theorem edge_row_bound (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1)
    (hp : p.Prime) (he : 2*d-1=p*q)
    (hq : 3≤q) (h₁ : q-1∣p-1) :
    let U := mult q p
    4*a (q-1)<3*U := by
  intro U
  have h₃ : ¬2∣p*q := by omega
  have hp₀ : 3≤p := by
    have := hp.two_le
    have h₄ : ¬2∣p := fun h => h₃ (dvd_mul_of_dvd_left h q)
    omega
  obtain ⟨_,_,hw,_,hz,hz',_⟩ := exact_before hd hu hv ha
  have h₀ : (a (q-1)).Coprime (a p) :=
    (show (a (p-1)).Coprime (a p) by rw [OMA.A211384.prime_increment p hp₀ hp];simp).of_dvd_left
      (term_dvd h₁)
  have h₂ := Nat.le_of_dvd (pos _ (Nat.mul_pos (show 0<q-1 by omega) hp.pos))
    (h₀.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right (q-1) p))
      (term_dvd (dvd_mul_left p (q-1))))
  have h₄ := increasing.monotone (show (q-1)*p ≤ 2*d-2 by
    rw [Nat.sub_mul,one_mul,mul_comm q];omega)
  rw [show 2*d-2=2*(d-1) by omega,mult_eq 2 (d-1),hw] at h₄
  have h₅ : U*a p=4*a (d-1)+1 := by
    unfold U;rw [←mult_eq,mul_comm q,←he,hz,hz']
  have h₇ : 4*a (q-1)<3*U := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a p)
    rw [mul_assoc,mul_assoc,h₅];omega
  exact h₇

theorem edge_three (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1)
    (hp : p.Prime) (he : 2*d-1=p*q) (h₁ : q-1∣p-1) :
    3∣a (q-1) ∧ ¬9∣a (q-1) ∧ ¬8∣q-1 := by
  have h₀ := (exact_before hd hu hv ha).2.2.2.1
  have h₃ : ¬2∣p*q := by omega
  have hq : ¬2∣q := fun h => h₃ (dvd_mul_of_dvd_right h p)
  have hq' : 0<q := by omega
  have h₂ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣q-1 by omega))
  have h₄ := Nat.dvd_add (dvd_mul_of_dvd_left h₁ q) (dvd_refl (q-1))
  rw [Nat.sub_mul,one_mul,show p*q-q+(q-1)=2*d-2 by
    have := Nat.le_mul_of_pos_left q hp.pos;omega] at h₄
  have h₅ := term_dvd h₄
  rw [show 2*d-2=2*(d-1) by omega,mult_eq,(exact_before hd hu hv ha).2.2.1] at h₅
  have h₇ : ¬9∣a (q-1) := fun hh => by have := hh.trans h₅;omega
  exact ⟨h₂,h₇,fun hh => h₇ ((show 9∣a 8 by decide).trans (term_dvd hh))⟩

end A211384Reflect19
#print axioms A211384Reflect19.edge_row
#print axioms A211384Reflect19.edge_row_bound
#print axioms A211384Reflect19.edge_three
