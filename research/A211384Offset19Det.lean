import A211384GreedyBlock

/-!
# Comparing a deletion at a unit step with a divisor of its predecessor

Suppose n=kd, n−1=lm, and d−1=lx. The two products k(d−1)
and l(kx) give the same earlier index. We compare the separate rises
from d−1 to d and kx to m, weighted by the two *final* quotients.
The determinant is divisible by a gcd of two earlier terms.
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
variable {d n k l m x y u v i j b c g h w r s T : ℕ}

/-- The two weighted rises differ by one, up to a multiple of T.
The strict inequalities bound that error in both directions. -/
def Band (T r s : ℕ) : Prop := r<s+T ∧ s<r+T

theorem band_eq (h : r ≡ s [MOD T]) (ht : Band T r s) : r=s := by
  rcases lt_trichotomy r s with h₀|h₀|h₀
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₀) ((Nat.modEq_iff_dvd' h₀.le).mp h)
    exact False.elim (by have := ht.2;omega)
  · exact h₀
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₀) ((Nat.modEq_iff_dvd' h₀.le).mp h.symm)
  exact False.elim (by have := ht.1;omega)

theorem determinant (h : Bad n) (hn : n=k*d) (hm : n-1=l*m)
    (hi : i≤m) :
    let U := mult k d
    let W := mult l m
    let G := a d-a (d-1)
    let H := a m-a i
    U*a (d-1)+U*G = W*a i+(W*H+1) ∧ U.Coprime W := by
  intro U W G H
  have he₁ : a n=U*a d := by rw [hn];exact mult_eq ..
  have he₂ : a (n-1)=W*a m := by rw [hm];exact mult_eq ..
  have hu := h.2.2.2.2
  rw [he₁,he₂] at hu
  constructor
  · have h₁ := increasing.monotone (show d-1 ≤ d by omega)
    have h₂ := increasing.monotone hi
    rw [←mul_add,←add_assoc,←mul_add,Nat.add_sub_of_le h₁,Nat.add_sub_of_le h₂]
    exact hu
  have hc : (U*a d).Coprime (W*a m) := by rw [hu];simp
  exact (hc.of_dvd_left (dvd_mul_right ..)).of_dvd_right (dvd_mul_right ..)

theorem congruence (h : Bad n) (hn : n=k*d) (hm : n-1=l*m)
    (hi : i≤m) :
    mult k d*(a d-a (d-1)) ≡ mult l m*(a m-a i)+1 [MOD (a (d-1)).gcd (a i)] := by
  let T := (a (d-1)).gcd (a i)
  have h₁ : T ∣ mult k d*a (d-1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _
  have h₂ : T ∣ mult l m*a i := dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _
  have hh := (determinant h hn hm hi).1
  apply Nat.ModEq.add_left_cancel' (mult k d*a (d-1))
  rw [hh]
  exact (h₂.modEq_zero_nat.trans h₁.modEq_zero_nat.symm).add (Nat.ModEq.refl _)

def Balanced (k d l m i : ℕ) : Prop :=
  mult k d*a (d-1)=mult l m*a i

theorem balance (h : Bad n) (hn : n=k*d) (hm : n-1=l*m)
    (hi : i≤m)
    (hb : Band ((a (d-1)).gcd (a i)) (mult k d*(a d-a (d-1))) (mult l m*(a m-a i)+1)) :
    Balanced k d l m i ∧ mult k d*(a d-a (d-1))=mult l m*(a m-a i)+1 := by
  have he := band_eq (congruence h hn hm hi) hb
  have hh := (determinant h hn hm hi).1
  unfold Balanced
  exact ⟨by omega,he⟩

theorem Balanced.divides (hb : Balanced k d l m i)
    (hc : (mult k d).Coprime (mult l m)) :
    mult k d ∣ a i ∧ mult l m ∣ a (d-1) := by
  constructor
  · apply hc.dvd_of_dvd_mul_left
    rw [←show mult k d*a (d-1) = mult l m*a i from hb]
    exact dvd_mul_right ..
  apply hc.symm.dvd_of_dvd_mul_left
  rw [show mult k d*a (d-1) = mult l m*a i from hb]
  exact dvd_mul_right ..

end A211384Offset19
#print axioms A211384Offset19.determinant
#print axioms A211384Offset19.congruence
#print axioms A211384Offset19.balance
#print axioms A211384Offset19.Balanced.divides
