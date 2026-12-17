import A211384Offset19Steady

/-!
# The common part of two deletion quotients

Subtracting the two weighted comparisons cancels both the upper
term and the long part of the intervening interval. If the residual
is smaller than the modulus it vanishes. Coprimality from the bad
step then forces the gcd of the deletion quotients to divide a
difference of earlier terms.
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
variable {d n k l m x y u v i j b c g h w r s T : ℕ}

variable {p q : ℕ}

def jump (x : ℕ) := a x-a (x-1)

def modulus (k d l m i : ℕ) :=
  (mult k d*a (d-1)).gcd (mult l m*a i)

theorem weighted (h : Bad n) (hn : n=k*d) (hm : n-1=l*m)
    (hi : i≤m) :
    mult k d*jump d ≡ mult l m*(a m-a i)+1 [MOD modulus k d l m i] := by
  have h₁ := Nat.gcd_dvd_left (mult k d*a (d-1)) (mult l m*a i)
  have h₂ := Nat.gcd_dvd_right (mult k d*a (d-1)) (mult l m*a i)
  apply Nat.ModEq.add_left_cancel' (mult k d*a (d-1))
  rw [jump, (determinant h hn hm hi).1]
  exact (h₂.modEq_zero_nat.trans h₁.modEq_zero_nat.symm).add (Nat.ModEq.refl _)

def pairMod (p u q v l m i j : ℕ) :=
  (modulus p u l m i).gcd (modulus q v l m j)

theorem comparison (h : Bad n) (hp : n=p*u) (hq : n=q*v) (hm : n-1=l*m)
    (hi : i≤m) (hj : j≤ i) :
    mult p u*jump u + mult l m*(a i-a j) ≡ mult q v*jump v
      [MOD pairMod p u q v l m i j] := by
  have h₁ := (weighted h hp hm hi).of_dvd (Nat.gcd_dvd_left _ (modulus q v l m j))
  have h₂ := (weighted h hq hm (hj.trans hi)).of_dvd (Nat.gcd_dvd_right (modulus p u l m i) _)
  have h₃ := increasing.monotone hi
  have h₄ := increasing.monotone hj
  refine (h₁.add (Nat.ModEq.refl _)).trans (?_ : _ ≡ _ [MOD pairMod p u q v l m i j])
  rw [add_right_comm,←mul_add,show a m-a i+(a i-a j)=a m-a j by omega]
  exact h₂.symm

theorem short_interval (h : Bad n) (hp : n=p*u) (hq : n=q*v) (hm : n-1=l*m)
    (hi : i≤m) (hj : j< i) (hj₀ : 2≤j)
    (hb : Band (pairMod p u q v l m i j)
      (mult p u*jump u+mult l m*(a i-a j)) (mult q v*jump v)) :
    let C := (mult p u).gcd (mult q v)
    mult p u*jump u+mult l m*(a i-a j)=mult q v*jump v ∧
    C ∣ a i-a j ∧ C ≤ cost j (i-j) := by
  intro C
  have he := band_eq (comparison h hp hq hm hi hj.le) hb
  have hc : C.Coprime (mult l m) := (determinant h hp hm hi).2.of_dvd_left
    (Nat.gcd_dvd_left ..)
  have hd : C ∣ a i-a j := by
    apply hc.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) (jump u))).mp
    rw [he]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _
  have hu := cost_bound hj₀ (i-j)
  rw [Nat.add_sub_of_le hj.le] at hu
  exact ⟨he,hd,(Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing hj)) hd).trans (by omega)⟩

theorem joint (h : Bad n) (hp : n=p*u) (hq : n=q*v) (hm : n-1=l*m)
    (hi : i≤m) (hj : j< i) (hj₀ : 2≤j)
    (hb : Balanced p u l m i) (hb' : Balanced q v l m j) :
    let C := (mult p u).gcd (mult q v)
    C ∣ (a i).gcd (a j) ∧ C ∣ a i-a j ∧ C ≤ cost j (i-j) := by
  intro C
  have h₁ : C∣a i := (Nat.gcd_dvd_left ..).trans (hb.divides (determinant h hp hm hi).2).1
  have h₂ : C∣a j :=
    (Nat.gcd_dvd_right ..).trans (hb'.divides (determinant h hq hm (hj.le.trans hi)).2).1
  have h₃ := Nat.dvd_sub h₁ h₂
  have hu := cost_bound hj₀ (i-j)
  rw [Nat.add_sub_of_le hj.le] at hu
  exact ⟨Nat.dvd_gcd h₁ h₂,h₃,(Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing hj)) h₃).trans
    (by omega)⟩

end A211384Offset19
#print axioms A211384Offset19.weighted
#print axioms A211384Offset19.comparison
#print axioms A211384Offset19.short_interval
#print axioms A211384Offset19.joint
