import A211384Direct23Grid

/-!
# Descent from membership in a single interval of residues

All tests involve indices through 2d−2 and the two final moduli.
The previous doubling quotient may have arbitrarily large product
with the smaller increment. The threshold grows with the distance
to the next residue determined by both congruences.
-/

namespace A211384Direct23
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22
variable {J L c : ℕ}

def floorGap (d : ℕ) : ℕ :=
  Nat.gcd (M (2*d)) (a (2*(d-1)))

theorem floor_le (hd : 3≤d) (hu : Bad (2*d)) : floorGap d≤ rise d := by
  have h₀ := Nat.sub_pos_of_lt (increasing (show 2*(d-1)<2*d by omega))
  have h₁ : floorGap d∣a (2*d) := (Nat.gcd_dvd_left ..).trans
    (modulus_dvd (show 3≤2*d by omega))
  have h₂ : floorGap d∣a (2*(d-1)) := Nat.gcd_dvd_right ..
  rw [rise,←hu.2.2.2.2]
  exact Nat.le_of_dvd h₀ (Nat.dvd_sub h₁ h₂)

theorem pressure (hd : 3≤d) (hu : Bad (2*d)) (hj : J∣M (2*d-1))
    (hf : Fits d J (mult 2 (d-1)) t) :
    t*a d+floorGap d≤ mult 2 (d-1)*(a d-a (d-1)) ∨
    (stride 2 d*J-t)*a d+mult 2 (d-1)*(a d-a (d-1))≤M (2*d-1)+1 := by
  obtain ⟨h₀,_,h₁,_⟩ := data hd hu
  have h₂ := floor_le hd hu
  have h₃ := Nat.mul_le_mul_left (mult 2 (d-1)) (increasing (by omega : d-1<d)).le
  rw [prior_eq hu,mult_eq 2 (d-1)] at h₀
  simp only [Nat.mul_sub (mult 2 (d-1))]
  rcases neighbors hd hu hj hf with h|h
  · have h₄ := Nat.mul_le_mul_right (a d) h
    rw [add_mul] at h₄
    exact .inl (by omega)
  have h₄ := Nat.mul_le_mul_right (a d) h
  rw [add_mul] at h₄
  exact .inr (by omega)

theorem descent (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (hj : J∣M (2*d-1)) (hf : Fits d J (mult 2 (d-1)) t)
    (hg : mult 2 (d-1)*(a d-a (d-1))< t*a d+floorGap d)
    (ht : M (2*d-1)+1<(stride 2 d*J-t)*a d+2*mult 2 (d-1)) :
    Bad d ∧ Earlier (2*d) := by
  have h₀ := (pressure (by omega) hu hj hf).resolve_left hg.not_ge
  have h₁ := increasing (by omega : d-1<d)
  have h₂ : a d=a (d-1)+1 := by
    by_contra! hh
    have h₃ := Nat.mul_le_mul_left (mult 2 (d-1)) (by omega : 2≤a d-a (d-1))
    rw [mul_comm _ 2] at h₃
    omega
  have hb : Bad d := ⟨by omega,hn,by omega,by omega,h₂⟩
  exact ⟨hb,d,by omega,hb⟩

theorem earlier_moduli (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (hj : J∣M (2*d-1)) (hf : Fits d J (mult 2 (d-1)) t)
    (hg : mult 2 (d-1)*M d< t*a d+floorGap d)
    (ht : M (2*d-1)+1<(stride 2 d*J-t)*a d+2*mult 2 (d-1)) :
    Bad d ∧ Earlier (2*d) :=
  descent hd hn hu hj hf ((Nat.mul_le_mul_left _ (greedy d (by omega))).trans_lt hg) ht

end A211384Direct23
#print axioms A211384Direct23.descent
#print axioms A211384Direct23.earlier_moduli
