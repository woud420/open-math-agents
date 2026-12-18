import A211384Direct23Canonical

/-!
# Simultaneous reduction of the quotient and the joint residue

Write X=a(d), T=a(2d)-a(2d-2), G=a(d)-a(d-1),
L=Q₂(d-1) and P=J M(2d)/X with J dividing M(2d-1).
Then LG is congruent to tX+T modulo PX. For any natural h,
reduce hL modulo PX and ht modulo P. These two reductions
give a new test for a smaller unit step even if LG is very large.
-/

namespace A211384Direct23
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22
variable {L J z h b : ℕ}

theorem growth_residue (hd : 3≤d) (hu : Bad (2*d))
    (hj : J∣M (2*d-1)) (hf : Fits d J (mult 2 (d-1)) t) :
    mult 2 (d-1)*(a d-a (d-1)) ≡ t*a d+rise d [MOD stride 2 d*J*a d] := by
  obtain ⟨h₀,_,_,_⟩ := data hd hu
  rw [prior_eq hu,mult_eq 2 (d-1)] at h₀
  have h₁ := (grid hd hu hj hf).mul_right' (a d)
  rw [add_mul,←h₀] at h₁
  apply Nat.ModEq.add_left_cancel' (mult 2 (d-1)*a (d-1))
  rw [←mul_add,Nat.add_sub_of_le (increasing (by omega : d-1<d)).le]
  rwa [add_comm (t*a d),←add_assoc]

theorem scale (hd : 3≤d) (hu : Bad (2*d))
    (hj : J∣M (2*d-1)) (hf : Fits d J (mult 2 (d-1)) t)
    (hz : h*t ≡ z [MOD stride 2 d*J]) :
    h*mult 2 (d-1)*(a d-a (d-1)) ≡ z*a d+h*rise d [MOD stride 2 d*J*a d] := by
  have h₀ := (growth_residue hd hu hj hf).mul_left h
  rw [←mul_assoc,mul_add,←mul_assoc] at h₀
  exact h₀.trans ((hz.mul_right' (a d)).add_right _)

theorem reduced_pressure (hd : 3≤d) (hu : Bad (2*d))
    (hj : J∣M (2*d-1)) (hf : Fits d J (mult 2 (d-1)) t)
    (hb : h*mult 2 (d-1) ≡ b [MOD stride 2 d*J*a d])
    (hz : h*t ≡ z [MOD stride 2 d*J]) :
    z*a d+h*floorGap d≤b*(a d-a (d-1)) ∨
      b*(a d-a (d-1))+stride 2 d*J*a d≤z*a d+h*(M (2*d-1)+1) := by
  have h₀ := (hb.symm.mul_right (a d-a (d-1))).trans (scale hd hu hj hf hz)
  have h₁ := Nat.mul_le_mul_left h (floor_le hd hu)
  have h₂ := Nat.mul_le_mul_left h (data hd hu).2.2.1
  rcases le_or_gt (z*a d+h*rise d) (b*(a d-a (d-1))) with h₃|h₃
  · exact .inl (by omega)
  have h₄ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₃) ((Nat.modEq_iff_dvd' h₃.le).mp h₀)
  exact .inr (by omega)

theorem reduced_descent (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (hj : J∣M (2*d-1)) (hf : Fits d J (mult 2 (d-1)) t)
    (hb : h*mult 2 (d-1) ≡ b [MOD stride 2 d*J*a d])
    (hz : h*t ≡ z [MOD stride 2 d*J])
    (hg : b*M d<z*a d+h*floorGap d)
    (ht : z*a d+h*(M (2*d-1)+1)<2*b+stride 2 d*J*a d) :
    Bad d ∧ Earlier (2*d) := by
  have h₀ := (Nat.mul_le_mul_left b (greedy d (by omega))).trans_lt hg
  have h₁ := (reduced_pressure (by omega) hu hj hf hb hz).resolve_left h₀.not_ge
  have h₂ := increasing (show d-1<d by omega)
  have h₃ : a d=a (d-1)+1 := by
    by_contra! hh
    have h₄ := Nat.mul_le_mul_left b (show 2≤a d-a (d-1) by omega)
    rw [mul_comm _ 2] at h₄
    omega
  have h₄ : Bad d := ⟨by omega,hn,by omega,by omega,h₃⟩
  exact ⟨h₄,d,by omega,h₄⟩

end A211384Direct23
#print axioms A211384Direct23.reduced_descent
