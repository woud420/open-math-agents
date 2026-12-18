import A211384Direct23Flat

/-!
# A positive quotient drop at a least bad double

If M(2d−1)+1 < 2L, a least bad double with composite half
forces a positive drop s. The product of s with the earlier
greedy multiplier is strictly below L. Every such drop reduces
to the joint residue t. A bound on L relative to the period
therefore pins down the exact drop.
-/

namespace A211384Direct23
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22
variable {J s : ℕ}

theorem drop (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (he : ¬Earlier (2*d)) (ht : M (2*d-1)+1<2*mult 2 (d-1)) :
    ∃ s, 0< s ∧ mult 2 d+s=mult 2 (d-1) ∧
      s*(a d/M d)< mult 2 (d-1) ∧
      s*a d+rise d=mult 2 (d-1)*(a d-a (d-1)) ∧
      2*mult 2 (d-1)≤ s*a d+(M (2*d-1)+1) := by
  obtain ⟨h₀,h₁,h₂,_⟩ := data (by omega) hu
  rw [prior_eq hu,mult_eq 2 (d-1)] at h₀
  have h₃ := increasing (show d-1<d by omega)
  have h₄ : 2≤a d-a (d-1) := by
    by_contra! hh
    exact he ⟨d,by omega,by omega,hn,by omega,by omega,by omega⟩
  have h₅ := Nat.mul_le_mul_left (mult 2 (d-1)) h₄
  rw [mul_comm _ 2,Nat.mul_sub] at h₅
  have h₆ : mult 2 d< mult 2 (d-1) := by
    by_contra! hh
    have := Nat.mul_le_mul_right (a d) hh
    omega
  let s := mult 2 (d-1)-mult 2 d
  have hs : 0< s := by unfold s;omega
  have hs' : mult 2 (d-1)=mult 2 d+s := by unfold s;omega
  have h₇ : s*a d+rise d=mult 2 (d-1)*(a d-a (d-1)) := by
    have h₈ := congrArg (· * a d) hs'
    rw [add_mul] at h₈
    rw [Nat.mul_sub]
    omega
  have h₈ := Nat.mul_le_mul_left (mult 2 (d-1)) (greedy d (by omega))
  have h₉ : s*(a d/M d)< mult 2 (d-1) := by
    suffices s*(a d/M d)*M d< mult 2 (d-1)*M d from Nat.lt_of_mul_lt_mul_right this
    rw [mul_assoc,Nat.div_mul_cancel (modulus_dvd (by omega))]
    omega
  rw [Nat.mul_sub] at h₇
  refine ⟨s,hs,hs'.symm,h₉,?_,by omega⟩
  rwa [Nat.mul_sub]

theorem determined (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (he : ¬Earlier (2*d)) (ht : M (2*d-1)+1<2*mult 2 (d-1))
    (hj : J∣M (2*d-1)) (hf : Fits d J (mult 2 (d-1)) t)
    (hw : mult 2 (d-1)≤ stride 2 d*J*(a d/M d)) :
    0<t ∧ mult 2 d+t=mult 2 (d-1) ∧ t*(a d/M d)< mult 2 (d-1) ∧
      t*a d+rise d=mult 2 (d-1)*(a d-a (d-1)) ∧
      2*mult 2 (d-1)≤ t*a d+(M (2*d-1)+1) := by
  obtain ⟨s,hs,h₀,h₁,h₂,h₃⟩ := drop hd hn hu he ht
  have h₄ := grid (by omega) hu hj hf
  rw [←h₀] at h₄
  have h₅ := (Nat.ModEq.add_left_cancel' _ h₄).eq_of_lt_of_lt
    (Nat.lt_of_mul_lt_mul_right (h₁.trans_le hw)) hf.1
  subst s
  exact ⟨hs,h₀,h₁,h₂,h₃⟩

end A211384Direct23
#print axioms A211384Direct23.drop
#print axioms A211384Direct23.determined
