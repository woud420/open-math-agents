import A211384Direct24Large

/-!
# Nonzero residues after the upper trial

Compare the large modulus J to the trial shift 2L−1. Its two
gcd factors can exclude the entire interval [2L,J+1] at once.
Given T<2L and a least bad double, the drop is positive. Its exact
value is determined whenever the period times the smaller
greedy multiplier is at least L.
-/

namespace A211384Direct24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22 A211384Direct23
variable {b c h J : ℕ}

theorem under (hd : 3≤d) (hu : Bad (2*d))
    (hj : M (2*d-1)+1<2*mult 2 (d-1)-1+anchor d (2*mult 2 (d-1)-1)) :
    rise d<2*mult 2 (d-1) := by
  have h₀ := upper hd hu hj
  have h₁ := mult_lower (by omega : 0<d-1) 2
  omega

theorem positive (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (he : ¬Earlier (2*d)) (ht : rise d<2*mult 2 (d-1)) :
    ∃ s, 0< s ∧ mult 2 d+s=mult 2 (d-1) ∧
      s*(a d/M d)< mult 2 (d-1) ∧
      s*a d+rise d=mult 2 (d-1)*(a d-a (d-1)) := by
  obtain ⟨h₀,h₁,_,_⟩ := data (by omega) hu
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
  exact ⟨s,hs,hs'.symm,h₉,h₇⟩

theorem scaled_drop (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (he : ¬Earlier (2*d)) (ha : h*(M (2*d-1)+1)<b+weight d h b)
    (hb : b<h*(2*mult 2 (d-1))) (hj : J∣M (2*d-1))
    (hf : Fits d J (mult 2 (d-1)) t)
    (hw : mult 2 (d-1)≤ stride 2 d*J*(a d/M d)) :
    0<t ∧ mult 2 d+t=mult 2 (d-1) ∧ t*(a d/M d)< mult 2 (d-1) ∧
      t*a d+rise d=mult 2 (d-1)*(a d-a (d-1)) ∧
      h*(2*mult 2 (d-1))≤h*(t*a d)+b := by
  have h₀ := cut (by omega) hu (data (by omega) hu).2.2.1 ha
  have h₁ := Nat.lt_of_mul_lt_mul_left (h₀.trans_lt hb)
  obtain ⟨s,hs,h₂,h₃,h₄⟩ := positive hd hn hu he h₁
  have h₅ := grid (by omega) hu hj hf
  rw [←h₂] at h₅
  have h₆ := (Nat.ModEq.add_left_cancel' _ h₅).eq_of_lt_of_lt
    (Nat.lt_of_mul_lt_mul_right (h₃.trans_le hw)) hf.1
  subst s
  have h₇ := increasing (show d-1<d by omega)
  have h₈ : 2≤a d-a (d-1) := by
    by_contra! hh
    exact he ⟨d,by omega,by omega,hn,by omega,by omega,by omega⟩
  refine ⟨hs,h₂,h₃,h₄,?_⟩
  have h₉ := Nat.mul_le_mul_left h (Nat.mul_le_mul_left (mult 2 (d-1)) h₈)
  rw [mul_comm _ 2,←h₄,mul_add] at h₉
  omega

end A211384Direct24
#print axioms A211384Direct24.under
#print axioms A211384Direct24.scaled_drop
