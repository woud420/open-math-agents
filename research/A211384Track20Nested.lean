import A211384Track20Transmit

/-!
# Two short final intervals force a strict change on the inner scale
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {K F S : ℕ}

theorem nested (hr : 2≤r) (ht : 2≤t) (hd : 26≤d)
    (hf : F=mult r (t*d)) (hs : S=mult t d)
    (hk : K=mult (r*t) d)
    (he : a (r*t*d)=a (r*t*(d-1))+K)
    (hy : K≤a (d-1))
    (hw : a (r*(t*d)) < a (r*(t*d-1))+2*F)
    (hm : ¬Bad (t*d)) :
    let R := mult r (t*(d-1))
    let P := mult r (t*d-1)
    let H := a (t*(d-1))
    let D := a (t*d-1)-H
    let W := a (r*(t*d))-a (r*(t*d-1))
    F<P ∧ P≤R ∧ P*D+W=K+(R-P)*H ∧ H+K≤F*(a (t*d)-H) := by
  intro R P H D W
  obtain ⟨hK,hF,hS⟩ := exact_factor (by omega) (by omega) (by omega) hf hs hk
  have h₀ := Nat.le_mul_of_pos_right F hS
  have h₁ := Nat.le_mul_of_pos_left d (show 0<t by omega)
  have h₂ := Nat.mul_lt_mul_of_pos_left (by omega : 1<d) (by omega : 0<t)
  rw [mul_one] at h₂
  have h₃ : t*(d-1)<t*d-1 := by rw [Nat.mul_sub,mul_one];omega
  have h₄ := increasing h₃
  have h₅ := increasing.monotone (Nat.le_mul_of_pos_left (d-1) (by omega : 0<t))
  have h₆ := increasing (Nat.mul_lt_mul_of_pos_left h₃ (by omega : 0<r))
  have h₇ := increasing (Nat.mul_lt_mul_of_pos_left (show t*d-1<t*d by omega)
    (by omega : 0<r))
  rw [mul_assoc,mul_assoc r t (d-1)] at he
  have h₈ : a (r*(t*d))=F*a (t*d) := by rw [hf,←mult_eq]
  have h₉ : a (r*(t*(d-1)))=R*H := mult_eq _ _
  have h₁₀ : a (r*(t*d-1))=P*a (t*d-1) := mult_eq _ _
  have h₁₁ := increasing (show t*d-1<t*d by omega)
  change a (d-1)≤H at h₅
  change H<a (t*d-1) at h₄
  have h₁₂ : F<P := by
    by_contra! hh
    have h₁₃ : P=F := by
      by_contra! hn
      have ht' := Nat.mul_le_mul_right (a (t*d-1)) (show P<F by omega)
      rw [Nat.succ_mul] at ht'
      have := Nat.mul_le_mul_left F h₁₁.le
      omega
    have hb := (final_iff (by omega : 26≤t*d)
      (Nat.not_prime_of_dvd_of_ne (dvd_mul_right t d) (by omega) h₂.ne) hr
      (by rw [←hf];omega) (by omega)).mpr ⟨h₁₃.trans hf,by rw [←hf];omega⟩
    exact hm hb
  have h₁₃ : P≤R := by
    by_contra! hh
    have ht' := Nat.mul_le_mul_right H hh
    rw [Nat.succ_mul] at ht'
    have := Nat.mul_le_mul_left P h₄.le
    omega
  refine ⟨h₁₂,h₁₃,?_,?_⟩
  · unfold D W
    rw [Nat.mul_sub P,Nat.sub_mul]
    have := Nat.mul_le_mul_left P h₄.le
    have := Nat.mul_le_mul_right H h₁₃
    omega
  have ht' := Nat.mul_le_mul_right H (show F<R by omega)
  rw [Nat.succ_mul] at ht'
  rw [Nat.mul_sub F]
  omega

end A211384Track20
#print axioms A211384Track20.nested
