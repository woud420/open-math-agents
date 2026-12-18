import A211384Track20Gap

/-!
# Exact determination of the outer increase from a short interior block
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
variable {K A R : ℕ}

theorem partial_rise (hr : 0<r) (ht : 0<t) (hd : 2≤d)
    (ha : A=mult t (d-1)) (hk : K=mult (r*t) d)
    (he : a (r*t*d)=a (r*t*(d-1))+K) (hy : K≤a (d-1))
    (hu : a d=a (d-1)+1) (hi : t*(d-1)< i) (hj : i<t*d)
    (hw : a i-a (t*(d-1))≤A^2) :
    let R := mult r (t*(d-1))
    let D := a i-a (t*(d-1))
    D<A ∧ K=R*A ∧ mult r i=R ∧
      a (r*t*d)=a (r*i)+R*(A-D) ∧
      ∀ j, t*(d-1)≤j → j≤ i → mult r j=R := by
  intro R D
  have h₁ := gap hr ht hd ha hk he hy hu hi hj.le
  obtain ⟨hp,_,hh⟩ := h₁.resolve_right (fun h => hw.not_gt h.2.2)
  have h₂ := hh hj
  have h₃ := mult_eq (r*t) d
  rw [←hk,he,hu,mul_add,mul_one] at h₃
  have h₄ : K=R*A := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<d-1))
    unfold R
    rw [ha,mul_assoc (mult _ _),←mult_eq,←mult_eq,←mul_assoc]
    omega
  refine ⟨h₂,h₄,hp,?_,?_⟩
  · rw [he,mul_assoc r t (d-1),mult_eq r (t*(d-1)),mult_eq r i,hp,h₄,
      show R=mult r (t*(d-1)) by rfl,←mul_add,←mul_add]
    have := increasing hi
    congr 1
    unfold D
    omega
  intro j h₅ h₆
  rcases h₅.eq_or_lt with h|h
  · rw [←h]
  exact ((gap hr ht hd ha hk he hy hu h (h₆.trans hj.le)).resolve_right (fun h' =>
    h'.2.2.not_ge ((Nat.sub_le_sub_right (increasing.monotone h₆) _).trans hw))).1

theorem two_step (hr : 0<r) (hd : 2≤d)
    (ha : A=mult 2 (d-1)) (hk : K=mult (r*2) d)
    (he : a (r*2*d)=a (r*2*(d-1))+K) (hy : K≤a (d-1))
    (hu : a d=a (d-1)+1) (hp : (2*d-1).Prime) :
    let W := a (r*2*d)-a (r*(2*d-1))
    K=mult r (2*(d-1))*A ∧
      W=mult r (2*(d-1))*(A-1) ∧ K≤2*W ∧
      (W<2*mult r (2*d) → A=2 ∧ mult 2 d≤3) := by
  intro W
  have h₀ := OMA.A211384.prime_increment _ (by omega : 3≤2*d-1) hp
  rw [show 2*d-1-1=2*(d-1) by omega] at h₀
  have h₁ := mult_lower (by omega : 0<d-1) 2
  have h₂ := Nat.pow_le_pow_left (show 2≤A by omega) 2
  obtain ⟨_,h₃,_,h₄,_⟩ := partial_rise hr (by decide) hd ha hk he hy hu
    (by omega : 2*(d-1)<2*d-1) (by omega) (by omega)
  rw [show a (2*d-1)-a (2*(d-1))=1 by omega] at h₄
  have h₅ : W=mult r (2*(d-1))*(A-1) := by unfold W;omega
  have h₆ : K≤2*W := by
    rw [h₃,h₅,mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨h₃,h₅,h₆,?_⟩
  intro h
  have h₇ := (exact_factor hr (by decide) hd rfl rfl hk).1
  have h₈ := mult_lower (by omega : 0<d) 2
  have h₉ : mult 2 d≤3 := by
    by_contra! hh
    have := Nat.mul_le_mul_left (mult r (2*d)) hh
    rw [←h₇,mul_comm] at this
    omega
  have h₁₁ : mult 2 (d-1)≤ mult 2 d := by
    by_contra! hh
    have h₁₂ := Nat.mul_le_mul_right (a (d-1)) hh
    rw [Nat.succ_mul,←mult_eq 2 (d-1)] at h₁₂
    have h₁₃ := increasing (by omega : 2*(d-1)<2*d)
    rw [mult_eq 2 d,hu,mul_add,mul_one] at h₁₃
    have h₁₄ := (exact_factor hr (by decide) hd rfl rfl hk).2.1
    have := Nat.le_mul_of_pos_left (mult 2 d) h₁₄
    omega
  have h₁₂ : A≠3 := by
    intro hx
    have ht : mult 2 d=3 := by omega
    rw [ht] at h₇
    rw [hx] at h₃ h₅
    omega
  exact ⟨by omega,h₉⟩

end A211384Track20
#print axioms A211384Track20.partial_rise
#print axioms A211384Track20.two_step
