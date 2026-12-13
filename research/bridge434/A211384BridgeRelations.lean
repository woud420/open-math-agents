import A211384BridgeWindow
import A211384SixthAuxiliary
import A211384SixthDepressed
import A211384ABCDepressed

/-!
# Short rational relations are impossible in the sixth-power case
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 A211384ABC Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 6000

def Separated (H I : ℕ) : Prop :=
  ∀ u v w M : ℕ, 0<u → 0<v → u≤M → v≤M → w≤M → M^25 ≤ H →
    ¬ (v*I=u*H+w ∨ v*I+w=u*H)

private theorem cubic {X Y H J K D C F I : ℕ} (hx : X=Y+1) (hh : 100 ≤ H)
    (hl : X^32 < H^100) (hd : 0<D) (hj : 0<J) (hc : 0<C)
    (hD : D^10 < H) (hJ : J^10 < H)
    (hu : D*(Y*H+1)=(H-1)*J*C^6)
    (he : J*C^6+2*D=K*F^6+H*I) (hi : J*C^6+K*F^6+H*D=H^2*I)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L H) (hb : 5000*L 2 ≤ L H) :
    Separated H I := by
  have hs : C^6 ≤ 2*D*X := by
    apply le_trans (Nat.le_mul_of_pos_left _ hj)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < H-1 by omega)
    rw [← mul_assoc,← hu,show (H-1)*(2*D*X)=D*(2*(H-1)*X) by ring]
    apply Nat.mul_le_mul_left
    have hm : H ≤ 2*(H-1) := by omega
    nlinarith only [Nat.mul_le_mul_right X hm,hx,hh]
  intro u v w M h₁ h₂ h₃ h₄ h₅ h₆ hw
  have hm := (Nat.le_self_pow (by decide : 25 ≠ 0) M).trans h₆
  obtain ⟨T,R,hT,_,hr,hR,h⟩ :=
    A211384Sixth.depressed hh hd he hi h₁ h₂ h₃ h₄ h₅ hm hw
  exact no_cube (by omega) hT h₆ h₁ h₂ h₃ h₄ hd hj hD hJ hc hs (by omega) hl hr hR ht hb h

private theorem identify {X H K D F G I J C : ℕ}
    (hh : 1 < H) (hd : 0<D) (hg : H^2-1=G*D)
    (hw : D*(X*H+1)=(H+1)*K*F^6)
    (he : J*C^6+2*D=K*F^6+H*I) (hi : J*C^6+K*F^6+H*D=H^2*I) :
    2*X+H=G*I+1 := by
  have h₀ : H^2=G*D+1 := by
    have : 1 < H^2 := one_lt_pow₀ hh (by decide)
    omega
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega : 0 < H) hd)
  linear_combination 2*hw - (H+1)*he + (H+1)*hi + H*I*h₀

theorem Residual.relations {X Y H G P R D : ℕ} (h : Residual X Y H G P R D)
    (hh : 2^80 ≤ H) (ht : (heightThreshold (1/1000) : ℝ) ≤ L H)
    (hb : 5000*L 2 ≤ L H) :
    ∃ J K C F I : ℕ, J*K=R*D ∧ C*F=P ∧ 2*X+H=G*I+1 ∧
      Separated H I ∧
      (∀ t : ℕ, 2*J*I ≠ t^2) ∧ (∀ t : ℕ, 2*K*I ≠ t^2) ∧
      (∀ t : ℕ, 4*J^2*H^2*I ≠ t^3) ∧ (∀ t : ℕ, 4*K^2*H^2*I ≠ t^3) := by
  obtain ⟨J,K,C,F,hj,hk,hc,_,hjk,hcf,hu,hv,_,_⟩ := h.twist
  have hm : H ≤ Y+1 := by
    have h₀ := (A211384Sixth.sizes h.hh h.lower h.upper).1
    nlinarith only [h.hx,h₀,h.hh]
  obtain ⟨I,Z,_,_,he,hi,_⟩ := A211384Sixth.square_error
    (E:=J*C^6) (W:=K*F^6) (by omega) hm h.posD
    (by rw [hu,mul_assoc]) (by rw [← h.hx,hv,mul_assoc])
  have hD := Nat.le_mul_of_pos_left D h.pos
  have hD' := (Nat.pow_le_pow_left hD 10).trans_lt h.small
  have hs : (J*K)^10 < H := by rw [hjk]; exact h.small
  have hJ := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right J hk) 10).trans_lt hs
  exact ⟨J,K,C,F,I,hjk,hcf,identify (by omega) h.posD h.shared hv he hi,
    cubic h.hx (by omega) h.lower h.posD hj hc hD' hJ hu he hi ht hb,
    A211384Sixth.auxiliary h.hx hh h.lower h.upper hj hk h.posD (by rwa [hjk]) hs hu hv hi⟩

#print axioms Residual.relations

end A211384Bridge
