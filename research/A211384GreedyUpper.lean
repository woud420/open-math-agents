import A211384GreedyReflect

/-!
# A second large jump immediately past the reflected prime pair
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem upper_reflection {D X P V z : ℕ} (hd : 8≤D)
    (hx : X=(D+1)*(D-2)+1) (hp : P=X+D)
    (hv : P+5≤V) (hz : (D-2)*X<z) (hz' : z<(D-1)*(X-1))
    (hc : z<(D-2)*X+(D-2) ∨ (D-1)*(X-1)≤z+(D-2))
    (ht : V∣z) : P+D+3≤V := by
  obtain ⟨c,he⟩ := ht
  have h₀ : (D-1)*(X-1)=(D-2)*P := by
    rw [hp,hx,Nat.add_sub_cancel,show D-1=D-2+1 by omega,show D+1=D-2+3 by omega]
    have h := congrArg (fun t => (D-2)*t) (show D=D-2+2 by omega)
    nlinarith only [h]
  have h₁ : c≤D-3 := by
    by_contra! h
    have := Nat.mul_le_mul (show P≤V by omega) (show D-2≤c by omega)
    rw [mul_comm P] at this
    omega
  have h₂ : P+1=D^2 := by
    rw [hp,hx,show D=D-2+2 by omega];simp;ring
  by_contra! hn
  have h₃ := Nat.mul_le_mul (show V≤P+D+2 by omega) h₁
  have h₄ : (D-1)*(X-1)=(D-3)*P+P := by rw [h₀,show D-2=D-3+1 by omega];ring
  have h₅ : (P+D+2)*(D-3)+D+5=(D-3)*P+P := by
    rw [show D=D-3+3 by omega] at h₂ ⊢
    simp only [Nat.add_sub_cancel]
    nlinarith only [h₂]
  rcases hc with h|h
  · have h₆ : (D-2)*X+1=(D-3)*P+2*D := by
      have h₇ : (D-2)*X=(D-3)*X+X := by rw [show D-2=D-3+1 by omega];ring
      rw [h₇,hp,mul_add]
      nlinarith only [h₂,hp,congrArg (fun t => t*D) (show D-3+3=D by omega)]
    have h₇ : c≤D-4 := by
      by_contra! h'
      rw [show c=D-3 by omega] at he
      have := Nat.mul_le_mul_right (D-3) hv
      rw [add_mul,mul_comm P] at this
      omega
    have h₈ := Nat.mul_le_mul (show V≤P+D+2 by omega) h₇
    have h₉ : (P+D+2)*(D-3)=(P+D+2)*(D-4)+(P+D+2) := by
      rw [show D-3=D-4+1 by omega];ring
    omega
  omega

#print axioms upper_reflection
end A211384Greedy
