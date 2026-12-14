import A211384GreedyTail

/-!
# Divisibility at reflected offsets strictly inside the half interval
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem lower_side {X D U z : ℕ} (hd : 5≤D) (hx : X=(D+1)*(D-2)+1)
    (hu : 3≤X-U) (hz : (D-2)*X<z) (hz' : z<(D-1)*(X-1))
    (hc : z<(D-2)*X+(D-2) ∨ (D-1)*(X-1)≤z+(D-2))
    (ht : U∣z) : D≤X-U := by
  obtain ⟨c,he⟩ := ht
  have hx' : X+1=D*(D-1) := by
    rw [hx,show D-1=D-2+1 by omega];nlinarith only [show D-2+2=D by omega]
  have h₁ : D-1≤c := by
    by_contra! h
    have := Nat.mul_le_mul (show U≤X by omega) (show c≤D-2 by omega)
    rw [mul_comm X] at this
    omega
  by_contra! h
  have h₂ : X≤U+(D-1) := by omega
  have h₃ := Nat.mul_le_mul_right (D-1) h₂
  have h₄ := Nat.mul_le_mul_left U h₁
  have h₅ : X=(D-1)*(D-1)+(D-2) := by
    rw [hx,show D-1=D-2+1 by omega,show D+1=D-2+3 by omega];ring
  have h₆ : D-1=D-2+1 := by omega
  rcases hc with hc|hc
  · rw [add_mul] at h₃
    have h₇ : X*(D-1)=(D-2)*X+X := by rw [h₆];ring
    omega
  have h₇ : D≤c := by
    by_contra! hn
    have h₈ := Nat.mul_le_mul_left (D-1) (show U+2≤X-1 by omega)
    rw [mul_add,mul_comm _ U] at h₈
    rw [show c=D-1 by omega] at he
    omega
  have h₈ := Nat.mul_le_mul_right D h₂
  have h₉ := Nat.mul_le_mul_left U h₇
  rw [add_mul,mul_comm (D-1) D] at h₈
  have h₁₀ : (D-1)*(X-1)+X+(D-1)=X*D := by
    rw [show (D-1)*(X-1)+X+(D-1)=(D-1)*(X-1+1)+X by ring,
        Nat.sub_add_cancel (by omega : 1≤X),←Nat.succ_mul,show (D-1).succ=D by omega,mul_comm]
  omega

theorem upper_side {X D V z : ℕ} (hd : 5≤D) (hx : X=(D+1)*(D-2)+1)
    (hv : X+D<V) (hz : (D-2)*X<z) (hz' : z<(D-1)*(X-1))
    (ht : V∣z) : X<(D-3)*(V-X) ∧ D+3≤V-X := by
  obtain ⟨c,he⟩ := ht
  have h₀ : (D-1)*(X-1)=(D-2)*(X+D) := by
    rw [hx,Nat.add_sub_cancel,show D-1=D-2+1 by omega,show D+1=D-2+3 by omega]
    have h := congrArg (fun t => (D-2)*t) (show D=D-2+2 by omega)
    nlinarith only [h]
  have h₁ : c≤D-3 := by
    by_contra! h
    have := Nat.mul_le_mul (show X+D≤V by omega) (show D-2≤c by omega)
    rw [mul_comm (X+D)] at this
    omega
  have h₂ := Nat.mul_le_mul_right V h₁
  have h₃ : X<(D-3)*(V-X) := by
    rw [Nat.mul_sub]
    have h₄ : (D-2)*X=(D-3)*X+X := by rw [show D-2=D-3+1 by omega];ring
    rw [mul_comm V] at he
    omega
  refine ⟨h₃,?_⟩
  by_contra! hn
  have := Nat.mul_le_mul_left (D-3) (show V-X≤D+2 by omega)
  have h₄ := hx
  rw [show D-2=D-3+1 by omega,show D+1=D-3+4 by omega] at h₄
  rw [show D+2=D-3+5 by omega] at this
  nlinarith only [this,h₃,h₄]

#print axioms lower_side
#print axioms upper_side
end A211384Greedy
