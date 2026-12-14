import A211384GreedyRectangle

/-!
# Factoring the two endpoint quotients with a square successor
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem rectangular_split {F w D K X c d u v : ℕ} (hf : 1≤F)
    (hw : w=1 ∨ w=3) (hd : D=w*F+2) (hk : K=w*(D+1)) (hx : X=K*F+1)
    (hu : 2≤u) (h₂ : D%2=0) (h₀ : c*u=K)
    (h₁ : d*v=X+1) (h₃ : (D+1)*(D-1)∣d*(K*F))
    (h₄ : c*F*X<d*(K*F)) :
    (c=w ∧ d=D-1 ∧ u=D+1 ∧ v=D) ∨ c*F*X+F*X≤d*(K*F) := by
  have hw₀ : 0<w := by omega
  have hd₀ : 2<D := by have := Nat.mul_pos hw₀ hf;omega
  have hk₀ : 0<K := hk.symm ▸ Nat.mul_pos hw₀ (by omega)
  have hy : K*F=(D+1)*(D-2) := by
    rw [hk,show D-2=w*F by omega];ring
  have hv : X+1=(D-1)*D := by
    have h : D-1=D-2+1 := by omega
    rw [h];nlinarith only [hx,hy,show D-2+2=D by omega,
      congrArg (fun z => z*(D-2)) (show D-2+2=D by omega)]
  rw [hy,mul_left_comm d] at h₃
  have h₅ := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<D+1) h₃
  have h₆ := Nat.dvd_sub (dvd_mul_left (D-1) d) h₅
  rw [←Nat.mul_sub,show D-1-(D-2)=1 by omega,mul_one] at h₆
  obtain ⟨t,ht⟩ := h₆
  rw [ht,mul_assoc,hv] at h₁
  have ht' := Nat.eq_of_mul_eq_mul_left (by omega : 0<D-1) h₁
  have ht₀ := Nat.pos_of_mul_pos_right (show 0<t*v by omega)
  have h₇ : d=w*t*F+t := by rw [ht,show D-1=w*F+1 by omega];ring
  have h₈ : c*F<d := by
    by_contra! hn
    exact h₄.not_ge ((Nat.mul_le_mul_right _ hn).trans (Nat.mul_le_mul_left _ (by omega)))
  have h₉ : 3≤u := by
    by_contra! hn
    rw [show u=2 by omega] at h₀
    rcases hw with h|h <;> rw [h] at hk <;> omega
  have h₁₀ := Nat.mul_le_mul_left c h₉
  have h₁₁ : c≤w*t := by
    by_contra! h
    have h' := Nat.mul_le_mul_right F (show w*t+1≤c by omega)
    rw [add_mul,one_mul] at h'
    rcases hw with h|h <;> subst w <;> omega
  rcases h₁₁.eq_or_lt with h|h
  · left
    have hu' : t*u=D+1 := Nat.eq_of_mul_eq_mul_left hw₀
      (by rw [←mul_assoc,←h,h₀,hk])
    have h₁₂ := Nat.dvd_sub (show t∣D+1 from ⟨u,hu'.symm⟩) (show t∣D from ⟨v,ht'.symm⟩)
    rw [Nat.add_sub_cancel_left] at h₁₂
    have h₁₃ := Nat.eq_one_of_dvd_one h₁₂
    rw [h₁₃,mul_one] at h ht
    rw [h₁₃,one_mul] at hu' ht'
    exact ⟨h,ht,hu',ht'⟩
  right
  have h₁₂ := Nat.mul_le_mul_right F (show c+1≤w*t by omega)
  have h₁₃ := Nat.mul_le_mul_right (K*F) (show (c+1)*F+1≤d by omega)
  have h₁₄ : c+1≤K := by omega
  have h₁₅ := Nat.mul_le_mul_right F h₁₄
  rw [hx]
  nlinarith only [h₁₃,h₁₅]

#print axioms rectangular_split
end A211384Greedy
