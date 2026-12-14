import A211384GreedyDefect

/-!
# Recover an integral denominator from an exact quotient relation
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem direct {E F G Y P K W H Q : ℕ} (he : 0<E) (hg : 0<G)
    (hk : 0<K) (hw : 0<W) (hq : 0<Q)
    (hE : E=F+G) (hY : Y=K*F) (hP : P=W*E) (hQ : P=Y+Q)
    (hv : P∣Y*((Y+1)*H+1)) (hj : K*Q*H=W*Q*H+K*(H+1)) :
    ∃ D L : ℕ, 0<D ∧ 0<L ∧ D*L*H=(D+L)*(H+1) ∧ G∣L ∧
      G^2*Y=(D+L)*E*F ∧ G*P=G*Y+D*E ∧ G*K=G*W+L := by
  have hl : W<K := by
    by_contra! hn
    have := Nat.mul_le_mul_right H (Nat.mul_le_mul_right Q hn)
    have := Nat.mul_pos hk (show 0<H+1 by omega)
    omega
  obtain ⟨l,hL⟩ := Nat.exists_eq_add_of_le hl.le
  have hl₀ : 0<l := by omega
  have h₀ : l*Q*H=K*(H+1) := by linear_combination hj - Q*H*hL
  have h₁ : K*G=l*E+Q := by
    linear_combination hQ - hP + hY + E*hL - K*hE
  have h₂ : P∣Q*((Y+1)*H+1) := by
    have h := dvd_mul_right P ((Y+1)*H+1)
    conv_rhs at h => rw [hQ,add_mul]
    exact (Nat.dvd_add_right hv).mp h
  have h₃ : Q*((Y+1)*H+1)*l+W*Q*(H+1)=P*(Q*H*l) := by
    symm
    linear_combination (Q*H*l)*hQ + Q*(H+1)*hL + Q*h₀
  have h₄ : E*l∣Q*(H+1) := by
    apply Nat.dvd_of_mul_dvd_mul_left hw
    rw [←mul_assoc,←hP,←mul_assoc]
    apply (Nat.dvd_add_right (Nat.mul_dvd_mul h₂ (dvd_refl l))).mp
    rw [h₃]
    exact ⟨Q*H,by ring⟩
  have h₅ : E∣G*Q := by
    have h₆ : G*Q*(l*H)=Q*(H+1)+E*(l*(H+1)) := by
      linear_combination G*h₀ + (H+1)*h₁
    have h₇ : E∣G*Q*H := by
      apply Nat.dvd_of_mul_dvd_mul_right hl₀
      rw [show G*Q*H*l=G*Q*(l*H) by ring,h₆]
      exact dvd_add h₄ ⟨H+1,by ring⟩
    have h₈ := dvd_mul_of_dvd_right ((dvd_mul_right E l).trans h₄) G
    rwa [show G*(Q*(H+1))=G*Q*H+G*Q by ring,Nat.dvd_add_right h₇] at h₈
  obtain ⟨D,hD⟩ := h₅
  have hd := Nat.pos_of_mul_pos_left (show 0<E*D by rw [←hD];exact Nat.mul_pos hg hq)
  refine ⟨D,G*l,hd,Nat.mul_pos hg hl₀,?_,dvd_mul_right ..,?_,?_,by rw [hL,mul_add]⟩
  · apply Nat.eq_of_mul_eq_mul_left he
    linear_combination G^2*h₀ + G*(H+1)*h₁ - (G*l*H)*hD + (H+1)*hD
  · linear_combination G^2*hY + G*F*h₁ + F*hD
  linear_combination G*hQ + hD

#print axioms direct
end A211384Greedy
