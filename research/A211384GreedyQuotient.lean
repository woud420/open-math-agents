import A211384GreedyRatio

/-!
# A signed test on the two doubling quotients

The quadratic is equivalent to K(H+1)=(K-W)QH for K=Y/F, W=P/E,
Q=P-Y. Work over the naturals to include the case K≤W.
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem quotient {E F G K W H P Y Q D L : ℕ}
    (hF : 0<F) (hg : 0<G) (hE : E=F+G) (hk : Y=K*F) (hw : P=W*E)
    (hQ : P=Y+Q) (h₀ : D*L*H=(D+L)*(H+1))
    (h₁ : G^2*Y=(D+L)*E*F) (h₂ : G*P=G*Y+D*E) :
    G*K=G*W+L ∧ K*Q*H=W*Q*H+K*(H+1) := by
  have he : 0<E := by omega
  have h₃ : G^2*K=(D+L)*E := by
    apply Nat.eq_of_mul_eq_mul_right hF
    rw [mul_assoc,←hk,h₁]
  have h₄ : G*Q=D*E := by linear_combination h₂ - G*hQ
  have h₅ : G*K=G*W+L := by
    apply Nat.eq_of_mul_eq_mul_right he
    linear_combination h₃ - h₄ - G*hQ + G*hw - G*hk + G*K*hE
  refine ⟨h₅,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg hg)
  linear_combination G*Q*H*h₅ + L*H*h₄ + E*h₀ - (H+1)*h₃

theorem quotient_test {p q K W : ℕ} (hp : p.Prime) (hq : 3≤q) (he : p+1=2*q)
    (hu : Bad (p^2)) (hk : a (p-1)=K*a (q-1)) (hw : a (p+1)=W*a q) :
    let r := missing (a q) (a (p-1))
    let H := scale p
    let Q := a (p+1)-a (p-1)
    budget q H r≤a (q-1) →
    W<K ∧ H∣K ∧ (K-W)*Q*H=K*(H+1) ∧ (K=W+1 ∨ K=W+2 ∨ K=W+3 ∨ K=W+4 ∨ K=W+6) := by
  intro r H Q hs
  obtain ⟨_,_,D,L,hD,hL,h₀,_,_,h₁,h₂⟩ := ratio hp hq he hu hs
  have h₃ := increasing (show q-1<q by omega)
  have h₄ := increasing (show p-1<p+1 by omega)
  have hh : 0<H := (scale_eq hp (by omega) hu).1
  obtain ⟨h₁₁,h₅⟩ : (a q-a (q-1))*K=(a q-a (q-1))*W+L ∧ K*Q*H=W*Q*H+K*(H+1) :=
    quotient (pos _ (by omega)) (Nat.sub_pos_of_lt h₃) (Nat.add_sub_of_le h₃.le).symm
      hk hw (Nat.add_sub_of_le h₄.le).symm h₀ h₁ h₂
  have hK := Nat.pos_of_mul_pos_right (show 0<K*a (q-1) by rw [←hk];exact pos _ (by omega))
  have h₆ : W<K := by
    by_contra! hn
    have := Nat.mul_le_mul_right H (Nat.mul_le_mul_right Q hn)
    have := Nat.mul_pos hK (show 0<H+1 by omega)
    omega
  have h₇ : (K-W)*Q*H=K*(H+1) := by rw [Nat.sub_mul,Nat.sub_mul,h₅,Nat.add_sub_cancel_left]
  have h₈ : H∣K := by
    have h₉ := dvd_mul_left H ((K-W)*Q)
    rwa [h₇,mul_add,mul_one,Nat.dvd_add_right (dvd_mul_left ..)] at h₉
  refine ⟨h₆,h₈,h₇,?_⟩
  have h₉ := denominator hD hL hh h₀
  have h₁₀ : L∣12 := by
    have h₁₁ : H∣D+L := by
      have h₁₂ := dvd_mul_left H (D*L)
      rwa [h₀,mul_add,mul_one,Nat.dvd_add_right (dvd_mul_left ..)] at h₁₂
    exact (possibilities hD hL hh (absolute hp hq he hu hs).1 h₀ dvd_rfl h₁₁).1
  have h₁₂ : L=(a q-a (q-1))*(K-W) := by rw [Nat.mul_sub,h₁₁,Nat.add_sub_cancel_left]
  have h₁₃ : K-W∣12 := (show K-W∣L by rw [h₁₂];exact dvd_mul_left ..).trans h₁₀
  have h₁₄ := Nat.le_of_dvd hL (show K-W∣L by rw [h₁₂];exact dvd_mul_left ..)
  have h₁₅ : K-W≠5 := fun h => (by decide : ¬5∣12) (h ▸ h₁₃)
  omega

#print axioms quotient_test
end A211384Greedy
