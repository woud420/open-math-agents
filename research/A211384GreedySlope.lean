import A211384GreedyDirection

/-!
# A comparison of the relative growth at two earlier indices
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem slope_split {d q k : ℕ} (hk : 2≤k) (hd : 26≤d)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) (hc : ¬d.Prime ∨ ¬q.Prime) :
    let G := a d-a (d-1)
    let D := a q-a (q-1)
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    a (q-1)*G≥a (d-1)*D → L*G<a d+k → window k d<a q+U*D+1 →
    Earlier (k*d) ∨ (L*G=U*D+1 ∧ L.gcd U=1 ∧ G < D ∧ G.Coprime D ∧
      a (q-1)*G=a (d-1)*D+(a (d-1)).gcd (a (q-1))) := by
  intro G D L U h hg hw
  obtain ⟨h₀,_,_⟩ := factor_indices hk (by omega) he
  obtain ⟨h₁,_,h₂,h₃,h₄,h₅,h₆,h₇⟩ := shared_terms hk (by omega) he hu
  let K := mult k d
  let V := mult (k-1) q
  have h₈ : L≤K := by
    by_contra! hn
    have h₉ : L*G=(a (k*d)-a (left k d))+(L-K)*a d := h₆ hn.le
    have := Nat.le_mul_of_pos_left (a d) (show 0<L-K by omega)
    omega
  have h₉ : V≤U := by
    by_contra! hn
    exact hw.not_ge ((h₇ hn).trans h₃)
  change L*a d+_=K*a d+L*G at h₄
  change U*a q+_=V*a q+U*D+1 at h₅
  have h₁₀ := Nat.mul_le_mul_right (a d) h₈
  have h₁₁ := Nat.mul_le_mul_right (a q) h₉
  have h₁₂ : U<L := h₁

  have hy := pos _ (by omega : 0<d-1)
  have hr := pos _ (by omega : 0<q-1)
  have h₁₃ : L*a (d-1)=U*a (q-1) := by
    have h' := (factor_indices hk (by omega) he).2.1
    rw [←show a (left k d)=L*a (d-1) from mult_eq ..,h'];exact mult_eq ..
  have h₁₄ : U*D≤L*G := by
    apply Nat.le_of_mul_le_mul_right _ hy
    rw [mul_right_comm U,mul_right_comm L,h₁₃]
    nlinarith only [Nat.mul_le_mul_left U h]
  have h₁₅ : K=L := by
    by_contra! hn
    have := Nat.mul_le_mul_right (a d) (show L+1≤K by omega)
    rw [add_mul,one_mul] at this
    have h' := hd.trans (increasing.id_le d)
    omega
  have h₁₆ : U=V := by
    by_contra! hn
    have := Nat.mul_le_mul_right (a q) (show V+1≤U by omega)
    rw [add_mul,one_mul] at this
    have h' := h₀.le.trans (increasing.id_le q)
    omega
  obtain ⟨h₁₇,h₁₈,h₁₉,_⟩ := (common_residual hk (by omega) he hu).2 ⟨h₁₅,h₁₆⟩
  have h₂₀ := (gap_identity hy hr h₁₃ h₁₈ h₁₇).1
  rcases le_or_gt D G with h'|h'
  · exact .inl (direction_descent hk hd he hu hc h' hg hw)
  exact .inr ⟨h₁₇,h₁₈,h',h₁₉,h₂₀⟩

#print axioms slope_split
end A211384Greedy
