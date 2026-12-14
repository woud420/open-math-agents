import A211384GreedyFlat

/-!
# An exact alternative from the two opposite quotient directions
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem jump_alternative {d q k : ℕ} (hk : 2≤k) (hd : 26≤d)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) :
    let G := a d-a (d-1)
    let D := a q-a (q-1)
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    L*G<a d+k → window k d<a q+U*D+1 →
    (L*G=U*D+1 ∧ L.gcd U=1 ∧ G.Coprime D) ∨
    (U*D+1≥L*G+a d ∧ (U*D+1=L*G+a d ∨ U*D+1≥L*G+min (2*a d) (a q))) := by
  intro G D L U hg hw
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

  by_cases h : L=K ∧ U=V
  · obtain ⟨ha,hb,hc,_⟩ := (common_residual hk (by omega) he hu).2 ⟨h.1.symm,h.2⟩
    exact .inl ⟨ha,hb,hc⟩
  right
  have h₁₃ : L*G+min (2*a d) (a q)≤U*D+1 ∨ L*G+a d=U*D+1 := by
    rcases h₉.eq_or_lt with h'|h'
    · have h₁₄ : L<K := h₈.lt_of_ne (fun h'' => h ⟨h'',h'.symm⟩)
      rw [h'] at h₅
      by_cases h₁₅ : L+1=K
      · rw [←h₁₅,add_mul,one_mul] at h₄
        right;omega
      have h₁₆ := Nat.mul_le_mul_right (a d) (by omega : L+2≤K)
      rw [add_mul] at h₁₆
      left;omega
    have h₁₄ := Nat.mul_le_mul_right (a q) (show V+1≤U by omega)
    rw [add_mul,one_mul] at h₁₄
    left;omega
  have := increasing h₀
  omega

#print axioms jump_alternative
end A211384Greedy
