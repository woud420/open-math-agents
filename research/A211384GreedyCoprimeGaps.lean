import A211384GreedyStability

/-!
# A forced strict ordering of earlier increments and their prime factors
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem gap_order {L U G D : ℕ} (h₀ : U < L) (h₁ : 2≤U)
    (h₂ : 1≤G) (he : L*G=U*D+1) :
    (G=D ∧ G=1 ∧ L=U+1) ∨
      (G < D ∧ L-G≤U*D ∧ U∣(L-U)*G-1 ∧ (L-U).Coprime (D-G)) := by
  have h₃ : (L-U)*G=U*(D-G)+1 := by
    have h₄ := Nat.mul_le_mul_right G (show U+1≤L by omega)
    rw [add_mul,one_mul] at h₄
    have h₅ := Nat.mul_le_mul_right G h₀.le
    rw [Nat.sub_mul,Nat.mul_sub];omega
  have h₄ := Nat.le_mul_of_pos_left G (show 0<L-U by omega)
  by_cases h : D≤G
  · rw [show D-G=0 by omega,mul_zero] at h₃
    have h₅ := Nat.le_mul_of_pos_right (L-U) h₂
    rw [show G=1 by omega,mul_one] at he
    have h₆ := Nat.mul_le_mul_left U h
    rw [show G=1 by omega,mul_one] at h₆
    have h₇ : D≠0 := by rintro rfl;rw [mul_zero] at he;omega
    exact .inl ⟨by omega,by omega,by omega⟩
  have h₅ : ((L-U)*G).Coprime (U*(D-G)) := by rw [h₃];simp
  have h₆ := Nat.le_mul_of_pos_right L h₂
  exact .inr ⟨by omega,by omega,by rw [h₃,Nat.add_sub_cancel];exact dvd_mul_right ..,
    (h₅.of_dvd_left (dvd_mul_right ..)).of_dvd_right (dvd_mul_left ..)⟩

theorem gap_pair {d q k : ℕ} (hk : 3≤k) (hd : 26≤d) (hc : ¬d.Prime)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) (hm : ¬Earlier (k*d)) :
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    let G := a d-a (d-1)
    let D := a q-a (q-1)
    window k d≤a d → L*G<a d+k → U*D<a q+k-1 →
    2≤G ∧ G < D ∧ ¬q.Prime ∧ G.Coprime D ∧
      U∣(L-U)*G-1 ∧ (L-U).Coprime (D-G) := by
  intro L U G D hw hg hD
  have h₀ := (factor_indices (by omega) (by omega : 2≤d) he).1
  have h₁ := (shared_terms (by omega) (by omega) he hu).1
  have h₂ : 2≤U := (by omega : 2≤k-1).trans (mult_lower (by omega) _)
  obtain ⟨_,_,h₃,_,h₄,_⟩ := stable_quotients (by omega) (by omega) he hu hw hg hD
  have h₅ := increasing (show d-1<d by omega)
  have h₆ : 2≤G := by
    by_contra! h
    unfold G at h
    exact hm ⟨d,by nlinarith,by omega,hc,by omega,by omega,by omega⟩
  obtain ⟨h₇,_,h₈,h₉⟩ := (gap_order h₁ h₂ (by omega : 1≤G) h₃).resolve_left
    (fun h => by have : G=1 := h.2.1;omega)
  refine ⟨h₆,h₇,?_,h₄,h₈,h₉⟩
  intro hp
  have h₁₀ : D=1 := by unfold D;rw [OMA.A211384.prime_increment q (by omega) hp];omega
  omega

#print axioms gap_pair
end A211384Greedy
