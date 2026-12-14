import A211384GreedyCountGap

/-!
# Descent by comparing the increments of two earlier divisors
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem direction_descent {d q k : ℕ} (hk : 2≤k) (hd : 26≤d)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) (hc : ¬d.Prime ∨ ¬q.Prime) :
    let G := a d-a (d-1)
    let D := a q-a (q-1)
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    D≤G → L*G<a d+k → window k d<a q+U*D+1 → Earlier (k*d) := by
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
  have h₁₃ := Nat.mul_le_mul_right G (show U+1≤L by omega)
  rw [add_mul,one_mul] at h₁₃
  have h₁₄ := Nat.mul_le_mul_left U h
  have h₁₅ : 1≤D := Nat.sub_pos_of_lt (increasing (by omega : q-1<q))
  have h₁₆ : G=1 ∧ D=1 := by omega
  unfold G D at h₁₆
  rcases hc with h'|h'
  · exact ⟨d,by nlinarith,by omega,h',by omega,by omega,by omega⟩
  have h₁₇ := Nat.le_mul_of_pos_left q (by omega : 0<k-1)
  exact ⟨q,by omega,by omega,h',by omega,by omega,by omega⟩

theorem direction_simple {d q k : ℕ} (hk : 2≤k) (hd : 26≤d)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) (hc : ¬d.Prime ∨ ¬q.Prime)
    (h : a q-a (q-1)≤a d-a (d-1)) (hg : mult k (d-1)*M d<a d+k)
    (hw : window k d<a q+k) : Earlier (k*d) := by
  have h₀ := (factor_indices hk (by omega) he).1
  have h₁ := mult_lower (by omega : 0<q-1) (k-1)
  have h₂ := Nat.le_mul_of_pos_right (mult (k-1) (q-1))
    (Nat.sub_pos_of_lt (increasing (show q-1<q by omega)))
  exact direction_descent hk hd he hu hc h
    ((Nat.mul_le_mul_left _ (greedy d (by omega))).trans_lt hg) (by omega)

#print axioms direction_descent
#print axioms direction_simple
end A211384Greedy
