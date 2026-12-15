import A211384ScaleWeighted

/-!
# A short outer interval forces individually large inner jumps
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

theorem decline {q b e : ℕ} (hb : 0<b) (_hbe : b≤e) (hq : 0<q)
    (hs : a (q*e)≤a (q*b)+a b) :
    ∀ i j, b ≤ i → i≤j → j≤e → mult q j ≤ mult q i := by
  intro i j hi hij hj
  rcases hij.eq_or_lt with h|h
  · rw [h]
  by_contra! hh
  have h₀ := increasing.monotone (Nat.mul_le_mul_left q hi)
  have h₁ := increasing.monotone (Nat.mul_le_mul_left q hj)
  have h₂ := increasing.monotone (hi.trans hij)
  exact hh.not_ge (signed_change (by omega) h hq (by omega) hh.ne).le

theorem step_cost {q b e i A Z : ℕ} (hq : 0<q) (hb : 2≤b)
    (hi : b < i) (he : i≤e) (hz : Z≤a b) (ha : a (q*e)≤A)
    (h : mult q i < mult q (i-1)) :
    (mult q (i-1)-mult q i)*Z^2 < A*(a i-a (i-1)) ∧
    (mult q (i-1)-mult q i)*Z^2 < A*M i := by
  have h₀ := hz.trans (increasing.monotone (show b ≤ i-1 by omega))
  have h₁ := hz.trans (increasing hi).le
  have h₂ := (increasing.monotone (Nat.mul_le_mul_left q he)).trans ha
  have h₃ := cost_drop (by omega : 0 < i-1) (by omega : i-1 < i) hq h
  have h₄ := (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₀) h₁).trans_lt
    (h₃.trans_le (Nat.mul_le_mul_right _ h₂))
  rw [mul_assoc,←sq] at h₄
  exact ⟨h₄,h₄.trans_le (Nat.mul_le_mul_left _ (greedy i (by omega)))⟩

theorem dropping_step {b e q : ℕ} (h : mult q e < mult q b) (hh : b≤e) :
    ∃ i, b < i ∧ i≤e ∧ mult q i < mult q (i-1) := by
  induction e, hh using Nat.le_induction with
  | base => omega
  | succ e he ih =>
    by_cases hl : mult q (e+1) < mult q e
    · exact ⟨e+1,by omega,le_rfl,by simpa using hl⟩
    obtain ⟨i,hi,hi',hd⟩ := ih (by omega)
    exact ⟨i,hi,by omega,hd⟩

end A211384Scale
#print axioms A211384Scale.decline
#print axioms A211384Scale.step_cost
#print axioms A211384Scale.dropping_step
