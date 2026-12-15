import A211384ScalePointwise

/-!
# An individual drop above the square threshold in the large endpoint case
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

theorem large_increment {b e T : ℕ} (hbe : b≤e) (h : a b+(e-b)*T<a e) :
    ∃ i, b < i ∧ i≤e ∧ T<a i-a (i-1) := by
  induction e, hbe using Nat.le_induction with
  | base => simp at h
  | succ e he ih =>
    by_cases hh : T<a (e+1)-a e
    · exact ⟨e+1,by omega,le_rfl,by simpa using hh⟩
    rw [show e+1-b=e-b+1 by omega,Nat.succ_mul] at h
    obtain ⟨i,hi,hi',ht⟩ := ih (by omega)
    exact ⟨i,hi,by omega,ht⟩

theorem spike {b e q T Z : ℕ} (hb : 2≤b) (hbe : b≤e) (hq : 0<q)
    (hs : a (q*e)≤a (q*b)+T) (ht : T≤Z)
    (h : a b+(e-b)*Z<a e) :
    ∃ i, b < i ∧ i≤e ∧ mult q i < mult q (i-1) ∧ Z<a i-a (i-1) ∧ Z<M i := by
  obtain ⟨i,hi,hi',hg⟩ := large_increment hbe h
  have h₀ := increasing.monotone (Nat.mul_le_mul_left q (show b ≤ i-1 by omega))
  have h₁ := increasing.monotone (Nat.mul_le_mul_left q hi')
  exact ⟨i,hi,hi',strict_fall (by omega) (by omega) hq (by omega),hg,
    hg.trans_le (greedy i (by omega))⟩

theorem single_large {b e q T Z : ℕ} (hb : 2≤b) (hbe : b≤e) (hq : 0<q)
    (hs : a (q*e)≤a (q*b)+T) (ht : T≤Z)
    (h : (e+1)*Z<a e) (hd : mult q e < mult q b) :
    ∃ i, b < i ∧ i≤e ∧ mult q i < mult q (i-1) ∧
      Z^2 < a (q*e)*(a i-a (i-1)) ∧ Z^2 < a (q*e)*M i := by
  by_cases hl : Z≤a b
  · obtain ⟨i,hi,hi',hd'⟩ := dropping_step hd hbe
    obtain ⟨h₀,h₁⟩ := step_cost hq hb hi hi' hl le_rfl hd'
    have h₂ := Nat.le_mul_of_pos_left (Z^2) (Nat.sub_pos_of_lt hd')
    exact ⟨i,hi,hi',hd',h₂.trans_lt h₀,h₂.trans_lt h₁⟩
  have h₀ := Nat.mul_le_mul_right Z (show e-b≤e by omega)
  rw [Nat.succ_mul] at h
  obtain ⟨i,hi,hi',hd',hg,hm⟩ := spike hb hbe hq hs ht (by omega)
  have hy : Z<a (q*e) := lt_of_lt_of_le (by omega : Z<a e)
    (increasing.monotone (Nat.le_mul_of_pos_left e hq))
  rw [sq]
  exact ⟨i,hi,hi',hd',Nat.mul_lt_mul_of_lt_of_lt hy hg,Nat.mul_lt_mul_of_lt_of_lt hy hm⟩

end A211384Scale
#print axioms A211384Scale.large_increment
#print axioms A211384Scale.spike
#print axioms A211384Scale.single_large
