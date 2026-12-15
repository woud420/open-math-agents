import A211384ProngFinal

/-!
# The preceding doubling quotient controls the greedy multiple at a drop
-/
namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem sharp_drop {n : ℕ} (hn : 8≤n) (hv : mult 2 n=2)
    (hw : 2 < mult 2 (n-1)) :
    3∣M n ∧ (a n=M n ∨
      (a n=2*M n ∧ mult 2 (n-1)=3 ∧ M n≤a (n-1) ∧ 3*a (n-1)<4*M n)) := by
  obtain ⟨hg,hM,_⟩ := drop_two hn hv hw
  have hd := (by decide : 3∣a 2).trans (term_dvd (dvd_mul_right 2 n))
  rw [mult_eq 2 n,hv] at hd
  rcases hM with h|h
  · exact ⟨by omega,.inl h⟩
  have g := greedy n (by omega)
  have hl : M n≤a (n-1) := by omega
  have ht := increasing (show 2*(n-1)<2*n by omega)
  rw [mult_eq 2 (n-1),mult_eq 2 n,hv] at ht
  refine ⟨by omega,.inr ⟨h,?_,hl,by omega⟩⟩
  by_contra! he
  have := Nat.mul_le_mul_right (a (n-1)) (show 4 ≤ mult 2 (n-1) by omega)
  omega

#print axioms sharp_drop
end A211384Prong
