import A211384GreedyReduced
import A211384GreedyStride

/-!
# Comparing quotient rises on two blocks of multiples
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

variable {k l d b j : ℕ}

theorem block_lengths (hk : 2 ≤ k) (hd : 1 < d) :
    a d∣a (k*d)-a ((k-1)*d) ∧
    (a (k*d)-a ((k-1)*d))/a d = rise k d := by
  have h := (rise_facts hk hd).2.1
  rw [h,Nat.add_sub_cancel_left]
  exact ⟨dvd_mul_left .., Nat.mul_div_cancel _ (pos d (by omega))⟩

theorem residue_block_descent (hk : 2 ≤ k) (hl : 2 ≤ l) (hd : 1 < d)
    (hu : Bad (k*d)) (hj : j=(l-1)*d+1) (hj' : 26 ≤ j) (hn : j < k*d)
    (hc : ¬j.Prime) (hb : b∣a (k*d-1)-a ((k-1)*d)) (he : b∣a (l*d)-a j)
    (hr : rise l d%b < 2*(rise k d%b))
    (hm : M j*(rise k d%b) < b+rise l d%b) : Bad j ∧ Earlier (k*d) := by
  have h₁ : (k-1)*d < k*d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h₂ : j ≤ l*d := by
    have := Nat.mul_lt_mul_of_pos_right (show l-1 < l by omega) (show 0 < d by omega)
    omega
  have h₃ := block_lengths hk hd
  have h₄ := block_lengths hl hd
  have h₅ : j-1=(l-1)*d := by omega
  apply reduced_descent hu h₁ hj' hn h₂ hc h₃.1 (by rw [h₅];exact h₄.1) hb he
  · rwa [h₅,h₃.2,h₄.2]
  rwa [h₅,h₃.2,h₄.2]

theorem same_rise (hk : 2 ≤ k) (hl : 2 ≤ l) (hd : 1 < d)
    (hu : Bad (k*d)) (hj : j=(l-1)*d+1) (hj' : 26 ≤ j) (hn : j < k*d)
    (hc : ¬j.Prime) (hb : b∣a (k*d-1)-a ((k-1)*d)) (he : b∣a (l*d)-a j)
    (hr : rise l d ≡ rise k d [MOD b]) (hm : M j ≤ b) :
    Bad j ∧ Earlier (k*d) := by
  have h₀ := hu.2.2.2.2
  have h₁ := (rise_facts hk hd).2.1
  have h₂ := (rise_facts hl hd).2.1
  have h₃ := increasing (show j-1 < j by omega)
  have h₄ := greedy j (by omega)
  have h₅ : (l-1)*d=j-1 := by omega
  rw [h₅] at h₂
  have h₆ := increasing.monotone (show j ≤ l*d from
    by have := Nat.mul_lt_mul_of_pos_right (by omega : l-1 < l) (by omega : 0<d);omega)
  have h₇ := increasing (Nat.mul_lt_mul_of_pos_right (by omega : k-1 < k) (by omega : 0<d))
  have h₈ : rise k d*a d ≡ 1 [MOD b] := by
    symm
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    rwa [show rise k d*a d-1=a (k*d-1)-a ((k-1)*d) by omega]
  have h₉ : a j-a (j-1) ≡ rise l d*a d [MOD b] := by
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    rwa [show rise l d*a d-(a j-a (j-1))=a (l*d)-a j by omega]
  have hh := h₉.trans ((hr.mul_right _).trans h₈)
  have hbad : Bad j := by
    refine ⟨by omega,hc,by omega,by omega,?_⟩
    by_contra! h
    have := Nat.le_of_dvd (by omega : 0 < a j-a (j-1)-1)
      ((Nat.modEq_iff_dvd' (by omega)).mp hh.symm)
    omega
  exact ⟨hbad,j,hn,hbad⟩

end A211384Greedy
#print axioms A211384Greedy.residue_block_descent
#print axioms A211384Greedy.same_rise
