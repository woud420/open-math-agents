import A211384TenthLow

/-!
# An unaligned jump restriction before a bad double
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {s q d : ℕ}

theorem five_large_only (hu : Bad (2*d)) (hv : mult 2 d=2)
    (hq : q.Prime) (hs : s=5*q) (h : 2*d-1=5*s)
    (hj : 5*a (2*d-2)<4*a (2*d-1)) :
    2^128<s ∧ 2*a d=31*a s+1 ∧ 24*a s < a (2*d-2) ∧
      5*a (2*d-2)<124*a s ∧ mult 3 s=16 ∧ mult 4 s=18 := by
  obtain ⟨hl,he,hh,h₃,h₄⟩ := five_large_grid hu hv hq hs h hj
  have hx : a (2*d)=2*a d := by rw [mult_eq 2 d,hv]
  have hy := hu.2.2.2.2
  rw [h] at hy
  have hf : a (5*s)=31*a s := by omega
  have hz : 5*a (5*s-1)<124*a s := by rwa [show 5*s-1=2*d-2 by omega]
  have hb := increasing (show 3*s<4*s by omega)
  have hc : mult 3 s < mult 4 s := by
    rw [mult_eq 3 s,mult_eq 4 s] at hb
    exact Nat.lt_of_mul_lt_mul_right hb
  have h₅ : mult 3 s=16 := by
    rcases h₃ with h'|h'
    · exact h'
    exact False.elim (five_twenty hl hz hf (by rw [mult_eq 3 s,h'])
      (by rw [mult_eq 4 s,show mult 4 s=24 by omega]))
  have h₆ : a (3*s)=16*a s := by rw [mult_eq 3 s,h₅]
  have h₇ : mult 4 s=18 := by
    rcases h₄ with h'|h'
    · exact h'
    exact False.elim (five_twenty_four hl hz hf h he h₆ (by rw [mult_eq 4 s,h']))
  exact ⟨hl,he,lt_of_not_ge fun hn => five_windows_short hl h h₆
    (by rw [mult_eq 4 s,h₇]) hn (by omega) (by omega),hh,h₅,h₇⟩

theorem twenty_five_jump (hu : Bad (2*d)) (hv : mult 2 d=2)
    (hq : q.Prime) (h : 2*d-1=25*q) :
    24*a (2*d-1) < 31*a (2*d-2) ∧
    48*a d < 31*mult 2 (d-1)*a (d-1)+24 := by
  have h₀ := hq.two_le
  have hx : a (2*d)=2*a d := by rw [mult_eq 2 d,hv]
  have hy := hu.2.2.2.2
  have hz : a (2*d-2)=mult 2 (d-1)*a (d-1) := by
    rw [show 2*d-2=2*(d-1) by omega,mult_eq]
  rw [mul_assoc 31]
  by_cases hj : 5*a (2*d-2)<4*a (2*d-1)
  · obtain ⟨_,he,hl,_⟩ := five_large_only hu hv hq (rfl : 5*q=5*q) (by omega) hj
    omega
  have := increasing.id_le (2*d-2)
  omega

theorem twenty_five_drop (hu : Bad (2*d)) (hv : mult 2 d=2)
    (hq : q.Prime) (h : 2*d-1=25*q) (hw : mult 2 (d-1) ≤ 3) :
    48*a d < 93*a (d-1)+24 ∧ a d<2*a (d-1) := by
  have h₁ := (twenty_five_jump hu hv hq h).2
  have := Nat.mul_le_mul_right (a (d-1)) hw
  have := hq.two_le
  have hl : 8 ≤ a (d-1) := (show 8≤d-1 by omega).trans (increasing.id_le _)
  rw [mul_assoc 31] at h₁
  omega

end A211384Edge
#print axioms A211384Edge.five_large_only
#print axioms A211384Edge.twenty_five_jump
#print axioms A211384Edge.twenty_five_drop
