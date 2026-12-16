import A211384SuperTripleOdd

/-!
# The weighted comparison when one prime is two
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

theorem eleven (hr : t≤r) (ht : 0<t) (hb : 0<B)
    (he : ¬Large (2*(2*11*r)) t B) (h : Bound t B (2*(2*11*r)) 2 11 r 1 C)
    (hg : Growth (2*(2*11*r)) r t B C) : False := by
  have h₁ := single ht hb he h.symm (by decide) (by decide) (by omega)
    (x:=21) (by decide) (.inl (by decide)) (by omega)
  have h₂ := sup_product he ht hb (x:=4) (y:=5) (d:=r) (by decide) (by decide)
    (by omega) (.inr (by decide)) (by omega)
  have h₃ := sup_product he ht hb (x:=3) (y:=3) (d:=4*r) (by decide) (by decide)
    (by omega) (.inl (by decide)) (by omega)
  rw [show 3*(4*r)=12*r by omega] at h₃
  have h₄ := (Nat.mul_le_mul (wmono (t:=t) hb (show 11*r ≤ 12*r by omega))
    (wmono (t:=t) hb (show 11*r ≤ 12*r by omega))).trans
    (h₃.trans (Nat.mul_le_mul_right _ (wmono (t:=t) hb
      (show 3*3*(4*r) ≤ 2*(2*11*r) by omega))))
  have h₅ := h₂.trans (Nat.mul_le_mul_right _ (wmono (t:=t) hb (show 4*5*r ≤ 21*r by omega)))
  have h₆ : (1:ℕ)^2*W t B (5*r) ≤ C^2*W t B (2*r) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (wpos (t:=t) hb (show 0<4*r by omega))
      (Nat.mul_pos (wpos (t:=t) hb (show 0<11*r by omega)) (wpos (t:=t) hb (by omega : 0<r))))
    calc
      _ = (1:ℕ)^2*(W t B (4*r)*W t B (5*r))*(W t B (11*r)*W t B r) := by ring
      _ ≤ (1:ℕ)^2*(W t B (21*r)*W t B r)*(W t B (11*r)*W t B r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₅)
      _ = (1:ℕ)*((1:ℕ)*W t B (21*r))*(W t B r*W t B r)*W t B (11*r) := by ring
      _ ≤ (1:ℕ)*(C*W t B (11*r))*(W t B r*W t B r)*W t B (11*r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁))
      _ = (1:ℕ)*C*(W t B (11*r)*W t B (11*r))*(W t B r*W t B r) := by ring
      _ ≤ (1:ℕ)*C*(W t B (2*(2*11*r))*W t B (4*r))*(W t B r*W t B r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₄)
      _ = (C*W t B (4*r)*W t B r)*((1:ℕ)*(W t B (2*(2*11*r))*W t B r)) := by ring
      _ ≤ (C*W t B (4*r)*W t B r)*(C*(W t B (2*r)*W t B (11*r))) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have hk := hg 2 5 (by decide) (by decide) (by omega)
  norm_num at h₆
  exact hk.not_ge h₆

theorem even (hq : q.Prime) (ho : 2<q) (h₅ : q≠5) (hr : t≤r) (ht : 0<t) (hb : 0<B)
    (he : ¬Large (2*(2*q*r)) t B) (h : Bound t B (2*(2*q*r)) 2 q r 1 C)
    (hg : Growth (2*(2*q*r)) r t B C) : False := by
  by_cases h₁₁ : q=11
  · subst q; exact eleven hr ht hb he h hg
  let l := 2*((q+2)/6)+1
  have hq' := (Nat.odd_iff.mp (hq.odd_of_ne_two (by omega)))
  have hl : 0 < l ∧ q≤3*l ∧ 9*l<4*q ∧ 2*l<q := by
    by_cases hq₀ : 15≤q
    · unfold l;omega
    unfold l
    interval_cases q <;> omega
  have h₁ := interval ht hb he h (by decide) (by omega) (l:=l) hl.1
    (x:=3) (y:=3) (by decide) (by decide) (.inr (by unfold l;omega)) (.inl (by decide))
    (by rw [←mul_assoc 2]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    (by rw [←mul_assoc 2]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    hl.2.1
  have h₂ := single ht hb he h.symm (by omega) (by decide) (by omega)
    (x:=2*q-1) (by omega) (.inl (by omega)) (by
      rw [←mul_assoc 2]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  rw [one_mul] at h₁ h₂
  refine conflict hb hg h₁ h₂ (by omega) (by omega) (by omega) ?_
  rw [←mul_assoc 2]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.even
