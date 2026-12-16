import A211384MidBoxes

/-!
# An earlier mixed third difference at distinct odd primes or a bounded interval of growth
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

open A211384Jump17

theorem two_boxes (hp : 18238≤p) (hq : p≤q) (hr : p≤r)
    (hv : mult 2 (p*q*r)=2) (ht : ¬ThirdLoss (2*(p*q*r)))
    (hc : 48*C^2 ≤ mult 2 (3*r/2)) :
    Smaller p q r 2 p r C ∨ Smaller p q r 3 p r C := by
  obtain ⟨x,y,z,hw,hb,hy,_⟩ := boxes ht hp hq hr (.inl ⟨rfl,rfl,rfl⟩)
  obtain ⟨u,v,w,hw',hb',_,hv'⟩ := boxes ht hp hq hr (.inr ⟨rfl,rfl,rfl⟩)
  have hy' := hy rfl
  by_contra! hno
  have h₁ := sharpen_row (by omega) (by omega) (by omega) (by decide) hw hv
    (C:=C) (fun hh => hno.1 ((split_loss hh).resolve_left (not_not.mpr hb)))
  have h₂ := sharpen_row (by omega) (by omega) (by omega) (by decide) hw' hv
    (C:=C) (fun hh => hno.2 ((split_loss hh).resolve_left (not_not.mpr hb')))
  rw [show a 2=3 by decide] at h₁
  rw [show a 3=4 by decide] at h₂
  have h₃ := h₁.trans_le (Nat.mul_le_mul_left _ (increasing.monotone (show y≤3*r/2 by omega)))
  have h₄ := h₂.trans_le (Nat.mul_le_mul_left _ ((increasing.monotone hv').trans h₃.le))
  have h₅ := Nat.mul_le_mul_right (a (3*r/2)) hc
  rw [←mult_eq] at h₅
  exact h₄.not_ge ((show _ = 48*C^2 * a (3*r/2) by ring).trans_le
    (h₅.trans (increasing.monotone (show 2*(3*r/2)≤3*r by omega))))

theorem two_losses (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 18238≤p) (hpq : p<q) (hpr : p<r)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) (ht : ¬ThirdLoss (2*(p*q*r)))
    (hb : A211384GrowthTriple.Balanced 2 p r) (h₀ : A211384GrowthTriple.Balanced 3 p r)
    (hc : 48*C^2 ≤ mult 2 (3*r/2)) :
    C*pairs p q r < amount p q r ∧ C<Triple.overlap p q r := by
  have h₁ (k : ℕ) (h : Smaller p q r k p r C)
      (h' : A211384GrowthTriple.Balanced k p r) :
      C*pairs p q r < amount p q r := by
    apply Nat.lt_of_mul_lt_mul_right (a:=pairs k p r)
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h')).trans_lt h
  have h₂ : C*pairs p q r < amount p q r := by
    rcases two_boxes hp₀ hpq.le hpr.le hv ht hc with h|h
    · exact h₁ 2 h hb
    exact h₁ 3 h h₀
  have h₃ := top hp hq hr hv he
  rw [Upper,mult_eq 2,hv,mul_assoc 2,mul_assoc 2] at h₃
  exact ⟨h₂,Nat.lt_of_mul_lt_mul_right (h₂.trans_le
    (Nat.le_of_mul_le_mul_left h₃ (by decide)))⟩

theorem either_loss (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 18238≤p) (hpq : p<q) (hpr : p<r) (hv : mult 2 (p*q*r)=2) :
    Decrease (2*(p*q*r)) ∨ ThirdLoss (2*(p*q*r)) ∨
      ¬A211384GrowthTriple.Balanced 2 p r ∨ ¬A211384GrowthTriple.Balanced 3 p r ∨
      (37837*pairs p q r < amount p q r ∧ 37837<Triple.overlap p q r) := by
  by_cases he : Decrease (2*(p*q*r))
  · exact .inl he
  right
  by_cases ht : ThirdLoss (2*(p*q*r))
  · exact .inl ht
  right
  by_cases hb : A211384GrowthTriple.Balanced 2 p r
  · right
    by_cases h₀ : A211384GrowthTriple.Balanced 3 p r
    · right
      apply two_losses hp hq hr hp₀ hpq hpr hv he ht hb h₀
      have hl : 2*(3*r/2)<2*(p*q*r) := by
        have := Nat.mul_le_mul_right r (Nat.mul_le_mul hp.two_le hq.two_le)
        omega
      exact le_trans (by decide) (A211384GrowthTriple.high_double he (by omega) hl)
    exact .inl h₀
  exact .inl hb

end A211384Short.Mid
#print axioms A211384Short.Mid.two_boxes
#print axioms A211384Short.Mid.two_losses
#print axioms A211384Short.Mid.either_loss
