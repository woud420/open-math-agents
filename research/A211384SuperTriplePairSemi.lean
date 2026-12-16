import A211384SuperTriplePairSupport

/-!
# A semiprime estimate that includes base one
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

theorem single_large (_hb : 0<B) (C : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ m : ℕ, p≤m → p.Prime → ¬Failure (2*(p*m)) B →
      C*(a p*a m) < a (2*(p*m)) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hundredth_prime (by decide : 0<40))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop 10,
    above_two (C*B*a 3) 3 1 (by decide) (by decide)] with p hp₀ hp' h m hpm hp he
  obtain ⟨t,ht,h₁,h₂⟩ := hT m (by omega)
  have hl : p*t*3<2*(p*m) := by
    rw [mul_assoc p,mul_left_comm 2 p]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  have ha : Q p 3 ≤ B*Q p (t*3) := le_of_not_gt fun hh =>
    he ⟨p,t,3,hp,ht,.inr (by omega),by decide,hl,hh⟩
  have h₃ := row_comparison ha
  apply Nat.lt_of_mul_lt_mul_right (a:=B*a 3)
  calc
    _ = C*B*a 3*a p*a m := by ring
    _ < a (3*p)*a m := Nat.mul_lt_mul_of_pos_right (h (3*p) (by omega)) (apos (by omega))
    _ ≤ a (p*3)*a (t*3) := by rw [mul_comm 3 p];exact Nat.mul_le_mul_left _ (increasing.monotone (by omega))
    _ ≤ B*a (p*t*3)*a 3 := h₃
    _ ≤ B*a (2*(p*m))*a 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (increasing.monotone hl.le))
    _ = _ := by ring

theorem single (hb : 0<B) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p m, n=p*m → p≤m → Nat.Prime p → ¬Failure (2*n) B →
      C*(a p*a m) < a (2*n) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (single_large hb C)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (above_two (C*a T) 4 1 (by decide) (by decide))
  filter_upwards [eventually_gt_atTop (T*R)] with n hn p m hh ho hp he
  subst n
  by_cases ht : T≤p
  · exact hT p ht m ho hp he
  have hm : R≤m := by
    by_contra! h
    exact hn.not_ge (Nat.mul_le_mul (by omega) h.le)
  have h₀ := Nat.mul_le_mul_right m hp.two_le
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C (increasing.monotone (by omega : p≤T)))).trans_lt
    (hR m hm _ (by omega))

theorem no_semi (hb : 0<B) :
    ∀ᶠ n : ℕ in atTop, Q 2 n=2 → 2<Q 2 (n-1) → ¬Failure (2*n) B →
      ∀ p q, Nat.Prime p → Nat.Prime q → n≠p*q := by
  filter_upwards [single hb 4,eventually_ge_atTop 3] with n h hn hv hw he p q hp hq hh
  subst n
  have hx := (two_m hn hv hw).trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd
    (Nat.mul_pos (apos hp.pos) (apos hq.pos)) (Boundary.semi_bound hp hq)))
  rcases le_total p q with ho|ho
  · exact hx.not_gt (h p q rfl ho hp he)
  rw [mul_comm (a p)] at hx
  exact hx.not_gt (h q p (mul_comm ..) ho hq he)

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.single
#print axioms SuperGrowth.Triple.PairWindow.no_semi
