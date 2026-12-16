import A211384GrowthTriplePair

/-!
# Bounds for the balance ratios without any prior quotient hypothesis
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}
open A211384Short.Triple
variable {k D H t : ℕ}


theorem even_bound (hq : q.Prime) (hr : r.Prime)
    (h : 2<q) (ha : a (2*q*r)≤H*M (2*q*r)) :
    amount 2 q r ≤ H*pairs 2 q r := by
  have h₀ := hq.eq_two_or_odd
  have h₁ := (show 3∣a 2 by decide).trans (term_dvd (by omega : 2∣q-1))
  have h₂ := OMA.A211384.prime_increment q h hq
  have h₃ := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣a q by omega)
  have h₄ : A211384Short.Triple.overlap 2 q r=1 := by
    unfold A211384Short.Triple.overlap
    rw [show a 2=3 by decide,h₃.gcd_eq_one,Nat.gcd_one_left]
  have h₅ := Nat.le_of_dvd (Nat.mul_pos (pairs_pos Nat.prime_two.pos hq.pos hr.pos)
    (overlap_pos Nat.prime_two.pos q r)) (modulus_product Nat.prime_two hq hr)
  rw [h₄,mul_one] at h₅
  exact (Nat.mul_le_mul_right _ ha).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ h₅)

theorem all_drop_bounds (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : p<q) (h' : q<r)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) :
    ∃ H, (H=1 ∨ H=2 ∧ mult 2 (p*q*r-1)=3) ∧
      ((p=2 ∧ amount 2 q r ≤ H*pairs 2 q r) ∨
       (3≤p ∧
        (∃ x y z, Window p q r 2 x y z ∧ 2*y≤3*r ∧ PairBound p q r 2 x y z (2*H)) ∧
        (p=3 ∧ q=7 ∨
         ∃ x y z, Window p q r 3 x y z ∧ y≤2*r ∧ PairBound p q r 3 x y z (2*H)))) := by
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  obtain ⟨H,hH,h₀⟩ : ∃ H, a (p*q*r)≤H*M (p*q*r) ∧
      (H=1 ∨ H=2 ∧ mult 2 (p*q*r-1)=3) := by
    rcases (sharp_drop hn hv hw).2 with ha|⟨ha,hw',_⟩
    · exact ⟨1,by omega,.inl rfl⟩
    exact ⟨2,ha.le,.inr ⟨rfl,hw'⟩⟩
  refine ⟨H,h₀,?_⟩
  by_cases hp₂ : p=2
  · subst p; exact .inl ⟨rfl,even_bound hq hr h hH⟩
  have hp₀ : 3≤p := by have := hp.two_le;omega
  refine .inr ⟨hp₀,two_bound hp hq hr hp₀ h h' hv hH,?_⟩
  by_cases h₇ : p=3 ∧ q=7
  · exact .inl h₇
  exact .inr (three_bound hp hq hr hp₀ h h' hv hH (by omega))

end A211384GrowthTriple
#print axioms A211384GrowthTriple.even_bound
#print axioms A211384GrowthTriple.all_drop_bounds
