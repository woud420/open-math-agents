import A211384GrowthTripleBinary

/-!
# A large earlier decrease at the binary scale, or failure of a balance test
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}
open A211384Short.Triple
variable {k D H t : ℕ}


theorem severe (hq : q.Prime) (hr : r.Prime) (hq₀ : 3≤q) (hqr : q<r)
    (hv : mult 2 (2*q*r)=2) :
    Decrease (2*(2*q*r)) ∨
    ¬Balanced 3 q r ∨
    (∃ x y, 4*r≤3*x ∧ 2*x≤3*r ∧ 3*q≤4*y ∧ 9*y<8*q ∧
      ¬2∣x ∧ ¬2∣y ∧ ¬Balanced 3 x y) ∨
    72*mult 2 (2*r) < mult 2 r := by
  by_cases he : Decrease (2*(2*q*r))
  · exact .inl he
  by_cases hb : Balanced 3 q r
  · right;right
    have hq' : 24≤q := by
      by_contra! h
      exact he (family Nat.prime_two hq hr hq₀ hv (.inl ⟨rfl,by omega⟩))
    have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hq.two_le) hr.two_le
    have hn' := low_double (by omega) hv
    have hr₀ : 1000≤r := by
      by_contra! hh
      have := Nat.mul_le_mul (Nat.mul_le_mul (show 2≤2 by decide)
        (show q≤1000 by omega)) hh.le
      omega
    have hw := double_floor (small he) (show 500≤2*q*r-1 by omega) (by omega)
    obtain ⟨H,hH,h⟩ := binary hq hr (by omega) hqr hv (by omega) (L:=1)
      (by rw [mul_one];exact modulus_product Nat.prime_two hq hr)
    have h₀ : H=1 := by omega
    let x := 2*((3*r-2)/4)+1
    let y := 2*((3*q+3)/8)+1
    have hx : 4*r≤3*x ∧ 2*x≤3*r ∧ ¬2∣x := by unfold x;omega
    have hy : 3*q≤4*y ∧ 9*y<8*q ∧ ¬2∣y := by unfold y;omega
    by_cases hb' : Balanced 3 x y
    · right
      have ht := h x y hx.1 hx.2.1 hy.1 hy.2.1
      rw [h₀] at ht
      have hn₀ := Nat.mul_le_mul_right r (Nat.mul_le_mul Nat.prime_two.two_le hq.two_le)
      have hm := double_floor (small he) (show 500≤x by omega) (by omega)
      have hs := Nat.mul_le_mul
        (show pairs 3 q r≤amount 3 q r from hb) (show pairs 3 x y≤amount 3 x y from hb')
      apply Nat.lt_of_mul_lt_mul_right (a:=64*(pairs 3 q r*pairs 3 x y))
      calc
        _ = (9*1^2*(pairs 3 q r*pairs 3 x y)*512)*mult 2 (2*r) := by ring
        _ ≤ 9*1^2*amount 3 q r*amount 3 x y*mult 2 x*mult 2 (2*r) := by
          rw [mul_assoc (9*1^2) (amount 3 q r)]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hm)
        _ < _ := ht.trans_eq (by ring)
    exact .inl ⟨x,y,hx.1,hx.2.1,hy.1,hy.2.1,hx.2.2,hy.2.2,hb'⟩
  exact .inr (.inl hb)

end A211384GrowthTriple
#print axioms A211384GrowthTriple.severe
