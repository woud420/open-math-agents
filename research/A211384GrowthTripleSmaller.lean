import A211384GrowthTripleBinarySeed

/-!
# Both odd primes of an even triple must show a large binary decrease
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}
open A211384Short.Triple
variable {k D H t : ℕ}


private theorem low_q (hd : 24≤d) (hu : d≤375) :
    8*mult 2 d≤3*mult 3 d := by
  have h : 8*a (2*d)≤3*a (3*d) := by
    have h₀ : ∀ i : Fin 376, 24≤ i.val → 8*table5 (2*i.val)≤3*table5 (3*i.val) := by
      decide +kernel
    rw [←table_eq (2*d) (by omega) (by omega),←table_eq (3*d) (by omega) (by omega)]
    exact h₀ ⟨d,by omega⟩ hd
  rw [mult_eq 2 d,mult_eq 3 d,←mul_assoc,←mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (pos _ (by omega))

private theorem no_binary (hd : 375≤d) (hu : d≤1250000) :
    mult 2 d ≤ 72*mult 2 (2*d) := by
  by_cases h₀ : 1000≤d
  · exact no_severe h₀ hu
  have h := binaryCover_sound (xs:=[506,637,854,1000])
    (by decide +kernel) hd (show d≤1000 by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos _ (by omega : 0<d))
    (pos _ (by omega : 0<2*d)))
  rw [←mul_assoc,←mult_eq,←sq]
  exact h.trans_eq (by rw [show 4*d=2*(2*d) by omega,mult_eq 2 (2*d)];ring)

theorem smaller_severe (hq : q.Prime) (hr : r.Prime) (hq₀ : 3≤q) (hqr : q<r)
    (hv : mult 2 (2*q*r)=2) :
    Decrease (2*(2*q*r)) ∨
    ¬Balanced 3 q r ∨
    (∃ x y, 4*q≤3*x ∧ 2*x≤3*q ∧ 3*r≤4*y ∧ 9*y<8*r ∧
      ¬2∣x ∧ ¬2∣y ∧ ¬Balanced 3 x y) ∨
    (1250000<q ∧ 72*mult 2 (2*q) < mult 2 q) := by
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
    obtain ⟨H,hH,ht⟩ := even_upper hq hr (by omega) hv (by omega) (L:=1)
      (by rw [mul_one];exact modulus_product Nat.prime_two hq hr)
    have h₀ : H=1 := by omega
    rw [h₀] at ht
    have hb₀ : Balanced 3 r q := by
      unfold Balanced singles pairs
      rw [mul_right_comm 3 r q,mul_comm (a (3*r)) (a (3*q)),
        mul_right_comm (a 3),mul_comm r q]
      exact hb
    have hd := direct hq.pos hr.pos (by decide : 0<1) ht
    have hq₁ : 375≤q := by
      by_contra! hs
      have hh := low_q hq' hs.le
      have h₁ : mult 2 r ≤ mult 3 r := by
        apply Nat.le_of_mul_le_mul_right _ (pos _ hr.pos)
        rw [←mult_eq,←mult_eq]
        exact increasing.monotone (by omega)
      have h₂ := Nat.mul_le_mul (Nat.mul_le_mul hh h₁)
        (show pairs 3 q r≤amount 3 q r from hb)
      exact hd.not_ge (by simpa [mul_assoc] using h₂)
    let x := 2*((3*q-2)/4)+1
    let y := 2*((3*r+3)/8)+1
    have hx : 4*q≤3*x ∧ 2*x≤3*q ∧ ¬2∣x := by unfold x;omega
    have hy : 3*r≤4*y ∧ 9*y<8*r ∧ ¬2∣y := by unfold y;omega
    by_cases hb' : Balanced 3 x y
    · right
      have ht' : 1*(a (2*(2*r*q))*singles 2 r q) ≤ 2*1*pairs 2 r q := by
        rwa [mul_right_comm 2 r q,singles,pairs,mul_right_comm (a 2),
          mul_comm (a (2*r)) (a (2*q)),mul_comm r q]
      have h₁ := Nat.mul_le_mul hx.1 hy.1
      have h₂ := Nat.mul_lt_mul_of_pos_left hy.2.1 (show 0<2*x by omega)
      have h₃ := Nat.mul_le_mul_right (8*r) hx.2.1
      have h₄ := join_binary hr.pos hq.pos (by omega) hx.2.1 hx.1 (by omega : y≤r)
        (direct hr.pos hq.pos (by decide) ht')
        (cross hq.pos hr.pos (by omega : 0<x) (by omega : 0<y) (by decide)
          (by nlinarith only [h₂,h₃]) (by nlinarith only [h₁]) (by omega) ht)
      have hn₀ := Nat.mul_le_mul_left (2*q) hr.two_le
      have hm := double_floor (small he) (show 500≤x by omega) (by omega)
      have hs := Nat.mul_le_mul
        (show pairs 3 r q≤amount 3 r q from hb₀) (show pairs 3 x y≤amount 3 x y from hb')
      suffices 72*mult 2 (2*q) < mult 2 q from ⟨by
        by_contra! hx
        exact this.not_ge (no_binary hq₁ hx),this⟩
      apply Nat.lt_of_mul_lt_mul_right (a:=64*(pairs 3 r q*pairs 3 x y))
      calc
        _ = (9*1^2*(pairs 3 r q*pairs 3 x y)*512)*mult 2 (2*q) := by ring
        _ ≤ 9*1^2*amount 3 r q*amount 3 x y*mult 2 x*mult 2 (2*q) := by
          rw [mul_assoc (9*1^2) (amount 3 r q)]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hm)
        _ < _ := h₄.trans_eq (by ring)
    exact .inl ⟨x,y,hx.1,hx.2.1,hy.1,hy.2.1,hx.2.2,hy.2.2,hb'⟩
  exact .inr (.inl hb)

end A211384GrowthTriple
#print axioms A211384GrowthTriple.smaller_severe
