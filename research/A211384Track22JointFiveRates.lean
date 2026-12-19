import A211384Track22JointFiveCount

/-!
# Paying for each active deletion from a cumulative budget
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A B C D E H : Nat}

set_option exponentiation.threshold 12000

def fiveRate : Nat → Nat
  | 2 => 4307
  | 3 => 3334
  | 4 => 2703
  | 5 => 2314
  | 6 => 2038
  | 7 => 1821
  | 8 => 1643
  | 9 => 1499
  | 10 => 1378
  | 11 => 1275
  | _ => 0

def fiveBudget (p : Nat) : Nat → Nat
  | 0 => 0
  | 1 => if p%3=1 then 3400 else 4330
  | 2 => if p%3=1 then 5800 else 6690
  | 3 => if p%3=1 then 7700 else 8410
  | _ => if p%3=1 then 9300 else 9820

theorem five_budget (p : Nat) (hi : i≤4) (hj : j<i) :
    2≤fiveLevel p i j ∧ fiveLevel p i j≤11 ∧
    (i-j)*fiveRate (fiveLevel p i j)≤fiveBudget p i-fiveBudget p j := by
  have hp : p%3=1 ∨ p%3≠1 := Classical.em _
  rcases (show (i=1 ∧ j=0) ∨ (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) ∨
      (i=3 ∧ j=0) ∨ (i=3 ∧ j=1) ∨ (i=3 ∧ j=2) ∨
      (i=4 ∧ j=0) ∨ (i=4 ∧ j=1) ∨ (i=4 ∧ j=2) ∨ (i=4 ∧ j=3) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hp with hp|hp <;> simp only [fiveLevel,fiveBudget,hp,if_true,if_false] <;> decide

theorem FiveTable.interval (h : FiveTable n b A H) (hx : 1<x) (hy : x≤y)
    (ht : 10^10≤y) (ha : y≤A) (hc : FiveEnough b A i y) (hi : 2≤i) (hu : i≤11) :
    ∃ k, FiveBill A (b^12*H) x y k 1 ∧ 10000*k≤fiveRate i*(y.log2-x.log2) := by
  obtain ⟨h5,h8,h13,h20,h30,h45,h68,h102,h153,h230⟩ := h
  rcases (show i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h5.segment (j:=4307) (by decide) (by decide) (by decide +kernel) hx hy ht ha hc
  · exact h8.segment (j:=3334) (by decide) (by decide) (by decide +kernel) hx hy ht ha hc
  · exact h13.segment (j:=2703) (by decide) (by decide) (by decide +kernel) hx hy ht ha hc
  · exact h20.segment (j:=2314) (by decide) (by decide) (by decide +kernel) hx hy ht ha hc
  · exact h30.segment (j:=2038) (by decide) (by decide) (by decide +kernel) hx hy ht ha hc
  · exact h45.segment (j:=1821) (by decide) (by decide) (by decide +kernel) hx hy ht ha hc
  · exact h68.segment (j:=1643) (by decide) (by decide) (by decide +kernel) hx hy ht ha hc
  · exact h102.segment (j:=1499) (by decide) (by decide) (by decide +kernel) hx hy ht ha hc
  · exact h153.segment (j:=1378) (by decide) (by decide) (by decide +kernel) hx hy ht ha hc
  · exact h230.segment (j:=1275) (by decide) (by decide) (by decide +kernel) hx hy ht ha hc

theorem FiveLayout.interval (h : FiveLayout b p A B C D E)
    (hh : FiveTable n b A H) (hp : ¬3∣p) (hx : 10^10≤x) (hy : x≤y) (ha : y≤A)
    (ht : FiveTop y i B C D E) (hf : FiveTop y j (B/p) (C/p) (D/p) (E/p))
    (hi : i≤4) (hj : j<i) :
    ∃ k, FiveBill A (b^12*H) x y k 1 ∧
      10000*((i-j)*k)≤(fiveBudget p i-fiveBudget p j)*(y.log2-x.log2) := by
  obtain ⟨hl,hu,hv⟩ := five_budget p hi hj
  have hc := h.count hp (by omega) ha ht hf hi (by omega)
  obtain ⟨k,hk,he⟩ := hh.interval (by omega : 1<x) hy (by omega) ha hc hl hu
  refine ⟨k,hk,?_⟩
  rw [Nat.mul_left_comm]
  have hs := Nat.mul_le_mul_left (i-j) he
  rw [←Nat.mul_assoc (i-j) (fiveRate _)] at hs
  exact Nat.le_trans hs (Nat.mul_le_mul_right _ hv)

end A211384Rounding
#print axioms A211384Rounding.five_budget
#print axioms A211384Rounding.FiveTable.interval
#print axioms A211384Rounding.FiveLayout.interval
