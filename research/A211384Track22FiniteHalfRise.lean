import A211384Track22FiniteHalfSum

/-!
# A cubic rise in the doubling interval gives a five-odd-prime modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem FallsAt.tight (hf : FallsAt p z m) (hh : a (z-1)<2*(m+1)) (hm : 20≤m) :
    10*Q p z*a (z-1)<51*Q p (z-1) := by
  have ht := Nat.mul_lt_mul_of_pos_left hf (by decide : 0<10)
  rw [←Nat.mul_assoc 10,←Nat.mul_assoc 10,Nat.mul_comm 10 m,←Nat.mul_assoc 10 (a _+_+_)] at ht
  apply Nat.lt_of_mul_lt_mul_left (a:=m)
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc m 51]
  exact Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_right _ (by omega))

theorem half_rise (hz : 1<z) (hf : FallsAt p z m) (hh : a (z-1)<2*(m+1)) (hm : 20≤m)
    (hk : m+1≤Q p z) :
    5*a (z-1)^3<51*a (p*(z-1)) := by
  have h₁ := Nat.mul_le_mul_right (a (z-1)) (show 5*a (z-1)≤10*Q p z by omega)
  have h₂ := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt h₁ (hf.tight hh hm))
    (positive (by omega : 0<z-1))
  rw [Nat.mul_assoc 51,quot, Nat.mul_assoc 5,Nat.mul_assoc 5,←Nat.pow_two,←Nat.pow_succ] at h₂
  exact h₂

def HalfObstruction (w : Nat) :=
  ∃ d, w<d ∧ d≤2*w ∧ FiveOdd d ∧ a w^3<8*d*modulus d

theorem Prior.half_obstruction (h : Prior n) (hw : 3000≤w) (hn : 2*w+420<n)
    (hr : 5*a w^3<51*a (2*w)) : HalfObstruction w := by
  by_contra hh
  have ht := half_sum_full (by omega : 2≤w) (c:=a w^3) (by
    intro d hd he
    exact Nat.le_of_not_lt fun hu=>hh ⟨d,hd,he,h.half_five_odd hw hn hd he hu,hu⟩)
  have hy := above (by omega : 1<w)
  have ha := Nat.mul_le_mul (by omega : 20≤a w) (by omega : 20≤a w)
  have hb := Nat.mul_le_mul_right (a w) ha
  rw [Nat.pow_succ,Nat.pow_two] at hr ht
  omega

end A211384Rounding
#print axioms A211384Rounding.FallsAt.tight
#print axioms A211384Rounding.half_rise
#print axioms A211384Rounding.Prior.half_obstruction
