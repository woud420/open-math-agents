import A211384Track22OffsetLJunctionPair

/-!
# Total cost beginning with the exceptional pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A s : Nat} {l : List Nat}


theorem OffJunction.meet (f : OffJunction n b p A t) (g : JunctionRate p k j m)
    (ht : 24*t*t≤d) (ho : (d::l).Pairwise (· < ·)) (hl : ∀ i∈d::l, Removed p A i)
    (hw : y∈l) (hv : y≤6*d) :
    thirdQ (p*d)^(k+1)*fee p (d::l) ≤ b^(10*m+4*m*l.length)*(b^(2*m)*halfQ A^m) := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := g.pay
  have hh := Nat.le_mul_of_pos_right (24*t) (by omega : 0<t)
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  have hy := hl y (.tail _ hw)
  have hd := hl d (.head _)
  have h₃ := (List.pairwise_cons.mp ho).1 y hw
  have h₄ (i) (hi : i∈l) (he : i≠y) : (p*i)%3=1 :=
    f.pale hd hy ht h₃ hv hd (hl i (.tail _ hi))
      ((List.pairwise_cons.mp ho).1 i hi) (by have := (List.pairwise_cons.mp ho).1 i hi;omega) he
  cases l with
  | nil => exact False.elim (List.not_mem_nil hw)
  | cons z l =>
    obtain ⟨ha,hr⟩ := List.pairwise_cons.mp ho
    obtain ⟨_,hz⟩ := List.forall_mem_cons.mp hl
    have hz' : y=z := by
      rcases List.mem_cons.mp hw with he|he
      · exact he
      have h₅ := (List.pairwise_cons.mp hr).1 y he
      have h₆ := ha z (.head _)
      have h₇ := f.before_short hd (hz z (.head _)) hy ht h₆ h₅ (by omega)
      omega
    subst z
    have h₅ := f.tail g.toSoloRate (by omega) hr hz
      (fun i hi=>h₄ i (.tail _ hi) (by have := (List.pairwise_cons.mp hr).1 i hi;omega))
    have h₆ := f.pair g hd hy (by omega) h₃ hv
    rw [fee_cons,fee_cons,←Nat.mul_assoc (Q p d),←Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ h₆)
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h₅)
    rw [←Nat.mul_assoc,←Nat.pow_mul,←Nat.pow_add,List.length_cons,Nat.mul_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))

end A211384Rounding
#print axioms A211384Rounding.OffJunction.meet
