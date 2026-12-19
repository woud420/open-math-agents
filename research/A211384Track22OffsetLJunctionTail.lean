import A211384Track22OffsetLJunctionRun

/-!
# The tail following the only short pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A s : Nat} {l : List Nat}


theorem OffJunction.tail (f : OffJunction n b p A t) (g : SoloRate p k j m)
    (ht : t≤d) (ho : (d::l).Pairwise (· < ·)) (hl : ∀ i∈d::l, Removed p A i)
    (hw : ∀ y∈l, (p*y)%3=1) :
    halfQ (p*d)^(2*m)*fee p l ≤ (b^(4*m))^l.length*(b^(2*m)*halfQ A^m) := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := g.pay
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  induction l generalizing d with
  | nil =>
    have hd := hl d (.head _)
    have hv := Nat.pow_le_pow_left (f.final hd ht) m
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hv
    rwa [fee_nil,Nat.mul_one,List.length_nil,Nat.pow_zero,Nat.one_mul]
  | cons y l ih =>
    obtain ⟨hd,hy⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ha,hr⟩ := List.pairwise_cons.mp ho
    have hv := ha y (.head _)
    obtain ⟨hh,hf⟩ := List.forall_mem_cons.mp hw
    have h₃ := Nat.le_mul_of_pos_left y (by omega : 0<p)
    have hm : 0<halfQ (p*y) := q_pos (by decide) (by omega)
    have h₄ := Nat.pow_le_pow_left (f.step hd (hy _ (.head _)) hv ht hh) m
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at h₄
    have h₅ := solo_pay hm hb h₄ ((f.bill g (hy _ (.head _)) (by omega)).2 hh)
      (by omega : m+(k+1)≤2*m)
    rw [show 2*m+2*m=4*m by omega] at h₅
    rw [fee_cons,←Nat.mul_assoc,List.length_cons,Nat.pow_succ' (m:=b^(4*m)),
      Nat.mul_assoc (b^(4*m))]
    apply Nat.le_trans (Nat.mul_le_mul_right _ h₅)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (ih (by omega) hr hy hf)

end A211384Rounding
#print axioms A211384Rounding.OffJunction.tail
