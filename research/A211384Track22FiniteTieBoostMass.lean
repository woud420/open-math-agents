import A211384Track22FiniteTieBoostRepeat

/-!
# Summing the disjoint charges over every divisor with odd complement
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_pay (h : Peak 2 q z) (hd : 1<d) (hh : 2*d≤q ∨ d=q ∧ 2∣z)
    {l : List Nat} (hl : l.Pairwise (· > ·)) (hu : 0<u)
    (ht : ∀ i∈l, 1< i ∧ i≤u ∧ ∃ r, z=r*i ∧ 0<r ∧ ¬2∣r) :
    Q 2 d^l.length*a q ≤ Q 2 z^l.length*a (q*u) := by
  induction l generalizing u with
  | nil => simpa using term_mono (Nat.le_mul_of_pos_right q hu)
  | cons i l ih =>
    obtain ⟨hi,hv,r,he,hr,ho⟩ := ht i (.head _)
    obtain ⟨hh',hl⟩ := List.pairwise_cons.mp hl
    have hv' := ih hl (by omega : 0< i-1) (by
      intro j hj
      obtain ⟨hj',_,hh⟩ := ht j (.tail _ hj)
      have : j< i := hh' j hj
      exact ⟨hj',by omega,hh⟩)
    rw [List.length_cons,Nat.pow_succ',Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ hv') ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_lt (h.tie_charge hi he hr ho hd hh))
      (Nat.mul_le_mul_left _ (term_mono (Nat.mul_le_mul_left q hv))))

def tieCharged (z : Nat) :=
  z.divisors.filter fun i=> 1< i ∧ ¬2∣(z/i)

theorem Peak.tie_pay_all (h : Peak 2 q z) (hd : 1<d) (hh : 2*d≤q ∨ d=q ∧ 2∣z) :
    Q 2 d^(tieCharged z).card ≤ Q 2 z^(tieCharged z).card * Q z q := by
  let l := (tieCharged z).sort (· ≥ ·)
  have hz := h.base
  have hl : l.Pairwise (· > ·) := by exact (Finset.sortedGT_sort (tieCharged z)).pairwise
  have ht : ∀ i∈l, 1< i ∧ i≤z ∧ ∃ r, z=r*i ∧ 0<r ∧ ¬2∣r := by
    intro i hi
    obtain ⟨hi,hj,hh'⟩ := Finset.mem_filter.mp (Finset.mem_sort (α:=Nat) (r:= (· ≥ ·)) |>.mp hi)
    have hu := (Nat.mem_divisors.mp hi).1
    have hv := (Nat.div_mul_cancel hu).symm
    exact ⟨hj,Nat.le_of_dvd (by omega) hu,z/i,hv,Nat.pos_of_mul_pos_right (by omega : 0<z/i*i),hh'⟩
  have hq := h.pair.right.large
  have hv := h.tie_pay hd hh hl (by omega) ht
  rw [show l.length=(tieCharged z).card by simp [l]] at hv
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  rw [Nat.mul_assoc,quot,Nat.mul_comm z]
  exact hv

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_pay
#print axioms A211384Rounding.Peak.tie_pay_all
