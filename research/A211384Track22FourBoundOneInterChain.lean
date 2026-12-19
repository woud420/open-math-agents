import A211384Track22FourBoundOneInterPair

/-!
# All remaining choices after the two initial deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleInter.initial (f : SingleInter n b p A t) (g : OmniRate p k j m)
    (hd : Removed p A d) (ht : t≤d) :
    halfQ d*Q p d≤b^(2*m+1)*halfQ (p*d)^(2*(k+1)) := by
  have h₀ := g.big
  have h₁ := f.large
  have h₂ := Nat.mul_le_mul_right d f.lo
  have hp : 0<halfQ (p*d) := q_pos (by decide) (by omega)
  apply Nat.le_trans (Nat.mul_le_mul (f.push (i:=d) hd ht (by omega) (by omega)) (f.bill g hd ht).1)
  rw [Nat.mul_mul_mul_comm,←Nat.pow_succ',←Nat.pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))

theorem SingleInter.open_pair (f : SingleInter n b p A t) (g : OmniRate p k j m) (hs : k+j+2≤m)
    (ht : t≤d) (ho : (d::z::y::l).Pairwise (· < ·)) (hl : ∀ i∈d::z::y::l, Removed p A i)
    (he : (p*d)%3≠1) (hf : (p*z)%3≠1) :
    halfQ d*fee p (d::z::y::l) ≤ (b^(14*m))^(l.length+3)*Q p A := by
  have h₀ := g.big
  have h₁ := g.pay
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  obtain ⟨hd,hz⟩ := List.forall_mem_cons.mp hl
  obtain ⟨hz',hy⟩ := List.forall_mem_cons.mp hz
  obtain ⟨ha,hr⟩ := List.pairwise_cons.mp ho
  obtain ⟨hc,hm⟩ := List.pairwise_cons.mp hr
  have hv := ha z (.head _)
  have hv' := hc y (.head _)
  have hh : ∀ i∈y::l, (p*i)%3=1 := fun i hi =>
    (f.later _ _ _ hd hz' (hy i hi) hv (hc i hi)).resolve_left hf
  have hy' := hh y (.head _)
  have h₄ := f.pair g hs hd hz' (hy y (.head _)) hv hv' ht he hy'
  have h₅ := f.normal g (by omega) hm hy (List.forall_mem_cons.mp hh).2 (.inl hy')
    (by omega : 2*(k+1)≤m) (Nat.le_refl _) (by
      intro i hi hi'
      have hir := hc i hi
      have hfar := f.far d z i hd hz' (hy _ hi) ht hv hir hf
      exact Nat.le_trans (f.distant g (hy _ hi) (by omega) hi' hfar)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))))
  rw [fee_cons,fee_cons,fee_cons,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₄)
  rw [Nat.mul_assoc,show l.length+3=2+(l.length+1) by omega,
    Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _) h₅

theorem SingleInter.start (f : SingleInter n b p A t) (g : OmniRate p k j m) (hs : k+j+2≤m)
    (ht : t≤d) (ho : (d::l).Pairwise (· < ·)) (hl : ∀ i∈d::l, Removed p A i)
    (hv : ∀ z, l=[z] → (p*d)%3=1 ∨ (p*z)%3=1) :
    halfQ d*fee p (d::l) ≤ (b^(14*m))^(l.length+1)*(b^(2*m+1)*Q p A) := by
  have h₀ := g.big
  have h₁ := g.pay
  have h₂ := f.large
  have h₃ := f.lo
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  obtain ⟨hd,hl'⟩ := List.forall_mem_cons.mp hl
  by_cases he : (p*d)%3=1
  · rw [fee_cons,←Nat.mul_assoc,Nat.mul_left_comm _ (b^(2*m+1))]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (f.initial g hd ht))
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (f.terminal g ht ho hl he)
  cases l with
  | nil =>
    have h₄ := Nat.mul_le_mul_right d h₃
    rw [fee_cons,fee_nil,Nat.mul_one,List.length_nil,Nat.pow_one,←Nat.mul_assoc,←Nat.pow_add]
    have h₅ := Nat.mul_le_mul_right (Q p d) (f.push (i:=d) hd ht (by omega) (by omega))
    rw [Nat.mul_assoc] at h₅
    apply Nat.le_trans h₅
    apply Nat.le_trans (Nat.mul_le_mul_left _ (f.short g hd ht))
    rw [←Nat.mul_assoc,←Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))
  | cons z l =>
    obtain ⟨ha,hr⟩ := List.pairwise_cons.mp ho
    have h₄ := ha z (.head _)
    have hz := hl' z (.head _)
    by_cases hf : (p*z)%3=1
    · have h₅ : 0<halfQ (p*z) := q_pos (by decide) (by
        have := Nat.le_mul_of_pos_left z (by omega : 0<p);omega)
      have h₆ := solo_pay h₅ hb (solo_power h₅ hb (by omega) (f.step hd hz h₄ ht hf))
        ((f.bill g hz (by omega)).2 hf) (by omega : k+1+(k+1)≤2*(k+1))
      have h₇ := f.terminal g (by omega) hr hl' hf
      rw [fee_cons,←Nat.mul_assoc,Nat.mul_left_comm _ (b^(2*m+1))]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (f.initial g hd ht))
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      rw [fee_cons,←Nat.mul_assoc,List.length_cons,Nat.pow_succ' (m:=b^(14*m)),
        Nat.mul_assoc (b^(14*m))]
      apply Nat.le_trans (Nat.mul_le_mul_right _ h₆)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) h₇
    cases l with
    | nil => exact (hf ((hv z rfl).resolve_left he)).elim
    | cons y l =>
      apply Nat.le_trans (f.open_pair g hs ht ho hl he hf)
      rw [List.length_cons,List.length_cons]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos hb))

end A211384Rounding
#print axioms A211384Rounding.SingleInter.initial
#print axioms A211384Rounding.SingleInter.open_pair
#print axioms A211384Rounding.SingleInter.start
