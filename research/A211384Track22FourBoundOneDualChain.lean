import A211384Track22FourBoundOneDualCombine

/-!
# Accumulating regular charges before and after an exceptional center
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleDual.normal (f : SingleDual n b p A t) (g : DualRate p k j m)
    (ht : t≤d) (ho : (d::l).Pairwise (· < ·)) (hl : ∀ i∈d::l, Removed p A i)
    (he : ∀ i∈l, (p*i)%3=1) :
    halfQ (p*d)^m * fee p l ≤ (b^(14*m))^(l.length+1)*halfQ A^m := by
  have h₀ := g.big
  have h₁ := g.pay
  have h₂ := f.large
  have h₃ := f.lo
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  induction l generalizing d with
  | nil =>
    have hd := hl d (.head _)
    rw [fee_nil,Nat.mul_one,List.length_nil,Nat.pow_one]
    have hv := Nat.pow_le_pow_left (f.final hd ht) m
    rw [Nat.mul_pow] at hv
    exact Nat.le_trans hv (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega)))
  | cons y l ih =>
    obtain ⟨hd,hy⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ha,hr⟩ := List.pairwise_cons.mp ho
    obtain ⟨he',hf⟩ := List.forall_mem_cons.mp he
    have hv := ha y (.head _)
    have h₄ := f.step hd (hy _ (.head _)) hv ht he'
    have h₅ := (f.bill g (hy _ (.head _)) (by omega)).2 he'
    have h₆ := ih (by omega) hr hy hf
    have hy' : 0<halfQ (p*y) := q_pos (by decide) (by
      have := Nat.le_mul_of_pos_left y (by omega : 0<p)
      omega)
    have h₇ := Nat.pow_le_pow_left h₄ (m-(k+1))
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at h₇
    have h₈ : 0<halfQ (p*d) := q_pos (by decide) (by
      have := Nat.le_mul_of_pos_left d (by omega : 0<p)
      omega)
    have h₉ := Nat.le_trans (Nat.pow_le_pow_right h₈ (by omega : m≤2*(m-(k+1)))) h₇
    have h₁₀ := solo_pay hy' hb
      (Nat.le_trans h₉ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb
        (by omega : 2*(m-(k+1))≤2*m)))) h₅ (by omega : m-(k+1)+(k+1)≤m)
    rw [fee_cons,←Nat.mul_assoc,List.length_cons,Nat.pow_succ' (m:=b^(14*m)),
      Nat.mul_assoc (b^(14*m))]
    apply Nat.le_trans (Nat.mul_le_mul_right _ h₁₀)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) h₆

theorem SingleDual.terminal (f : SingleDual n b p A t) (g : DualRate p k j m)
    (ht : t≤d) (ho : (d::l).Pairwise (· < ·)) (hl : ∀ i∈d::l, Removed p A i)
    (he : (p*d)%3=1) :
    halfQ (p*d)^(2*(k+1))*fee p l ≤ (b^(14*m))^(l.length+1)*halfQ A^m := by
  have h₀ := g.big
  have h₁ := g.pay
  have h₂ := f.large
  have h₃ := f.lo
  have hp : 50≤p := by
    have := Nat.pow_le_pow_of_le (by decide : 1<2) g.lower
    have := g.fit
    omega
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  induction l generalizing d with
  | nil =>
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (show 0<halfQ (p*d) from q_pos (by decide) (by
        have := Nat.le_mul_of_pos_left d (by omega : 0<p)
        omega)) (by omega : 2*(k+1)≤m)))
    exact f.normal g ht ho hl (by simp)
  | cons z l ih =>
    obtain ⟨hd,hz⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ha,hr⟩ := List.pairwise_cons.mp ho
    have hv := ha z (.head _)
    have hz' := hz z (.head _)
    have h₄ : 0<halfQ (p*z) := q_pos (by decide) (by
      have := Nat.le_mul_of_pos_left z (by omega : 0<p)
      omega)
    by_cases he' : (p*z)%3=1
    · have h₅ := (f.bill g hz' (by omega)).2 he'
      have h₆ := solo_pay h₄ hb (solo_power h₄ hb (by omega) (f.step hd hz' hv ht he'))
        h₅ (by omega : k+1+(k+1)≤2*(k+1))
      have h₇ := ih (by omega) hr hz he'
      rw [fee_cons,←Nat.mul_assoc,List.length_cons,Nat.pow_succ' (m:=b^(14*m)),
        Nat.mul_assoc (b^(14*m))]
      apply Nat.le_trans (Nat.mul_le_mul_right _ h₆)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) h₇
    have hf : ∀ y∈l, (p*y)%3=1 := fun y hy =>
      (f.once _ _ hz' (hz _ (List.mem_cons_of_mem _ hy)) ((List.pairwise_cons.mp hr).1 y hy)).resolve_left he'
    cases l with
    | nil =>
      have h₅ : 0<halfQ A := q_pos (by decide) (by have := hz'.lt f.pos;omega)
      have h₆ := dual_end g hb h₅ (f.end_pair hd hz' hv ht he)
        (f.last_bill g hz' (by omega))
      rw [fee_cons,fee_nil,Nat.mul_one,List.length_cons,List.length_nil,←Nat.pow_mul]
      exact Nat.le_trans h₆ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega)))
    | cons y l =>
      obtain ⟨hy,hl'⟩ := List.forall_mem_cons.mp (List.forall_mem_cons.mp hz).2
      obtain ⟨he'',hf'⟩ := List.forall_mem_cons.mp hf
      obtain ⟨h₅,h₆⟩ := List.pairwise_cons.mp hr
      have h₇ := h₅ y (.head _)
      have h₈ := f.close hd hz' hy hv h₇ hp ht he he''
      have h₉ := f.step hz' hy h₇ (by omega) he''
      have h₁₀ := dual_mix g hb h₄ h₈ h₉ (f.bill g hz' (by omega)).1
      have h₁₁ := (f.bill g hy (by omega)).2 he''
      have h₁₂ := f.normal g (by omega) h₆ (List.forall_mem_cons.mpr ⟨hy,hl'⟩) hf'
      have h₁₃ := Nat.mul_le_mul h₁₀ h₁₁
      rw [Nat.mul_mul_mul_comm (b^(10*m)),←Nat.pow_add,←Nat.pow_add,
        show m-(k+1)+(k+1)=m by omega] at h₁₃
      rw [fee_cons,fee_cons,←Nat.mul_assoc,←Nat.mul_assoc,List.length_cons,List.length_cons,
        show l.length+1+1+1=2+(l.length+1) by omega,Nat.pow_add,←Nat.pow_mul,
        Nat.mul_assoc (b^(14*m*2))]
      apply Nat.le_trans (Nat.mul_le_mul_right _ h₁₃)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) h₁₂

end A211384Rounding
#print axioms A211384Rounding.SingleDual.normal
#print axioms A211384Rounding.SingleDual.terminal
