import A211384Track22OffsetLSevRules

/-!
# Summing the separated and exceptional deletion costs at seventeen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

variable {l : List Nat}

def StartsSeventeen (d : Nat) : List Nat → Prop
  | [] => True
  | y::_ => 34*d+100≤y

theorem SeventeenTrial.posb (h : SeventeenTrial n b x w) : 0<b :=
  Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.mul_pos (by decide) h.pos)) h.band.low.2.2

theorem SeventeenTrial.chain (h : SeventeenTrial n b x w) {d : Nat} {l : List Nat} (ho : (d::l).Pairwise (· < ·))
    (hl : ∀ y∈d::l, Removed 17 x y) (hw : StartsSeventeen d l) :
    Q 17 d*fee 17 (d::l)≤(b^20)^(l.length+1)*Q 17 x := by
  have hp := h.posb
  have h₀ := Nat.pow_le_pow_right hp (by decide : 9≤20)
  have hd := hl d (.head _)
  match l with
  | [] =>
    rw [fee_cons,fee_nil,Nat.mul_one,List.length_nil,Nat.pow_one,←Nat.pow_two]
    exact Nat.le_trans (h.square hd (.inr rfl) (h.top hd)) (Nat.mul_le_mul_right _ h₀)
  | y::l =>
    obtain ⟨hi,hj⟩ := List.pairwise_cons.mp ho
    have hm := (List.forall_mem_cons.mp hl).2
    have hy := hm y (.head _)
    by_cases hh : StartsSeventeen y l
    · have hs := h.square hd (.inl hy) hw
      have ht := h.chain (d:=y) hj hm hh
      rw [fee_cons,←Nat.mul_assoc,←Nat.pow_two,List.length_cons,Nat.pow_succ' (m:=b^20),
        Nat.mul_assoc (b^20)]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans hs (Nat.mul_le_mul_right _ h₀)))
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ht
    match l with
    | [] => exact False.elim (hh trivial)
    | z::l =>
      have hz := hm z (.tail _ (.head _))
      have hi' := hi _ (.head _)
      obtain ⟨hj',hk⟩ := List.pairwise_cons.mp hj
      have hj'' := hj' _ (.head _)
      have hw' : ¬34*y+100≤z := hh
      have hs {t : Nat} := h.triple (t:=t) hd hy hz
      have hf : Q 17 d*fee 17 (d::y::z::l)=(Q 17 d^2*Q 17 y*Q 17 z)*fee 17 l := by
        rw [fee_cons,fee_cons,fee_cons,Nat.pow_two];ac_rfl
      rw [hf]
      have hv : 0<b^20 := Nat.pow_pos hp
      match l with
      | [] =>
        rw [fee_nil,Nat.mul_one]
        exact Nat.le_trans (hs (t:=x) (.inr rfl) hi' hj'' (hz.lt h.pos) hw')
          (Nat.mul_le_mul_right _ (Nat.le_self_pow (by simp) _))
      | t::l =>
        obtain ⟨hk',hu⟩ := List.pairwise_cons.mp hk
        have ht := hm t (.tail _ (.tail _ (.head _)))
        have hu' := (List.forall_mem_cons.mp (List.forall_mem_cons.mp hm).2).2
        have hw'' : StartsSeventeen t l := by
          cases l with
          | nil => trivial
          | cons u l =>
            exact h.unique hy hz ht (hu' u (.tail _ (.head _))) hj'' (hk' _ (.head _))
              ((List.pairwise_cons.mp hu).1 _ (.head _)) hw'
        have hr := h.chain (d:=t) hu hu' hw''
        apply Nat.le_trans (Nat.mul_le_mul_right _ (hs (.inl ht) hi' hj'' (hk' _ (.head _)) hw'))
        rw [Nat.mul_assoc]
        apply Nat.le_trans (Nat.mul_le_mul_left _ hr)
        rw [←Nat.mul_assoc,←Nat.pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hv (by simp))
termination_by l.length

end A211384Rounding
#print axioms A211384Rounding.SeventeenTrial.posb
#print axioms A211384Rounding.SeventeenTrial.chain
