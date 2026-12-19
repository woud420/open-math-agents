import A211384Track22JointFixedSeal

/-!
# Bounding all later deletion quotients at 41 and 47
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem FortyTrial.chain (f : FortyTrial n b p x w)
    {d y : Nat} {l : List Nat} (hd : FixedEntry p x w d) (hdy : d<y)
    (ho : (y::l).Pairwise (· < ·)) (hl : ∀ j∈y::l, FixedEntry p x w j) :
    Q p y*fee p (y::l)≤(b^28)^(l.length+1)*Q p x := by
  obtain ⟨hy,hl'⟩ := List.forall_mem_cons.mp hl
  have hv : 0<b^28 := Nat.pow_pos f.posb
  have hp : 0<p := Nat.lt_trans Nat.zero_lt_one f.prime.large
  have hq := q_pos hp (Nat.pos_of_dvd_of_pos hy.1.dvd f.pos)
  rw [fee_cons,←Nat.mul_assoc,←Nat.pow_two]
  match l with
  | [] =>
    rw [fee_nil,Nat.mul_one,List.length_nil,Nat.pow_one]
    exact forty_square f.posb hq (f.wide hy (.inr rfl) (f.top hy))
  | z::l =>
    obtain ⟨hi,hj⟩ := List.pairwise_cons.mp ho
    obtain ⟨hz,hl''⟩ := List.forall_mem_cons.mp hl'
    have hq' := q_pos hp (Nat.pos_of_dvd_of_pos hz.1.dvd f.pos)
    have hyz := hi _ (.head _)
    obtain ⟨_,hw|hf⟩ := f.class_two hy hz hyz
    · have hs := forty_square f.posb hq (f.wide hy (.inl hz) hw)
      have ht := f.chain hy hyz hj hl'
      rw [List.length_cons,Nat.pow_succ' (m:=b^28),Nat.mul_assoc (b^28)]
      apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ht
    have hs := f.short hy hz hyz hf
    rw [fee_cons,←Nat.mul_assoc]
    match l with
    | [] =>
      rw [fee_nil,Nat.mul_one]
      exact Nat.le_trans (forty_seal_one f.posb hq' hs (f.wide hz (.inr rfl) (f.top hz)))
        (Nat.mul_le_mul_right _ (Nat.le_self_pow (by simp) _))
    | t::l =>
      obtain ⟨hi',hj'⟩ := List.pairwise_cons.mp hj
      obtain ⟨ht,hl'''⟩ := List.forall_mem_cons.mp hl''
      have hzt := hi' _ (.head _)
      obtain ⟨_,hw|hf'⟩ := f.class_two hz ht hzt
      · have ht' := f.chain hz hzt hj' hl''
        apply Nat.le_trans (Nat.mul_le_mul_right _
          (forty_seal_one f.posb hq' hs (f.wide hz (.inl ht) hw)))
        rw [Nat.mul_assoc]
        apply Nat.le_trans (Nat.mul_le_mul_left _ ht')
        rw [←Nat.mul_assoc,←Nat.pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hv (by simp))
      have hs' := f.double hd hy hz ht hdy hyz hzt hf hf'
      rw [fee_cons,←Nat.mul_assoc]
      match l with
      | [] =>
        rw [fee_nil,Nat.mul_one]
        exact Nat.le_trans (forty_seal_two f.posb hq' hs hs' (f.wide ht (.inr rfl) (f.top ht)))
          (Nat.mul_le_mul_right _ (Nat.le_self_pow (by simp) _))
      | u::l =>
        obtain ⟨hi'',hj''⟩ := List.pairwise_cons.mp hj'
        have hu := hl''' _ (.head _)
        have htu := hi'' _ (.head _)
        have hw := f.outer hd hy hz ht hu hdy hyz hzt htu hf hf'
        have ht' := f.chain ht htu hj'' hl'''
        apply Nat.le_trans (Nat.mul_le_mul_right _
          (forty_seal_two f.posb hq' hs hs' (f.wide ht (.inl hu) hw)))
        rw [Nat.mul_assoc]
        apply Nat.le_trans (Nat.mul_le_mul_left _ ht')
        rw [←Nat.mul_assoc,←Nat.pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hv (by simp))
termination_by l.length

end A211384Rounding
#print axioms A211384Rounding.FortyTrial.chain
