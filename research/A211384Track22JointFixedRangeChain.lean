import A211384Track22JointFixedRangePlan

/-!
# Paying for all sufficiently large deletions at 53 and 59
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem range_square (hp : 0<b) (ha : 0<y) (he : y^5≤b^26*t^2) :
    y^2≤b^40*t := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←Nat.pow_mul,Nat.mul_pow,←Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right ha (by decide)) (Nat.le_trans he
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))))

theorem range_intermediate (hp : 0<b) (ha : 0<z)
    (he : y^3≤b^19*z^2) : (y^2*z)^2≤b^47*z^5 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
  rw [←Nat.pow_mul,Nat.mul_pow,←Nat.pow_mul,show 2*(2*3)=3*4 by decide,Nat.pow_mul y,
    Nat.mul_pow (b^47),←Nat.pow_mul b,←Nat.pow_mul z]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he 4))
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul, Nat.mul_assoc,←Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hp (by decide)) (Nat.pow_le_pow_right ha (by decide))

set_option exponentiation.threshold 1000 in
theorem range_intermediate_two (hp : 0<b) (ha : 0<z)
    (he : y^3≤b^19*z^2) (hf : z^8≤b^31*t^5) : (y^2*z)^2≤b^47*t^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 15≠0)).mp
  rw [←Nat.pow_mul,Nat.mul_pow,←Nat.pow_mul,show 2*(2*15)=3*20 by decide,Nat.pow_mul y,
    Nat.mul_pow (b^47),←Nat.pow_mul b,←Nat.pow_mul t]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he 20))
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_assoc,←Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.pow_le_pow_right ha (by decide : 2*20+2*15≤8*9))
    (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hf 9 : z^(8*9)≤(b^31*t^5)^9)))
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))

theorem range_seal (hp : 0<b) (he : y^2≤b^47*t^3) (hf : t^5≤b^26*u^2) :
    y*t≤b^40*u := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [Nat.mul_pow,Nat.mul_pow (b^40),←Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_right _ he)
  rw [Nat.mul_assoc,←Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hf)
  rw [←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))

theorem range_seal_one (hp : 0<b) (ha : 0<z)
    (he : y^3≤b^19*z^2) (hf : z^5≤b^26*t^2) :
    y^2*z≤b^40*t := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [Nat.mul_pow (b^40),←Nat.pow_mul]
  apply Nat.le_trans (range_intermediate hp ha he)
  apply Nat.le_trans (Nat.mul_le_mul_left _ hf)
  rw [←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))

theorem range_seal_two (hp : 0<b) (ha : 0<z)
    (he : y^3≤b^19*z^2) (hf : z^8≤b^31*t^5) (hg : t^5≤b^26*u^2) :
    y^2*z*t≤b^40*u :=
  range_seal hp (range_intermediate_two hp ha he hf) hg


theorem RangeTrial.chain (f : RangeTrial n b p x w) (g : RangePlan p)
    {d y : Nat} {l : List Nat} (hd : FixedEntry p x w d) (hdy : d<y)
    (ho : (y::l).Pairwise (· < ·)) (hl : ∀ j∈y::l, FixedEntry p x w j) :
    Q p y*fee p (y::l)≤(b^40)^(l.length+1)*Q p x := by
  obtain ⟨hy,hl'⟩ := List.forall_mem_cons.mp hl
  have hv : 0<b^40 := Nat.pow_pos f.posb
  have hp : 0<p := Nat.lt_trans Nat.zero_lt_one f.prime.large
  have hq := q_pos hp (Nat.pos_of_dvd_of_pos hy.1.dvd f.pos)
  rw [fee_cons,←Nat.mul_assoc,←Nat.pow_two]
  match l with
  | [] =>
    rw [fee_nil,Nat.mul_one,List.length_nil,Nat.pow_one]
    exact range_square f.posb hq (f.wide g hy (.inr rfl) (f.top hy))
  | z::l =>
    obtain ⟨hi,hj⟩ := List.pairwise_cons.mp ho
    obtain ⟨hz,hl''⟩ := List.forall_mem_cons.mp hl'
    have hq' := q_pos hp (Nat.pos_of_dvd_of_pos hz.1.dvd f.pos)
    have hyz := hi _ (.head _)
    obtain ⟨_,hw|hf⟩ := f.class_two hy hz hyz
    · have hs := range_square f.posb hq (f.wide g hy (.inl hz) hw)
      have ht := f.chain g hy hyz hj hl'
      rw [List.length_cons,Nat.pow_succ' (m:=b^40),Nat.mul_assoc (b^40)]
      apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ht
    have hs := f.short g hy hz hyz hf
    rw [fee_cons,←Nat.mul_assoc]
    match l with
    | [] =>
      rw [fee_nil,Nat.mul_one]
      exact Nat.le_trans (range_seal_one f.posb hq' hs (f.wide g hz (.inr rfl) (f.top hz)))
        (Nat.mul_le_mul_right _ (Nat.le_self_pow (by simp) _))
    | t::l =>
      obtain ⟨hi',hj'⟩ := List.pairwise_cons.mp hj
      obtain ⟨ht,hl'''⟩ := List.forall_mem_cons.mp hl''
      have hzt := hi' _ (.head _)
      obtain ⟨_,hw|hf'⟩ := f.class_two hz ht hzt
      · have ht' := f.chain g hz hzt hj' hl''
        apply Nat.le_trans (Nat.mul_le_mul_right _
          (range_seal_one f.posb hq' hs (f.wide g hz (.inl ht) hw)))
        rw [Nat.mul_assoc]
        apply Nat.le_trans (Nat.mul_le_mul_left _ ht')
        rw [←Nat.mul_assoc,←Nat.pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hv (by simp))
      have hs' := f.double g hd hy hz ht hdy hyz hzt hf hf'
      rw [fee_cons,←Nat.mul_assoc]
      match l with
      | [] =>
        rw [fee_nil,Nat.mul_one]
        exact Nat.le_trans (range_seal_two f.posb hq' hs hs' (f.wide g ht (.inr rfl) (f.top ht)))
          (Nat.mul_le_mul_right _ (Nat.le_self_pow (by simp) _))
      | u::l =>
        obtain ⟨hi'',hj''⟩ := List.pairwise_cons.mp hj'
        have hu := hl''' _ (.head _)
        have htu := hi'' _ (.head _)
        have hw := f.outer hd hy hz ht hu hdy hyz hzt htu hf hf'
        have ht' := f.chain g ht htu hj'' hl'''
        apply Nat.le_trans (Nat.mul_le_mul_right _
          (range_seal_two f.posb hq' hs hs' (f.wide g ht (.inl hu) hw)))
        rw [Nat.mul_assoc]
        apply Nat.le_trans (Nat.mul_le_mul_left _ ht')
        rw [←Nat.mul_assoc,←Nat.pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hv (by simp))
termination_by l.length

end A211384Rounding
#print axioms A211384Rounding.range_square
#print axioms A211384Rounding.range_seal_two
#print axioms A211384Rounding.RangeTrial.chain
