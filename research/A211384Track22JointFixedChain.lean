import A211384Track22JointFixedFollow

/-!
# Charging the deletion list from its second member onward
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat}

theorem FixedTrial.posb (f : FixedTrial n b p x w) : 0<b :=
  Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1)) f.low.2.2

theorem FixedTrial.pair (f : FixedTrial n b p x w) (hd : FixedEntry p x w d) :
    Q 2 d≤b ∧ Q 2 (p*d)≤b ∧ 2*(p*d)<n :=
  f.band_pair hd.1.dvd (by have := (hd.room f.large).1;omega)

theorem FixedTrial.endpoint (f : FixedTrial n b p x w) (hd : FixedEntry p x w d) :
    Q 2 x≤b ∧ Q 2 (p*x)≤b ∧ 2*(p*x)<n :=
  f.band_pair (Nat.dvd_refl _) (by have := (hd.room f.large).1;have := hd.1.lt f.pos;omega)

theorem FixedTrial.chain (f : FixedTrial n b p x w) (g : FixedPlan p k)
    {d y : Nat} {l : List Nat} (hd : FixedEntry p x w d) (hdy : d<y)
    (ho : (y::l).Pairwise (· < ·)) (hl : ∀ j∈y::l, FixedEntry p x w j) :
    Q p y*fee p (y::l)≤(b^k)^(l.length+1)*Q p x := by
  obtain ⟨hy,hl'⟩ := List.forall_mem_cons.mp hl
  obtain ⟨h₁,h₂,_⟩ := f.pair hy
  obtain ⟨h₃,h₄,h₅⟩ := f.endpoint hy
  have hh := (hy.room f.large).1
  have hv : 0<b^k := Nat.pow_pos f.posb
  rw [fee_cons,←Nat.mul_assoc,←Nat.pow_two]
  match l with
  | [] =>
    rw [fee_nil,Nat.mul_one,List.length_nil,Nat.pow_one]
    exact g.square f.before hh (f.top hy) h₅ h₁ h₂ h₃ h₄
  | z::l =>
    obtain ⟨hi,hj⟩ := List.pairwise_cons.mp ho
    have hz := hl' z (.head _)
    obtain ⟨h₆,h₇,h₈⟩ := f.pair hz
    have hyz := hi _ (.head _)
    obtain ⟨he,hw|⟨hf,_⟩⟩ := f.class_two hy hz hyz
    · have hs := g.square f.before hh hw h₈ h₁ h₂ h₆ h₇
      have ht := f.chain g hy hyz hj hl'
      rw [List.length_cons,Nat.pow_succ' (m:=b^k),Nat.mul_assoc (b^k)]
      apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ht
    rw [fee_cons,←Nat.mul_assoc]
    match l with
    | [] =>
      rw [fee_nil,Nat.mul_one]
      exact Nat.le_trans (g.short f.before hh (Nat.le_of_lt he) hf ((f.follow hd hy hz (.inr rfl) hdy hyz
        (hz.1.lt f.pos)).resolve_left (by omega)) h₅
        h₁ h₂ h₆ h₇ h₃ h₄) (Nat.mul_le_mul_right _ (Nat.le_self_pow (by simp) _))
    | t::l =>
      obtain ⟨hi',hj'⟩ := List.pairwise_cons.mp hj
      have ht := hl' t (.tail _ (.head _))
      have hzt := hi' _ (.head _)
      obtain ⟨h₉,h₁₀,h₁₁⟩ := f.pair ht
      have h₁₂ := (f.follow hd hy hz (.inl ht) hdy hyz hzt).resolve_left (by omega)
      have hs := g.short f.before hh (Nat.le_of_lt he) hf h₁₂ h₁₁ h₁ h₂ h₆ h₇ h₉ h₁₀
      have ht' := f.chain g hz hzt hj' (List.forall_mem_cons.mp hl').2
      apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
      rw [Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ ht')
      rw [←Nat.mul_assoc,←Nat.pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hv (by simp))
termination_by l.length

end A211384Rounding
#print axioms A211384Rounding.FixedTrial.posb
#print axioms A211384Rounding.FixedTrial.pair
#print axioms A211384Rounding.FixedTrial.endpoint
#print axioms A211384Rounding.FixedTrial.chain
