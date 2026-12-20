import A211384Track22FiniteJointLossOriginForced

/-!
# An omitted prime gives a silent prime quotient at every eligible subindex
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_silent_step (ht : IsPrime t) (hr : IsPrime r) (hu : 0<u)
    (hv : v∣u) (hv' : 0<v) (ha : (a (r*u)).factorization t≤(a v).factorization t) :
    ¬t∣Q r u := by
  have hr' := Nat.zero_lt_of_lt hr.large
  have hl := joint_value_dvd (positive hv') (positive hu) (divides hv) t
  rw [←quot,joint_value_mul (q_pos hr' hu) (positive hu)] at ha
  rw [(prime_iff.mp ht).dvd_iff_one_le_factorization (q_pos hr' hu).ne']
  omega

theorem Peak.joint_omit (h : Peak p q z) (ht : IsPrime t)
    (he : ¬OriginRise p q z t) (hr : IsPrime r) (h₁ : IsPrime s) (h₂ : IsPrime u)
    (hn : s*u=p*q) (hi : CornerIndex z i) (hd : r∣z/i)
    (ha : (a (s*z)).factorization t≤(a (s*i)).factorization t) :
    JointSilent t (s*z) r := by
  have hx := Nat.zero_lt_of_lt h₁.large
  have hy := Nat.zero_lt_of_lt h.base
  have hw := Nat.div_pos (Nat.le_of_dvd hy hi.2.2) hi.1
  obtain ⟨x,hd⟩ := hd
  have hv := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hu : r*(x*(s*i))=s*z := by
    rw [←Nat.mul_assoc,←hd,Nat.mul_left_comm,Nat.div_mul_cancel hi.2.2]
  refine h.joint_silent ht he hr hu ?_ ?_ (joint_silent_step ht hr
    (Nat.mul_pos hv (Nat.mul_pos hx hi.1)) (Nat.dvd_mul_left ..)
    (Nat.mul_pos hx hi.1) (by rw [hu];exact ha))
  · rw [←hn,Nat.mul_comm s u,Nat.mul_assoc]
    exact lt_index h₂.large (Nat.mul_pos hx hy)
  rw [←hn,Nat.mul_comm s u,Nat.mul_assoc]
  exact Nat.dvd_mul_left ..

theorem JointMaximum.omit_odd (h : JointMaximum t i u) (hr : IsPrime r)
    (ho : r≠2) (hs : JointSilent t i r) : ¬r∣u := by
  rintro ⟨x,e⟩
  subst u
  exact hs.mult hr (prime_complement hr h.2.1 h.1) h.2.2.1 (.inl ho) h.2.2.2.1

theorem joint_full_odd (h : JointMaximum t (s*z) (s*i)) (hr : IsPrime r)
    (ho : r≠2) (hs : JointSilent t (s*z) r) (hi : CornerIndex z i) :
    ∀ k, r^k∣z → r^k∣z/i := by
  intro k hd
  have hu : ¬r∣i := fun hh=>h.omit_odd hr ho hs (Nat.dvd_mul_left_of_dvd hh _)
  exact ((hr.coprime_of_not_dvd hu).pow_left k).dvd_of_dvd_mul_right
    (by rw [Nat.div_mul_cancel hi.2.2];exact hd)

end A211384Rounding
#print axioms A211384Rounding.joint_silent_step
#print axioms A211384Rounding.Peak.joint_omit
#print axioms A211384Rounding.JointMaximum.omit_odd
#print axioms A211384Rounding.joint_full_odd
