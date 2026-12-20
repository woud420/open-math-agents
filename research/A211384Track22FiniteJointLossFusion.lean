import A211384Track22FiniteJointLossSilence

/-!
# Composite multipliers sharing a prime are closed under earlier least common multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_lcm_supplies (hu : 0<u) (hv : 0<v) (hr : IsPrime r)
    (hd : r∣Nat.lcm u v) :
    (r∣u ∧ ¬r∣Nat.lcm u v/u) ∨ (r∣v ∧ ¬r∣Nat.lcm u v/v) := by
  have hl := Nat.lcm_pos hu hv
  have hx := Nat.dvd_lcm_left u v
  have hy := Nat.dvd_lcm_right u v
  have ha := Nat.div_pos (Nat.le_of_dvd hl hx) hu
  have hb := Nat.div_pos (Nat.le_of_dvd hl hy) hv
  have ht {i : Nat} (h : i≠0) := (prime_iff.mp hr).dvd_iff_one_le_factorization h
  rw [ht hu.ne',ht hv.ne',ht ha.ne',ht hb.ne',Nat.factorization_div hx,
    Nat.factorization_div hy,Finsupp.tsub_apply,Finsupp.tsub_apply,
    Nat.factorization_lcm hu.ne' hv.ne',Finsupp.sup_apply]
  rw [ht hl.ne',Nat.factorization_lcm hu.ne' hv.ne',Finsupp.sup_apply] at hd
  change 1≤max _ _ at hd
  rw [show u.factorization r ⊔ v.factorization r = max (u.factorization r) (v.factorization r) from rfl]
  omega

theorem Peak.joint_lcm_step (h : Peak p q z) (ht : IsPrime t)
    (he : ¬OriginRise p q z t) (hu : 1<u) (hc : ¬IsPrime u)
    (h₁ : t∣multiplier u) (hr : IsPrime r)
    (hd : r∣u) (ha : u∣i) (hb : ¬r∣i/u) (hn : i<p*q*z) (hv : i∣p*q*z)
    (hi : i=r*x) : t∣Q r x := by
  obtain ⟨y,hy⟩ := hd
  have hx : 1<y := prime_complement hr (hy ▸ hc) (hy ▸ hu)
  have ha' : y∣x := Nat.dvd_of_mul_dvd_mul_left (Nat.zero_lt_of_lt hr.large)
    (by rwa [←hy,←hi])
  rw [hi,hy,Nat.mul_div_mul_left _ _ (Nat.zero_lt_of_lt hr.large)] at hb
  refine h.joint_sparse ht he hr hx ha' ?_ (by rwa [←hi]) (by rwa [←hi])
    ((multiplier_deletions hu).mp h₁ r y hr hy)
  by_cases h : r=2
  · exact .inr (h ▸ hb)
  · exact .inl h

theorem Peak.joint_lcm_mult (h : Peak p q z) (ht : IsPrime t)
    (he : ¬OriginRise p q z t) (hu : 1<u) (hv : 1<v)
    (hc : ¬IsPrime u) (hd : ¬IsPrime v) (h₁ : t∣multiplier u) (h₂ : t∣multiplier v)
    (hn : Nat.lcm u v<p*q*z) (ha : Nat.lcm u v∣p*q*z) :
    t∣multiplier (Nat.lcm u v) := by
  have hu' := Nat.zero_lt_of_lt hu
  have hv' := Nat.zero_lt_of_lt hv
  have hl := Nat.le_of_dvd (Nat.lcm_pos hu' hv') (Nat.dvd_lcm_left u v)
  apply (multiplier_deletions (lt_of_lt_of_le hu hl)).mpr
  intro r x hr hx
  rcases joint_lcm_supplies hu' hv' hr ⟨x,hx⟩ with h₃|h₃
  · exact h.joint_lcm_step ht he hu hc h₁ hr h₃.1 (Nat.dvd_lcm_left ..) h₃.2 hn ha hx
  · exact h.joint_lcm_step ht he hv hd h₂ hr h₃.1 (Nat.dvd_lcm_right ..) h₃.2 hn ha hx

end A211384Rounding
#print axioms A211384Rounding.joint_lcm_supplies
#print axioms A211384Rounding.Peak.joint_lcm_step
#print axioms A211384Rounding.Peak.joint_lcm_mult
