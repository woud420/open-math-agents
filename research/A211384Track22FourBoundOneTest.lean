import A211384Track22FourBoundOneRows

/-!
# An exceptional bounded prime in a close pair of deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

def SingleBad (p A s r : Nat) := Factor A r ∧ r≠p ∧ r≠s ∧ r%3=2

def SingleHit (p A s i j : Nat) :=
  ((p%3=1 ∧ ∃ r q d x, SingleColumn p A s r d ∧ SingleColumn p A s q x ∧
    (i=d ∨ i=p*d) ∧ (j=x ∨ j=p*x) ∧ (r%3=2 ∨ q%3=2) ∧
    ∀ v, SingleBad p A s v → v=r ∨ v=q) ∨
  (p%3=2 ∧ ∃ r d, SingleColumn p A s r d ∧ (i=p*d ∨ j=p*d) ∧
    (∀ v, SingleBad p A s v → v≤r) ∧ ((∃ v, SingleBad p A s v) → r%3=2)))

theorem SingleHit.flip (h : SingleHit p A s i j) : SingleHit p A s j i := by
  rcases h with ⟨hp,r,q,d,x,hr,hq,hi,hj,he,hh⟩|⟨hp,r,d,hr,hi,hh⟩
  · exact .inl ⟨hp,q,r,x,d,hq,hr,hj,hi,he.symm,fun v hv=>(hh v hv).symm⟩
  exact .inr ⟨hp,r,d,hr,hi.symm,hh⟩

variable {F : Nat}

theorem SingleRow.pair_primes (f : SingleRow n b p A w s)
    (hr : SingleColumn p A s r (q*F)) (hq : SingleColumn p A s q (r*F))
    (hi : i=q*F ∨ i=p*(q*F)) (hj : j=r*F ∨ j=p*(r*F))
    (hc : RowClose (q*F) (r*F)) : SingleHit p A s i j := by
  have hf := factor_of_other (show Factor (q*F) s from ⟨f.key,hr.2.2.2⟩)
    rfl hq.1 (Ne.symm (hq.ne f))
  have hp := f.hi
  have hc' : RowClose (q*(p*F)) (r*(p*F)) := by
    rw [Nat.mul_left_comm q p,Nat.mul_left_comm r p]
    exact ⟨fun he=>hc.ne (Nat.eq_of_mul_eq_mul_left (by omega : 0<p) he),
      by rw [Nat.mul_left_comm 6];exact Nat.mul_le_mul_left p hc.left,
      by rw [Nat.mul_left_comm 6];exact Nat.mul_le_mul_left p hc.right⟩
  have he : p*A=q*(r*(p*F)) := by rw [hr.2.2.1];ac_rfl
  obtain ⟨hu,hv,_⟩ := f.shared he (Nat.dvd_mul_left_of_dvd hf p) hq.1.large hr.1.large hc'
  have hn := f.apart
  refine .inl ⟨hv p ⟨f.prime,Nat.dvd_mul_right ..⟩ hn,r,q,_,_,hr,hq,hi,hj,hu.symm,?_⟩
  intro v h
  by_cases h₁ : v=r
  · exact .inl h₁
  by_cases h₂ : v=q
  · exact .inr h₂
  have hd := factor_of_other (show Factor (q*F) v from
    ⟨h.1.prime,factor_of_other h.1 hr.2.2.1 hr.1 h₁⟩) rfl hq.1 h₂
  have := hv v ⟨h.1.prime,Nat.dvd_mul_left_of_dvd hd _⟩ h.2.2.1
  have := h.2.2.2
  omega

end A211384Rounding
#print axioms A211384Rounding.SingleHit.flip
#print axioms A211384Rounding.SingleRow.pair_primes
