import A211384Track22FiniteJointLossMild11Cost

/-!
# Only the second prime can cross the old index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointOrbit.mild11_upper (o : JointOrbit (p*x) p r s t u v)
    (h : Prior n) (hx : 0<x) (hn : p*x≤n) (hp : IsPrime p) (hq : IsPrime q)
    (hm : a (p*x)=modulus (p*x)) (ha : a (2*(p*x))=modulus (2*(p*x)))
    (hb : a (q*(p*x))=modulus (q*(p*x)))
    (he : b=1 ∨ b=2) (hj : p*b<q) (hl : q≤s)
    (hi : (q≤r ∧ i=p*x-1) ∨ (r<q ∧ i=q*(p*(x/r)))) :
    17^5*(a (b*(p*x))*a (q*(p*x)))≤a i*a (p*x-1)^5*a (q*x) := by
  have h₀ := o.hl
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have hc : a (b*(p*x))≤(∏ r∈(p*x).primeFactors.erase p,jointMildQ p b x r)*a (b*x) := by
    rcases he with rfl|rfl
    · rw [Nat.one_mul,Nat.one_mul]
      exact joint_mild_axis hp hx hm
    exact joint_mild_cover hp twoPrime hx hm ha
  have h₆ := Nat.mul_le_mul hc (joint_mild7_cover hp hq hx hm hb)
  rw [Nat.mul_mul_mul_comm,←Finset.prod_mul_distrib,o.hset,
    Finset.erase_insert (by simp;omega)] at h₆
  repeat rw [Finset.prod_insert (by simp;omega)] at h₆
  rw [Finset.prod_singleton] at h₆
  obtain ⟨hr,hs,ht,hu,hv⟩ := o.mild11_rungs hx
  have hh {k : Nat} (hk : JointMild7Index x k) (hk' : q≤k) :=
    h.joint_mild11_row h₀ (odd_prime_not_even hp (by omega)) hn hk (by omega : 0<b) hj hk'
  have h₇ : 17*jointMild11Pair p q x b r≤a i := by
    rcases hi with ⟨hf,rfl⟩|⟨hf,rfl⟩
    · exact hh hr hf
    exact joint_mild11_short hr (by omega) hj hf
  have h₈ := Nat.mul_le_mul (Nat.mul_le_mul (hh hs hl) (hh ht (by omega)))
    (Nat.mul_le_mul (hh hu (by omega)) (hh hv (by omega)))
  have hf := Nat.mul_lt_mul_of_pos_right (by omega : b<p) hx
  have hg := Nat.mul_le_mul (Nat.mul_le_mul h₇ h₈)
    (Nat.mul_le_mul_right (a (q*x)) (term_mono (by omega : b*x≤p*x-1)))
  unfold jointMild11Pair at hg
  exact le_trans (Nat.mul_le_mul_left _ h₆) (le_trans (le_of_eq (by ring))
    (le_trans hg (le_of_eq (by ring))))

end A211384Rounding
#print axioms A211384Rounding.JointOrbit.mild11_upper
