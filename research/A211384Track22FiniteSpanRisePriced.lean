import A211384Track22FiniteSpanRiseCut

/-!
# Small prime factors must either pay for a large jump or coexist with a dense group of larger primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem span_rise_cost (hz : 27≤z) (hu : 0<u) (hb : 14*12^k*b≤a (Nat.sqrt z)^(2*k))
    (hv : v+w=2*k) (hp : 1<q)
    (hl : ∀ r∈spanAboveCut q z u,q<r) (hw : ScaleWidth q (spanAboveCut q z u) (v+1)) :
    (14*12^k*(b*spanAbovePay q z u))^u*a (z-1)^((w+1)*u) ≤
      a (z-1)^(2*(k+1)*u)*a (Nat.sqrt z)^((w+1)*u-1) := by
  have ha := Nat.pow_le_pow_left (span_rise_above_cost hp (by omega) hl hw) u
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at ha
  have hb := Nat.pow_le_pow_left hb u
  rw [←Nat.pow_mul,←hv,Nat.add_mul,Nat.pow_add] at hb
  have hc : w*u≤(w+1)*u-1 := by rw [Nat.succ_mul];omega
  have hd := Nat.le_trans hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (positive (Nat.sqrt_pos.mpr (by omega))) hc))
  rw [←Nat.mul_assoc (14*12^k),Nat.mul_pow (14*12^k*b)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd))
  rw [show 2*(k+1)=v+1+(w+1) by omega,Nat.add_mul (v+1),Nat.pow_add _ ((v+1)*u)]
  exact Nat.le_trans (Nat.le_of_eq (by ring))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha))

theorem Peak.span_rise_priced (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q+1)
    (hb : RungEarly q z 1 b) (hb' : 0<b) (hu : 0<u) (hv : v+w=2*k)
    (hc : 14*12^k*b≤a (Nat.sqrt z)^(2*k)) (ht : z<q^(u*((w+1)*u+1))) :
    ∃ e, ScalePacket z q q e ∧ v+1<e.card ∧ ∀ r∈e,r≤q^u := by
  have hp := h.pair.right.large
  have hr : ∀ r∈spanAboveCut q z u,q<r := fun r hr=>(Finset.mem_filter.mp hr).2.2
  have hw : ¬ScaleWidth q (spanAboveCut q z u) (v+1) := by
    intro hw
    have hm := span_rise_cost hz hu hc hv hp hr hw
    have h₁ : 1≤(w+1)*u := Nat.mul_pos (by omega) hu
    have h₂ := h.span_rise_strong (m:=(w+1)*u-1) hz hs hf hh hd hq hu
      (span_above_early u hb) (Nat.mul_pos hb' (span_above_pay_pos (by omega)))
      (by rw [Nat.sub_add_cancel h₁];exact hm)
    rw [Nat.sub_add_cancel h₁] at h₂
    exact Nat.not_le_of_gt ht (A211384Rounding.span_grid_density (by omega) hp h₂).1
  unfold ScaleWidth at hw
  push Not at hw
  obtain ⟨i,hi,hw⟩ := hw
  refine ⟨_,⟨?_,?_⟩,hw,?_⟩
  · intro r hh'
    have hm := (Finset.mem_filter.mp hh').1
    obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hm).1
    exact ⟨⟨prime_iff.mpr ha,hb⟩,hr r hm⟩
  · intro r hh' s hs'
    exact Nat.lt_of_lt_of_le (Finset.mem_filter.mp hh').2.2
      (Nat.mul_le_mul_left _ (Finset.mem_filter.mp hs').2.1)
  intro r hh'
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hh').1).2.1

end A211384Rounding
#print axioms A211384Rounding.span_rise_cost
#print axioms A211384Rounding.Peak.span_rise_priced
