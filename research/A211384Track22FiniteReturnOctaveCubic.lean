import A211384Track22FiniteReturnOctaveThreshold
import A211384Track22FiniteReturnOctaveGradient
import A211384Track22FiniteReturnLogCost

/-!
# A cubic cutoff with twenty-two distinct primes and least prime at most three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_octave_cubic (hz : z≠0) (hq : z^3≤q)
    (hi : 10+5*k+8*t≤10*Nat.log 2 z) :
    4*2^k*3^t*z≤q := by
  have hp := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hz) 10
  rw [←Nat.pow_mul,Nat.mul_comm (Nat.log 2 z)] at hp
  have hv : 4*2^k*3^t≤z^2 := by
    apply le_of_not_gt
    intro h
    have hh := Nat.pow_lt_pow_left h (by decide : 5≠0)
    apply Nat.not_le_of_lt hh
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm t,
      Nat.mul_comm k,Nat.pow_mul 3,←Nat.pow_mul z]
    apply Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide : 3^5≤2^8) t))
    apply Nat.le_trans _ (Nat.le_trans (Nat.pow_le_pow_right (by decide) hi) hp)
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul 2 8]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hv) (by rw [←Nat.pow_succ];exact hq)

theorem Peak.return_octave_large (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : z^3≤q) (hd : 1<d) (hl : d≤z) (he : s*x=z) (hr : s=z.minFac) (hu : s≤3)
    (hm : 21≤(x.primeFactors.erase s).card ∨
      8*(x.primeFactors.erase s).card+9≤Nat.log 2 z) :
    Q 2 d*Q z q≤a q := by
  let S := x.primeFactors.erase s
  let j := Nat.log 2 z
  have hq' : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<3)) hq
  have hi : 2≤s := by rw [hr];exact (Nat.minFac_prime (by omega : z≠1)).two_le
  have hi' : Nat.log 2 s=1 := by
    rcases (by omega : s=2 ∨ s=3) with rfl|rfl <;> decide
  have ht : z≤2^(j+1)*(s-1) := Nat.le_trans (Nat.le_of_lt
    (Nat.lt_pow_succ_log_self (by decide) _)) (Nat.le_mul_of_pos_right _ (by omega))
  by_cases hj : 8*S.card+9≤j
  · have hv := h.return_log_cost hz hc hs hf hq' he hr
      (Nat.le_trans (Nat.sub_le z 1) ht)
    rw [hi'] at hv
    have hh := h.return_log_gradient hz hd hl (m:=0) (t:=2*S.card+(j+1))
      (return_octave_cubic (by omega) hq (by unfold j at *;omega))
    rw [Nat.pow_one] at hh
    exact Nat.le_trans (Nat.mul_le_mul_left _ hv) hh
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<s*x)
  have hv : (∏ r∈S, r)∣x := Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.erase_subset s x.primeFactors)) (Nat.prod_primeFactors_dvd _)
  have ha := Nat.mul_le_mul hi (Nat.le_of_dvd hx hv)
  rw [he] at ha
  have hp (r : Nat) (hr' : r∈S) : Nat.Prime r ∧ 2<r ∧ r∣z := by
    obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hr'
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hw
    have hd' := Nat.dvd_trans hd (by rw [←he];exact Nat.dvd_mul_left .. : x∣z)
    have := Nat.minFac_le_of_dvd hp.two_le hd'
    exact ⟨hp,by omega,hd'⟩
  obtain ⟨b,u,k,w,hb,hu',hk,ho,hw,h₁⟩ := return_octave_threshold hp ha
    (hm.resolve_right hj) (by omega) (by unfold j at hj;omega)
  have h₂ : 2^(j-2*u)*w^2≤z := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)) ?_
    rw [←Nat.pow_mul,Nat.mul_comm u,←Nat.pow_add,Nat.sub_add_cancel hu']
    exact Nat.pow_log_le_self _ (by omega)
  have h₃ : z≤2^((1+2*u)+(j-2*u))*(s-1) := by
    rw [show 1+2*u+(j-2*u)=j+1 by unfold j;omega]
    exact ht
  have hh := h.return_octave_cost hz hc hs hf hq' he hr ho h₃ h₂
    (Nat.zero_le _) (.inl rfl)
  rw [Nat.zero_mul,Nat.zero_add,Nat.sub_zero,hi'] at hh
  exact h.return_octave_gradient hz hd hl hb hh hk
    (return_octave_cubic (by omega) hq (by unfold S at h₁;omega))

end A211384Rounding
#print axioms A211384Rounding.return_octave_cubic
#print axioms A211384Rounding.Peak.return_octave_large
