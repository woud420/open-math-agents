import A211384Track22FiniteTieForceCap

/-!
# A large greedy obstruction requires a multiplier at a polynomially large index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_active_power (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 1<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hv : 5*(p*x)≤6*v)
    (hn : v<n) (hb : 0<b) (hg : (c*b^(x.log2+1))^4≤a v)
    (hc : a u*a v<c*modulus (p*x)) :
    ∃ i, TieModActive p x b i ∧ x≤(3*i)^12 ∧ ¬a (p*i)∣tieCommon p x*a x := by
  have hp' := hp.1.large
  have hx' : 0<x := by omega
  have hv' := h.tie_common_cap hp hx hs hu hv hn hg
  have hh : ¬modulus (p*x)∣b^(x.log2+1)*(tieCommon p x*a x) := by
    intro he
    have ht := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hb)
      (Nat.mul_pos (tie_common_positive hp' x) (positive hx'))) he
    rw [Nat.mul_assoc c] at hv'
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ ht) hv') hc
  by_contra! he
  apply hh
  apply tie_chain_top hp.1 hx' Nat.lt_log2_self (Nat.dvd_mul_left ..)
  intro i hi hl hi' ht
  by_contra! hh'
  exact ht (he i ⟨hi,hl,hi',fun hf=>ht (Nat.dvd_trans hf (Nat.dvd_mul_left ..)),hh'⟩
    (Nat.le_of_not_lt (fun ht'=>ht (tie_common_all hp' hx hi' ht'))))

theorem tie_force_uniform (b c k : Nat) (hb : 0<b) :
    ∃ w, ∀ n p x u v, Prior n → TieLeast p (p*x) → w≤p*x → p*x≤2*u →
      5*(p*x)≤6*v → v<n → a u*a v<c*(p*x)^k*modulus (p*x) →
      ∃ i, TieModActive p x b i ∧ x≤(3*i)^12 ∧ ¬a (p*i)∣tieCommon p x*a x := by
  let j := b.log2+1
  obtain ⟨w,hw⟩ := ratio_four_uniform c k
  obtain ⟨t,ht⟩ := prior_power_uniform ((c*b)^4) ((k+j)*4)
  refine ⟨w+t+2,?_⟩
  intro n p x u v h hp hd hu hv hn hc
  have hs := hw n _ u v h (by omega) hu hv hn hc
  have hr := ht n (p*x) v h (by omega) (Nat.le_trans (by omega : p*x≤2*v)
    (Nat.le_self_pow (by decide) _)) hn
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
  have hp' := hp.1.large
  have hx' : 1<x := by
    by_contra! hh
    obtain ⟨r,s,t,_,hr,hs,ht,_,hl,hm,_⟩ := hs
    rw [show x=1 by omega,Nat.mul_one] at hr hs ht
    have := hp.1.factors s hs.dvd
    have := hp.1.factors t ht.dvd
    have := hs.prime.large
    omega
  have h₁ := tie_chain_power hx (Nat.le_of_lt (Nat.lt_log2_self (n:=b)))
  have h₂ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left x (by omega : 0<p)) j
  have h₃ := Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₂)
  have h₄ := Nat.pow_le_pow_left (Nat.mul_le_mul_left (c*(p*x)^k) h₃) 4
  rw [show c*(p*x)^k*(b*(p*x)^j)=c*b*(p*x)^(k+j) by rw [Nat.pow_add (p*x) k j];ac_rfl,
    Nat.mul_pow (c*b),←Nat.pow_mul] at h₄
  exact h.tie_active_power hp hx' hs hu hv hn hb (Nat.le_trans h₄ hr) hc

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_active_power
#print axioms A211384Rounding.tie_force_uniform
