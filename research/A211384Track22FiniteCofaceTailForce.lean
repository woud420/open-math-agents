import A211384Track22FiniteCofaceTailShort

/-!
# Nonempty supports in a uniform subpolynomial range
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tail_bound_bits (hz : 27≤z) :
    slowBound z≤2^(2*z.log2.log2+12) := by
  have hx := five_log_mono (by omega : 0<z-1) (Nat.sub_le (m:=1) z)
  have hy : 4≤z.log2 := (Nat.le_log2 (by omega : z≠0)).mpr (by omega)
  have hw : 4*(z-1).log2+16≤2^(z.log2.log2+4) := by
    rw [show z.log2.log2+4=z.log2.log2+1+3 by omega,Nat.pow_add]
    have := Nat.lt_log2_self (n:=z.log2)
    omega
  apply le_trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hw 2))
  rw [←Nat.pow_mul,show (16:Nat)=2^4 by decide,←Nat.pow_add,
    show 4+(z.log2.log2+4)*2=2*z.log2.log2+12 by omega]

theorem Peak.tail_short (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hl : p≤q)
    (hk : 0<k) (hu : (2*z.log2.log2+12)*(16*k^2)≤z.log2)
    (hr : r∈tailFront p z) : r^k<z := by
  have hp := h.pair.left.large
  have hv := le_trans (h.slow_bound hz hs hf hh hl).le (tail_bound_bits hz)
  exact tail_cut_power hp hk (tail_cut_length hp hv hu (by omega)) hr

theorem cut_positive {l e : Finset Nat} {D C W V : Nat → Nat}
    (h : CutMin x b D C W V l e) (hb : 0<b)
    (hw : ∀ i∈l,0<W i) (hv : ∀ i∈e,0<V i) : l.Nonempty := by
  by_contra! hn
  have hh : cutSet x D C l e=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨ht,hd,_⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht',ht'',hx⟩ := Nat.mem_primeFactors.mp ht
    have hk : 0<x.factorization t := (ht'.dvd_iff_one_le_factorization hx).mp ht''
    rw [hn,Finset.lcm_empty] at hd
    exact ht'.ne_one (Nat.eq_one_of_dvd_one (Nat.dvd_trans (dvd_pow_self _ hk.ne') hd))
  have hu := h.1
  rw [cutValue,hh,Finset.prod_empty] at hu
  exact Nat.not_lt_of_ge (Nat.mul_pos hb (Nat.mul_pos (Finset.prod_pos hw) (Finset.prod_pos hv))) hu

end A211384Rounding
#print axioms A211384Rounding.tail_bound_bits
#print axioms A211384Rounding.Peak.tail_short
#print axioms A211384Rounding.cut_positive
