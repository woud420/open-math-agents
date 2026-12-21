import A211384Track22FiniteGreedyOriginWidePayProduct

/-!
# A binomial lower bound for every repeated-prime peak with sparse quotient support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem Peak.origin_pay_count (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hz' : p<z) (ha : 24*(i*i)≤p) (hi : 0< i)
    (hr : ∀ r∈K,1<r ∧ 3*d≤p*r ∧ r<d)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hd : (∏ r∈K,r)∣d) (hl : p≤d) (hv : d∣z)
    (hj : j<K.card) (hb : 0<b) (hw : 0<w)
    (hc : (a (z-1)*w^((p*p).log2+1))^(residual (Q d (p*p*(z/d))) b).primeFactors.card*b≤
      a (z-1)^i)
    (hm : m*(residual (Q d (p*p*(z/d))) b).primeFactors.card<j) :
    K.card.choose j≤(K.card-(m+1)).choose (j-(m+1))*
      (originPaySet (p*p*z) z w (p*p*(z/d))).card := by
  have hp := h.pair.left.large
  have o := h.origin_pay_face hz hs hf hh hz' ha hi hr he hd hl hv
  have h₁ : p*p*z/(p*p*(z/d))=d := by
    have hx : 0<p*p*(z/d) := Nat.zero_lt_of_lt o.large
    have h₂ : p*p*z=d*(p*p*(z/d)) := by rw [Nat.mul_left_comm,Nat.mul_div_cancel' hv]
    rw [h₂,Nat.mul_div_cancel _ hx]
  apply o.count h.before (by positivity) h.base (origin_tall_depth (by omega) (by omega)) hj hb hw
  · rw [h₁];exact hc
  rw [h₁];exact hm

theorem Peak.origin_pay_single (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hz' : p<z) (ha : 24*(i*i)≤p) (hi : 0< i)
    (hr : ∀ r∈K,1<r ∧ 3*d≤p*r ∧ r<d)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hd : (∏ r∈K,r)∣d) (hl : p≤d) (hv : d∣z)
    (hj : j<K.card) (hj' : 0<j) (hb : 0<b) (hw : 0<w)
    (hc : a (z-1)*w^((p*p).log2+1)*b≤a (z-1)^i)
    (hm : (residual (Q d (p*p*(z/d))) b).primeFactors.card≤1) :
    K.card.choose j≤(originPaySet (p*p*z) z w (p*p*(z/d))).card := by
  have hy := positive (by omega : 0<z-1)
  have h₁ := Nat.pow_le_pow_right (Nat.mul_pos hy (Nat.pow_pos (n:=(p*p).log2+1) hw)) hm
  rw [Nat.pow_one] at h₁
  have h₂ := le_trans (Nat.mul_le_mul_right _ h₁) hc
  have h₃ := Nat.mul_le_mul_left (j-1) hm
  rw [Nat.mul_one] at h₃
  have hv' := h.origin_pay_count hz hs hf hh hz' ha hi hr he hd hl hv hj hb hw h₂
    (by omega : (j-1)*(residual (Q d (p*p*(z/d))) b).primeFactors.card<j)
  rwa [Nat.sub_add_cancel hj',Nat.sub_self,Nat.choose_zero_right,Nat.one_mul] at hv'

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_pay_count
#print axioms A211384Rounding.Peak.origin_pay_single
