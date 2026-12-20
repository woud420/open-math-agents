import A211384Track22FiniteGreedyOriginSplit

/-!
# A single earlier greedy step charges every prime deletion in its complement
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginStep (p q z k b c i : Nat) :=
  c∣originPiece p (originCover p q z k) i ∧ c∣multiplier (p*i) ∧
  b*a (p*i)≤(b+1)*a (p*i-1) ∧ ¬p∣z/i ∧
  ∀ r∈(z/i).primeFactors, r∈rungFront p z k ∧ c∣spanRisePart p z r

theorem origin_step (hp : 3≤p) (hi : CornerIndex z i) (hb : 0<b) (hc : b<c)
    (hd : c∣originPiece p (originCover p q z k) i) :
    OriginStep p q z k b c i := by
  have hz := Nat.zero_lt_of_lt hi.2.1
  have hm := Nat.le_mul_of_pos_right p hi.1
  have ht := Nat.dvd_trans hd (Nat.gcd_dvd_right ..)
  have hh := Nat.le_of_dvd (mul_pos_of_step (by omega)) ht
  have hv := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right
    (residual (a (p*i)) (originCover p q z k)) _) (mul_pos_of_step (by omega : 0<p*i))
  have hg := Nat.le_of_dvd hv hd
  obtain ⟨hs,hu⟩ := origin_block (by omega : 0<p) hz hi.1 hi.2.2
    (show 1<originPiece p (originCover p q z k) i from lt_of_le_of_lt hb (lt_of_lt_of_le hc hg))
  exact ⟨hd,ht,shift_mult_le (by omega) (by omega),hs,
    fun r hr=>⟨(hu r hr).1,Nat.dvd_trans hd (hu r hr).2⟩⟩

theorem origin_prime (hu : 0<u) (hh : ¬u∣Nat.lcmUpto b) :
    ∃ t n, IsPrime t ∧ 0<n ∧ b<t^n ∧ t^n∣u := by
  obtain ⟨t,n,ht,hn,hd,hv⟩ := corner_factor hu (Nat.lcmUpto_pos b) hh
  exact ⟨t,n,ht,hn,Nat.lt_of_not_ge
    (fun hg=>hv (tie_lcm_dvd (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) hg)),hd⟩

theorem Peak.origin_one_power (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 2≤k) (ht : z<(p^k+1)^(k+1)) (hn : z≤2^n)
    (hb : 0<b) (hr : (2*(Nat.lcmUpto b)^n)^2≤a (Nat.sqrt z)) :
    ∃ i t m, CornerIndex z i ∧ IsPrime t ∧ 0<m ∧ b<t^m ∧
      t^m∣tieShare p q z ∧ OriginStep p q z k b (t^m) i := by
  obtain ⟨i,hi,he⟩ := h.origin_escape hz hs hf hh hp hk ht hn (Nat.lcmUpto_pos b) hr
  have hc := Nat.mul_pos (by omega : 0<p) hi.1
  obtain ⟨t,m,ht,hm,hg,hd⟩ := origin_prime
    (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right ..) (mul_pos_of_step hc)) he
  exact ⟨i,t,m,hi,ht,hm,hg,Nat.dvd_trans hd
    (origin_size (by omega) h.pair.right.large (by omega) hi.2.2 hi.1),
    origin_step hp hi hb hg hd⟩

end A211384Rounding
#print axioms A211384Rounding.origin_step
#print axioms A211384Rounding.origin_prime
#print axioms A211384Rounding.Peak.origin_one_power
