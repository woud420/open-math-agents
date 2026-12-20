import A211384Track22FiniteGreedyOriginDouble

/-!
# Recover a large common prime power at earlier terms or descend
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_power (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p) (hq : 3≤q)
    (hm : 0<m) (hk : 4*m≤k) (ht : z<(p^k+1)^(m+1)) (hu : z<(q^k+1)^(m+1))
    (hd : 0<d) (hb : 0<b)
    (hr : (2*((Nat.lcmUpto b)^(2*z.log2-1)*d))^2≤a (z-1)) :
    ∃ i j t n, IsPrime t ∧ 0<n ∧ b<t^n ∧ t^n∣residual (requirement p q z) d ∧
      OriginPair p q z k b (t^n) i j := by
  obtain ⟨i,j,hi,hj,he⟩ := h.origin_grant hz hs hf hh hp hq hm hk ht hu hd
    (Nat.lcmUpto_pos _) hr
  obtain ⟨t,n,ht',hn,hg,hv⟩ := origin_prime
    (origin_joint_pos (by omega) (by omega) hi.1 hj.1) he
  exact ⟨i,j,t,n,ht',hn,hg,origin_double hp hq hi hj hb hg hv⟩

theorem Peak.origin_loss (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p) (hq : 3≤q)
    (hm : 0<m) (hk : 4*m≤k) (ht : z<(p^k+1)^(m+1)) (hu : z<(q^k+1)^(m+1))
    (hb : 0<b)
    (hr : (2*((Nat.lcmUpto b)^(2*z.log2-1)*multiplier (p*q*z)))^2≤a (z-1)) :
    ∃ i j t n, IsPrime t ∧ 0<n ∧ b<t^n ∧ t^n∣lossDiv p q z ∧
      OriginPair p q z k b (t^n) i j := by
  simp only [need_greedy (by omega : 0<p) (by omega : 0<q) (by omega : 0<z)]
  exact h.origin_power hz hs hf hh hp hq hm hk ht hu
    (mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))) hb hr

theorem Peak.origin_or_earlier (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p) (hq : 3≤q)
    (hm : 0<m) (hk : 4*m≤k) (ht : z<(p^k+1)^(m+1)) (hu : z<(q^k+1)^(m+1))
    (hc : ¬Nat.Prime z) (hb : 0<b)
    (hr : (2*(Nat.lcmUpto b)^(2*z.log2-1))^2≤a (z-1)) :
    (FailedComposite p q z ∧ Earlier (p*q*z)) ∨
    ∃ i j t n, IsPrime t ∧ 0<n ∧ b<t^n ∧ t^n∣requirement p q z ∧
      OriginPair p q z k b (t^n) i j := by
  by_cases hf : (test p q z).fits (a (z-1)+2)
  · obtain ⟨i,j,t,n,ht',hn,hg,hv,he⟩ := h.origin_power hz hs hf hh hp hq hm hk ht hu
      (by decide : 0<1) hb (by rwa [Nat.mul_one])
    exact Or.inr ⟨i,j,t,n,ht',hn,hg,Nat.dvd_trans hv (residual_dvd ..),he⟩
  exact Or.inl (h.test_descent (by omega) hc hf)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_power
#print axioms A211384Rounding.Peak.origin_loss
#print axioms A211384Rounding.Peak.origin_or_earlier
