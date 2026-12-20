import A211384Track22FiniteGreedyOriginRoute

/-!
# Either an actual denominator or the same prime power at three greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginThree (p q z k b : Nat) :=
  ∃ i j t n, IsPrime t ∧ 0<n ∧ b<t^n ∧ OriginPair p q z k b (t^n) i j ∧
    OriginEither p q z b (t^n)

theorem Peak.origin_three (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p) (hq : 3≤q)
    (hm : 0<m) (hk : 4*m≤k) (ht : z<(p^k+1)^(m+1)) (hu : z<(q^k+1)^(m+1))
    (hb : 0<b)
    (hr : (2*(Nat.lcmUpto b*Nat.lcmUpto b)^(2*z.log2-1))^2≤a (z-1)) :
    OriginThree p q z k b := by
  have hl := Nat.lcmUpto_pos b
  obtain ⟨i,j,hi,hj,he⟩ := h.origin_grant hz hs hf hh hp hq hm hk ht hu
    (by decide : 0<1) (Nat.mul_pos hl hl) (by rwa [Nat.mul_one])
  have hv := corner_raw_need (by omega : 0<p) (by omega : 0<q) (by omega : 0<z) hi hj
  obtain ⟨t,n,ht',hn,hg,hd,hw⟩ := origin_route_power hp hq (by omega : 0<z)
    (Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.dvd_trans (residual_dvd ..) hv)) he
  exact ⟨i,j,t,n,ht',hn,hg,(origin_double hp hq hi hj hb hg hd).2,hw⟩

theorem Peak.origin_three_descent (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p) (hq : 3≤q)
    (hm : 0<m) (hk : 4*m≤k) (ht : z<(p^k+1)^(m+1)) (hu : z<(q^k+1)^(m+1))
    (hc : ¬Nat.Prime z) (hb : 0<b)
    (hr : (2*(Nat.lcmUpto b*Nat.lcmUpto b)^(2*z.log2-1))^2≤a (z-1))
    (he : ¬OriginThree p q z k b) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>he (h.origin_three hz hs hf hh hp hq hm hk ht hu hb hr)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_three
#print axioms A211384Rounding.Peak.origin_three_descent
