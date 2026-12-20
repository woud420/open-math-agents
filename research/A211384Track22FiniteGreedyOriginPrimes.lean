import A211384Track22FiniteGreedyOriginFee

/-!
# Both entire complements satisfy both exceptional size tests
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginPrimes (p q z k b u v : Nat) :=
  ∃ i j t n, IsPrime t ∧ 0<n ∧ b<t^n ∧ OriginPair p q z k b (t^n) i j ∧
    OriginEither p q z b (t^n) ∧ OriginStrong p z u v (t^n) i ∧ OriginStrong q z u v (t^n) j

theorem Peak.origin_primes (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p) (hq : 3≤q)
    (hm : 0<m) (hk : 4*m≤k) (ht : z<(p^k+1)^(m+1)) (hu : z<(q^k+1)^(m+1))
    (hb : 0<b) (hd : d=25344) (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hr : (cornerFee (2*b) z*z^(2*u))^4≤a (z-1)) :
    OriginPrimes p q z k b u (4*d) := by
  have hz' : 0<z := by omega
  have hv := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have ha := h.before.root_scale h.base hv rfl rfl hj le_rfl hd
  have hl := Nat.lcmUpto_pos b
  have h₀ := origin_budget_pos (u:=u) (v:=4*d) (z:=z) (by omega : 0<p)
  have h₁ := origin_budget_pos (u:=u) (v:=4*d) (z:=z) (by omega : 0<q)
  obtain ⟨i,j,hi,hj,he⟩ := h.origin_grant hz hs hf hh hp hq hm hk ht hu
    (Nat.mul_pos h₀ h₁) (Nat.mul_pos hl hl) (origin_fee h.base (by omega) ha hr)
  have hv := corner_raw_need (by omega : 0<p) (by omega : 0<q) hz' hi hj
  obtain ⟨t,n,ht',hn,hg,hd,hw⟩ := origin_route_power hp hq hz'
    (Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.dvd_trans (residual_dvd ..) hv)) he
  refine ⟨i,j,t,n,ht',hn,hg,(origin_double hp hq hi hj hb hg hd).2,hw,?_,?_⟩
  · exact origin_strong (by omega) hi (by omega)
      (origin_joint_cut (by omega) (by omega) hi hj (Nat.dvd_mul_right_of_dvd
        (Nat.dvd_mul_right ..) _) hd)
  change t^n∣originJoint p q z _ i j at hd
  rw [origin_joint_swap] at hd
  exact origin_strong (by omega) hj (by omega)
    (origin_joint_cut (by omega) (by omega) hj hi (Nat.dvd_mul_right_of_dvd
      (Nat.dvd_mul_left ..) _) hd)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_primes
