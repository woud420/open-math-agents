import A211384Track22FiniteSevenFactors

/-!
# An upper bound for every modulus with exactly six distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.six_upper (h : Prior n) (hd : 2869≤d) (hn : d≤n)
    (hs : SlotSix d) (ho : ¬SevenFactors d) :
    8*d*modulus d≤a (d-1)^3 := by
  obtain ⟨p,r,s,t,u,v,fp,fr,fs,ft,fu,fv,hi,hj,hk,hl,hm⟩ := hs.ordered
  obtain ⟨x,hx⟩ := fp.six_dvd fr fs ft fu fv hi hj hk hl hm
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
  have ha : 0<p*(r*(s*(t*(u*(v*x))))) := by omega
  have hx' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left ha)))))
  have hc : SixCover p r s t u v (r*(s*(t*(u*(v*x))))) := by
    intro w hw he hw'
    have fw : Factor d w := ⟨hw,by rw [hx];exact Nat.dvd_mul_left_of_dvd hw' _⟩
    by_contra! hh
    obtain ⟨hr,hs',ht,hu,hv⟩ := hh
    exact ho (fp.separate_seven fr fs ft fu fv fw hi hj hk hl hm he hr hs' ht hu hv)
  have hp := fp.prime.large
  by_cases he : p=2
  · subst p
    have hh := lane_small_prime fs.prime (by omega)
    have hh' := lane_small_prime ft.prime (by omega)
    have hh'' := lane_small_prime fu.prime (by omega)
    have h₁ := h.six_even fr.prime fs.prime fu.prime hi hj hk hl hm (by omega) (by omega)
      hx' hc hx hn hd
    have h₂ := Nat.mul_le_mul (by omega : 7≤t)
      (Nat.mul_le_mul hi (Nat.mul_le_mul (by omega : 5≤s) (Nat.mul_le_mul (by omega : 11≤u) hx')))
    have := above (by omega : 1<t*(r*(s*(u*x))))
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) h₁
  have h₁ := h.six_odd fp.prime fr.prime fs.prime ft.prime (by omega) hi hj hk hl hm
    hx' hc hx hn
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by
    rw [hx];exact six_odd_pay (by omega) hi hj hk hl hm hx')) h₁

theorem Peak.seven_cube (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hl : a (z-1)^3<8*z*modulus z)
    (ho : SlotSix z) : SevenFactors z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  by_contra he
  exact Nat.not_lt_of_ge (h.before.six_upper (h.high_slot hz hs hf hh).1
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))) ho he) hl

end A211384Rounding
#print axioms A211384Rounding.Prior.six_upper
#print axioms A211384Rounding.Peak.seven_cube
