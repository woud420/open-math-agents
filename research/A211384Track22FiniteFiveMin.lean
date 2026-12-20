import A211384Track22FiniteFiveOdd

/-!
# Explicit lower bounds on both indices under the binary slot assumption
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Factor.corner_five (hp : Factor d p) (hr : Factor d r) (hs : Factor d s)
    (ht : Factor d t) (hu : Factor d u)
    (h₁ : p<r) (h₂ : r<s) (h₃ : s<t) (h₄ : t<u) :
    p*(r*(s*(t*u)))∣d :=
  ((hp.coprime hr (by omega)).mul_right ((hp.coprime hs (by omega)).mul_right
    ((hp.coprime ht (by omega)).mul_right (hp.coprime hu (by omega))))).mul_dvd_of_dvd_of_dvd
      hp.dvd (hr.four hs ht hu h₂ h₃ h₄)

theorem FiveOdd.minimum (h : FiveOdd d) (hd : 0<d) : 15015≤d := by
  obtain ⟨p,r,s,t,u,fp,fr,fs,ft,fu,hl,hr,hs,ht,hu⟩ := h.ordered
  have h₁ := lane_small_prime fr.prime (by omega)
  have h₂ := lane_small_prime fs.prime (by omega)
  have h₃ := lane_small_prime ft.prime (by omega)
  have h₄ := lane_small_prime fu.prime (by omega)
  exact Nat.le_trans (Nat.mul_le_mul (by omega : 3≤p) (Nat.mul_le_mul (by omega : 5≤r)
    (Nat.mul_le_mul (by omega : 7≤s) (Nat.mul_le_mul (by omega : 11≤t) (by omega : 13≤u)))))
    (Nat.le_of_dvd hd (fp.corner_five fr fs ft fu hr hs ht hu))

def OddWindow (z : Nat) :=
  ∃ t y d, FourCorner 3 5 7 t ∧ 36≤y ∧ z=210*(t*y) ∧ FourOddSupport 3 5 7 t z ∧
    231*y<d ∧ d≤420*y ∧ FiveOdd d ∧
    a (231*y)*a (165*y)*a (105*y)<8*d*modulus d

theorem Peak.odd_window (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) : FiveOdd z ∨ (83160≤z ∧ OddWindow z) := by
  rcases h.corner_link hz hs hf hh with ho|⟨t,y,d,hc,hy,he,hw,hd,hv,_,hu⟩
  · exact .inl ho
  have hl := hc.2.2.2
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  have hi := Nat.mul_le_mul_right y (by omega : 11≤t)
  have ho := h.before.corner_five_odd hy (by omega) hd hv hu
  have hm := ho.minimum (by omega)
  exact .inr ⟨by omega,t,y,d,hc,by omega,he,hw,hd,hv,ho,hu⟩

end A211384Rounding
#print axioms A211384Rounding.Factor.corner_five
#print axioms A211384Rounding.FiveOdd.minimum
#print axioms A211384Rounding.Peak.odd_window
