import A211384Track22FiniteSixSqrt

/-!
# Root estimate at every large-slot peak with at most six distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.six_root (h : Prior n) (hd : 2869≤d) (hn : d≤n)
    (hs : SlotSix d) (ho : ¬SevenFactors d) :
    RootCharge d := by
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
    have h₁ := h.six_even_sqrt fr.prime fs.prime fu.prime hi hj hk hl hm (by omega) (by omega)
      hx' hc hx hn hd
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega : 0<d))) h₁
  have h₁ := h.six_odd fp.prime fr.prime fs.prime ft.prime (by omega) hi hj hk hl hm
    hx' hc hx hn
  have h₂ := Nat.mul_le_mul hi.le (Nat.mul_pos (by omega : 0<s) (Nat.mul_pos (by omega : 0<u) hx'))
  rw [Nat.mul_one] at h₂
  have h₃ := slot_root_aux (by repeat' first | apply Nat.mul_pos | omega : 0<r*(s*(u*(v*x))))
    (by repeat' first | apply Nat.mul_pos | omega : 0<u*(r*(s*(t*x)))) (d:=d)
    (by rw [hx];exact Nat.le_trans (Nat.mul_le_mul_right _ h₂) (Nat.le_of_eq (by ac_rfl)))
  exact Nat.le_trans (Nat.mul_le_mul_right _ h₃) h₁

theorem Peak.seven_root_charge (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (ho : ¬SevenFactors z) : RootCharge z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  rcases h.slot_charge hz hs hf hh with h₁|h₁
  · exact h.before.six_root (h.high_slot hz hs hf hh).1
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))) h₁ ho
  exact h₁

end A211384Rounding
#print axioms A211384Rounding.Prior.six_root
#print axioms A211384Rounding.Peak.seven_root_charge
