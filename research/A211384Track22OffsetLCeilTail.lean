import A211384Track22OffsetLCeilStep

/-!
# Saturation on an interval forces a contradiction at every interior prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem TripleCap.small_gap (h : TripleCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 3 z=r) (hi : 2*(r*r+1)≤i) (hb : (i+1)*z≤b)
    (hw : 576*b^5≤w) (hl : w<n) :
    r*(a ((i+1)*z)-a (i*z))<a (i*z) := by
  apply Nat.lt_of_not_ge
  intro hk
  let j := r*r+1
  have hj : 0<j := by unfold j;omega
  have hu : j+j≤i+1 := by unfold j;omega
  have hs := h.summation hn hz hr (by omega) hb hw hl hk hj hu
  have h₁ := Nat.mul_le_mul_right z (by omega : j≤i+1)
  have he := h.same hn hz hr hj (by omega : j*z≤b) hw hl
  have h₂ := Nat.mul_le_mul_right z (by omega : j+j≤3*j)
  rw [Nat.mul_assoc] at h₂
  have hv := term_mono h₂
  rw [←quot 3,he] at hv
  have hp := positive (Nat.mul_pos hj (by omega : 0<z))
  have hx := Nat.le_trans hs (Nat.mul_le_mul_left r
    (Nat.le_trans (Nat.sub_le _ _) hv))
  rw [←Nat.mul_assoc r r] at hx
  have := Nat.le_of_mul_le_mul_right hx hp
  unfold j at this
  omega

theorem TripleCap.tail (h : TripleCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 3 z=r) (hx : 2*(r*r+1)*z≤x) (hb : x+z≤b)
    (hw : 576*b^5≤w) (hl : w<n) : Q 3 x=r := by
  let i := x/z
  have hi : 2*(r*r+1)≤i := (Nat.le_div_iff_mul_le (by omega : 0<z)).mpr hx
  have h₀ : i*z≤x := Nat.div_mul_le_self _ _
  have h₁ : x≤(i+1)*z := Nat.le_of_lt (by rw [Nat.mul_comm];exact Nat.lt_mul_div_succ x (by omega))
  have h₂ : (i+1)*z≤b := by rw [Nat.add_mul,Nat.one_mul];omega
  exact offset_squeeze h₀ h₁ (h.same hn hz hr (by omega) (by omega : i*z≤b) hw hl)
    (h.same hn hz hr (by omega) h₂ hw hl) (h.small_gap hn hz hr hi h₂ hw hl)

theorem TripleCap.bend (h : TripleCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 3 z=r) (hp : IsPrime p) (ha : 2*(r*r+1)*z<p)
    (hb : p+1+z≤b) (hw : 576*b^5≤w) (hl : w<n) : False := by
  have hh := Nat.le_mul_of_pos_left z (by omega : 0<2*(r*r+1))
  have ht := h.tail hn hz hr (by omega : 2*(r*r+1)*z≤p-1) (by omega) hw hl
  have hu := h.tail hn hz hr (by omega : 2*(r*r+1)*z≤p+1) hb hw hl
  have hc : (p-1)*(p+1)<p*p := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    have := Nat.le_mul_of_pos_right p (by omega : 0<p)
    omega
  exact Nat.not_le_of_lt (offset_prime_bend hp (by omega))
    (Nat.le_of_lt (h.order hn (by omega) (by omega) hp.large hp.large
      (by omega) (by omega) (by omega) (by omega) hc hw hl ht hu))

end A211384Rounding
#print axioms A211384Rounding.TripleCap.small_gap
#print axioms A211384Rounding.TripleCap.tail
#print axioms A211384Rounding.TripleCap.bend
