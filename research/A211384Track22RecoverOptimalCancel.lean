import A211384Track22RecoverOptimalSplit

/-!
# Eliminating a constant half quotient by an integer gap at the split base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem split_margin (hu : 0 < u) (hv : 0 < v) (he : u*v=c)
    (hb : 3*b ≤ v) (hz : b < z) :
    (c+1)*(c+u)*b ≤ c^2*z := by
  have hc := Nat.mul_pos hu hv
  rw [he] at hc
  have hl := Nat.mul_le_mul_left u hb
  rw [he,Nat.mul_left_comm] at hl
  have hh : (c+1)*(c+u)*b ≤ c^2*(b+1) := by
    have hj := Nat.mul_le_mul_right c hl
    have ha := Nat.mul_le_mul_right b hu
    have hk := Nat.mul_le_mul_left (u*b) (show 1 ≤ c by omega)
    nlinarith only [hj,ha,hk,Nat.mul_le_mul_right c ha]
  exact hh.trans (Nat.mul_le_mul_left _ hz)

theorem split_impossible (hu : 0 < u) (hv : 0 < v) (he : u*v=c)
    (hb : 3*b ≤ v) (hz : b < z) (hj : v ≤ x) (hs : s+1 ≤ u)
    (hw : (u-1)*(x-v) ≤ v+1)
    (hf : c^2*z < (x+1)*(c+1)*(s*b)) : False := by
  have ht := split_margin hu hv he hb hz
  have hd := Nat.mul_le_mul_left (u-1) hj
  have hm := Nat.le_mul_of_pos_left v hu
  rw [Nat.mul_sub,Nat.sub_mul (u) 1 v,Nat.one_mul,he] at hw
  rw [Nat.sub_mul u 1 v,Nat.one_mul,he] at hd
  rw [he] at hm
  have hl : (x+1)*s ≤ c+u := by
    have hh := Nat.mul_le_mul_right (x+1) (by omega : s ≤ u-1)
    rw [Nat.mul_add (u-1),Nat.mul_one,Nat.mul_comm s] at hh
    omega
  have hg : (x+1)*(c+1)*(s*b) ≤ (c+1)*(c+u)*b := by
    rw [Nat.mul_comm (x+1),Nat.mul_assoc,←Nat.mul_assoc (x+1),←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
  exact hf.not_ge (hg.trans ht)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.split_margin
#print axioms A211384Rounding.LastFall.split_impossible
