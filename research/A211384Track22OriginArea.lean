import A211384Track22OriginCube

/-!
# Growth over both intervals at a one-sided peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ridgeBound.area {T L g : Nat} (h : ridgeBound x y k d (side x k g b) T L)
    (hk : 0<k) (hb : 0<b) (hg : g∣k) :
    T*(x*y)<L*b := by
  have hu := step_side_above (x:=x) hk hb hg
  have hv : T*(side x k g b*y)<L := by
    by_cases hi : 2*k≤side x k g b
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.le_add_right _ _))) (h.height hi)
    rcases ridge_small (Nat.lt_of_not_ge hi) with he|he
    · rw [he,Nat.zero_mul] at hu;omega
    rw [he]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (by omega : y≤2*y))) (h.2.2 he)
  have ha := Nat.mul_le_mul_left T (Nat.mul_le_mul_right y (Nat.le_of_lt hu))
  rw [Nat.mul_right_comm (side ..),←Nat.mul_assoc T _ b] at ha
  exact Nat.lt_of_le_of_lt ha (Nat.mul_lt_mul_of_pos_right hv hb)

theorem Crossing.area (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    T p q z*(a (p*z-1)*a (q*z-1))<G p q z*previousRow p q z*b := by
  have hz := h.hz
  obtain ⟨hp,hq,_⟩ := h.ridge_reset hb hs hf
  have hg : G p q z∣K p z := by rw [←reset_quotient hp];exact Nat.gcd_dvd_left ..
  have hg' : G p q z∣K q z := by rw [←reset_quotient hq];exact Nat.gcd_dvd_right ..
  rcases hs with hs|hs
  · exact ridgeBound.area hs (pitch_pos h.hp (by omega)) hb hg
  rw [Nat.mul_comm (a (p*z-1))]
  exact ridgeBound.area hs (pitch_pos h.hq (by omega)) hb hg'

end A211384Rounding
#print axioms A211384Rounding.ridgeBound.area
#print axioms A211384Rounding.Crossing.area
