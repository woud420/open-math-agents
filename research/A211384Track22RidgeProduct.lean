import A211384Track22RidgeSquare

/-!
# Both rounded multipliers contribute to the required base jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem ridgeBound.product {T L g : Nat} (h : ridgeBound x y k d (side x k g b) T L)
    (hk : 0<k) (hl : 0<L) (hb : 0<b) (ht : b≤t) (hv : w≤t)
    (hh : L≤T*(side x k g t*side y d g t*w))
    (he : k<side x k g b ∨ d<side y d g b) :
    side x k g b*side y d g b*b<k*d*w := by
  obtain ⟨hp,hq,h₁⟩ := ridgeBound.one h hk hl hb ht hv hh
  have ha := scaled_upper b x k g
  have hc := scaled_upper b y d g
  let u := side x k g b
  let v := side y d g b
  rcases Nat.lt_or_ge u (2*k) with hi|hi
  · rcases ridge_small hi with hf|hf
    · rw [hf,Nat.zero_mul,Nat.zero_mul]
      rw [Nat.mul_assoc]
      exact Nat.mul_pos hk (Nat.lt_of_le_of_lt (Nat.zero_le _) hq)
    have h₂ : 2*d≤v := by
      apply Nat.le_of_not_lt
      intro he'
      rcases ridge_small he' with h₃|h₃ <;> omega
    have h₃ := Nat.mul_le_mul_right b h₂
    have h₄ : v*b<d*w := by change side y d g b*b<d*w;unfold v at *;rw [Nat.mul_assoc] at h₃;omega
    rw [hf,Nat.mul_assoc,Nat.mul_assoc k d]
    exact Nat.mul_lt_mul_of_pos_left h₄ hk
  have h₂ := Nat.lt_of_lt_of_le (h.2.1 hi) (Nat.mul_le_mul_right _ hp)
  rw [Nat.mul_assoc T] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_left h₂
  have h₄ : (u-k)*(v*b)≤(u-k)*y+x*d := by
    have h₅ := Nat.mul_le_mul_left (u-k) hc
    rw [Nat.mul_add,Nat.mul_left_comm _ d,Nat.mul_comm d] at h₅
    exact Nat.le_trans h₅ (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (show (u-k)*b≤x by rw [Nat.sub_mul];unfold u;omega)) _)
  apply Nat.lt_of_mul_lt_mul_right (a:=u-k)
  rw [show side x k g b*side y d g b*b*(u-k)=u*((u-k)*(v*b)) by
    unfold u v;ac_rfl]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h₄) h₃

theorem Test.oneSided_product {r : Test} (h : r.oneSided b)
    (hk : 0<r.kp) (hd : 0<r.kq) (hl : 0<r.left) (hb : 0<b)
    (hf : r.fits b) (hr : r.fits r.value) (he : r.kp<r.first b ∨ r.kq<r.second b) :
    r.first b*r.second b*b<r.kp*r.kq*r.value := by
  have ht := Nat.le_max_left b r.value
  have hv := Nat.le_max_right b r.value
  have hh := Test.combine hr hf
  rcases h with h|h
  · exact ridgeBound.product h hk hl hb ht hv hh he
  unfold Test.fits at hh
  rw [Nat.mul_comm (side ..)] at hh
  rw [Nat.mul_comm r.kp r.kq,Nat.mul_comm (r.first b)]
  exact ridgeBound.product h hd hl hb ht hv hh he.symm

def Test.highProduct (r : Test) (b : Nat) :=
  r.oneSided b ∧ (r.kp<r.first b ∨ r.kq<r.second b)

theorem Crossing.ridge_product (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).highProduct b) (hf : (test p q z).fits b) :
    (test p q z).first b*(test p q z).second b*b<K p z*K q z*a z :=
  Test.oneSided_product hs.1 (pitch_pos h.hp (by have := h.hz;omega))
    (pitch_pos h.hq (by have := h.hz;omega)) h.left_positive hb hf h.valid hs.2

theorem ridge_large_side {g : Nat} (hk : 0<k) (hb : 0<b)
    (hg : g∣k) (he : k*b≤x) : 2*k≤side x k g b := by
  have hd : k∣2*k := Nat.dvd_mul_left ..
  apply (side_keeps hb hk hd (Nat.dvd_trans hg hd)).mpr
  rwa [show 2*k-k=k by omega]

theorem Crossing.ridge_two (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).highProduct b) (hf : (test p q z).fits b) :
    2*b<a z := by
  have hz := h.hz
  obtain ⟨hp,hq,_⟩ := h.ridge_reset hb hs.1 hf
  have hk := pitch_pos h.hp (by omega : 0<z)
  have hd := pitch_pos h.hq (by omega : 0<z)
  have hu : G p q z∣K p z := by rw [←reset_quotient hp];exact Nat.gcd_dvd_left ..
  have hv : G p q z∣K q z := by rw [←reset_quotient hq];exact Nat.gcd_dvd_right ..
  have hl : K p z≤(test p q z).first b :=
    (side_keeps hb hk (Nat.dvd_refl _) hu).mpr (by rw [Nat.sub_self,Nat.zero_mul];omega)
  have hr : K q z≤(test p q z).second b :=
    (side_keeps hb hd (Nat.dvd_refl _) hv).mpr (by rw [Nat.sub_self,Nat.zero_mul];omega)
  have hh : 2*(K p z*K q z)≤(test p q z).first b*(test p q z).second b := by
    have aux {x k g : Nat} (he : k<side x k g b) : 2*k≤side x k g b := by
      apply Nat.le_of_not_lt
      intro hi
      rcases ridge_small hi with he'|he' <;> omega
    rcases hs.2 with he|he
    · rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul (aux he) hr
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul hl (aux he)
  have hh' := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hh) (h.ridge_product hb hs hf)
  rw [Nat.mul_comm 2,Nat.mul_assoc _ 2] at hh'
  exact Nat.lt_of_mul_lt_mul_left hh'

end A211384Rounding
#print axioms A211384Rounding.ridgeBound.product
#print axioms A211384Rounding.Test.oneSided_product
#print axioms A211384Rounding.Crossing.ridge_product
#print axioms A211384Rounding.Crossing.ridge_two
