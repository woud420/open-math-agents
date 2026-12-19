import A211384Track22RidgeShare

/-!
# The square of the rounded multiplier bounds the base jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem ridge_square_lower (hs : x*d≤k*y) (hb : (u-k)*b≤x) (hk : k≤u) :
    u*u*d*b*(u-k)≤k*ridgePrice x y k d u := by
  have hg := Nat.le_trans (Nat.mul_le_mul_right d hb) hs
  have hh := Nat.add_le_add (Nat.mul_le_mul_left (u-k) hg)
    (Nat.mul_le_mul_left k (Nat.mul_le_mul_right d hb))
  rw [←Nat.add_mul,Nat.sub_add_cancel hk] at hh
  unfold ridgePrice
  have hl := Nat.mul_le_mul_left u hh
  rw [Nat.mul_left_comm k u,Nat.mul_add k,Nat.mul_left_comm k (u-k)]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hl

theorem ridge_square {T L : Nat} (hs : x*d≤k*y)
    (hk : 0<k) (hu : 2*k≤u)
    (hb : (u-k)*b≤x) (hf : T*ridgePrice x y k d u<L*(u-k))
    (hl : L≤T*(k*d*w)) :
    u*u*b<k*k*w := by
  have hi := Nat.lt_of_lt_of_le hf (Nat.mul_le_mul_right _ hl)
  rw [Nat.mul_assoc T] at hi
  have hh := Nat.lt_of_mul_lt_mul_left hi
  apply Nat.lt_of_mul_lt_mul_right (a:=d*(u-k))
  have h₁ := ridge_square_lower hs hb (by omega)
  have h₂ := Nat.lt_of_le_of_lt h₁ (Nat.mul_lt_mul_of_pos_left hh hk)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_lt_of_le h₂
    (Nat.le_of_eq (by ac_rfl)))

def ridgeHigh (r : Test) (b m : Nat) :=
  (ridgeBound r.xp r.xq r.kp r.kq (r.first b) r.top r.left ∧ m*r.kp≤r.first b) ∨
  (ridgeBound r.xq r.xp r.kq r.kp (r.second b) r.top r.left ∧ m*r.kq≤r.second b)

theorem ridgeHigh.one {r : Test} (hh : ridgeHigh r b m) : r.oneSided b :=
  hh.elim (fun h=>.inl h.1) (fun h=>.inr h.1)

theorem ridgeBound.high {g T L : Nat}
    (h : ridgeBound x y k d (side x k g b) T L) (hk : 0<k)
    (hm : 2≤m) (ha : m*k≤side x k g b) (hl : L≤T*(k*d*w)) :
    m*m*b<w := by
  have hu := Nat.le_trans (Nat.mul_le_mul_right _ hm) ha
  have hb := scaled_upper b x k g
  have hh := ridge_square (b:=b) h.1 hk hu (by rw [Nat.sub_mul];omega) (h.2.1 hu) hl
  apply Nat.lt_of_mul_lt_mul_left (a:=k*k)
  refine Nat.lt_of_le_of_lt ?_ hh
  rw [←Nat.mul_assoc,Nat.mul_mul_mul_comm k k,Nat.mul_comm k m]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ha ha)

theorem Test.high {r : Test} (h : ridgeHigh r b m) (hm : 2≤m)
    (hk : 0<r.kp) (hd : 0<r.kq) (hl : 0<r.left) (hb : 0<b)
    (hf : r.fits b) (hr : r.fits r.value) :
    m*m*b<r.value := by
  have hh := (Test.oneSided_both h.one hk hd hl hb hf hr).1
  rcases h with ⟨h,ha⟩|⟨h,ha⟩
  · exact ridgeBound.high h hk hm ha hh
  rw [Nat.mul_comm r.kp r.kq] at hh
  exact ridgeBound.high h hd hm ha hh

theorem Crossing.ridge_high (h : Crossing p q z) (hb : 0<b)
    (hs : ridgeHigh (test p q z) b m) (hm : 2≤m)
    (hf : (test p q z).fits b) : m*m*b<a z :=
  Test.high hs hm (pitch_pos h.hp (by have := h.hz;omega))
    (pitch_pos h.hq (by have := h.hz;omega)) h.left_positive hb hf h.valid

end A211384Rounding
#print axioms A211384Rounding.ridge_square_lower
#print axioms A211384Rounding.ridge_square
#print axioms A211384Rounding.Test.high
#print axioms A211384Rounding.Crossing.ridge_high
