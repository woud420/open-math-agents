import A211384Track22FiniteSpanWindowTailPeak

/-!
# Three binary quotations with their smallest denominator retained
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_pre_cluster (h : Prior n) {j : Nat}
    (hk : 0<k) (_hj : 0<j) (hm : 10≤m) (hm' : m≤k) (hj' : j≤m)
    (hi : 2*k≤3*m) (hd : 14*m≤28*x) (hn : 210*x≤n) :
    Q 2 k*Q 2 m*Q 2 j*a j≤a (28*x) := by
  have h₁ := h.product (by decide : 0<3) (by decide : 0<2)
    (by omega : 1<m) (.inl (by decide)) (by omega)
  have h₂ := Nat.le_trans (Nat.mul_le_mul (term_mono hi) (term_mono (by omega : 2*j≤2*m))) h₁
  have h₃ := h.product (by decide : 0<7) (by decide : 0<2)
    (by omega : 1<m) (.inl (by decide)) (by omega)
  have h₄ := Nat.le_trans (Nat.mul_le_mul_right (a (2*m))
    (term_mono (by omega : 3*(2*m)≤7*m))) (Nat.le_trans h₃
      (Nat.mul_le_mul (term_mono (by omega : 7*(2*m)≤28*x)) (term_mono hm')))
  have h₅ := Nat.le_trans (Nat.mul_le_mul_right (a (2*m)) h₂)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right (a m) h₄))
  apply Nat.le_of_mul_le_mul_right _ (positive hk)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<m))
  rw [←quot 2 k,←quot 2 m,←quot 2 j] at h₅
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₅ (Nat.le_of_eq (by ac_rfl)))

theorem Prior.span_pre_tight (h : Prior n) {j : Nat}
    (hk : 0<k) (_hj : 0<j) (hm : 10≤m) (hm' : m≤k) (hj' : j≤m)
    (hi : 2*k≤3*m) (hd : 10*m≤28*x) (hn : 210*x≤n)
    (ha : 6*j+10≤5*k) (hb : 8*k+20≤28*x) (hc : 12*j+20≤28*x) :
    Q 2 k*Q 2 m*Q 2 j*a j≤a (28*x) := by
  let e := max (4*k) (6*j)+5
  have he : e≤5*k ∧ 2*e≤28*x := by unfold e;omega
  have h₁ := h.span_cover (by decide : 0<3) (by decide : 0<2)
    (by decide) (by omega : 3<2*k) (by omega : 0<2*j) hi (by omega)
    (by unfold e;omega : 2*(2*k)+3*2≤e+1) (by unfold e;omega) (by omega)
  rw [Nat.add_sub_cancel] at h₁
  let y := max ((e+4)/5) m
  have hy : 1<y ∧ y≤k ∧ e≤5*y ∧ m≤y ∧ 10*y≤28*x := by unfold y e;omega
  have h₂ := h.product (by decide : 0<5) (by decide : 0<2)
    hy.1 (.inl (by decide)) (by omega)
  have h₃ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : e≤5*y))
    (term_mono (by omega : 2*m≤2*y))) (Nat.le_trans h₂
      (Nat.mul_le_mul (term_mono (by omega : 5*(2*y)≤28*x)) (term_mono hy.2.1)))
  have h₄ := Nat.le_trans (Nat.mul_le_mul_right (a (2*m)) h₁)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right (a m) h₃))
  apply Nat.le_of_mul_le_mul_right _ (positive hk)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<m))
  rw [←quot 2 k,←quot 2 m,←quot 2 j] at h₄
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₄ (Nat.le_of_eq (by ac_rfl)))

theorem Prior.span_pre_loose (h : Prior n) {j : Nat}
    (hk : 10≤k) (_hj : 0<j) (hm : 10≤m) (hm' : m≤k) (hj' : j≤m)
    (hi : 3*m≤2*k) (hd : 10*k≤28*x) (hn : 210*x≤n) :
    Q 2 k*Q 2 m*Q 2 j*a j≤a (28*x) := by
  have h₁ := h.product (by decide : 0<3) (by decide : 0<2)
    (by omega : 1<m) (.inl (by decide)) (by omega)
  have h₂ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 2*j≤3*m)) (Nat.le_refl _)) h₁
  have h₃ := h.product (by decide : 0<5) (by decide : 0<2)
    (by omega : 1<k) (.inl (by decide)) (by omega)
  have h₄ := Nat.le_trans (Nat.mul_le_mul_right (a (2*k))
    (term_mono (by omega : 3*(2*m)≤5*k))) (Nat.le_trans h₃
      (Nat.mul_le_mul_right _ (term_mono (by omega : 5*(2*k)≤28*x))))
  have h₅ := Nat.le_trans (Nat.mul_le_mul_right (a (2*k)) h₂)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right (a m) h₄))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<k))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<m))
  rw [←quot 2 k,←quot 2 m,←quot 2 j] at h₅
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₅ (Nat.le_of_eq (by ac_rfl)))

theorem Prior.span_pre_middle (h : Prior n) {j : Nat}
    (hk : 10≤k) (_hj : 0<j) (hm : 10≤m) (hm' : m≤k) (hj' : j≤m)
    (hi : 3*m≤2*k) (hd : 14*m≤28*x) (hn : 210*x≤n) (he : 4*k+6≤7*m) :
    Q 2 k*Q 2 m*Q 2 j*a j≤a (28*x) := by
  have h₁ := h.span_cover (by decide : 0<3) (by decide : 0<2)
    (by decide) (by omega : 3<2*k) (by omega : 0<2*j) (by omega : 2*k≤3*k) (by omega)
    (by omega : 2*(2*k)+3*2≤7*m+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at h₁
  have h₂ := h.product (by decide : 0<7) (by decide : 0<2)
    (by omega : 1<m) (.inl (by decide)) (by omega)
  have h₃ := Nat.le_trans h₂ (Nat.mul_le_mul_right _
    (term_mono (by omega : 7*(2*m)≤28*x)))
  have h₄ := Nat.le_trans (Nat.mul_le_mul_right (a (2*m)) h₁)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right (a k) h₃))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<m))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<k))
  rw [←quot 2 k,←quot 2 m,←quot 2 j] at h₄
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₄ (Nat.le_of_eq (by ac_rfl)))

theorem Prior.span_pre_wide (h : Prior n) {j : Nat}
    (hk : 10≤k) (_hj : 0<j) (hm : 10≤m) (hj' : j≤m)
    (hi : 2*j≤k) (hd : 10*m≤28*x) (hn : 210*x≤n) (he : 6*k≤28*x) :
    Q 2 k*Q 2 m*Q 2 j*a j≤a (28*x) := by
  have ha : a (2*k)*a (2*m)*a (2*j)≤a (28*x)*a k*a m := by
    by_cases hl : 2*m≤k
    · have h₁ := h.product (by decide : 0<3) (by decide : 0<2)
        (by omega : 1<m) (.inl (by decide)) (by omega)
      have h₂ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 2*j≤3*m)) (Nat.le_refl _)) h₁
      have h₃ := h.product (by decide : 0<3) (by decide : 0<2)
        (by omega : 1<k) (.inl (by decide)) (by omega)
      have h₄ := Nat.le_trans (Nat.mul_le_mul_right (a (2*k))
        (term_mono (by omega : 3*(2*m)≤3*k))) (Nat.le_trans h₃
          (Nat.mul_le_mul_right _ (term_mono (by omega : 3*(2*k)≤28*x))))
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_right (a (2*k)) h₂)
        (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right (a m) h₄)))
    have h₁ := h.product (by decide : 0<5) (by decide : 0<2)
      (by omega : 1<m) (.inl (by decide)) (by omega)
    have h₂ := Nat.le_trans (Nat.mul_le_mul_right (a (2*m))
      (term_mono (by omega : 2*k≤5*m))) (Nat.le_trans h₁
        (Nat.mul_le_mul_right _ (term_mono (by omega : 5*(2*m)≤28*x))))
    rw [Nat.mul_right_comm (a (28*x))]
    exact Nat.mul_le_mul h₂ (term_mono hi)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<k))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<m))
  rw [←quot 2 k,←quot 2 m,←quot 2 j] at ha
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))



set_option maxHeartbeats 800000 in
theorem Prior.span_pre_triple (h : Prior n) {j : Nat}
    (hn : 210*x≤n) (hd : 2*d<105*x)
    (hs : IsPrime s) (ht : IsPrime t) (hu : IsPrime u)
    (hl : 17≤s) (hi : s<t) (ho : t<u)
    (hk : d=s*k) (hm : d=t*m) (hj : d=u*j) (ha : 300≤j) :
    Q 2 k*Q 2 m*Q 2 j*a j≤a (28*x) := by
  have h₁ := lane_small_prime hs (by omega)
  have h₂ := lane_small_prime ht (by omega)
  have h₃ := lane_small_prime hu (by omega)
  have h₄ := Nat.mul_le_mul_right k hl
  have h₅ := Nat.mul_le_mul_right m (by omega : 19≤t)
  have h₆ := Nat.mul_le_mul_right j (by omega : 23≤u)
  have h₇ := span_room_le (by omega : 0<s) hk hm (by omega : 1*s≤1*t)
  have h₈ := span_room_le (by omega : 0<t) hm hj (by omega : 1*t≤1*u)
  by_cases he : 2*k≤3*m
  · by_cases hf : 14*m≤28*x
    · exact h.span_pre_cluster (by omega) (by omega) (by omega) (by omega)
        (by omega) he hf hn
    have ht' : t≤23 := by
      by_contra! hg
      have := Nat.mul_le_mul_right m (by omega : 29≤t)
      omega
    have := span_room_le (by omega : 0<s) hk hj (by omega : 115*s≤95*u)
    exact h.span_pre_tight (by omega) (by omega) (by omega) (by omega) (by omega)
      he (by omega) hn (by omega) (by omega) (by omega)
  by_cases hf : 10*k≤28*x
  · exact h.span_pre_loose (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hf hn
  by_cases hg : 2*j≤k
  · exact h.span_pre_wide (by omega) (by omega) (by omega)
      (by omega) hg (by omega) hn (by omega)
  have hs' : s=17 := by
    by_contra hh
    have := Nat.mul_le_mul_right k (by omega : 19≤s)
    omega
  have hu' : u<34 := by
    by_contra! hh
    have := span_room_le (by omega : 0<s) hk hj (by omega : 2*s≤1*u)
    omega
  have ht' : 25<t := by
    by_contra! hh
    have := span_room_le (by omega : 0<t) hm hk (by omega : 2*t≤3*s)
    omega
  have h₉ := span_small_prime hu (by omega) (by omega)
  have h₁₀ := Nat.mul_le_mul_right m (by omega : 29≤t)
  have h₁₁ := span_room_le (by omega : 0<t) hm hk (by omega : 68*t≤116*s)
  exact h.span_pre_middle (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hn (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_pre_cluster
#print axioms A211384Rounding.Prior.span_pre_tight
#print axioms A211384Rounding.Prior.span_pre_loose
#print axioms A211384Rounding.Prior.span_pre_middle
#print axioms A211384Rounding.Prior.span_pre_wide
#print axioms A211384Rounding.Prior.span_pre_triple
