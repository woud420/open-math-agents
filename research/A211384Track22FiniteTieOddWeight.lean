import A211384Track22FiniteTieOddRise

/-!
# Controlling three distinct factors in the interval up to 42x
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_odd_ninth (h : Prior n) (hx : 0<x) (hp : 11≤p) (he : 5*(p*x)≤21*u)
    (hu : 192≤u) (hn : u<n) : 37*(p*a x)≤17*a u := by
  have hh := Nat.mul_le_mul_right x (show 42*(p/9)+3≤5*p by omega)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc 5] at hh
  have hv := Nat.le_trans (growth.scale hx (p/9)) (term_mono (by omega : p/9*x≤u/2))
  have hw := Nat.mul_le_mul_right (a x) (by omega : p≤17*(p/9))
  rw [Nat.mul_assoc] at hw
  have ha := Nat.mul_le_mul_right (a (u/2)) (h.pack_thirtySeven (by omega : 96≤u/2) (by omega))
  rw [quot] at ha
  have hb := Nat.le_trans ha (term_mono (by omega : 2*(u/2)≤u))
  have hf := Nat.le_trans hw (Nat.mul_le_mul_left 17 hv)
  have := Nat.mul_le_mul_left 37 hf
  omega

theorem Prior.tie_odd_weight (h : Prior n) (hp : 1<p) (hs : IsPrime r) (ht : IsPrime q) (hu : IsPrime p) (hq : p<q) (hr : q<r)
    (hx : 0<x) (hn : 42*y<n) (hy : 192≤y)
    (hd : 21*y<p*(q*(r*x))) (he : p*(q*(r*x))≤42*y) :
    120*(r*a (p*(q*x)))*x≤a (10*y)*(a (q*x)*a (r*x)) := by
  have hr' : 5*(r*(p*(q*x)))≤21*(10*y) :=
    by rw [show r*(p*(q*x))=p*(q*(r*x)) by ac_rfl];omega
  have hl := Nat.mul_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<q) hx)
  by_cases hv : 11≤r
  · have h₁ := h.tie_odd_ninth hl hv hr' (by omega) (by omega)
    have h₂ := Nat.le_trans (growth.scale (by decide : 0<3) x)
      (term_mono (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm ..))
        (Nat.mul_le_mul_right _ (by omega : 3≤q))))
    rw [show a 3=4 by decide,Nat.mul_comm x 4] at h₂
    have h₃ := term_mono (Nat.le_trans (by omega : 11≤r) (Nat.le_mul_of_pos_right _ hx))
    rw [show a 11=22 by decide] at h₃
    have h₄ := Nat.mul_le_mul_right x h₁
    rw [Nat.mul_assoc 37,Nat.mul_assoc 17] at h₄
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₂ h₃))
    rw [Nat.mul_assoc 120,Nat.mul_comm _ 22,Nat.mul_left_comm (a (10*y)) 22,
      Nat.mul_left_comm (a (10*y)) 4]
    omega
  have h₀ := lane_small_prime hs (by omega)
  have h₀' := odd_prime_not_even ht (by omega)
  have h₀'' : p≤3 := by
    by_contra! hh
    have := lane_small_prime hu hh
    omega
  have hw : 40≤q*x ∧ 40≤r*x := by
    have h₁ := Nat.mul_le_mul_right (q*x) (Nat.mul_le_mul
      (by omega : p≤3) (by omega : r≤7))
    have h₂ := Nat.mul_le_mul_right (r*x) (Nat.mul_le_mul
      (by omega : p≤3) (by omega : q≤5))
    rw [show p*r*(q*x)=p*(q*(r*x)) by ac_rfl] at h₁
    rw [Nat.mul_assoc p q] at h₂
    omega
  have hb := Nat.le_mul_of_pos_left (q*x) (Nat.mul_pos (by omega : 0<p) (by omega : 0<r))
  rw [show p*r*(q*x)=p*(q*(r*x)) by ac_rfl] at hb
  have hc := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  rw [Nat.mul_assoc p q] at hc
  have h₁ := h.small_21 hw.1 (by omega)
  have h₂ := h.small_21 hw.2 (by omega)
  have h₃ := Nat.mul_le_mul_right x (by omega : 3≤q)
  have h₄ := Nat.mul_le_mul_right (p*(q*x)) (by omega : 5≤r)
  have h₅ := Nat.mul_le_mul_right (a (p*(q*x))) (by omega : r≤7)
  have h₆ := Nat.le_trans h₅ (Nat.mul_le_mul_left 7
    (term_mono (by omega : p*(q*x)≤10*y)))
  have h₇ := Nat.mul_le_mul (by omega : 63*x≤a (q*x)) (by omega : 21≤a (r*x))
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₆))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl : 120*(7*a (10*y))*x=a (10*y)*(120*7*x)))
      (Nat.mul_le_mul_left _ (by rw [Nat.mul_comm _ 21] at h₇;omega)))

theorem Prior.tie_odd_triple (h : Prior n)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hl : p<q) (hk : q<r)
    (hx : 0<x) (hc : ThreePrimesOnly p q r x) (hn : 42*y<n) (hy : 192≤y)
    (hd : 21*y<p*(q*(r*x))) (he : p*(q*(r*x))≤42*y) :
    8*(p*(q*(r*x)))*modulus (p*(q*(r*x)))≤a (21*y)*a (14*y)*a (10*y) := by
  have ha := hp.large
  have h₁ := A211384Rounding.small_scale (Nat.mul_pos (by omega : 0<q) (Nat.mul_pos (by omega : 0<r) hx))
    ha (by omega : p*(q*(r*x))≤2*(21*y))
  have h₂ := corner_third (Nat.mul_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<r) hx))
    (by omega : 3≤q) (by rw [Nat.mul_left_comm];omega : q*(p*(r*x))≤3*(14*y))
  have h₃ := h.tie_odd_weight ha hr hq hp hl hk hx hn hy hd he
  have h₄ := small_mod_three hp hq hr hx hc
  have h₅ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
  have h₆ := Nat.mul_le_mul_left (120*(p*(q*(r*x)))) h₄
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos
    (positive (Nat.mul_pos (by omega : 0<q) hx))
    (positive (Nat.mul_pos (by omega : 0<r) hx)))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<15)
  rw [show 120=15*8 by decide] at h₆ h₅
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₆
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₅
      (by rw [show 15=3*5 by decide];exact Nat.le_of_eq (by ac_rfl)))))

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_odd_ninth
#print axioms A211384Rounding.Prior.tie_odd_weight
#print axioms A211384Rounding.Prior.tie_odd_triple
