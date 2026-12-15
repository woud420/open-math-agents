import A211384AdjacentWidth

/-!
# Many subintervals force a larger gap between quotients

Write A for a(n−1). For each interval [h,j] whose endpoints have
a positive common multiple below n, A/a(h)−A/a(j) is at least one.
These inequalities telescope after clearing denominators.
-/
namespace A211384Adjacent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem unit_width {n h j b : ℕ} (hj : h<j)
    (hb : 0<b) (hl : b<n) (hd : h∣b) (hj' : j∣b) :
    a h*a j ≤ a (n-1)*(a j-a h) := by
  obtain ⟨e,he⟩ := term_dvd hd
  obtain ⟨f,hf⟩ := term_dvd hj'
  have hf₀ : 0<f := Nat.pos_of_mul_pos_left (by rw [←hf];exact pos _ hb)
  have h₂ := increasing hj
  have h₃ : f<e := Nat.lt_of_mul_lt_mul_left (show a h*f<a h*e by
    rw [←he,hf];exact Nat.mul_lt_mul_of_pos_right h₂ hf₀)
  have h₄ := Nat.mul_le_mul_left (a h) (show f+1≤e by omega)
  rw [mul_add,mul_one] at h₄
  have h₅ : a h ≤ f*(a j-a h) := by
    rw [mul_comm,Nat.sub_mul]
    omega
  have h₆ := Nat.mul_le_mul_left (a j) h₅
  rw [←mul_assoc,←hf,mul_comm (a j)] at h₆
  exact h₆.trans (Nat.mul_le_mul_right _ (increasing.monotone (by omega)))

theorem add_width {A x y z r s : ℕ} (hy : 0<y) (h₀ : x≤y) (h₁ : y≤z)
    (h₂ : r*x*y ≤ A*(y-x)) (h₃ : s*y*z ≤ A*(z-y)) :
    (r+s)*x*z ≤ A*(z-x) := by
  apply Nat.le_of_mul_le_mul_right _ hy
  calc
    _ = r*x*y*z+s*y*z*x := by ring
    _ ≤ A*(y-x)*z+A*(z-y)*x := Nat.add_le_add (Nat.mul_le_mul_right z h₂)
      (Nat.mul_le_mul_right x h₃)
    _ = _ := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h₀
      obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le h₁
      rw [he,hd,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,add_assoc x,
        Nat.add_sub_cancel_left]
      ring

theorem chain {n m u : ℕ} (hm : 0<m) (hu : 0<u)
    (d : ℕ) (hb : (m+d-1)*((m+d)*u)<n) :
    d*a (m*u)*a ((m+d)*u) ≤ a (n-1)*(a ((m+d)*u)-a (m*u)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₀ : (m+d)*u < (m+(d+1))*u := Nat.mul_lt_mul_of_pos_right (by omega) hu
    have h₁ : 0<(m+d)*u := by positivity
    have h₂ : (m+d)*((m+(d+1))*u)<n := by
      rw [show m+(d+1)-1=m+d by omega] at hb;exact hb
    have h₃ := ih ((Nat.mul_le_mul (Nat.sub_le _ _) h₀.le).trans_lt h₂)
    have h₄ : (m+d)*u∣(m+d)*((m+(d+1))*u) := by
      rw [mul_left_comm]
      exact dvd_mul_left ..
    have h₅ := unit_width h₀ (by positivity) h₂ h₄ (dvd_mul_left ..)
    exact add_width (pos _ h₁) (increasing.monotone (Nat.mul_le_mul_right _ (by omega)))
      (increasing h₀).le h₃ (by rw [one_mul];exact h₅)

theorem widen {A x y z w r : ℕ} (hy : 0<y) (hz : 0<z)
    (h₁ : x≤y) (h₂ : z≤w) (h₃ : r*y*z ≤ A*(z-y)) : r*x*w ≤ A*(w-x) := by
  by_cases h : z<y
  · rw [Nat.sub_eq_zero_of_le h.le,mul_zero] at h₃
    have : r=0 := by
      by_contra! h'
      have hs : 0<r*y*z := by positivity
      omega
    simp [this]
  have h₄ := add_width (A:=A) (r:=0) hy h₁ (le_of_not_gt h) (by simp) h₃
  simpa only [zero_add,add_zero] using
    add_width (A:=A) (s:=0) hz (h₁.trans (le_of_not_gt h)) h₂ h₄ (by simp)

theorem quotient_gap {n p q U V d : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (h : d*a p*a q ≤ a (n-1)*(a q-a p)) :
    V+d<U := by
  have h₀ := increasing hpq
  have h₁ := hu.2.2.2.2
  rw [hb,mul_comm (a q) V, mul_right_comm V] at h
  have h₂ : d*a p≤V*(a q-a p) := Nat.le_of_mul_le_mul_right h (pos _ (by omega))
  rw [Nat.mul_sub,mul_comm V (a q),mul_comm V (a p),←hb,mul_comm d] at h₂
  have h₃ := Nat.mul_le_mul_left V h₀.le
  rw [mul_comm V (a q),mul_comm V (a p),←hb] at h₃
  exact Nat.lt_of_mul_lt_mul_left (show a p*(V+d)<a p*U by rw [mul_add];omega)

#print axioms chain
#print axioms quotient_gap
end A211384Adjacent
