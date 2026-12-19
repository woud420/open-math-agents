import A211384Track22FiniteTernaryTail

/-!
# Polynomial payment with the first endpoint reduced to one third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ThirdPay (n d b : Nat) :=
  RatioPay n d b ∧ ∀ v y, 0<y → d*y^3≤(3*v)^3 → v<n → b*a y≤a v

theorem third_cube (b k : Nat) :
    ∃ w, ∀ n d v y, Prior n → 0<y → w≤d → d*y^3≤(3*v)^3 → v<n →
      b*d^k*a y≤a v := by
  obtain ⟨m,hm⟩ := prior_ratio_large (b*3^(3*k)) (3*k)
  refine ⟨(3*m)^3+1,?_⟩
  intro n d v y h hy hw hd hn
  have hh : m*y≤v := by
    apply Nat.le_of_not_lt
    intro hh
    have hi := Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 (Nat.le_of_lt hh)) 3
    rw [←Nat.mul_assoc,Nat.mul_pow (3*m)] at hi
    exact Nat.not_lt_of_ge (Nat.le_trans hd hi)
      (Nat.mul_lt_mul_of_pos_right hw (Nat.pow_pos hy))
  have hf := hm n v y h hy hh hn
  have ht := Nat.pow_le_pow_left hd k
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_pow] at ht
  have ha := Nat.mul_le_mul_right (a y) (Nat.mul_le_mul_left b ht)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hy (n:=3*k))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hf))

theorem third_pay_uniform (b k : Nat) :
    ∃ w, ∀ n d, Prior n → w≤d → ThirdPay n d (b*d^k) := by
  obtain ⟨w,hw⟩ := ratio_pay_uniform b k
  obtain ⟨m,hm⟩ := third_cube b k
  exact ⟨w+m,fun n d h hd=>⟨hw n d h (by omega),
    fun v y hy=>hm n d v y h hy (by omega)⟩⟩

theorem shallow_pair (hp : IsPrime p) (hq : IsPrime q) (hi : p<q) (hx : 0<x)
    (hc : ¬ThreeDistinct (p*(q*x))) (hd : p*(q*x)≤3*u) (he : p*(q*x)≤2*v)
    (hu' : u<n) (hb : ThirdPay n (p*(q*x)) b) :
    b*modulus (p*(q*x))≤a u*a v := by
  have hp' := hp.large
  have hq' := hq.large
  have hu := Nat.mul_pos (by omega : 0<q) hx
  have hw := Nat.mul_pos (by omega : 0<p) hx
  have hm := Nat.le_of_dvd (pair_pos (by omega) (by omega) hx)
    (offset_cover_pair hp hq (all_or_extra hp hq (by omega) hc))
  have hl : L p q x*a x≤a (p*x)*a (q*x) := by
    unfold L
    have hh : a x≤Nat.gcd (a (p*x)) (a (q*x)) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (positive hw)) (Nat.dvd_gcd
        (divides (Nat.dvd_mul_left ..)) (divides (Nat.dvd_mul_left ..)))
    exact Nat.le_trans (Nat.mul_le_mul_left _ hh)
      (Nat.le_of_eq (by rw [Nat.mul_comm,Nat.gcd_mul_lcm]))
  have ht := Nat.mul_le_mul_left p (Nat.mul_le_mul_right x (by omega : 3≤q))
  rw [Nat.mul_left_comm p 3] at ht
  have hj := Nat.mul_le_mul_right (q*x) hp'
  have ha := Nat.le_trans (Nat.mul_le_mul_right _ hm) hl
  have hy := Nat.le_mul_of_pos_left x (by omega : 0<p)
  by_cases hh : q≤x
  · have hv := Nat.mul_le_mul (by omega : p≤x) (Nat.mul_le_mul_right x hh)
    have hs := hb.1.1 x (Nat.le_trans hv (by
      rw [Nat.pow_succ,Nat.pow_two,Nat.mul_assoc]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))) (by omega)
    rw [Nat.mul_comm b]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hs) (Nat.le_trans ha
      (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega))))
  have hv : p*(q*x)≤q^3 := by
    rw [Nat.pow_succ,Nat.pow_two,Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  have ht' := Nat.mul_le_mul_right ((p*x)^3) hv
  rw [←Nat.mul_pow,Nat.mul_left_comm q p] at ht'
  have hs := hb.2 u (p*x) hw (Nat.le_trans ht' (Nat.pow_le_pow_left hd _)) hu'
  have hh' := Nat.le_trans (Nat.le_mul_of_pos_right _ (positive hx)) ha
  exact Nat.le_trans (Nat.mul_le_mul_left _ hh')
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul hs (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.third_cube
#print axioms A211384Rounding.third_pay_uniform
#print axioms A211384Rounding.shallow_pair
