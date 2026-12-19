import A211384Track22FiniteRatioCube

/-!
# A polynomial modulus estimate for two distinct primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def RatioPay (n d b : Nat) :=
  (∀ v, d≤(2*v)^3 → v<n → b≤a v) ∧
  ∀ v y, 0<y → d*y^3≤(2*v)^3 → v<n → b*a y≤a v

theorem ratio_pay_uniform (b k : Nat) :
    ∃ w, ∀ n d, Prior n → w≤d → RatioPay n d (b*d^k) := by
  obtain ⟨u,hu⟩ := prior_power_uniform b k
  obtain ⟨v,hv⟩ := ratio_cube b k
  refine ⟨u+v,?_⟩
  intro n d h hd
  exact ⟨fun y hy hn=>hu n d y h (by omega) hy hn,
    fun s t ht hs hn=>hv n d s t h ht (by omega) hs hn⟩

theorem ratio_pay_two (hp : IsPrime p) (hq : IsPrime q) (hi : p<q) (hx : 0<x)
    (hc : ¬ThreeDistinct (p*(q*x))) (hd : p*(q*x)≤2*u) (he : p*(q*x)≤2*v)
    (hn : v<n) (hb : RatioPay n (p*(q*x)) b) :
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
  have hj := Nat.mul_le_mul_right (q*x) hp'
  have ht := Nat.mul_le_mul_left p (Nat.mul_le_mul_right x hq')
  change p*(2*x)≤_ at ht
  rw [Nat.mul_left_comm p 2] at ht
  have ha := Nat.le_trans (Nat.mul_le_mul_right _ hm) hl
  rw [Nat.mul_comm (a (p*x))] at ha
  have hy := Nat.le_mul_of_pos_left x (by omega : 0<p)
  by_cases hh : q≤x
  · have hv := Nat.mul_le_mul (by omega : p≤x) (Nat.mul_le_mul_right x hh)
    have hs := hb.1 x (Nat.le_trans hv (by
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
  have hs := hb.2 v (p*x) hw (Nat.le_trans ht' (Nat.pow_le_pow_left he _)) hn
  have hh' := Nat.le_trans (Nat.le_mul_of_pos_right _ (positive hx)) ha
  exact Nat.le_trans (Nat.mul_le_mul_left _ hh')
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul (term_mono (by omega)) hs)

end A211384Rounding
#print axioms A211384Rounding.ratio_pay_uniform
#print axioms A211384Rounding.ratio_pay_two
