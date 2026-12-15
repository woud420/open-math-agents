import A211384GreedySmoothTower

/-!
# Bounding exponents when a neighbour of a power is smooth

For 1<x and k>0, k divides φ(x^k−1), and 2k divides φ(x^k+1).
Thus a smooth neighbour forces a smooth exponent.
-/

namespace A211384GreedyTable.Fifth

variable {b x k m : ℕ}

theorem Smooth.totient (hm : Smooth b m) (h : 0<m) : Smooth b m.totient := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m=1
    · subst m
      simp only [Nat.totient_one]
      exact fun p hp hd => False.elim (hp.not_dvd_one hd)
    obtain ⟨p,hp,t,ht⟩ := Nat.exists_prime_and_dvd he
    have ht' : 0<t := Nat.pos_of_mul_pos_left (by omega : 0<p*t)
    have hp' := hp.two_le
    have hl := hm p hp ⟨t,ht⟩
    have hw := ih t (by nlinarith) (hm.of_dvd (by rw [ht];exact dvd_mul_left ..)) ht'
    intro q hq hd
    rw [ht] at hd
    by_cases hpt : p∣t
    · rw [Nat.totient_mul_of_prime_of_dvd hp hpt] at hd
      exact (hq.dvd_mul.mp hd).elim (fun hv => (Nat.le_of_dvd hp.pos hv).trans hl) (hw q hq)
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hpt] at hd
    exact (hq.dvd_mul.mp hd).elim (fun hv => (Nat.le_of_dvd (by omega) hv).trans (by omega)) (hw q hq)

private theorem order_bound (hx : 1<x) (hc : x.Coprime m)
    (hd : m∣x^k-1) (hl : 0<k) (hu : x^(k/2)≤m) : k∣m.totient := by
  have h₀ : m∣x^m.totient-1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp (Nat.ModEq.pow_totient hc).symm
  have h₁ := Nat.dvd_gcd hd h₀
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at h₁
  have h₂ := Nat.pow_lt_pow_right hx (show 0<k.gcd m.totient from Nat.gcd_pos_of_pos_left _ hl)
  rw [pow_zero] at h₂
  have h₃ := Nat.le_of_dvd (by omega) h₁
  suffices k.gcd m.totient=k from this ▸ Nat.gcd_dvd_right k m.totient
  by_contra h
  obtain ⟨r,hr⟩ := Nat.gcd_dvd_left k m.totient
  have hr' : 2≤r := by
    by_contra! h'
    interval_cases r <;> simp only [mul_zero,mul_one] at hr <;> omega
  have hg := Nat.mul_le_mul_left (k.gcd m.totient) hr'
  rw [mul_two,←hr] at hg
  have := Nat.pow_le_pow_right (by omega : 0<x) (show k.gcd m.totient≤k/2 by omega)
  omega

theorem Smooth.exponent_sub (hx : 1<x) (hk : 0<k) (hs : Smooth b (x^k-1)) :
    Smooth b k := by
  have h₀ := Nat.pow_lt_pow_right hx (by omega : k/2<k)
  have h₁ := Nat.one_le_pow (k/2) x (by omega)
  have h₂ : x.Coprime (x^k-1) := by
    have h : (x^k).Coprime (x^k-1) := by
      simpa only [Nat.sub_add_cancel (by omega : 1≤x^k)] using
        (show (x^k-1+1).Coprime (x^k-1) by simp)
    exact h.of_dvd_left (dvd_pow_self x (by omega))
  exact (hs.totient (by omega)).of_dvd (order_bound hx h₂ dvd_rfl hk (by omega))

theorem Smooth.exponent_add (hx : 1<x) (hk : 0<k) (hs : Smooth b (x^k+1)) :
    Smooth b (2*k) := by
  have h₀ : x.Coprime (x^k+1) := (show (x^k).Coprime (x^k+1) by simp).of_dvd_left
    (dvd_pow_self x (by omega))
  have h₁ : x^k+1∣x^(2*k)-1 := by
    rw [mul_comm,pow_mul,sq]
    refine ⟨x^k-1,?_⟩
    have h := Nat.one_le_pow k x (by omega)
    rw [Nat.mul_sub,mul_one,add_mul,one_mul]
    omega
  exact (hs.totient (by omega)).of_dvd (order_bound hx h₀ h₁ (by omega)
    (by rw [Nat.mul_div_cancel_left _ (by decide : 0<2)];omega))

#print axioms Smooth.exponent_sub
#print axioms Smooth.exponent_add
end A211384GreedyTable.Fifth
