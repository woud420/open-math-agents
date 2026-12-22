import A211384Track22FinitePowerExclude

/-!
# Exact products in a divisor without index alignment

At a prime-power term, coprimality at the left endpoint follows
directly from the common prime base. The three-prime argument
works in every exact divisor even when there is no unit step.
-/

namespace A211384Rounding.PowerLoss

variable {n p q t r s e f g b k v x y : ℕ} {L : List ℕ}

structure Flat (n : ℕ) : Prop where
  pos : 0 < n
  odd : ¬2 ∣ n
  cop : ∀ p x, p.Prime → p*x ∣ n → (a x).Coprime (a (p-1))
  mul : ∀ x y, x*y ∣ n → a (x*y) = a x*a y

theorem power_cop (hp : p.Prime) (hp₃ : 3 ≤ p) (hr : r.Prime)
    (hs : a n = r^s) (hd : p*x ∣ n) : (a x).Coprime (a (p-1)) := by
  have hi := Nat.dvd_trans (Nat.dvd_mul_right ..) hd
  have hj := Nat.dvd_trans (Nat.dvd_mul_left ..) hd
  have ha := ExactFactors.weight_eq hr hs hi
  have hb := ExactFactors.weight_eq hr hs hj
  have hc := base_coprime hr ha (ExactFactors.weight_pos hr hs hp hi) (by decide : 0 < 1)
  rw [pow_one,prime_step (prime_iff.mpr hp) hp₃,Nat.add_sub_cancel] at hc
  rw [hb]
  exact hc.pow_left _

theorem odd_factor (ho : ¬2 ∣ n) (hp : p.Prime) (hd : p ∣ n) : 3 ≤ p := by
  have : p ≠ 2 := by intro he;rw [he] at hd;exact ho hd
  have := hp.two_le
  omega

theorem flat_power (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime) (hs : a n = r^s)
    (hm : ∀ x y, x*y ∣ n → a (x*y) = a x*a y) : Flat n := by
  refine ⟨hn,ho,?_,hm⟩
  exact fun _ _ hp hd => power_cop hp
    (odd_factor ho hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hd)) hr hs hd

namespace Flat

theorem large (h : Flat n) (hp : p.Prime) (hd : p ∣ n) : 3 ≤ p :=
  odd_factor h.odd hp hd

theorem edge (h : Flat n) (hp : p.Prime) (hd : p*y ∣ n) :
    a ((p-1)*y) = a (p-1) * a y := by
  have hp' := Nat.dvd_trans (Nat.dvd_mul_right ..) hd
  have hy := Nat.dvd_trans (Nat.dvd_mul_left ..) hd
  exact prev_exact hp (h.large hp hp') (Nat.pos_of_dvd_of_pos hy h.pos)
    (h.cop _ _ hp hd) (h.mul _ _ hd)

theorem of_dvd (h : Flat n) (hd : x ∣ n) : Flat x :=
  ⟨Nat.pos_of_dvd_of_pos hd h.pos,fun ht => h.odd (Nat.dvd_trans ht hd),
    fun _ _ hp ht => h.cop _ _ hp (Nat.dvd_trans ht hd),
    fun _ _ ht => h.mul _ _ (Nat.dvd_trans ht hd)⟩

end Flat
end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.flat_power
