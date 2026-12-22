import A211384Track22FinitePowerNinthStep

/-!
# Extra growth at the square and cube of a prime

For a first unit step at p^9 with a(p^9)=X^10 a prime power, the
square jump g must satisfy (r g)^3 | X where r is the underlying
prime. This strengthens g³ ≤ X. In particular r^6 divides X.
-/

namespace A211384Rounding.PowerLoss

variable {p r g t s u v k z : ℕ}

theorem divide_of_le (hr : r.Prime) (hx : u ∣ r^s) (hy : v ∣ r^t)
    (h : u ≤ v) : u ∣ v := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hr).mp hx
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hr).mp hy
  rw [hi,hj] at h ⊢
  exact Nat.pow_dvd_pow r ((Nat.pow_le_pow_iff_right hr.one_lt).mp h)

theorem prime_gain (hr : r.Prime) (hx : u ∣ r^s) (hy : v ∣ r^t)
    (h : u < v) : r*u ∣ v := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hr).mp hx
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hr).mp hy
  rw [hi,hj] at h ⊢
  rw [←pow_succ']
  exact Nat.pow_dvd_pow _ ((Nat.pow_lt_pow_iff_right hr.one_lt).mp h)

theorem ninth_gain (hp : p.Prime) (hp₇ : 7 ≤ p) (hr : r.Prime)
    (hs : a (p^9) = r^s) (hu : a (p^9) = a (p^9-1)+1)
    (hn : ¬ Earlier (p^9)) (hz : a (p^9) = a p^10) :
    ∃ g, 1 < g ∧ g ∣ a p ∧ a (p^2)=g*a p^2 ∧ a (p^2)=a (p^2-1)+g ∧
      r*g*a p^3 ∣ a (p^3) ∧ (r*g)^3 ∣ a p ∧ r^6 ∣ a p := by
  obtain ⟨i,m,g,z,hi,hm,hg,hg',ha,hj,hz',hl,_⟩ :=
    first_power hp hp₇ (by decide : 3 ≤ 9) hr hs hu hn
  have h₀ := Nat.pow_right_injective (hp.one_lt.trans (above hp.one_lt))
    (hz'.symm.trans hz)
  rw [show i=4 by omega] at hl
  rw [show m=2 by omega] at ha
  have hb : a (p^2-1) = g * (a p^2-1) := by
    rw [Nat.mul_sub,Nat.mul_one,← ha]
    omega
  have h₁ := divides (dvd_pow_self p (by decide : 9 ≠ 0))
  have h₂ := divides (Nat.pow_dvd_pow p (by decide : 3 ≤ 9))
  rw [hs] at h₁ h₂
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp h₁
  have hdg := Nat.dvd_trans hg' (dvd_of_eq ht)
  have h₃ := small_factor hp (by omega) hr hs hu (by omega) hg' ha hb hz
    (by decide : 1 ≤ 1) (by decide : 1 ≤ 3) (by decide)
  have h₄ : g^3 ∣ a p := divide_of_le hr
    (by rw [pow_mul r t 3];exact pow_dvd_pow_of_dvd hdg 3 : g^3 ∣ r^(t*3))
    h₁ h₃
  have h₅ := single_chain hp (by omega) hu (by decide : 2+1 ≤ 9)
  rw [pow_one,ha,Nat.mul_assoc,← pow_succ,show 2+1=3 by decide] at h₅
  have h₆ := lt_of_le_of_ne h₅ (ninth_strict hp (by omega) hg h₄ ha hb hz hu)
  have h₇ : g * a p^3 ∣ r^(t*4) := by
    rw [pow_mul,← ht,pow_succ' (a p) 3]
    exact Nat.mul_dvd_mul hg' (Nat.dvd_refl _)
  have h₈ := prime_gain hr h₇ h₂ h₆
  rw [←Nat.mul_assoc] at h₈
  have h₉ := Nat.dvd_trans (pow_dvd_pow_of_dvd h₈ 3)
    (repeat_factor (by omega : 3 ≤ p) hr hs hu (by decide : 0 < 3) (by decide))
  rw [mul_pow,←pow_mul,hz,show 3*3=9 by decide,pow_succ' (a p) 9] at h₉
  have h₁₀ := Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos (positive hp.pos)) h₉
  refine ⟨g,hg,hg',ha,hj,h₈,h₁₀,?_⟩
  have hd : r ∣ g := by
    obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow hr).mp hdg
    rw [hv] at hg ⊢
    exact dvd_pow_self _ (by intro h;rw [h,pow_zero] at hg;omega)
  rw [show 6=2*3 by decide,pow_mul]
  exact Nat.dvd_trans (pow_dvd_pow_of_dvd
    (show r^2 ∣ r*g by rw [sq];exact Nat.mul_dvd_mul_left _ hd) 3) h₁₀

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.ninth_gain
