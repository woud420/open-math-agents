import A211384OrderSquare

/-!
# Earlier terms forcing factors of a square exponent

At X = a(p) and a(p²) = X^m, any b dividing a(p²−1) divides X^m−1
if p² gives a unit step. Removing gcd(b,X−1) leaves a divisor of the
geometric sum. All its prime powers supported on X−1 must divide m if
X ≡ 1 mod 4 or m is odd. For even m, replacing X by X² also captures
primes supported on X+1. A prime-power exponent r^e restricts every
divisor of the excess to residues 0 and 1 modulo r.
-/

namespace A211384SquareLift
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384OrderSquare Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

private theorem geom_congr {x m l : ℕ} (hx : 1 < x) (hl : l ∣ x-1) :
    m ≡ ∑ i ∈ range m, x^i [MOD l] := by
  have he : 1 ≡ x [MOD l] := (Nat.modEq_iff_dvd' hx.le).mpr hl
  have hsum : ∑ i ∈ range m, (1:ℕ)^i ≡ ∑ i ∈ range m, x^i [MOD l] :=
    Nat.ModEq.sum (fun i _ => he.pow i)
  simpa using hsum

private theorem geom_dvd {x m b : ℕ} (hx : 1 < x) (hb : b ∣ x^m-1) :
    b / b.gcd (x-1) ∣ ∑ i ∈ range m, x^i := by
  have h : b ∣ (x-1) * ∑ i ∈ range m, x^i := by
    rw [mul_comm, geom_sum_mul_of_one_le hx.le]
    exact hb
  have hg := Nat.gcd_pos_of_pos_right b (show 0 < x-1 by omega)
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rwa [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

private theorem lift_prime {x m q j : ℕ} (hx : 1 < x) (hm : 0 < m)
    (h : Odd m ∨ x%4=1) (hq : q.Prime) (hd : q ∣ x-1)
    (hj : q^j ∣ ∑ i ∈ range m, x^i) : q^j ∣ m := by
  have : Fact q.Prime := ⟨hq⟩
  have hn : ¬ q ∣ x := by
    intro h'
    have hh := Nat.dvd_sub h' hd
    rw [show x-(x-1) = 1 by omega] at hh
    exact hq.not_dvd_one hh
  have hv : padicValNat q (x^m-1) = padicValNat q (x-1) + padicValNat q m := by
    by_cases h₂ : q = 2
    · subst q
      rcases Nat.even_or_odd m with he | ho
      · have hx4 := h.resolve_left (by rw [Nat.odd_iff]; rw [even_iff_two_dvd] at he; omega)
        have h₁ := padicValNat.pow_two_sub_one hx hn hm.ne' he
        have h₂ : padicValNat 2 (x+1) = 1 := by
          have h₃ := padicValNat_dvd_iff_le (p:=2) (n:=1) (Nat.succ_ne_zero x)
          have h₄ := padicValNat_dvd_iff_le (p:=2) (n:=2) (Nat.succ_ne_zero x)
          norm_num only [pow_one, show (2:ℕ)^2 = 4 by decide] at h₃ h₄
          have h₅ : 1 ≤ padicValNat 2 (x+1) := h₃.mp (by omega)
          have h₆ : ¬ (2 ≤ padicValNat 2 (x+1)) := fun h => by have := h₄.mpr h; omega
          omega
        omega
      · have hg := (geom_congr (m:=m) hx hd).dvd_iff dvd_rfl
        have hu : ¬ 2 ∣ ∑ i ∈ range m, x^i := by
          rw [← hg]
          rw [Nat.odd_iff] at ho
          omega
        rw [← geom_sum_mul_of_one_le hx.le, mul_comm]
        have hpos : (∑ i ∈ range m, x^i) ≠ 0 := by
          intro hz; rw [hz] at hu; exact hu (dvd_zero _)
        rw [padicValNat.mul (by omega) hpos,padicValNat.eq_zero_of_not_dvd hu,
          padicValNat.eq_zero_of_not_dvd (by rw [Nat.odd_iff] at ho; omega : ¬2 ∣ m)]
    simpa using padicValNat.pow_sub_pow (hq.odd_of_ne_two h₂) hx hd hn hm.ne'
  have hpos := one_lt_pow₀ hx hm.ne'
  have h' : (∑ i ∈ range m, x^i) ≠ 0 := by
    intro hz
    have hh := geom_sum_mul_of_one_le hx.le m
    rw [hz,zero_mul] at hh
    omega
  rw [← geom_sum_mul_of_one_le hx.le, mul_comm, padicValNat.mul (by omega) h'] at hv
  rw [padicValNat_dvd_iff_le hm.ne',← Nat.add_left_cancel hv]
  exact (padicValNat_dvd_iff_le h').mp hj

def excess (x b : ℕ) := b / b.gcd (x-1)

theorem lift {x m b : ℕ} (hx : 1 < x) (hm : 0 < m)
    (h : Odd m ∨ x%4=1) (hb : b ∣ x^m-1) (k : ℕ) :
    (excess x b).gcd ((x-1)^k) ∣ m := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro q j hq hj
  by_cases hj' : j = 0
  · simp [hj']
  obtain ⟨he,hk⟩ := Nat.dvd_gcd_iff.mp hj
  exact lift_prime hx hm h hq (hq.dvd_of_dvd_pow ((dvd_pow_self q hj').trans hk))
    (he.trans (geom_dvd hx hb))

theorem twice {x m b : ℕ} (hx : 1 < x) (hm : 0 < m)
    (ho : Odd x) (he : Even m) (hb : b ∣ x^m-1) (k : ℕ) :
    2 * (excess (x^2) b).gcd ((x^2-1)^k) ∣ m := by
  obtain ⟨j,rfl⟩ := even_iff_two_dvd.mp he
  rw [pow_mul] at hb
  have hx4 : (x^2)%4=1 := by
    rw [sq,Nat.mul_mod]
    have ho' := Nat.odd_iff.mp ho
    rcases (show x%4 = 1 ∨ x%4 = 3 by omega) with h|h <;> rw [h]
  exact Nat.mul_dvd_mul_left _ (lift (one_lt_pow₀ hx (by decide)) (by omega) (Or.inr hx4) hb k)


/-- A prime factor q of an excess term divides m or shares a prime divisor
with m through q − 1. In the prime-power case the conclusion fixes one
residue for every divisor of every excess term. -/
theorem excess_prime {x m b q : ℕ} (hx : 1 < x) (hm : 0 < m)
    (hb : b ∣ x^m-1) (hq : q.Prime) (he : q ∣ excess x b) :
    q ∣ m ∨ ∃ t : ℕ, 1 < t ∧ t ∣ m ∧ t ∣ q-1 := by
  by_cases hd : q ∣ x-1
  · exact Or.inl (((geom_congr hx hd).dvd_iff dvd_rfl).mpr (he.trans (geom_dvd hx hb)))
  right
  have : Fact q.Prime := ⟨hq⟩
  have hx1 := Nat.one_le_pow m x (by omega)
  have hd' : q ∣ x^m-1 := he.trans ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)).trans hb)
  have hpow : (x:ZMod q)^m = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_one (R:=ZMod q),ZMod.natCast_eq_natCast_iff]
    exact ((Nat.modEq_iff_dvd' hx1).mpr hd').symm
  have hne : (x:ZMod q) ≠ 0 := by
    intro h; rw [h,zero_pow hm.ne'] at hpow; exact zero_ne_one hpow
  have h₁ : (x:ZMod q) ≠ 1 := by
    intro h
    rw [← Nat.cast_one (R:=ZMod q),ZMod.natCast_eq_natCast_iff] at h
    exact hd ((Nat.modEq_iff_dvd' hx.le).mp h.symm)
  have ht := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have ht' := Nat.pos_of_dvd_of_pos ht hm
  have hne' : orderOf (x:ZMod q) ≠ 1 := fun h => h₁ (orderOf_eq_one_iff.mp h)
  exact ⟨_,by omega,ht,orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hne)⟩

theorem excess_residue {x r e b y : ℕ} (hx : 1 < x) (hr : r.Prime)
    (hb : b ∣ x^(r^e)-1) (hy : y ∣ excess x b) :
    r ∣ y ∨ 1 ≡ y [MOD r] := by
  induction y using Nat.recOnMul with
  | zero => exact Or.inl (dvd_zero _)
  | one => exact Or.inr (Nat.ModEq.refl _)
  | mul i j hi hj =>
    rcases hi ((dvd_mul_right ..).trans hy) with h|h
    · exact Or.inl (dvd_mul_of_dvd_left h _)
    rcases hj ((dvd_mul_left ..).trans hy) with h'|h'
    · exact Or.inl (dvd_mul_of_dvd_right h' _)
    exact Or.inr (by simpa using h.mul h')
  | prime q hq =>
    rcases excess_prime hx (pow_pos hr.pos e) hb hq hy with h|⟨t,ht,htm,htq⟩
    · exact Or.inl (((Nat.prime_dvd_prime_iff_eq hq hr).mp
        (hq.dvd_of_dvd_pow h)) ▸ dvd_refl _)
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hr).mp htm
    have hi' : i ≠ 0 := by rintro rfl; rw [pow_zero] at hi; omega
    rw [hi] at htq
    exact Or.inr ((Nat.modEq_iff_dvd' hq.one_lt.le).mpr ((dvd_pow_self r hi').trans htq))


/-- M can be an lcm of any subset of terms at divisors of p²−1.
The even case recomputes the excess at X² to include factors of X+1. -/
theorem square {p m M : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 0 < m)
    (he : a (p^2) = (a p)^m) (hu : a (p^2) = a (p^2-1)+1)
    (hM : M ∣ a (p^2-1)) :
    let x := a p
    Odd x ∧
    (∀ k, Odd m ∨ x%4=1 → (excess x M).gcd ((x-1)^k) ∣ m) ∧
    (∀ k, Even m → 2 * (excess (x^2) M).gcd ((x^2-1)^k) ∣ m) ∧
    (∀ r e, r.Prime → m = r^e → ∀ y, y ∣ excess x M → r ∣ y ∨ 1 ≡ y [MOD r]) := by
  have hx : 1 < a p := hp.one_lt.trans_le (increasing.id_le p)
  have hb : M ∣ (a p)^m-1 := by rw [← he,hu,Nat.add_sub_cancel]; exact hM
  have h₄ : 4 ∣ p^2-1 := by
    obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
    refine ⟨u^2+u,?_⟩
    rw [hu,show (2*u+1)^2 = 4*(u^2+u)+1 by ring,Nat.add_sub_cancel]
  have h₂ := (show 2 ∣ a 4 by decide).trans (term_dvd h₄)
  have ho : Odd (a p) := by
    rw [Nat.odd_iff]
    by_contra h
    have := (show 2 ∣ a p by omega).trans (dvd_pow_self _ hm.ne')
    omega
  refine ⟨ho, fun k h => lift hx hm h hb k, fun k h => twice hx hm ho h hb k,?_⟩
  intro r e hr hm' y hy
  rw [hm'] at hb
  exact excess_residue hx hr hb hy

theorem excess_multipliers {p m r e d c : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hr : r.Prime) (hm : m = r^e)
    (he : a (p^2) = (a p)^m) (hu : a (p^2) = a (p^2-1)+1)
    (hd : d ∣ p+1) (hc : a (d*(p-1)) = a (p-1)*c) :
    ∀ y, y ∣ c → r ∣ y ∨ 1 ≡ y [MOD r] := by
  have hd' : d*(p-1) ∣ p^2-1 := by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact mul_dvd_mul hd dvd_rfl
  have hh := (square hp hp3 (by rw [hm]; exact pow_pos hr.pos _) he hu
    (term_dvd hd')).2.2.2 r e hr hm
  have hx := positive (p-1) (by omega)
  simpa only [excess,hc,OMA.A211384.prime_increment p hp3 hp,Nat.add_sub_cancel,
    Nat.gcd_eq_right (dvd_mul_right ..),Nat.mul_div_cancel_left _ hx] using hh

/-- Even a single even excess rules out all odd m. If a divisor of
one excess is neither divisible by r nor 1 modulo r, the relative
exponent cannot be any power of r, of any height. -/
theorem filters {p m d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 0 < m)
    (he : a (p^2) = (a p)^m) (hu : a (p^2) = a (p^2-1)+1)
    (hd : d ∣ p^2-1) :
    let x := a p
    let C := excess x (a d)
    (2 ∣ C → Even m) ∧
    (∀ q, Nat.Prime q → q ∣ C → ¬ q ∣ m →
      ∃ r, Nat.Prime r ∧ r ∣ m ∧ r ∣ q-1) ∧
    (∀ r e y, Nat.Prime r → y ∣ C → ¬ r ∣ y → ¬ r ∣ y-1 → m ≠ r^e) := by
  have hx : 1 < a p := hp.one_lt.trans_le (increasing.id_le p)
  have hb : a d ∣ (a p)^m-1 := by
    rw [← he,hu,Nat.add_sub_cancel]
    exact term_dvd hd
  obtain ⟨ho,_,_,hr⟩ := square hp hp3 hm he hu (term_dvd hd)
  refine ⟨?_,?_,?_⟩
  · intro h₂
    have h₁ : 2 ∣ a p-1 := by rw [Nat.odd_iff] at ho; omega
    exact even_iff_two_dvd.mpr (((geom_congr hx h₁).dvd_iff dvd_rfl).mpr
      (h₂.trans (geom_dvd hx hb)))
  · intro q hq hC hq'
    obtain ⟨t,ht,htm,htq⟩ := (excess_prime hx hm hb hq hC).resolve_left hq'
    obtain ⟨r,hr',hrt⟩ := Nat.exists_prime_and_dvd ht.ne'
    exact ⟨r,hr',hrt.trans htm,hrt.trans htq⟩
  · intro r e y hr' hy h₀ h₁ hme
    have hy' : 1 ≤ y := by by_contra! h; rw [show y=0 by omega] at h₀; exact h₀ (dvd_zero _)
    exact h₁ ((Nat.modEq_iff_dvd' hy').mp ((hr r e hr' hme y hy).resolve_left h₀))

theorem multiplier_bound {p m d c k T : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 0 < m)
    (he : a (p^2) = (a p)^m) (hu : a (p^2) = a (p^2-1)+1)
    (hd : d ∣ p+1) (hc : a (d*(p-1)) = a (p-1)*c)
    (ht : T ∣ c) (ht' : T ∣ (a (p-1))^k) (ho : Odd m ∨ a p%4=1) :
    T ∣ m ∧ (396*T*Nat.log2 (a p)-14000)^4 ≤ p^10 := by
  have hd' : d*(p-1) ∣ p^2-1 := by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact mul_dvd_mul hd dvd_rfl
  have h := (square hp hp3 hm he hu (term_dvd hd')).2.1 k ho
  have hx := positive (p-1) (by omega)
  simp only [excess,hc,OMA.A211384.prime_increment p hp3 hp,Nat.add_sub_cancel,
    Nat.gcd_eq_right (dvd_mul_right ..),Nat.mul_div_cancel_left _ hx] at h
  have hTm := (Nat.dvd_gcd ht ht').trans h
  have hb := growth_bound (hp.one_lt.trans_le (increasing.id_le p)) he
  rw [← pow_mul] at hb
  exact ⟨hTm,(Nat.pow_le_pow_left (Nat.sub_le_sub_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 396 (Nat.le_of_dvd hm hTm))) 14000) 4).trans hb⟩

end A211384SquareLift
