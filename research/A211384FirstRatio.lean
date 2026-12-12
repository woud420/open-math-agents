import A211384Amplify

/-!
# Passing the first jump in A211384

For a prime p with a(p) prime and a(q)=a(p)^t, the ratios
r(i)=a(iq)/(a(i)a(q)) are positive integers below p. If r(p)=1,
the first possible return to 1 after index 6 is at index 1140.
This would force r(1131)=2, then r(377)=2 by divisibility, and
then r(228)=2, impossible since 228 divides 1140.
-/

namespace A211384FirstRatio
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research
open A211384Table (lookup)

set_option maxHeartbeats 700000
set_option maxRecDepth 11000

private def row (i : ℕ) : Bool :=
  decide (i=1139 ∨ lookup (i+1) ≤ 2*lookup i) &&
    decide (i < 228 ∨ 1139 ≤ i ∨ i=377 ∨ 2*lookup (i+1) ≤ 3*lookup i)

private def test : ℕ → Bool
  | 0 => true
  | i+1 => row (i+2) && test i

private theorem sound {i m : ℕ} (ht : test m = true) (hi : 2 ≤ i) (hu : i < m+2) :
    row i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [test,Bool.and_eq_true] at ht
    rcases eq_or_ne i (m+2) with rfl | h
    · exact ht.1
    exact ih ht.2 (by omega)

private theorem step (i : ℕ) (hi : 2 ≤ i) (hu : i < 2435) :
    (i=1139 ∨ a (i+1) ≤ 2*a i) ∧
    (i < 228 ∨ 1139 ≤ i ∨ i=377 ∨ 2*a (i+1) ≤ 3*a i) := by
  have h : test 2433 = true := by decide +kernel
  have hh := sound h hi hu
  simp only [row,Bool.and_eq_true,decide_eq_true_eq] at hh
  rw [← (A211384Pairs.prefix_exact _ (by omega : 0 < i+1) (by omega)).1,
      ← (A211384Pairs.prefix_exact _ (by omega : 0 < i) (by omega)).1]
  exact hh

private theorem back {p q : ℕ} (hq : 0 < q) (r : ℕ → ℕ)
    (hr : ∀ i, 2 ≤ i → i ≤ p → a (i*q) = r i*a i*a q)
    {i x y : ℕ} (hi : 2 ≤ i) (hu : i < p) (ht : x*a (i+1) ≤ (y+1)*a i)
    (hh : r (i+1) ≤ x) : r i ≤ y := by
  have h := increasing (Nat.mul_lt_mul_of_pos_right (show i < i+1 by omega) hq)
  rw [hr i hi hu.le,hr (i+1) (by omega) hu] at h
  have h' := Nat.lt_of_mul_lt_mul_right h
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right
    (h'.trans_le ((Nat.mul_le_mul_right _ hh).trans ht)))

private theorem down {p q : ℕ} (hq : 0 < q) (r : ℕ → ℕ)
    (hr : ∀ i, 2 ≤ i → i ≤ p → a (i*q) = r i*a i*a q)
    {i j x : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hu : j ≤ p)
    (ht : ∀ k, i ≤ k → k < j → x*a (k+1) ≤ (x+1)*a k)
    (hh : r j ≤ x) : r i ≤ x := by
  induction hij using Nat.decreasingInduction with
  | self => exact hh
  | of_succ k h ih =>
    exact back hq r hr hi (by omega) (ht k le_rfl h)
      (ih (by omega) (fun t th h' => ht t (by omega) h'))

private theorem value (i : ℕ) (hi : 2 ≤ i) (hu : i ≤ 2435) : a i = lookup i :=
  (A211384Pairs.prefix_exact i (by omega) (by omega)).1.symm

set_option maxHeartbeats 450000

theorem obstruction {p q : ℕ} (hp : 1140 ≤ p) (hu : p ≤ 2435)
    (hq : q.Prime) (hq' : 7 < q)
    (r : ℕ → ℕ) (hr : ∀ i, 2 ≤ i → i ≤ p → a (i*q) = r i*a i*a q)
    (he : r p = 1) : False := by
  have hpos (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ p) : 0 < r i := by
    have h := positive (i*q) (Nat.mul_pos (by omega) hq.pos)
    rw [hr i hi hi'] at h
    exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right h)
  have h1 : r 1140 ≤ 1 := down hq.pos r hr (by omega) hp le_rfl (by
    intro k hk hk'
    have hh := (step k (by omega) (by omega)).1
    omega) he.le
  have h2 : r 1139 ≤ 2 := back (i:=1139) (x:=1) (y:=2) hq.pos r hr (by decide) (by omega) (by
    rw [value 1139 (by decide) (by decide), value (1139+1) (by decide) (by decide)]
    decide +kernel) h1
  have h3 (i : ℕ) (hi : 378 ≤ i) (hi' : i ≤ 1139) : r i ≤ 2 :=
    down hq.pos r hr (by omega) hi' (by omega) (by
      intro k hk hk'
      have hh := (step k (by omega) (by omega)).2
      omega) h2
  have hd (i j : ℕ) (hi : 2 ≤ i) (hj : j ≤ p) (hij : i ∣ j) (hj' : 0 < j) :
      r i * a i ∣ r j * a j := by
    have hi' := Nat.le_of_dvd hj' hij
    have h := term_dvd (Nat.mul_dvd_mul hij (dvd_refl q))
    rw [hr i hi (by omega),hr j (by omega) hj] at h
    exact Nat.dvd_of_mul_dvd_mul_right (positive q hq.pos) h
  have h4 : r 377 ≤ 2 := by
    have hb : r 377 ≤ 3 := back (i:=377) (x:=2) (y:=3) hq.pos r hr (by decide) (by omega) (by
      rw [value 377 (by decide) (by decide), value (377+1) (by decide) (by decide)]
      decide +kernel) (h3 378 le_rfl (by decide))
    by_contra! h
    have hh := hd 377 1131 (by decide) (by omega) (by decide) (by decide)
    rw [show r 377 = 3 by omega,
      value 377 (by decide) (by decide),value 1131 (by decide) (by decide)] at hh
    have hh' := h3 1131 (by decide) (by decide)
    have hh'' := hpos 1131 (by decide) (by omega)
    rcases (show r 1131 = 1 ∨ r 1131 = 2 by omega) with he' | he'
    · rw [he'] at hh; exact (by decide +kernel : ¬ 3*lookup 377 ∣ 1*lookup 1131) hh
    rw [he'] at hh; exact (by decide +kernel : ¬ 3*lookup 377 ∣ 2*lookup 1131) hh
  have h5 : r 228 ≤ 2 := down hq.pos r hr (by decide) (by decide : 228 ≤ 377)
      (by omega) (by
       intro k hk hk'
       have hh := (step k (by omega) (by omega)).2
       omega) h4
  have h6 : r 228 ≤ 1 := by
    by_contra! h
    have hh := hd 228 1140 (by decide) (by omega) (by decide) (by decide)
    have hh' := hpos 1140 (by decide) hp
    rw [show r 228=2 by omega,show r 1140=1 by omega,value 228 (by decide) (by decide),
        value 1140 (by decide) (by decide)] at hh
    exact (by decide +kernel : ¬ 2*lookup 228 ∣ 1*lookup 1140) hh
  have h7 (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 228) : a (i*q) = a i*a q := by
    have hh := down hq.pos r hr hi hi' (by omega) (by
      intro k hk hk'
      have hh := (step k (by omega) (by omega)).1
      omega) h6
    have := hpos i hi (by omega)
    rw [hr i hi (by omega), show r i=1 by omega,one_mul]
  have hh2 := h7 2 le_rfl (by decide)
  have hh3 := h7 3 (by decide) (by decide)
  have hh6 := h7 6 (by decide) (by decide)
  rw [show a 2=3 by decide] at hh2
  rw [show a 3=4 by decide] at hh3
  rw [show a 6=12 by decide] at hh6
  exact A211384Amplify.impossible hq hq' hh2 hh3 hh6.le

theorem strict {n p q : ℕ} (hn : IsPrimePow (a n)) (hp : p.Prime) (hq : q.Prime)
    (hpd : p ∣ n) (hqd : q ∣ n) (hpq : p < q) (hp5 : 5 ≤ p) (hp2435 : p ≤ 2435) :
    a p * a q < a (p*q) := by
  rcases le_or_gt p 1139 with hu|hu
  · exact A211384Amplify.strict hn hp hq hpd hqd hpq hp5 hu
  obtain ⟨r,k,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hn
  obtain ⟨u,_,hu'⟩ := (Nat.dvd_prime_pow hr).mp
    (show a p ∣ r^k by rw [he]; exact term_dvd hpd)
  obtain ⟨v,_,hv'⟩ := (Nat.dvd_prime_pow hr).mp
    (show a q ∣ r^k by rw [he]; exact term_dvd hqd)
  have ho : a p = r := by
    have hu0 : 0 < u := by
      have : p ≤ a p := increasing.id_le p
      by_contra! h
      rw [show u = 0 by omega,pow_zero] at hu'
      omega
    have hu1 : u = 1 := by
      by_contra h
      exact A211384Powers.no_power hp (by omega) (by omega) hr.one_lt (by omega) hu'
    rw [hu',hu1,pow_one]
  have hv : v ≠ 0 := by
    have : q ≤ a q := increasing.id_le q
    intro h
    rw [h,pow_zero] at hv'
    omega
  have hd : a p ∣ a q := by rw [ho,hv']; exact dvd_pow_self r hv
  refine lt_of_le_of_ne (A211384Strict.product hp.one_lt hq (by omega) hd).1 ?_
  intro heq
  let R := fun i => a (i*q) / (a i*a q)
  have hqt := positive q hq.pos
  have hR : R p=1 := by
    unfold R
    rw [← heq,Nat.div_self (Nat.mul_pos (positive p hp.pos) hqt)]
  refine obstruction (by omega : 1140 ≤ p) hp2435 hq (by omega) R ?_ hR
  intro i hi hi'
  rw [mul_assoc]
  change a (i*q) = a (i*q) / (a i*a q) * (a i*a q)
  apply (Nat.div_mul_cancel _).symm
  rcases hi'.eq_or_lt with h | h
  · rw [h,heq]
  have hh := increasing h
  rw [ho] at hh
  have hc := hr.coprime_pow_of_not_dvd (m:=v) (show ¬r ∣ a i from fun h' =>
    hh.not_ge (Nat.le_of_dvd (positive i (by omega)) h'))
  rw [← hv'] at hc
  exact hc.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right i q)) (term_dvd (dvd_mul_left q i))

end A211384FirstRatio
