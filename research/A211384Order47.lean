import A211384Research
import A211384Sharp
import A211384Prefix

/-!
# Large orders forced by the factors 47² and 4003 in A211384

The terms at 4418 and 8006 force large periods for prime indices in
two progressions. Lucas certificates check the large primes. Modular powers
are evaluated by repeated squaring using the kernel.
-/
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
namespace A211384Order47

private def power (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let u := power b m k (n/2)
    (u*u * (if n%2=0 then 1 else b)) % m

private theorem power_eq (b m k n : ℕ) (hn : n < 2^k) :
    (power b m k n : ZMod m) = (b:ZMod m)^n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    rw [this,power,pow_zero,Nat.cast_one]
  | succ k ih =>
    have h := ih (n/2) (by rw [pow_succ] at hn; omega)
    rw [power, ZMod.natCast_mod, Nat.cast_mul,Nat.cast_mul,h,← pow_add]
    split
    · rw [Nat.cast_one,mul_one,show n/2+n/2 = n by omega]
    · rw [← pow_succ,show n/2+n/2+1 = n by omega]

private theorem pow_iff (b m n : ℕ) (hm : 1 < m) (hn : n < 2^82) :
    (b : ZMod m)^n = 1 ↔ power b m 82 n % m = 1 := by
  rw [← power_eq b m 82 n hn,← Nat.cast_one (R:=ZMod m), ZMod.natCast_eq_natCast_iff]
  exact show power b m 82 n % m = 1 % m ↔ _ by rw [Nat.mod_eq_of_lt hm]

private def D : ℕ := 9132437985723780
private def M : ℕ := 5500404738825693860205

set_option maxRecDepth 4096 in
private theorem prime44507 : Nat.Prime 44507 := by
  have h : ∀ m : Fin 211, 2 ≤ m.val → ¬ m.val ∣ 44507 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,fun m hm hm' => ?_⟩
  exact h ⟨m,hm'.trans_lt (Nat.sqrt_lt.mpr (by decide))⟩ hm

set_option maxRecDepth 4096 in
private theorem big_prime : Nat.Prime 515124019 := by
  refine lucas_primality _ ((2:ℕ) : ZMod 515124019) ?_ ?_
  · rw [pow_iff _ _ _ (by decide) (by decide)]
    decide +kernel
  intro q hq hd
  have h := hd
  rw [show 515124019 - 1 = 2*3^2*643*44507 by decide] at h
  simp only [hq.dvd_mul] at h
  have h2 (p : ℕ) (hp : p.Prime) (hd : q ∣ p) : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  rw [ne_eq, pow_iff _ _ _ (by decide) ((Nat.div_le_self _ q).trans_lt (by decide))]
  rcases h with (((h|h)|h)|h)
  · rw [h2 2 (by decide) h]
    decide +kernel
  · rw [h2 3 (by decide) (hq.dvd_of_dvd_pow h)]
    decide +kernel
  · rw [h2 643 (by decide) h]
    decide +kernel
  · rw [h2 44507 prime44507 h]
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 14000000 in
private theorem exact_order : orderOf (4 : ZMod M) = D := by
  change orderOf ((4:ℕ) : ZMod M) = D
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_ ?_
  · rw [pow_iff 4 _ _ (by decide) (by decide)]
    decide +kernel
  intro q hq hd
  have h := hd
  rw [show D = 2^2*3*5*7*13*17*191*515124019 by decide] at h
  simp only [hq.dvd_mul] at h
  have h2 (p : ℕ) (hp : p.Prime) (hd : q ∣ p) : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  rw [ne_eq, pow_iff 4 M _ (by decide) ((Nat.div_le_self D q).trans_lt (by decide))]
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · rw [h2 2 (by decide) (hq.dvd_of_dvd_pow h)]
    decide +kernel
  · rw [h2 3 (by decide) h]
    decide +kernel
  · rw [h2 5 (by decide) h]
    decide +kernel
  · rw [h2 7 (by decide) h]
    decide +kernel
  · rw [h2 13 (by decide) h]
    decide +kernel
  · rw [h2 17 (by decide) h]
    decide +kernel
  · rw [h2 191 (by decide) h]
    decide +kernel
  · rw [h2 515124019 big_prime h]
    decide +kernel

/-- For the exceptional square, use the exact order at twice its index. -/
theorem large_of_square {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11)
    (he : a p = 4^j) (hd : 47^2 ∣ (p-1)/2) :
    9132437985723780 ∣ j ∧ 2642317750953 ≤ p := by
  have hd' : 4418 ∣ p-1 := by omega
  have hm : M ∣ a 4418 := by rw [A211384Prefix.value_4418]; exact dvd_rfl
  obtain ⟨_,hj,hb⟩ := A211384Sharp.order_bound hp (by omega) hd' hm he
  rw [exact_order] at hj hb
  refine ⟨hj,?_⟩
  by_contra! ht
  have h := Nat.pow_le_pow_left (show p ≤ 2642317750952 by omega) 4
  exact (by decide : (2642317750952:ℕ)^4 < 64 * D^3).not_ge (hb.trans h)

/-- Every surviving prime in the target class has a large prime in its
halfway index or forces a large common divisor of the exponent. -/
theorem dichotomy {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11)
    (he : a p = 4^j) :
    (∃ q : ℕ, q.Prime ∧ 89 ≤ q ∧ q ∣ (p-1)/2) ∨
      (47^2 ∣ (p-1)/2 ∧ 9132437985723780 ∣ j ∧ 2642317750953 ≤ p) := by
  rcases A211384Prefix.large_or_square hp hr he with hd | h
  · exact Or.inr ⟨hd,large_of_square hp hr he hd⟩
  · exact Or.inl h

theorem exclude_smooth {p : ℕ} (hp : p.Prime) (hr : p%12 = 11)
    (hl : p < 2642317750953) (hs : ∀ q : ℕ, q.Prime → q ∣ p-1 → q < 89) (j : ℕ) :
    a p ≠ 4^j := by
  intro he
  rcases dichotomy hp hr he with ⟨q,hq,h89,hd⟩ | ⟨_,_,h⟩
  · exact h89.not_gt (hs q hq (hd.trans ⟨2,by omega⟩))
  · exact hl.not_ge h

/-- A case of the original cofactor obstruction. It suffices to find
one prime divisor p other than 3 satisfying the smoothness and size tests. -/
theorem cofactor {n p : ℕ} (hn : 26 ≤ n) (ho : ¬ 2 ∣ n) (h3 : 3 ∣ n)
    (hv : IsPrimePow (a (n-1)+1)) (hp : p.Prime) (hd : p ∣ n) (hne : p ≠ 3)
    (hs : ∀ q : ℕ, q.Prime → q ∣ p-1 → q < 89)
    (hl : p < 2642317750953 ∨ ¬ 47^2 ∣ p-1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬ a (n/q) ∣ a (n-1)+1 := by
  by_contra! hall
  have hu := (unit_iff_prime_cofactors (by omega : 3 ≤ n)).mpr hall
  rw [← hu] at hv
  have hr := A211384Research.other_prime_divisor_mod_twelve h3 ho hv hp hd hne
  obtain ⟨j,hj⟩ := A211384Research.prime_divisor_term_is_power_of_four h3 ho hv hp hd
  rcases dichotomy hp hr hj with ⟨q,hq,h89,hqd⟩ | ⟨h47,_,hh⟩
  · exact h89.not_gt (hs q hq (hqd.trans ⟨2,by omega⟩))
  · exact hl.elim (fun h => h.not_ge hh) fun h => h (h47.trans ⟨2,by omega⟩)

/-- If the least prime divisor of n/3 has smooth predecessor, a unit
increase with a prime-power term would force n ≥ 3 * 2642317750953². -/
theorem smooth_lower {n : ℕ} (hn : 26 ≤ n) (ho : ¬ 2 ∣ n) (h3 : 3 ∣ n)
    (hu : a n = a (n-1)+1) (hv : IsPrimePow (a n))
    (hs : ∀ q : ℕ, q.Prime → q ∣ (n/3).minFac-1 → q < 89) :
    3 * 2642317750953^2 ≤ n := by
  obtain ⟨m,hm,_,hpm,hm1,hf⟩ := A211384Research.index_form hn h3 ho hu hv
  rw [hm,Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at hs
  have hq := Nat.minFac_prime (ne_of_gt hm1)
  obtain ⟨hr,j,hj⟩ := hf m.minFac hq (Nat.minFac_dvd m)
  have hb : 2642317750953 ≤ m.minFac := le_of_not_gt fun h =>
    exclude_smooth hq hr h hs j hj
  rw [hm]
  exact Nat.mul_le_mul_left 3 ((Nat.pow_le_pow_left hb 2).trans
    (Nat.minFac_sq_le_self (by omega) hpm))

private def E : ℕ := 4720478912507742433580856
private def N : ℕ := 1831920764647998908943868173

set_option maxRecDepth 4096 in
private theorem prime11579 : Nat.Prime 11579 := by
  refine lucas_primality _ ((2:ℕ) : ZMod 11579) ?_ ?_
  · rw [pow_iff _ _ _ (by decide) (by decide)]
    decide +kernel
  intro q hq hd
  have h := hd
  rw [show 11579 - 1 = 2*7*827 by decide] at h
  simp only [hq.dvd_mul] at h
  have h2 (p : ℕ) (hp : p.Prime) (hd : q ∣ p) : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  rw [ne_eq, pow_iff _ _ _ (by decide) ((Nat.div_le_self _ q).trans_lt (by decide))]
  rcases h with ((h|h)|h)
  · rw [h2 2 (by decide +kernel) h]
    decide +kernel
  · rw [h2 7 (by decide +kernel) h]
    decide +kernel
  · rw [h2 827 (by decide +kernel) h]
    decide +kernel

set_option maxRecDepth 4096 in
private theorem prime45337 : Nat.Prime 45337 := by
  refine lucas_primality _ ((5:ℕ) : ZMod 45337) ?_ ?_
  · rw [pow_iff _ _ _ (by decide) (by decide)]
    decide +kernel
  intro q hq hd
  have h := hd
  rw [show 45337 - 1 = 2^3*3*1889 by decide] at h
  simp only [hq.dvd_mul] at h
  have h2 (p : ℕ) (hp : p.Prime) (hd : q ∣ p) : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  rw [ne_eq, pow_iff _ _ _ (by decide) ((Nat.div_le_self _ q).trans_lt (by decide))]
  rcases h with ((h|h)|h)
  · rw [h2 2 (by decide +kernel) (hq.dvd_of_dvd_pow h)]
    decide +kernel
  · rw [h2 3 (by decide +kernel) h]
    decide +kernel
  · rw [h2 1889 (by decide +kernel) h]
    decide +kernel

set_option maxRecDepth 4096 in
private theorem prime277897 : Nat.Prime 277897 := by
  refine lucas_primality _ ((15:ℕ) : ZMod 277897) ?_ ?_
  · rw [pow_iff _ _ _ (by decide) (by decide)]
    decide +kernel
  intro q hq hd
  have h := hd
  rw [show 277897 - 1 = 2^3*3*11579 by decide] at h
  simp only [hq.dvd_mul] at h
  have h2 (p : ℕ) (hp : p.Prime) (hd : q ∣ p) : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  rw [ne_eq, pow_iff _ _ _ (by decide) ((Nat.div_le_self _ q).trans_lt (by decide))]
  rcases h with ((h|h)|h)
  · rw [h2 2 (by decide +kernel) (hq.dvd_of_dvd_pow h)]
    decide +kernel
  · rw [h2 3 (by decide +kernel) h]
    decide +kernel
  · rw [h2 11579 prime11579 h]
    decide +kernel

set_option maxRecDepth 4096 in
private theorem prime33842257021 : Nat.Prime 33842257021 := by
  refine lucas_primality _ ((7:ℕ) : ZMod 33842257021) ?_ ?_
  · rw [pow_iff _ _ _ (by decide) (by decide)]
    decide +kernel
  intro q hq hd
  have h := hd
  rw [show 33842257021 - 1 = 2^2*3^2*5*11*13*29*45337 by decide] at h
  simp only [hq.dvd_mul] at h
  have h2 (p : ℕ) (hp : p.Prime) (hd : q ∣ p) : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  rw [ne_eq, pow_iff _ _ _ (by decide) ((Nat.div_le_self _ q).trans_lt (by decide))]
  rcases h with ((((((h|h)|h)|h)|h)|h)|h)
  · rw [h2 2 (by decide +kernel) (hq.dvd_of_dvd_pow h)]
    decide +kernel
  · rw [h2 3 (by decide +kernel) (hq.dvd_of_dvd_pow h)]
    decide +kernel
  · rw [h2 5 (by decide +kernel) h]
    decide +kernel
  · rw [h2 11 (by decide +kernel) h]
    decide +kernel
  · rw [h2 13 (by decide +kernel) h]
    decide +kernel
  · rw [h2 29 (by decide +kernel) h]
    decide +kernel
  · rw [h2 45337 prime45337 h]
    decide +kernel

set_option maxRecDepth 4096 in
private theorem second_order : orderOf (4 : ZMod N) = E := by
  change orderOf ((4:ℕ) : ZMod N) = E
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_ ?_
  · rw [pow_iff 4 _ _ (by decide) (by decide)]
    decide +kernel
  intro q hq hd
  have h := hd
  rw [show E = 2^3*3*13*19*227*373*277897*33842257021 by decide] at h
  simp only [hq.dvd_mul] at h
  have h2 (p : ℕ) (hp : p.Prime) (hd : q ∣ p) : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  rw [ne_eq, pow_iff 4 N _ (by decide) ((Nat.div_le_self _ q).trans_lt (by decide))]
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · rw [h2 2 (by decide +kernel) (hq.dvd_of_dvd_pow h)]
    decide +kernel
  · rw [h2 3 (by decide +kernel) h]
    decide +kernel
  · rw [h2 13 (by decide +kernel) h]
    decide +kernel
  · rw [h2 19 (by decide +kernel) h]
    decide +kernel
  · rw [h2 227 (by decide +kernel) h]
    decide +kernel
  · rw [h2 373 (by decide +kernel) h]
    decide +kernel
  · rw [h2 277897 prime277897 h]
    decide +kernel
  · rw [h2 33842257021 prime33842257021 h]
    decide +kernel

/-- The first candidate beyond the previous bound was 40031. Its factor
4003 in p-1 forces the same obstruction for an entire progression. -/
theorem factor_4003 {p j : ℕ} (hp : p.Prime) (hd : 4003 ∣ p-1) (he : a p = 4^j) :
    4720478912507742433580856 ∣ j ∧ 9058046376439012030 ≤ p := by
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by omega
  obtain ⟨w,hw⟩ := hp.odd_of_ne_two (by omega)
  have hd' : 8006 ∣ p-1 := by omega
  have hm : N ∣ a 8006 := by
    rw [← A211384Prefix.exact_entries _ (by decide) (by decide)]
    decide +kernel
  obtain ⟨_,hj,hb⟩ := A211384Sharp.order_bound hp hp3 hd' hm he
  rw [second_order] at hj hb
  refine ⟨hj,?_⟩
  by_contra! ht
  have h := Nat.pow_le_pow_left (show p ≤ 9058046376439012029 by omega) 4
  exact (by decide : (9058046376439012029:ℕ)^4 < 64 * E^3).not_ge (hb.trans h)

end A211384Order47
