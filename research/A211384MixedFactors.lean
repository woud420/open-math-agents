import A211384Mixed
import A211384MixedTable
import A211384Pairs

/-!
# Two distinct large prime divisors of an A211384 exponent

For a divisor d of (p-1)/2 between 2 and 25000, terms at d and 2d
force two distinct prime factors of j above 3 unless d is one of ten
small integers. Seven rows use two modular powers to separate the
possible factors. The bound on d imposes no upper bound on p or j.
-/

namespace A211384Mixed
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Fifty A211384Base
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def small (d : ℕ) : Prop :=
  d = 5 ∨ d = 7 ∨ d = 13 ∨ d = 35 ∨ d = 41 ∨ d = 43 ∨ d = 53 ∨
  d = 61 ∨ d = 67 ∨ d = 73

private def splitFactor : ℕ → ℕ
  | 47 => 7
  | 65 => 5
  | 89 => 13
  | 101 => 7
  | 173 => 11
  | 271 => 5
  | 601 => 31
  | _ => 1

private def splitTest (d : ℕ) : Bool :=
  let x := lookup (2*d)
  let g := bound x (lookup d)
  let u := splitFactor d
  g % (6*u) == 0 && test x (6*u) && test x (g/u)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 8000000 in
private theorem extra {d : ℕ} (hs : special d = true) (hn : ¬ small d) :
    splitTest d = true := by
  simp only [special,Bool.or_eq_true,beq_iff_eq] at hs
  unfold small at hn
  have h : d = 47 ∨ d = 65 ∨ d = 89 ∨ d = 101 ∨ d = 173 ∨ d = 271 ∨ d = 601 := by
    tauto
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem verify {d : ℕ} (ho : Odd d) (hl : 2 ≤ d) (hu : d ≤ 25000)
    (h2 : ¬ 2 ∣ lookup (2*d)) (hn : ¬ small d) :
    ∃ u v : ℕ, bound (lookup (2*d)) (lookup d) ∣ u*v ∧ 6 ∣ u ∧ 6 ∣ v ∧
      test (lookup (2*d)) u = true ∧ test (lookup (2*d)) v = true := by
  by_cases h : special d = true
  · have he := extra h hn
    simp only [splitTest,Bool.and_eq_true,beq_iff_eq] at he
    obtain ⟨⟨hg,ht⟩,ht'⟩ := he
    have hd := Nat.dvd_of_mod_eq_zero hg
    rw [mul_comm 6] at hd
    have hd' := (dvd_mul_right _ _).trans hd
    refine ⟨_,_,?_,dvd_mul_right ..,Nat.dvd_div_of_mul_dvd hd,ht,ht'⟩
    rw [mul_assoc,Nat.mul_div_cancel' hd']
    exact dvd_mul_left ..
  · have ht := tested ho hl hu h2 h
    exact ⟨_,_,dvd_mul_right ..,dvd_mul_right ..,dvd_mul_right ..,ht,ht⟩

private theorem five_le {r : ℕ} (hr : r.Prime) (hn : ¬ r ∣ 6) : 5 ≤ r := by
  have := hr.two_le
  by_contra! h
  interval_cases r <;> first | exact hn (by decide) | exact (by decide : ¬ Nat.Prime 4) hr

theorem two_large {p d j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : a p = 4^j)
    (hd : Odd d) (hl : 2 ≤ d) (hu : d ≤ 25000) (hdp : d ∣ p-1) (hn : ¬ small d) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≠ q ∧ 5 ≤ r ∧ 5 ≤ q ∧ r*q ∣ j := by
  obtain ⟨u,hu'⟩ := hp.odd_of_ne_two (by omega)
  have hd2 : 2*d ∣ p-1 :=
    hd.coprime_two_left.mul_dvd_of_dvd_of_dvd (by omega) hdp
  have hj : 0 < j := by
    have h : p ≤ a p := A211384Prefix.increasing.id_le p
    by_contra! ht
    rw [show j = 0 by omega,pow_zero] at he
    omega
  have h2 : ¬ 2 ∣ a (2*d) := by
    intro hh
    have := hh.trans (term_dvd hd2)
    have h4 : 2 ∣ 4^j := (by decide : 2 ∣ 4).trans (dvd_pow_self _ hj.ne')
    rw [← he,OMA.A211384.prime_increment p hp3 hp] at h4
    omega
  have hx : 1 < a (2*d) := lt_of_lt_of_le (by omega : 1 < 2*d)
    (A211384Prefix.increasing.id_le _)
  have hy : a d ∣ a (2*d) := term_dvd (dvd_mul_left ..)
  have hmax : a 50000 ≤ 2^207 := by rw [← exact_lookup _ (by decide) le_rfl]; decide +kernel
  have hux := (A211384Prefix.increasing.monotone (by omega : 2*d ≤ 50000)).trans hmax
  have ho := A211384Research.order_constraint hp hp3 hd2 he
  have ht := verify hd hl hu
  rw [exact_lookup _ (by omega) (by omega),exact_lookup _ (by omega) (by omega)] at ht
  have hb : bound (a (2*d)) (a d) = obstruction (a (2*d)) (a d) 6 207 := by
    rw [bound,difference_eq (by omega),difference_eq (Nat.pos_of_dvd_of_pos hy (by omega))]
    rfl
  obtain ⟨w,v,hdiv,hw,hv,htw,htv⟩ := ht h2 hn
  rw [hb] at hdiv
  obtain ⟨r,q,hr,hq,hrq,hr6,hq6,hrd,hqd⟩ :=
    two_outside hx hy (by decide : 0 < 6) hux (Nat.pos_of_dvd_of_pos ho hj)
      hdiv hw hv (fun h => test_ne hx h htw) (fun h => test_ne hx h htv)
  exact ⟨r,q,hr,hq,hrq,five_le hr hr6,five_le hq hq6,
    ((Nat.coprime_primes hr hq).mpr hrq).mul_dvd_of_dvd_of_dvd (hrd.trans ho) (hqd.trans ho)⟩


/-- The allowed exponents include every 2^a * 3^b * r^c with r prime. -/
def sparse (j : ℕ) : Prop :=
  ¬ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≠ q ∧ 5 ≤ r ∧ 5 ≤ q ∧ r*q ∣ j

theorem sparse_of_form {a b r c : ℕ} (hr : r.Prime) : sparse (2^a * 3^b * r^c) := by
  rintro ⟨u,v,hu,hv,hne,hu5,hv5,h⟩
  have eq (q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q) (hd : q ∣ 2^a * 3^b * r^c) : q = r := by
    rcases hq.dvd_mul.mp hd with h|h
    · rcases hq.dvd_mul.mp h with h|h
      · have := Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow h)
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) (hq.dvd_of_dvd_pow h)
        omega
    · exact (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)
  exact hne ((eq _ hu hu5 ((dvd_mul_right ..).trans h)).trans
    (eq _ hv hv5 ((dvd_mul_left ..).trans h)).symm)

private theorem split_small {b : ℕ} (hb : 73 < b)
    (hs : ∀ d : ℕ, 2 ≤ d → d ≤ 25000 → d ∣ b → small d) :
    ∃ t m : ℕ, b = t*m ∧ (t = 1 ∨ small t) ∧
      1 < m ∧ 25000 < m.minFac ∧ (m.Prime ∨ 25001^2 ≤ m) := by
  let t := Nat.findGreatest (fun d => d ∣ b) 25000
  have ht : 1 ≤ t := Nat.le_findGreatest (P:=fun d => d ∣ b) (by decide) (one_dvd _)
  have htb : t ∣ b := Nat.findGreatest_spec (P:=fun d => d ∣ b)
    (by decide : 1 ≤ 25000) (one_dvd _)
  have ht' : t = 1 ∨ small t := by
    by_cases h : t = 1
    · exact Or.inl h
    exact Or.inr (hs t (by omega) (Nat.findGreatest_le _) htb)
  have ht73 : t ≤ 73 := by unfold small at ht'; omega
  obtain ⟨m,hm⟩ := htb
  have hm1 : 1 < m := by
    by_contra! h
    have := Nat.mul_le_mul_left t h
    omega
  have hq := Nat.minFac_prime hm1.ne'
  have hd : m.minFac ∣ b := (Nat.minFac_dvd m).trans ⟨t,hm.trans (mul_comm ..)⟩
  have hmin : 25000 < m.minFac := by
    by_contra! h
    have hq2 := hq.two_le
    have hx := hs _ hq2 h hd
    have hq73 : m.minFac ≤ 73 := by unfold small at hx; omega
    have hlt : t < t*m.minFac := by
      have := Nat.mul_le_mul_left t hq2
      omega
    have hle : t*m.minFac ≤ 25000 := (Nat.mul_le_mul ht73 hq73).trans (by decide)
    apply Nat.findGreatest_is_greatest (P:=fun d => d ∣ b) hlt hle
    exact (Nat.mul_dvd_mul_left t (Nat.minFac_dvd m)).trans (dvd_of_eq hm.symm)
  refine ⟨t,m,hm,ht',hm1,hmin,?_⟩
  by_cases hp : m.Prime
  · exact Or.inl hp
  exact Or.inr ((Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hp))

theorem halfway_shape {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11)
    (he : a p = 4^j) (hj : sparse j) :
    ∃ t m : ℕ, (p-1)/2 = t*m ∧ (t = 1 ∨ small t) ∧
      1 < m ∧ 25000 < m.minFac ∧ (m.Prime ∨ 25001^2 ≤ m) := by
  have h := A211384Pairs.prime_lower hp hr he
  apply split_small (by omega)
  intro d hl hu hd
  have ho : Odd d := by
    have h2 : ¬ 2 ∣ d := fun h => (show ¬ 2 ∣ (p-1)/2 by omega) (h.trans hd)
    exact Nat.odd_iff.mpr (by omega)
  have hd' : d ∣ p-1 := hd.trans ⟨2,by omega⟩
  by_contra hn
  exact hj (two_large hp (by omega) he ho hl hu hd' hn)

end A211384Mixed
