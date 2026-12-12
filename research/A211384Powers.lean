import A211384Pairs

/-!
# Detecting perfect powers at prime indices of A211384

For prime exponent r and a prime m = r*d + 1, a perfect r-th power
has d-th power congruent to 0 or 1 modulo m. Each tested exponent
comes with a short list of such d values. One failed congruence suffices.
The kernel verifies coverage, primality of the moduli, all evaluations,
and the computed terms against the greedy recurrence.
-/

namespace A211384Powers
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Certificate A211384Table
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000

private def tests : List (ℕ × List ℕ) :=
  [(2,[1,2,3,5,6,8,9,11,14,15,18,20,21,23,26,29,30,33,35,36,39,41,44]),
  (3,[2,4,6,10,12,14,20,22,24,26,32,34,36,42,46,50]),
  (5,[2,6,8,12,14,20,26,30,36,38]),
  (7,[4,6,10,16,18,28,30]),
  (11,[2,6,8,18,30,32]),
  (13,[4,6,10,12,24]),
  (17,[6,8,14,18,24,26]),
  (19,[10,12,22,24]),
  (23,[2,6,12,20]),
  (29,[2,8,12,18]),
  (31,[10,12,22,36]),
  (37,[4,6,16,34]),
  (41,[2,18,20,30]),
  (43,[4,10,22,24]),
  (47,[6,14,20,24]),
  (53,[2,14,20]),
  (59,[12,14,18]),
  (61,[6,12,16,28]),
  (67,[4,24,28]),
  (71,[8,12,18]),
  (73,[4,6,12,22]),
  (79,[4,18,28]),
  (83,[2,6,12]),
  (89,[2,12,24]),
  (97,[4,10,16]),
  (101,[6,8,12]),
  (103,[6,10,12]),
  (107,[6,8,14]),
  (109,[10,22,24]),
  (113,[2,14,24]),
  (127,[4,18,24]),
  (131,[2,6,8]),
  (137,[6,8,18]),
  (139,[4,12,18]),
  (149,[8,12,14]),
  (151,[6,10,16]),
  (157,[10,24,28]),
  (163,[4,16]),
  (167,[14,30,44]),
  (173,[2,6,14]),
  (179,[2,8,20]),
  (181,[6,10]),
  (191,[2,12]),
  (193,[4,10,16]),
  (197,[18,24]),
  (199,[4,12]),
  (211,[10,22,42]),
  (223,[12,30]),
  (227,[24,26,38]),
  (229,[12,22]),
  (233,[2,6,12]),
  (239,[2,8,14]),
  (241,[6,10]),
  (251,[2,18,20]),
  (257,[6,38]),
  (263,[6,20]),
  (269,[8,12]),
  (271,[6,10]),
  (277,[4,6]),
  (281,[2,12]),
  (283,[6,24]),
  (293,[2,6]),
  (307,[4,18]),
  (311,[6,12]),
  (313,[6,16]),
  (317,[26,30])]

private def good (x : ℕ) : Bool :=
  tests.all fun t =>
    x < 2^t.1 || t.2.any fun d =>
      let m := t.1*d+1
      let u := (x%m)^d % m
      u != 0 && u != 1

private def row (q x : ℕ) : Bool := !prime q || good x

private def first (s : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => first s i && row (s+i+1) (lookup (s+i+1))

private def scan (s v : ℕ) : ℕ → ℕ
  | 0 => v
  | i+1 =>
    let u := scan s v i
    let t := modulus hint lookup (s+i+1) 17 (s+i+1)
    let w := (u/t+1)*t
    if u != 0 && t != 0 && row (s+i+1) w then w else 0

private def last (s : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => last s i && scan (62500+500*(s+i)) (seed (s+i)) 500 != 0

private theorem cover : ∀ i : Fin 331, i.val.Prime →
    (tests.map Prod.fst).contains i.val = true := by decide +kernel

private theorem moduli : tests.all (fun t => t.2.all fun d =>
    let m := t.1*d+1
    decide (m ≤ 250000) && prime m) = true := by decide +kernel

private theorem append_first {s l i : ℕ} (h : first s i = true)
    (h' : first (s+i) l = true) : first s (i+l) = true := by
  induction l with
  | zero => exact h
  | succ j ih =>
    rw [first,Bool.and_eq_true] at h'
    rw [Nat.add_succ,first,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl

private theorem append_last {s l i : ℕ} (h : last s i = true)
    (h' : last (s+i) l = true) : last s (i+l) = true := by
  induction l with
  | zero => exact h
  | succ j ih =>
    rw [last,Bool.and_eq_true] at h'
    rw [Nat.add_succ,last,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl

private theorem first1 : first 97 2000 = true := by
  decide +kernel

private theorem first2 : first 97 4000 = true := by
  exact append_first (l:=2000) first1 (by decide +kernel)

private theorem first3 : first 97 6000 = true := by
  exact append_first (l:=2000) first2 (by decide +kernel)

private theorem first4 : first 97 8000 = true := by
  exact append_first (l:=2000) first3 (by decide +kernel)

private theorem first5 : first 97 10000 = true := by
  exact append_first (l:=2000) first4 (by decide +kernel)

private theorem first6 : first 97 12000 = true := by
  exact append_first (l:=2000) first5 (by decide +kernel)

private theorem first7 : first 97 14000 = true := by
  exact append_first (l:=2000) first6 (by decide +kernel)

private theorem first8 : first 97 16000 = true := by
  exact append_first (l:=2000) first7 (by decide +kernel)

private theorem first9 : first 97 18000 = true := by
  exact append_first (l:=2000) first8 (by decide +kernel)

private theorem first10 : first 97 20000 = true := by
  exact append_first (l:=2000) first9 (by decide +kernel)

private theorem first11 : first 97 22000 = true := by
  exact append_first (l:=2000) first10 (by decide +kernel)

private theorem first12 : first 97 24000 = true := by
  exact append_first (l:=2000) first11 (by decide +kernel)

private theorem first13 : first 97 26000 = true := by
  exact append_first (l:=2000) first12 (by decide +kernel)

private theorem first14 : first 97 28000 = true := by
  exact append_first (l:=2000) first13 (by decide +kernel)

private theorem first15 : first 97 30000 = true := by
  exact append_first (l:=2000) first14 (by decide +kernel)

private theorem first16 : first 97 32000 = true := by
  exact append_first (l:=2000) first15 (by decide +kernel)

private theorem first17 : first 97 34000 = true := by
  exact append_first (l:=2000) first16 (by decide +kernel)

private theorem first18 : first 97 36000 = true := by
  exact append_first (l:=2000) first17 (by decide +kernel)

private theorem first19 : first 97 38000 = true := by
  exact append_first (l:=2000) first18 (by decide +kernel)

private theorem first20 : first 97 40000 = true := by
  exact append_first (l:=2000) first19 (by decide +kernel)

private theorem first21 : first 97 42000 = true := by
  exact append_first (l:=2000) first20 (by decide +kernel)

private theorem first22 : first 97 44000 = true := by
  exact append_first (l:=2000) first21 (by decide +kernel)

private theorem first23 : first 97 46000 = true := by
  exact append_first (l:=2000) first22 (by decide +kernel)

private theorem first24 : first 97 48000 = true := by
  exact append_first (l:=2000) first23 (by decide +kernel)

private theorem first25 : first 97 50000 = true := by
  exact append_first (l:=2000) first24 (by decide +kernel)

private theorem first26 : first 97 52000 = true := by
  exact append_first (l:=2000) first25 (by decide +kernel)

private theorem first27 : first 97 54000 = true := by
  exact append_first (l:=2000) first26 (by decide +kernel)

private theorem first28 : first 97 56000 = true := by
  exact append_first (l:=2000) first27 (by decide +kernel)

private theorem first29 : first 97 58000 = true := by
  exact append_first (l:=2000) first28 (by decide +kernel)

private theorem first30 : first 97 60000 = true := by
  exact append_first (l:=2000) first29 (by decide +kernel)

private theorem first31 : first 97 62000 = true := by
  exact append_first (l:=2000) first30 (by decide +kernel)

private theorem first32 : first 97 62403 = true := by
  exact append_first (l:=403) first31 (by decide +kernel)

private theorem last1 : last 0 4 = true := by
  decide +kernel

private theorem last2 : last 0 8 = true := by
  exact append_last (l:=4) last1 (by decide +kernel)

private theorem last3 : last 0 12 = true := by
  exact append_last (l:=4) last2 (by decide +kernel)

private theorem last4 : last 0 16 = true := by
  exact append_last (l:=4) last3 (by decide +kernel)

private theorem last5 : last 0 20 = true := by
  exact append_last (l:=4) last4 (by decide +kernel)

private theorem last6 : last 0 24 = true := by
  exact append_last (l:=4) last5 (by decide +kernel)

private theorem last7 : last 0 28 = true := by
  exact append_last (l:=4) last6 (by decide +kernel)

private theorem last8 : last 0 32 = true := by
  exact append_last (l:=4) last7 (by decide +kernel)

private theorem last9 : last 0 36 = true := by
  exact append_last (l:=4) last8 (by decide +kernel)

private theorem last10 : last 0 40 = true := by
  exact append_last (l:=4) last9 (by decide +kernel)

private theorem last11 : last 0 44 = true := by
  exact append_last (l:=4) last10 (by decide +kernel)

private theorem last12 : last 0 48 = true := by
  exact append_last (l:=4) last11 (by decide +kernel)

private theorem last13 : last 0 52 = true := by
  exact append_last (l:=4) last12 (by decide +kernel)

private theorem last14 : last 0 56 = true := by
  exact append_last (l:=4) last13 (by decide +kernel)

private theorem last15 : last 0 60 = true := by
  exact append_last (l:=4) last14 (by decide +kernel)

private theorem last16 : last 0 64 = true := by
  exact append_last (l:=4) last15 (by decide +kernel)

private theorem last17 : last 0 68 = true := by
  exact append_last (l:=4) last16 (by decide +kernel)

private theorem last18 : last 0 72 = true := by
  exact append_last (l:=4) last17 (by decide +kernel)

private theorem last19 : last 0 76 = true := by
  exact append_last (l:=4) last18 (by decide +kernel)

private theorem last20 : last 0 80 = true := by
  exact append_last (l:=4) last19 (by decide +kernel)

private theorem last21 : last 0 84 = true := by
  exact append_last (l:=4) last20 (by decide +kernel)

private theorem last22 : last 0 88 = true := by
  exact append_last (l:=4) last21 (by decide +kernel)

private theorem last23 : last 0 92 = true := by
  exact append_last (l:=4) last22 (by decide +kernel)

private theorem last24 : last 0 96 = true := by
  exact append_last (l:=4) last23 (by decide +kernel)

private theorem last25 : last 0 100 = true := by
  exact append_last (l:=4) last24 (by decide +kernel)

private theorem last26 : last 0 104 = true := by
  exact append_last (l:=4) last25 (by decide +kernel)

private theorem last27 : last 0 108 = true := by
  exact append_last (l:=4) last26 (by decide +kernel)

private theorem last28 : last 0 112 = true := by
  exact append_last (l:=4) last27 (by decide +kernel)

private theorem last29 : last 0 116 = true := by
  exact append_last (l:=4) last28 (by decide +kernel)

private theorem last30 : last 0 120 = true := by
  exact append_last (l:=4) last29 (by decide +kernel)

private theorem last31 : last 0 124 = true := by
  exact append_last (l:=4) last30 (by decide +kernel)

private theorem last32 : last 0 125 = true := by
  exact append_last (l:=1) last31 (by decide +kernel)

set_option exponentiation.threshold 512 in
private theorem good_sound {x b j : ℕ} (h : good x = true)
    (hx : x < 2^330) (hb : 1 < b) (hj : 1 < j) : x ≠ b^j := by
  intro he
  have hj' : j < 330 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.pow_le_pow_left hb j).trans_lt (he ▸ hx))
  obtain ⟨r,hr,hrad⟩ := Nat.exists_prime_and_dvd hj.ne'
  have hrj := Nat.le_of_dvd (by omega : 0 < j) hrad
  obtain ⟨t,ht,hte⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (cover ⟨r,by omega⟩ hr))
  change t.1 = r at hte
  have hc := List.all_eq_true.mp h t ht
  have hl : 2^r ≤ x := (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hrj).trans
    ((Nat.pow_le_pow_left hb j).trans_eq he.symm)
  simp only [hte,Bool.or_eq_true,decide_eq_true_eq,not_lt_of_ge hl,false_or,List.any_eq_true,
    Bool.and_eq_true,bne_iff_ne] at hc
  obtain ⟨d,hd,h0,h1⟩ := hc
  have hm := List.all_eq_true.mp (List.all_eq_true.mp moduli t ht) d hd
  simp only [hte,Bool.and_eq_true,decide_eq_true_eq] at hm
  let m := r*d+1
  have hp : m.Prime := (prime_iff hm.1).mp hm.2
  have heq : x^d = (b^(j/r))^(m-1) := by
    unfold m
    rw [he,Nat.add_sub_cancel,← pow_mul,← pow_mul,← mul_assoc,Nat.div_mul_cancel hrad]
  have hmod : (x%m)^d % m = (b^(j/r))^(m-1) % m := by rw [← Nat.pow_mod,heq]
  by_cases hp0 : m ∣ b^(j/r)
  · exact h0 (hmod.trans (Nat.mod_eq_zero_of_dvd
      (hp0.trans (dvd_pow_self _ (by have := hp.two_le; omega : m-1 ≠ 0)))))
  have hp1 := Nat.ModEq.pow_card_sub_one_eq_one hp
    (hp.coprime_iff_not_dvd.mpr hp0).symm
  exact h1 (hmod.trans (Eq.trans hp1 (Nat.mod_eq_of_lt hp.one_lt)))

private theorem first_sound {i q : ℕ} (h : first 97 i = true)
    (hl : 97 < q) (hu : q ≤ 97+i) : row q (lookup q) = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [first,Bool.and_eq_true] at h
    by_cases he : q = 97+i+1
    · rw [he]; exact h.2
    · exact ih h.1 (by omega)

private theorem earlier (n : ℕ) (hn : 0 < n) (hu : n ≤ 62500) : lookup n = a n :=
  (A211384Pairs.prefix_exact n hn hu).1

private theorem seed_eq {i : ℕ} (hi : i ≤ 125) : seed i = a (62500+500*i) := by
  have cut (m : ℕ) (hm : i ≤ m) (h : A211384Certificate.sequence hint lookup seed 0 m = true) :
      A211384Certificate.sequence hint lookup seed 0 i = true := by
    induction m with
    | zero => rwa [show i = 0 by omega]
    | succ m ih =>
      by_cases he : i = m+1
      · rwa [he]
      rw [A211384Certificate.sequence,Bool.and_eq_true] at h
      exact ih (by omega) h.1
  exact (sequence_sound earlier (seed_zero.trans (earlier _ (by decide) le_rfl))
    hi (cut 125 hi segment25)).1

private theorem scan_sound {i k : ℕ} (hi : i < 125) (hk : k ≤ 500)
    (h : scan (62500+500*i) (seed i) k ≠ 0) :
    scan (62500+500*i) (seed i) k = a (62500+500*i+k) ∧
    ∀ q, 62500+500*i < q → q ≤ 62500+500*i+k → row q (a q) = true := by
  induction k with
  | zero => exact ⟨seed_eq hi.le,by intros; omega⟩
  | succ k ih =>
    rw [scan] at h ⊢
    split at h
    · next hc =>
      rw [if_pos hc]
      simp only [Bool.and_eq_true,bne_iff_ne] at hc
      obtain ⟨⟨hv,ht⟩,hr⟩ := hc
      obtain ⟨he,hold⟩ := ih (by omega) hv
      have hm := modulus_eq (by omega) (by omega) (fun d hd => earlier d
        (Nat.pos_of_mem_properDivisors hd) (by
          obtain ⟨⟨k,hk⟩,hdlt⟩ := Nat.mem_properDivisors.mp hd
          have hk2 : 2 ≤ k := by
            by_contra! h
            have := Nat.mul_le_mul_left d (show k ≤ 1 by omega)
            omega
          have := Nat.mul_le_mul_left d hk2
          omega)) ht
      have heq : (scan (62500+500*i) (seed i) k /
          modulus hint lookup (62500+500*i+k+1) 17 (62500+500*i+k+1)+1) *
          modulus hint lookup (62500+500*i+k+1) 17 (62500+500*i+k+1) =
          a (62500+500*i+k+1) := by
        rw [hm,he,recurrence (62500+500*i+k+1) (by omega),Nat.add_sub_cancel]
      refine ⟨heq,fun q hq hq' => ?_⟩
      by_cases he' : q = 62500+500*i+k+1
      · rw [he',← heq]; exact hr
      · exact hold q hq (by omega)
    · contradiction

private theorem last_sound {i q : ℕ} (hi : i ≤ 125) (h : last 0 i = true)
    (hl : 62500 < q) (hu : q ≤ 62500+500*i) : row q (a q) = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [last,Bool.and_eq_true,zero_add,bne_iff_ne] at h
    rcases le_or_gt q (62500+500*i) with hq|hq
    · exact ih (by omega) h.1 hq
    exact (scan_sound (i:=i) hi (by decide : 500 ≤ 500) h.2).2 q hq (by omega)

theorem no_power {q b j : ℕ} (hq : q.Prime) (hl : 97 < q) (hu : q ≤ 125000)
    (hb : 1 < b) (hj : 1 < j) : a q ≠ b^j := by
  have hr : row q (a q) = true := by
    by_cases h : q ≤ 62500
    · rw [← earlier _ hq.pos h]
      exact first_sound first32 hl h
    exact last_sound le_rfl last32 (by omega) hu
  have hp := (prime_iff (show q ≤ 250000 by omega)).mpr hq
  simp only [row,hp,Bool.not_true,Bool.false_or] at hr
  have hmax : a 125000 < 2^330 := by rw [← A211384Pairs.checked.1]; decide +kernel
  exact good_sound hr ((A211384Prefix.increasing.monotone hu).trans_lt hmax) hb hj

/-- No two odd prime divisors through 125000 can occur in an index
whose term is a prime power, even for arbitrarily large indices. -/
theorem unique {n p q : ℕ} (hn : IsPrimePow (a n)) (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hdp : p ∣ n) (hdq : q ∣ n) : 125000 < q := by
  by_contra! hu
  by_cases hq' : q ≤ 97
  · exact hpq.ne (A211384Prefix.unique_small_odd hn hp hq hp3 (by omega) hdp hdq
      (by omega) (by omega))
  obtain ⟨r,k,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hn
  have hdp' := term_dvd hdp
  have hdq' := term_dvd hdq
  rw [← he] at hdp' hdq'
  obtain ⟨u,_,hu'⟩ := (Nat.dvd_prime_pow hr).mp hdp'
  obtain ⟨v,_,hv'⟩ := (Nat.dvd_prime_pow hr).mp hdq'
  have hu0 : 0 < u := by
    have h : p ≤ a p := A211384Prefix.increasing.id_le p
    by_contra! hx
    rw [show u = 0 by omega,pow_zero] at hu'
    omega
  have huv := (Nat.pow_lt_pow_iff_right hr.one_lt).mp
    (show r^u < r^v by rw [← hu',← hv']; exact A211384Prefix.increasing hpq)
  exact no_power hq (by omega) hu hr.one_lt (by omega) hv'

theorem mixed {n : ℕ} (hn : 1 < n) (h3 : ¬ 3 ∣ n)
    (hm : ¬ IsPrimePow n) (h : IsPrimePow (a n)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ 125000 < q ∧ 5*q ≤ n := by
  have ho : ¬ 2 ∣ n := fun he => hm ((A211384Prefix.even_index he h).symm ▸ Nat.prime_two.isPrimePow)
  have hall (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : 5 ≤ p := by
    have hp2 : ¬ 2 ∣ p := fun h => ho (h.trans hd)
    have hp3 : ¬ 3 ∣ p := fun h => h3 (h.trans hd)
    have := hp.two_le
    omega
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn.ne'
  obtain ⟨q,hq,hqd,hneq⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ≠ p := by
    by_contra! hh
    have hsingle : n.primeFactors = {p} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩,?_⟩
      intro t ht
      obtain ⟨htp,htd,_⟩ := Nat.mem_primeFactors.mp ht
      exact hh t htp htd
    exact hm (isPrimePow_iff_card_primeFactors_eq_one.mpr (by rw [hsingle]; simp))
  have big (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hpd : p ∣ n) (hqd : q ∣ n) :
      125000 < q ∧ 5*q ≤ n := by
    have h5 := hall _ hp hpd
    have hd := ((Nat.coprime_primes hp hq).mpr hpq.ne).mul_dvd_of_dvd_of_dvd hpd hqd
    exact ⟨unique h hp hq (by omega) hpq hpd hqd,
      (Nat.mul_le_mul_right q h5).trans (Nat.le_of_dvd (by omega) hd)⟩
  rcases lt_or_gt_of_ne hneq with ht|ht
  · exact ⟨p,hp,hpd,big q p hq hp ht hqd hpd⟩
  · exact ⟨q,hq,hqd,big p q hp hq ht hpd hqd⟩

end A211384Powers
