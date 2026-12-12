import OMAReductions.R_oeis_a211384_R1_H1_R1
import Mathlib

/-!
# Bounding exponents in the greedy divisibility sequence A211384

This uses the Left to Solve recurrence and divisibility lemmas at revision
399367a70921e6fe29da1977f4b5a033a50376c0. The sequence is due to J. Lowell.

At an even index n, first take a(n/2). For each odd prime p dividing n
the remaining cost is at most a(n/p) / a(n/(2p)). These quotients telescope
along chains of primes with successive ratios at least two. The chain starts
below 541 have total inverse 4/3-power at most 0.855. Two telescoping sums
over the reduced residue classes modulo six bound the rest by 0.125.

The conclusion is 64 j³ ≤ n⁴ whenever a(n) = 4ʲ. At prime indices we can
therefore rule out a power using only a divisor of a single earlier term.

At all indices where the exponent is a powerful number times a bounded
cofactor, the sum of n^(-t) converges for every t > 2/3. This includes
all exponents of the form u^m with m ≥ 2. The proof writes the powerful
part as x²y³ and uses strict growth of the sequence to count each possible
triple of factors at most once.
-/

namespace A211384Sharp
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open Finset Real

private theorem pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : 3 ≤ n
    · rw [recurrence n ht]
      apply Nat.mul_pos (Nat.succ_pos _)
      apply Nat.pos_of_ne_zero
      apply Finset.lcm_ne_zero_iff.mpr
      intro d hd
      exact (ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_mem_properDivisors hd)).ne'
    · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
      all_goals decide

theorem increasing : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : 3 ≤ n+1
  · have hm : 0 < (n+1).properDivisors.lcm a := by
      apply Nat.pos_of_ne_zero
      apply Finset.lcm_ne_zero_iff.mpr
      exact fun d hd => (pos d (Nat.pos_of_mem_properDivisors hd)).ne'
    rw [recurrence _ hn,Nat.add_sub_cancel, Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ hm
  · have h : n ≤ 1 := by omega
    interval_cases n <;> decide

/-- The term at n/2 already accounts for a(n/(2p)) at every odd prime p dividing n. -/
def extra (n p : ℕ) := a (n/p) / a (n/p/2)

private theorem both {p n : ℕ} (he : 2 ∣ n) (hp : p.Prime) (hp2 : 2 < p)
    (hd : p ∣ n) : 2 ∣ n/p ∧ p ∣ n/2 := by
  have hcop := Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))
  have hu := hcop.mul_dvd_of_dvd_of_dvd he hd
  constructor
  · obtain ⟨t,ht⟩ := hu
    rw [ht,show 2*p*t = p*(2*t) by ring,Nat.mul_div_cancel_left _ hp.pos]
    exact dvd_mul_right ..
  · obtain ⟨t,ht⟩ := hu
    rw [ht,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact dvd_mul_right ..

private theorem extra_eq {n p : ℕ} (he : 2 ∣ n) (hp : p.Prime)
    (hp2 : 2 < p) (hd : p ∣ n) :
    extra n p * a (n/p/2) = a (n/p) :=
  Nat.div_mul_cancel (term_dvd (Nat.div_dvd_of_dvd (both he hp hp2 hd).1))

private theorem extra_pos {n p : ℕ} (hn : 0 < n) (he : 2 ∣ n)
    (hp : p.Prime) (hp2 : 2 < p) (hd : p ∣ n) : 0 < extra n p := by
  have hh := pos _ (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos)
  rw [← extra_eq he hp hp2 hd] at hh
  exact Nat.pos_of_mul_pos_right hh

/-- For q ≥ 2p the contribution of q fits below the denominator at p.
Thus each chain costs at most one term, even if some primes are absent. -/
private theorem chain_bound {n : ℕ} (hn : 0 < n) (he : 2 ∣ n)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 < p ∧ p ∣ n)
    (hsep : ∀ p ∈ s, ∀ q ∈ s, p < q → 2*p ≤ q)
    (b : ℕ) (hb : 0 < b) (hbs : ∀ p ∈ s, b ≤ p) (hbn : b ≤ n) :
    ∏ p ∈ s, extra n p ≤ a (n/b) := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let p := s.min' h
      have hp : p ∈ s := min'_mem _ h
      obtain ⟨hp',hp2,hd⟩ := hs p hp
      have hsub := Finset.erase_subset p s
      have hbig : 2*p ≤ n := Nat.le_of_dvd hn (by
        have ht := (Nat.coprime_two_left.mpr (hp'.odd_of_ne_two (by omega))).mul_dvd_of_dvd_of_dvd he hd
        exact ht)
      have ht := ih (s.erase p) (erase_ssubset hp) (fun q hq => hs q (hsub hq))
        (fun u hu v hv => hsep u (hsub hu) v (hsub hv)) (2*p) (by omega) (by
          intro q hq
          have hq' : p ≤ q := s.min'_le _ (hsub hq)
          exact hsep p hp q (hsub hq) (lt_of_le_of_ne hq' (mem_erase.mp hq).1.symm)) hbig
      rw [mul_comm 2 p,← Nat.div_div_eq_div_mul] at ht
      rw [← Finset.mul_prod_erase _ _ hp]
      refine (Nat.mul_le_mul_left _ ht).trans ?_
      rw [extra_eq he hp' hp2 hd]
      exact increasing.monotone (Nat.div_le_div_left (hbs p hp) hb)
    · rw [not_nonempty_iff_eq_empty.mp h,prod_empty]
      exact pos _ (Nat.div_pos hbn hb)

/-- Labels for the doubling chains on odd primes below 541. Larger primes stand alone. -/
def label (p : ℕ) : ℕ :=
  match p with
  | 7 | 17 | 37 | 79 | 163 | 331 => 3
  | 11 | 23 | 47 | 97 | 197 | 397 => 5
  | 29 | 59 | 127 | 257 | 521 => 13
  | 41 | 83 | 167 | 337 => 19
  | 67 | 137 | 277 => 31
  | 89 | 179 | 359 => 43
  | 107 | 227 | 457 => 53
  | 131 | 263 => 61
  | 149 | 307 => 71
  | 151 | 311 => 73
  | 211 | 431 => 101
  | 223 | 449 => 103
  | 229 | 461 => 109
  | 233 | 467 => 113
  | 281 => 139
  | 317 => 157
  | 347 => 173
  | 367 => 181
  | 383 => 191
  | 389 => 193
  | 401 => 199
  | 479 => 239
  | 487 => 241
  | 503 => 251
  | _ => p

def starts : Finset ℕ := [2,3,5,13,19,31,43,53,61,71,73,101,103,109,113,139,157,173,181,191,193,199,239,241,251,269,271,283,293,313,349,353,373,379,409,419,421,433,439,443,463,491,499,509,523].toFinset

private theorem large_label (p : ℕ) (hp : 541 ≤ p) : label p = p := by
  unfold label
  split <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem labels : ∀ p : Fin 541, p.val.Prime → 2 < p.val →
    2 < label p.val ∧ label p.val ≤ p.val ∧ label p.val ∈ starts ∧
    ∀ q : Fin 541, q.val.Prime → p.val < q.val → label p.val = label q.val →
      2*p.val ≤ q.val := by decide +kernel

private theorem label_spec {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    2 < label p ∧ label p ≤ p ∧ (label p ∈ starts ∨ 541 ≤ label p ∧ (label p).Prime) := by
  by_cases h : 541 ≤ p
  · rw [large_label p h]
    exact ⟨hp2,le_rfl,Or.inr ⟨h,hp⟩⟩
  obtain ⟨h₁,h₂,h₃,_⟩ := labels ⟨p,by omega⟩ hp hp2
  exact ⟨h₁,h₂,Or.inl h₃⟩

private theorem separated {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime)
    (hlt : p < q) (heq : label p = label q) : 2*p ≤ q := by
  have hle := (label_spec hp hp2).2.1
  have ht : q < 541 := by
    by_contra! h
    rw [large_label q h] at heq
    omega
  exact (labels ⟨p,by omega⟩ hp hp2).2.2.2 ⟨q,ht⟩ hq hlt heq

private def odds (n : ℕ) := n.primeFactors.erase 2
private def costs (n : ℕ) := if 2 ∣ n then insert 2 ((odds n).image label) else n.primeFactors

private theorem odd_spec {n p : ℕ} (hp : p ∈ odds n) :
    p.Prime ∧ 2 < p ∧ p ∣ n := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hm
  exact ⟨hpr,lt_of_le_of_ne hpr.two_le hne.symm,Nat.dvd_of_mem_primeFactors hm⟩

private theorem cost_spec {n p : ℕ} (hn : 0 < n) (hp : p ∈ costs n) :
    2 ≤ p ∧ p ≤ n := by
  unfold costs at hp
  split at hp
  · rcases mem_insert.mp hp with h|h
    · have := Nat.le_of_dvd hn (by assumption : 2 ∣ n)
      omega
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨hq',hq2,hqd⟩ := odd_spec hq
    obtain ⟨h₁,h₂,_⟩ := label_spec hq' hq2
    exact ⟨h₁.le,h₂.trans (Nat.le_of_dvd hn hqd)⟩
  · exact ⟨(Nat.prime_of_mem_primeFactors hp).two_le, Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)⟩

private theorem chain_product {n : ℕ} (hn : 0 < n) (he : 2 ∣ n) :
    a (n/2) * ∏ p ∈ odds n, extra n p ≤ ∏ b ∈ costs n, a (n/b) := by
  have hnot : 2 ∉ (odds n).image label := by
    intro hm
    obtain ⟨p,hp,heq⟩ := mem_image.mp hm
    obtain ⟨hp',hp2,_⟩ := odd_spec hp
    have := (label_spec hp' hp2).1
    omega
  rw [costs, if_pos he, prod_insert hnot]
  refine Nat.mul_le_mul_left _ ?_
  rw [← prod_fiberwise_of_maps_to (g:=label) (t:=(odds n).image label)
    (fun p hp => mem_image_of_mem _ hp) (extra n)]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro b hb
  obtain ⟨hb2,hbn⟩ := cost_spec hn (p:=b) (by rw [costs,if_pos he]; exact mem_insert_of_mem hb)
  apply chain_bound hn he _ (fun _ hp => odd_spec (mem_filter.mp hp).1) _ b (by omega) _ hbn
  · intro p hp q hq hlt
    obtain ⟨hpm,hpe⟩ := mem_filter.mp hp
    obtain ⟨hqm,hqe⟩ := mem_filter.mp hq
    obtain ⟨hp',hp2,_⟩ := odd_spec hpm
    exact separated hp' hp2 (odd_spec hqm).1 hlt (hpe.trans hqe.symm)
  · intro p hp
    obtain ⟨hpm,hpe⟩ := mem_filter.mp hp
    obtain ⟨hp',hp2,_⟩ := odd_spec hpm
    rw [← hpe]
    exact (label_spec hp' hp2).2.1

private theorem lcm_dvd_of_cofactors {n b : ℕ} (h : ∀ p ∈ n.primeFactors, a (n/p) ∣ b)
    (hn : 0 < n) : n.properDivisors.lcm a ∣ b := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨c,hc⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
  have hc1 : c ≠ 1 := by rintro rfl; simp_all
  obtain ⟨p, hpr, t, ht⟩ := Nat.exists_prime_and_dvd hc1
  have heq : n = (d*t)*p := by rw [hc, ht]; ac_rfl
  have hpm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr,heq ▸ dvd_mul_left _ _,hn.ne'⟩
  refine dvd_trans (term_dvd ?_) (h p hpm)
  rw [heq, Nat.mul_div_cancel _ hpr.pos]
  exact dvd_mul_right _ _

private theorem lcm_le {n : ℕ} (hn : 0 < n) :
    n.properDivisors.lcm a ≤ ∏ p ∈ costs n, a (n/p) := by
  by_cases he : 2 ∣ n
  · have ht : 0 < a (n/2) * ∏ p ∈ odds n, extra n p := by
      apply Nat.mul_pos (pos _ (Nat.div_pos (Nat.le_of_dvd hn he) (by decide)))
      apply prod_pos
      intro p hp
      obtain ⟨hp',hp2,hpd⟩ := odd_spec hp
      exact extra_pos hn he hp' hp2 hpd
    refine le_trans (Nat.le_of_dvd ht (lcm_dvd_of_cofactors ?_ hn)) (chain_product hn he)
    intro p hp
    by_cases hp2 : p = 2
    · rw [hp2]; exact dvd_mul_right ..
    have ho : p ∈ odds n := mem_erase.mpr ⟨hp2,hp⟩
    obtain ⟨hp',h2,hpd⟩ := odd_spec ho
    rw [← extra_eq he hp' h2 hpd, mul_comm (extra n p)]
    apply Nat.mul_dvd_mul _ (dvd_prod_of_mem _ ho)
    apply term_dvd
    rw [Nat.div_div_eq_div_mul, mul_comm p 2, ← Nat.div_div_eq_div_mul]
    exact Nat.div_dvd_of_dvd (both he hp' h2 hpd).2
  · rw [costs, if_neg he]
    refine Nat.le_of_dvd (prod_pos ?_) (lcm_dvd_of_cofactors (fun _ hp => dvd_prod_of_mem _ hp) hn)
    intro p hp
    exact pos _ (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))
      (Nat.prime_of_mem_primeFactors hp).pos)

private theorem step (n : ℕ) (hn : 3 ≤ n) :
    a n ≤ a (n-1) + ∏ p ∈ costs n, a (n/p) := by
  rw [recurrence n hn, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (lcm_le (by omega))

noncomputable def root (n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)
noncomputable def weight (n : ℕ) : ℝ := n * root n
noncomputable def mass (n : ℕ) : ℝ := (weight n)⁻¹

private theorem root_cube (n : ℕ) : root n ^ 3 = n := by
  rw [root, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem root_pos {n : ℕ} (hn : 0 < n) : 0 < root n := by
  unfold root; positivity

private theorem root_mono : Monotone root :=
  fun _ _ h => Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

private theorem mass_nn (p : ℕ) : 0 ≤ mass p := by
  unfold mass weight root; positivity

private theorem weight_cube (n : ℕ) : weight n ^ 3 = (n:ℝ)^4 := by
  rw [weight,mul_pow,root_cube]; ring

private theorem mass_upper {p : ℕ} (hp : 0 < p) (x : ℝ)
    (hx : 0 < x) (h : 1 ≤ x^3 * (p:ℝ)^4) : mass p ≤ x := by
  have hw : 0 < weight p := by unfold weight root; positivity
  rw [mass,inv_le_iff_one_le_mul₀ hw]
  by_contra! hl
  have ht := pow_lt_pow_left₀ hl (mul_nonneg hx.le hw.le) (by decide : 3 ≠ 0)
  rw [mul_pow,weight_cube,one_pow] at ht
  exact h.not_gt ht

private theorem root_lower {p : ℕ} {x : ℝ} (h : x^3 ≤ p) : x ≤ root p := by
  by_contra! hl
  have ht := pow_lt_pow_left₀ hl (by unfold root; positivity) (by decide : 3 ≠ 0)
  rw [root_cube] at ht
  exact h.not_gt ht

/-- A step of length six, summed separately for the two reduced classes modulo six. -/
private theorem gap {p : ℕ} (hp : 7 ≤ p) :
    mass p + 1/(2*root p) ≤ 1/(2*root (p-6)) := by
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  have ht : ((p-6:ℕ):ℝ) = (p:ℝ)-6 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hx := root_pos (show 0 < p by omega)
  have hy := root_pos (show 0 < p-6 by omega)
  have hw : ((p:ℝ)+2)*root (p-6) ≤ p*root p := by
    by_contra! hl
    have h := pow_lt_pow_left₀ hl (by positivity) (by decide : 3 ≠ 0)
    rw [mul_pow,mul_pow,root_cube,root_cube,ht] at h
    nlinarith [sq_nonneg (p:ℝ)]
  unfold mass weight
  rw [← one_div]
  field_simp
  linarith

private theorem tail (s : Finset ℕ) (b r : ℕ) (hb : 1 ≤ b)
    (hs : ∀ p ∈ s, b+6 ≤ p ∧ p%6 = r) :
    ∑ p ∈ s, mass p ≤ 1/(2*root b) := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · let p := s.min' hn
      have hp : p ∈ s := min'_mem _ hn
      obtain ⟨hbp,hodd⟩ := hs p hp
      have hr := ih (s.erase p) (erase_ssubset hp) p (by omega) (by
        intro q hq
        obtain ⟨hne,hqs⟩ := mem_erase.mp hq
        have hle : p ≤ q := s.min'_le _ hqs
        have := (hs q hqs).2
        omega)
      rw [← Finset.add_sum_erase s mass hp]
      apply ((add_le_add_right hr _).trans (gap (p := p) (by omega))).trans
      exact one_div_le_one_div_of_le (mul_pos (by norm_num) (root_pos hb))
        (mul_le_mul_of_nonneg_left (root_mono (by omega)) (by norm_num))
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
      have := root_pos hb
      positivity

private theorem large_primes (s : Finset ℕ) (b : ℕ) (hb : 1 ≤ b)
    (hs : ∀ p ∈ s, b+6 ≤ p ∧ p.Prime) :
    ∑ p ∈ s, mass p ≤ 1/root b := by
  have hres (p : ℕ) (hp : p ∈ s) : p%6 = 1 ∨ p%6 = 5 := by
    obtain ⟨hbp,hp'⟩ := hs p hp
    have h₂ := hp'.odd_of_ne_two (by omega)
    have h₃ : ¬ 3 ∣ p := by
      intro h
      rcases (Nat.dvd_prime hp').mp h with h|h <;> omega
    obtain ⟨t,ht⟩ := h₂
    omega
  rw [← sum_filter_add_sum_filter_not _ (fun p => p%6 = 1)]
  have hp := root_pos hb
  rw [show 1/root b = 1/(2*root b) + 1/(2*root b) by field_simp; ring]
  apply add_le_add
  · apply tail _ b 1 hb
    intro p hp
    obtain ⟨hm,hr⟩ := mem_filter.mp hp
    exact ⟨(hs p hm).1,hr⟩
  · apply tail _ b 5 hb
    intro p hp
    obtain ⟨hm,hr⟩ := mem_filter.mp hp
    exact ⟨(hs p hm).1,(hres p hm).resolve_left hr⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem even_initial : ∑ p ∈ ([2,3,5,13,19,31,43,53,61,71,73,101,103,109,113,139,157,173,181,191,193,199,239,241,251,269,271,283,293,313,349,353,373,379,409,419,421,433,439,443,463,491,499,509,523].toFinset : Finset ℕ), mass p ≤ 855/1000 := by
  simp only [List.toFinset_cons, List.toFinset_nil]
  rw [Finset.sum_insert (by decide)]
  have h2 := mass_upper (p:=2) (by decide) (39686/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h3 := mass_upper (p:=3) (by decide) (23113/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h5 := mass_upper (p:=5) (by decide) (11697/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h13 := mass_upper (p:=13) (by decide) (3272/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h19 := mass_upper (p:=19) (by decide) (1973/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h31 := mass_upper (p:=31) (by decide) (1027/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h43 := mass_upper (p:=43) (by decide) (664/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h53 := mass_upper (p:=53) (by decide) (503/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h61 := mass_upper (p:=61) (by decide) (417/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h71 := mass_upper (p:=71) (by decide) (341/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h73 := mass_upper (p:=73) (by decide) (328/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h101 := mass_upper (p:=101) (by decide) (213/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h103 := mass_upper (p:=103) (by decide) (208/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h109 := mass_upper (p:=109) (by decide) (193/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h113 := mass_upper (p:=113) (by decide) (184/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h139 := mass_upper (p:=139) (by decide) (139/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h157 := mass_upper (p:=157) (by decide) (119/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h173 := mass_upper (p:=173) (by decide) (104/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h181 := mass_upper (p:=181) (by decide) (98/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h191 := mass_upper (p:=191) (by decide) (91/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h193 := mass_upper (p:=193) (by decide) (90/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h199 := mass_upper (p:=199) (by decide) (87/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h239 := mass_upper (p:=239) (by decide) (68/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h241 := mass_upper (p:=241) (by decide) (67/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h251 := mass_upper (p:=251) (by decide) (64/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h269 := mass_upper (p:=269) (by decide) (58/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h271 := mass_upper (p:=271) (by decide) (58/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h283 := mass_upper (p:=283) (by decide) (54/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h293 := mass_upper (p:=293) (by decide) (52/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h313 := mass_upper (p:=313) (by decide) (48/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h349 := mass_upper (p:=349) (by decide) (41/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h353 := mass_upper (p:=353) (by decide) (41/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h373 := mass_upper (p:=373) (by decide) (38/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h379 := mass_upper (p:=379) (by decide) (37/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h409 := mass_upper (p:=409) (by decide) (33/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h419 := mass_upper (p:=419) (by decide) (32/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h421 := mass_upper (p:=421) (by decide) (32/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h433 := mass_upper (p:=433) (by decide) (31/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h439 := mass_upper (p:=439) (by decide) (30/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h443 := mass_upper (p:=443) (by decide) (30/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h463 := mass_upper (p:=463) (by decide) (28/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h491 := mass_upper (p:=491) (by decide) (26/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h499 := mass_upper (p:=499) (by decide) (26/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h509 := mass_upper (p:=509) (by decide) (25/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h523 := mass_upper (p:=523) (by decide) (24/100000) (by norm_num) (by norm_num)
  rw [sum_empty]
  linarith

private theorem odd_initial : ∑ p ∈ ([3,5,7,11,13,17,19,23,29].toFinset : Finset ℕ), mass p ≤ 566/1000 := by
  simp only [List.toFinset_cons, List.toFinset_nil]
  rw [Finset.sum_insert (by decide)]
  have h3 := mass_upper (p:=3) (by decide) (23113/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h5 := mass_upper (p:=5) (by decide) (11697/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h7 := mass_upper (p:=7) (by decide) (7468/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h11 := mass_upper (p:=11) (by decide) (4088/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h13 := mass_upper (p:=13) (by decide) (3272/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h17 := mass_upper (p:=17) (by decide) (2288/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h19 := mass_upper (p:=19) (by decide) (1973/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h23 := mass_upper (p:=23) (by decide) (1529/100000) (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide)]
  have h29 := mass_upper (p:=29) (by decide) (1123/100000) (by norm_num) (by norm_num)
  rw [sum_empty]
  linarith

private theorem odd_budget (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    ∑ p ∈ s, mass p ≤ 92/100 := by
  have ht := large_primes (s.filter (fun p => ¬ p < 31)) 25 (by omega) (by
    intro p hp
    obtain ⟨hm,hr⟩ := mem_filter.mp hp
    exact ⟨by omega,(hs p hm).1⟩)
  have hh : 1/root 25 ≤ 35/100 := by
    rw [div_le_iff₀ (root_pos (by decide))]
    linarith [root_lower (p:=25) (x:=20/7) (by norm_num)]
  have hsub : s.filter (fun p => p < 31) ⊆ ([3,5,7,11,13,17,19,23,29].toFinset : Finset ℕ) := by
    intro p hp
    obtain ⟨hm,hr⟩ := mem_filter.mp hp
    have h : ∀ p : Fin 31, p.val.Prime → 2 < p.val →
        p.val ∈ ([3,5,7,11,13,17,19,23,29].toFinset : Finset ℕ) := by decide
    exact h ⟨p,hr⟩ (hs p hm).1 (hs p hm).2
  have hsum := (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => mass_nn i)).trans odd_initial
  rw [← sum_filter_add_sum_filter_not _ (fun p => p < 31)]
  linarith

private theorem total_mass {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ costs n, mass p) ≤ if 541 ≤ n then 98/100 else 92/100 := by
  by_cases he : 2 ∣ n
  · have hsmall := sum_le_sum_of_subset_of_nonneg
      (show (costs n).filter (fun b => b ∈ starts) ⊆ starts from fun p hp => (mem_filter.mp hp).2)
      (f:=mass) (fun i _ _ => mass_nn i)
    have hstart : ∑ p ∈ starts, mass p ≤ 855/1000 := even_initial
    have hh (p : ℕ) (hp : p ∈ (costs n).filter (fun b => ¬ b ∈ starts)) :
        541 ≤ p ∧ p.Prime := by
      obtain ⟨hm,hr⟩ := mem_filter.mp hp
      rw [costs, if_pos he] at hm
      rcases mem_insert.mp hm with h|h
      · subst p; exact False.elim (hr (by decide))
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      obtain ⟨hq',hq2,_⟩ := odd_spec hq
      exact (label_spec hq' hq2).2.2.resolve_left hr
    rw [← sum_filter_add_sum_filter_not _ (fun b => b ∈ starts)]
    split
    · have ht := large_primes _ 535 (by decide) hh
      have hl : 1/root 535 ≤ 1/8 :=
        one_div_le_one_div_of_le (by norm_num) (root_lower (by norm_num))
      linarith
    · have hv : (costs n).filter (fun b => ¬ b ∈ starts) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        have := (hh p hp).1
        have := (cost_spec hn (mem_filter.mp hp).1).2
        omega
      rw [hv,sum_empty]
      linarith
  · have hu := odd_budget (costs n) (by
      intro p hp
      rw [costs,if_neg he] at hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by rintro rfl; exact he (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨hp',lt_of_le_of_ne hp'.two_le hp2.symm⟩)
    split <;> linarith

private theorem pack_one {n p : ℕ} (hn : 0 < n) (hp : p ∈ costs n) :
    weight (n/p) ≤ mass p * weight n := by
  obtain ⟨hp2,hpn⟩ := cost_spec hn hp
  have he : weight (p*(n/p)) = weight p * weight (n/p) := by
    unfold weight root
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hm : Monotone weight := fun i j h => by
    unfold weight
    exact mul_le_mul (by exact_mod_cast h) (root_mono h) (by unfold root; positivity)
      (by positivity)
  have hw : 0 < weight p := mul_pos (by exact_mod_cast (show 0 < p by omega))
    (root_pos (by omega))
  rw [mass,le_inv_mul_iff₀ hw,← he]
  exact hm (Nat.mul_div_le n p)

private theorem packing (n : ℕ) (hn : 25 ≤ n) :
    (∑ p ∈ costs n, weight (n/p)) + 4 ≤ weight n := by
  have hu := sum_le_sum (s:=costs n) (fun _ hp => pack_one (by omega : 0 < n) hp)
  rw [← sum_mul] at hu
  have hh := total_mass (by omega : 0 < n)
  have hl := root_lower (p:=n) (x:=2) (by
    have : (25:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hw : 2*(n:ℝ) ≤ weight n := by unfold weight; nlinarith
  have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ weight n by unfold weight root; positivity)
  split at hm
  · have : (541:ℝ) ≤ n := by exact_mod_cast (by assumption : 541 ≤ n)
    linarith
  · have : (25:ℝ) ≤ n := by exact_mod_cast hn
    linarith

noncomputable def budget (n : ℕ) := ⌊weight n / 2⌋₊ + if n = 2 then 1 else 0

private theorem budget_cast (n : ℕ) :
    (budget n : ℝ) ≤ weight n / 2 + if n = 2 then 1 else 0 := by
  unfold budget
  push_cast
  have hw : 0 ≤ weight n / 2 := by unfold weight root; positivity
  exact add_le_add_left (Nat.floor_le hw) _

private theorem prev (n : ℕ) (hn : 25 ≤ n) : budget (n-1)+1 ≤ budget n := by
  have hm : 2 ≤ root n := root_lower (by
    have : (25:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hh : ((n-1:ℕ):ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hw : weight (n-1) + 2 ≤ weight n := by
    unfold weight
    have hmul := mul_le_mul_of_nonneg_left (root_mono (show n-1 ≤ n by omega))
      (Nat.cast_nonneg (α := ℝ) (n-1))
    rw [hh] at hmul ⊢
    linarith
  simp only [budget, if_neg (show n-1 ≠ 2 by omega), if_neg (show n ≠ 2 by omega), add_zero]
  rw [← Nat.floor_add_one (by unfold weight root; positivity)]
  exact Nat.floor_mono (by linarith)

/-- A chain start need not divide n, but a start giving quotient 2 must itself
be the active prime. A later member of that chain would divide n/2 and be too large. -/
private theorem only_two {n p : ℕ} (hn : 25 ≤ n) (hp : p ∈ costs n)
    (h : n/p = 2) : p = n/2 := by
  suffices hd : p ∣ n by
    have := Nat.div_mul_cancel hd
    rw [h] at this
    omega
  unfold costs at hp
  split at hp
  · rename_i he
    rcases mem_insert.mp hp with h2|hm
    · rwa [h2]
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    obtain ⟨hq',hq2,hqd⟩ := odd_spec hq
    have hle := (label_spec hq' hq2).2.1
    have hqd2 := (both he hq' hq2 hqd).2
    have hlt := Nat.le_of_dvd (by omega : 0 < n/2) hqd2
    have h1 := (label_spec hq' hq2).1
    have hlt' := (Nat.div_lt_iff_lt_mul (show 0 < label q by omega)).mp (show n/label q < 3 by omega)
    obtain ⟨u,hu⟩ := hqd2
    have huf : u = 1 := by
      have h0 : 0 < u := Nat.pos_of_mul_pos_left (by omega : 0 < q*u)
      by_contra hne
      have : q*2 ≤ q*u := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [huf,mul_one] at hu
    by_cases heq : label q = q
    · rwa [heq]
    have hsep : 2 * label q ≤ q := by
      have hq541 : q < 541 := by
        by_contra! hbig
        exact heq (large_label q hbig)
      have hl : ∀ x : Fin 541, x.val.Prime → 2 < x.val → label x.val ≠ x.val →
          2 * label x.val ≤ x.val := by decide +kernel
      exact hl ⟨q,hq541⟩ hq' hq2 heq
    omega
  · exact Nat.dvd_of_mem_primeFactors hp

private theorem parts (n : ℕ) (hn : 25 ≤ n) :
    (∑ p ∈ costs n, budget (n/p)) + 1 ≤ budget n := by
  have hb : (∑ p ∈ costs n, if n/p = 2 then (1:ℝ) else 0) ≤ 1 := by
    apply le_trans (b := ∑ p ∈ costs n, if n/2 = p then (1:ℝ) else 0)
    · refine Finset.sum_le_sum (fun p hp => ?_)
      by_cases h : n/p = 2
      · simp [h, (only_two hn hp h).symm]
      · simp [h]; split <;> norm_num
    · rw [Finset.sum_ite_eq]; split <;> norm_num
  have hs := Finset.sum_le_sum (s := costs n) (fun p _ => budget_cast (n/p))
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hs
  unfold budget
  rw [if_neg (show n ≠ 2 by omega), add_zero]
  apply Nat.le_floor
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  unfold budget at hs
  linarith [packing n hn]

set_option maxRecDepth 6000 in
private theorem initial (n : ℕ) (hn : n < 25) : a n ≤ 2 ^ budget n := by
  have h : ∀ i : Fin 25, ∃ e : Fin 40, a i.val ≤ 2^(e.val + if i.val = 2 then 1 else 0)
      ∧ (2*e.val)^3 ≤ i.val^4 := by decide +kernel
  obtain ⟨e,ha,he⟩ := h ⟨n,hn⟩
  apply ha.trans
  apply Nat.pow_le_pow_right (by decide)
  unfold budget
  apply Nat.add_le_add_right
  apply Nat.le_floor
  have ht : ((2:ℝ)*e.val)^3 ≤ (n:ℝ)^4 := by exact_mod_cast he
  rw [← weight_cube] at ht
  by_contra! hl
  have hl' : weight n < 2*(e.val:ℝ) := by linarith
  exact ht.not_gt (pow_lt_pow_left₀ hl' (by unfold weight root; positivity) (by decide))

theorem growth (n : ℕ) : a n ≤ 2 ^ budget n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 25
    · exact initial n hn
    have hn' := le_of_not_gt hn
    have h1 := (ih (n-1) (by omega)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show budget (n-1) ≤ budget n - 1 from by
        have := prev n hn'
        omega))
    have h2 : (∏ p ∈ costs n, a (n/p)) ≤ 2 ^ (budget n - 1) := by
      have hprod : (∏ p ∈ costs n, a (n/p)) ≤
          ∏ p ∈ costs n, 2 ^ budget (n/p) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun p hp => ih _ (Nat.div_lt_self (by omega) (cost_spec (by omega : 0 < n) hp).1))
      rw [Finset.prod_pow_eq_pow_sum] at hprod
      exact hprod.trans (Nat.pow_le_pow_right (by decide) (by have := parts n hn'; omega))
    have hb : budget n - 1 + 1 = budget n := by have := prev n hn'; omega
    have hsum := Nat.add_le_add h1 h2
    rw [← Nat.mul_two, ← pow_succ, hb] at hsum
    exact (step n (by omega)).trans hsum

theorem exponent_bound {n j : ℕ} (h : a n = 4^j) : 64*j^3 ≤ n^4 := by
  have hn : n ≠ 2 := by
    rintro rfl
    have ht : a 2 = 3 := by decide
    cases j <;> simp [pow_succ] at h <;> omega
  have hb := growth n
  rw [h,show (4:ℕ)=2^2 by decide,← pow_mul] at hb
  have hl := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb
  have ht := budget_cast n
  rw [if_neg hn] at ht
  have hu : (4:ℝ)*j ≤ weight n := by
    have : (2:ℝ)*j ≤ budget n := by exact_mod_cast hl
    linarith
  have hs := pow_le_pow_left₀ (by positivity) hu 3
  rw [mul_pow,weight_cube] at hs
  have : (64:ℝ) * (j:ℝ)^3 ≤ (n:ℝ)^4 := by linarith
  exact_mod_cast this

/-- Combine multiplicative order and growth at a prime increment.
The modulus can be any factor of a term at an index dividing p-1. -/
theorem order_bound {p d m j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : d ∣ p-1) (hm : m ∣ a d) (hj : a p = 4^j) :
    let t := orderOf (4 : ZMod m)
    0 < t ∧ t ∣ j ∧ 64*t^3 ≤ p^4 := by
  have hu := OMA.A211384.prime_increment p hp3 hp
  have hdiv : m ∣ 4^j-1 := by
    rw [← hj,hu,Nat.add_sub_cancel]
    exact hm.trans (term_dvd hd)
  have he : 1 ≡ 4^j [MOD m] := (Nat.modEq_iff_dvd' (by omega)).mpr hdiv
  have horder : orderOf (4 : ZMod m) ∣ j := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    simpa using ((ZMod.natCast_eq_natCast_iff 1 (4^j) m).mpr he).symm
  have hj' : 0 < j := by
    by_contra! hz
    have : p ≤ a p := increasing.id_le p
    rw [show j=0 by omega,pow_zero] at hj
    omega
  refine ⟨Nat.pos_of_dvd_of_pos horder hj', horder, ?_⟩
  exact (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (Nat.le_of_dvd hj' horder) 3)).trans
    (exponent_bound hj)

theorem exclude {p d m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : d ∣ p-1) (hm : m ∣ a d)
    (test : orderOf (4 : ZMod m) = 0 ∨ p^4 < 64*orderOf (4 : ZMod m)^3) :
    ∀ j : ℕ, a p ≠ 4^j := by
  intro j hj
  obtain ⟨ht,_,hu⟩ := order_bound hp hp3 hd hm hj
  omega

/-- Every prime dividing a powerful integer divides it at least twice. -/
def Powerful (j : ℕ) := ∀ p : ℕ, p.Prime → p ∣ j → p^2 ∣ j

/-- Write a powerful positive integer as a square times a cube. -/
theorem powerful_shape {j : ℕ} (hj : 0 < j) (h : Powerful j) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ j = x^2*y^3 := by
  let m (p : ℕ) := j.factorization p
  let u (p : ℕ) := (m p - 3*(m p % 2))/2
  let v (p : ℕ) := m p % 2
  let X := ∏ p ∈ j.primeFactors, p ^ u p
  let Y := ∏ p ∈ j.primeFactors, p ^ v p
  have he : j = X^2*Y^3 := by
    unfold X Y
    rw [← prod_pow,← prod_pow,← prod_mul_distrib]
    refine (Nat.prod_primeFactors_pow_factorization hj.ne').trans ?_
    apply prod_congr rfl
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have h2 : 2 ≤ m p := (hp.pow_dvd_iff_le_factorization hj.ne').mp (h p hp hd)
    rw [← pow_mul,← pow_mul,← pow_add]
    congr 1
    change m p = u p *2 + v p*3
    unfold u v
    omega
  have hxy : 0 < X^2*Y^3 := he ▸ hj
  exact ⟨X,Y,by by_contra! hz; simp [show X = 0 by omega] at hxy,
    by by_contra! hz; simp [show Y = 0 by omega] at hxy,he⟩

theorem power_is_powerful {u m : ℕ} (hm : 2 ≤ m) : Powerful (u^m) := by
  intro p hp hd
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2).trans (pow_dvd_pow u hm)

noncomputable def twosum (s : ℝ) (z : ℕ × ℕ) :=
  (z.1:ℝ) ^ (-(2*s)) * (z.2:ℝ) ^ (-(3*s))

private theorem twosum_summable {s : ℝ} (hs : 1/2 < s) : Summable (twosum s) := by
  have h2 := Real.summable_nat_rpow.mpr (show -(2*s) < -1 by linarith)
  have h3 := Real.summable_nat_rpow.mpr (show -(3*s) < -1 by linarith)
  exact h2.mul_of_nonneg h3 (fun n => by positivity) (fun n => by positivity)

def Indices (B : ℕ) := {n : ℕ | ∃ j : ℕ, 0 < j ∧ a n = 4^j ∧
  ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ ∃ u : ℕ, Powerful u ∧ j = d*u}

private theorem encode {B : ℕ} (n : Indices B) :
    ∃ z : Fin B × ℕ × ℕ, 0 < z.2.1 ∧ 0 < z.2.2 ∧
      a n = 4^((z.1.val+1)*(z.2.1^2*z.2.2^3)) := by
  obtain ⟨j,hj,he,d,hd,hd',u,hu,rfl⟩ := n.property
  have hu' : 0 < u := Nat.pos_of_mul_pos_left hj
  obtain ⟨x,y,hx,hy,hxy⟩ := powerful_shape hu' hu
  refine ⟨(⟨d-1,by omega⟩,x,y),hx,hy,?_⟩
  change a n = 4^((d-1+1)*(x^2*y^3))
  rw [Nat.sub_add_cancel hd,← hxy,he]

private theorem compare_sums {n x y d : ℕ} {t : ℝ} (ht : 2/3 < t)
    (hx : 0 < x) (hy : 0 < y) (he : a n = 4^((d+1)*(x^2*y^3))) :
    (n:ℝ)^(-t) ≤ twosum (3*t/4) (x,y) := by
  let s := 3*t/4
  have hxy : (x^2*y^3)^3 ≤ n^4 := calc
    _ ≤ ((d+1)*(x^2*y^3))^3 :=
      Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos d)) 3
    _ ≤ 64*((d+1)*(x^2*y^3))^3 := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ n^4 := exponent_bound he
  have hh := Real.rpow_le_rpow_of_nonpos
    (by positivity : (0:ℝ) < ((x:ℝ)^2*(y:ℝ)^3)^3)
    (show ((x:ℝ)^2*(y:ℝ)^3)^3 ≤ (n:ℝ)^4 by exact_mod_cast hxy)
    (show -t/4 ≤ 0 by linarith)
  rw [← Real.rpow_natCast_mul (by positivity) 4,
      ← Real.rpow_natCast_mul (by positivity) 3] at hh
  rw [show (↑(4:ℕ):ℝ) * (-t/4) = -t by push_cast; ring,
      show (↑(3:ℕ):ℝ) * (-t/4) = -s by unfold s; push_cast; ring,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity) 2,
      ← Real.rpow_natCast_mul (by positivity) 3] at hh
  rw [show (↑(2:ℕ):ℝ) * -s = -(2*s) by push_cast; ring,
      show (↑(3:ℕ):ℝ) * -s = -(3*s) by push_cast; ring] at hh
  exact hh

/-- If the exponent is a powerful number times a bounded cofactor,
the sum of n^(-t) over all such indices converges for every t > 2/3. -/
theorem powerful_summable (B : ℕ) {t : ℝ} (ht : 2/3 < t) :
    Summable (fun n : Indices B => (n.val:ℝ)^(-t)) := by
  choose f hf using (fun n : Indices B => encode n)
  have hi : Function.Injective f := by
    intro n m he
    apply Subtype.ext
    apply increasing.injective
    have hn := (hf n).2.2
    rw [he] at hn
    exact hn.trans (hf m).2.2.symm
  let g := fun z : Fin B × ℕ × ℕ => twosum (3*t/4) z.2
  have hg : Summable g := by
    rw [summable_prod_of_nonneg (by intro i; unfold g twosum; positivity)]
    exact ⟨fun _ => twosum_summable (by linarith), summable_of_hasFiniteSupport (Set.toFinite _)⟩
  apply (hg.comp_injective hi).of_nonneg_of_le (fun _ => by positivity)
  intro n
  exact compare_sums ht (hf n).1 (hf n).2.1 (hf n).2.2

theorem perfect_power_summable {t : ℝ} (ht : 2/3 < t) :
    Summable (fun n : {n : ℕ | ∃ u m : ℕ, 0 < u ∧ 2 ≤ m ∧ a n = 4^(u^m)} =>
      (n.val:ℝ)^(-t)) := by
  let S := {n : ℕ | ∃ u m : ℕ, 0 < u ∧ 2 ≤ m ∧ a n = 4^(u^m)}
  have hs : S ⊆ Indices 1 := by
    intro n hn
    obtain ⟨u,m,hu,hm,he⟩ := hn
    exact ⟨u^m,pow_pos hu m,he,1,by decide,le_rfl,u^m,power_is_powerful hm,by simp⟩
  have hh := (powerful_summable 1 ht).comp_injective (Set.inclusion_injective hs)
  change Summable (fun n : S => (n.val:ℝ)^(-t)) at hh
  exact hh

/-- Quantitative bound on the number of indices with such exponents. -/
theorem powerful_count (B : ℕ) {t : ℝ} (ht : 2/3 < t) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ S : Finset ℕ, (∀ i ∈ S, i ≤ n ∧ i ∈ Indices B) →
      (#S:ℝ) ≤ C * (n:ℝ)^t := by
  let f := fun i : Indices B => (i.val:ℝ)^(-t)
  refine ⟨∑' i, f i,?_⟩
  intro n S hs
  have hf : Summable f := powerful_summable B ht
  let T := S.attach.image (fun i : S => (⟨i.val,(hs i.val i.property).2⟩ : Indices B))
  have hc : #T = #S := by
    unfold T
    rw [card_image_of_injective,card_attach]
    intro i j h
    exact Subtype.ext (congrArg (fun x : Indices B => x.val) h)
  have hsum : (∑ i ∈ T, f i) ≤ ∑' i, f i :=
    hf.sum_le_tsum T (fun _ _ => by unfold f; positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right hsum (by positivity : (0:ℝ) ≤ (n:ℝ)^t))
  have hone : (#S:ℝ) = ∑ _i ∈ T, (1:ℝ) := by simp [hc]
  rw [hone, sum_mul]
  refine sum_le_sum ?_
  intro i hi
  have hip : 0 < i.val := by
    obtain ⟨j,hj,he,_⟩ := i.property
    by_contra! h
    rw [show i.val = 0 by omega, show a 0 = 0 by decide] at he
    have := pow_pos (by decide : 0 < (4:ℕ)) j
    omega
  have hin : i.val ≤ n := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact (hs x.val x.property).1
  have hl : (i.val:ℝ)^t ≤ (n:ℝ)^t := Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast hin) (by linarith)
  unfold f
  rw [Real.rpow_neg (by positivity)]
  have hpos : 0 < (i.val:ℝ)^t := by positivity
  simpa [hpos.ne'] using (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hpos.le))

end A211384Sharp
