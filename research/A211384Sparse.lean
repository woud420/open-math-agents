import A211384Prefix

/-!
# Counting prime powers of four by the doubling multiplier in A211384

Suppose p < q < 2p are odd primes with a(p)=4^i and a(q)=4^j.
The half-index of q lies before p, so the multiplier at q−1 is at least
(4^j−1)/(4^i−1), strictly greater than 4^(j−i). This gives an injective
labelling of all the qualifying exponents in each dyadic interval.

A multiplier bounded by p^d yields O(d log² N) exceptions through N.
The sum of inverse t-th powers over these primes converges for every
real t > 0.
-/

namespace A211384Sparse
open Finset OMA.S_oeis_a211384
open A211384Prefix (increasing)

/-- The first prime in a dyadic interval bounds the denominator of the
multiplier for every later prime in the same interval. -/
theorem gap {p q i j B : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hlt : p < q) (hu : q < 2*p)
    (hi : a p = 4^i) (hj : a q = 4^j)
    (hb : a (q-1) ≤ 4^B * a ((q-1)/2)) : i < j ∧ j < i+B := by
  have h₁ := OMA.A211384.prime_increment p hp3 hp
  have h₂ := OMA.A211384.prime_increment q (by omega) hq
  have h₃ := increasing hlt
  have hij : i < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp (by omega)
  have h₄ := increasing.monotone (by omega : (q-1)/2 ≤ p-1)
  refine ⟨hij,(Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp ?_⟩
  by_cases hz : B = 0
  · rw [hz,pow_zero,one_mul] at hb
    omega
  have h₅ := Nat.mul_le_mul_left (4^B) h₄
  have h₆ := Nat.pow_lt_pow_right (by decide : 1 < 4) (show 0 < B by omega)
  rw [pow_zero] at h₆
  rw [pow_add,mul_comm (4^i),← hi,h₁,Nat.mul_add,Nat.mul_one]
  omega

def hits (h : ℕ → ℕ) : Set ℕ :=
  {p | p.Prime ∧ 3 ≤ p ∧ (∃ j : ℕ, a p = 4^j) ∧
      a (p-1) ≤ 4^(h (Nat.log 2 p)) * a ((p-1)/2)}

private def exponent (p : ℕ) := Nat.log 4 (a p)

private theorem eq_exp {p : ℕ} {h : ℕ → ℕ} (hp : p ∈ hits h) : a p = 4^exponent p := by
  obtain ⟨j,hj⟩ := hp.2.2.1
  rw [exponent,hj,Nat.log_pow (by decide : 1 < 4)]

theorem interval {S : Finset ℕ} {h : ℕ → ℕ} (hs : ∀ p ∈ S, p ∈ hits h) (n : ℕ) :
    #(S.filter (fun p => Nat.log 2 p = n)) ≤ h n := by
  let T := S.filter (fun p => Nat.log 2 p = n)
  change #T ≤ h n
  by_cases hT : T.Nonempty
  · let x := T.min' hT
    have hx : x ∈ T := min'_mem _ hT
    have mem {p : ℕ} (hp : p ∈ T) : p ∈ hits h ∧ Nat.log 2 p = n :=
      ⟨hs _ (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
    have hm := (mem hx).1
    have hpos : 0 < h n := by
      have ha := hm.2.2.2
      have hx' := hm.2.1
      have hb := increasing (by omega : (x-1)/2 < x-1)
      by_contra! hzero
      rw [(mem hx).2,show h n = 0 by omega,pow_zero,one_mul] at ha
      omega
    have hg (p q : ℕ) (hp : p ∈ T) (hq : q ∈ T) (hlt : p < q) :
        exponent p < exponent q ∧ exponent q < exponent p + h n := by
      obtain ⟨hpm,hpn⟩ := mem hp
      obtain ⟨hqm,hqn⟩ := mem hq
      have h₁ := Nat.pow_log_le_self 2 hpm.1.ne_zero
      have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
      rw [hpn] at h₁
      rw [hqn,pow_succ'] at h₂
      have hb := hqm.2.2.2
      rw [hqn] at hb
      exact gap hpm.1 hqm.1 hpm.2.1 hlt (by omega) (eq_exp hpm) (eq_exp hqm) hb
    have hmap : Set.MapsTo exponent ↑T ↑(Ico (exponent x) (exponent x+h n)) := by
      intro p hp
      rcases (show x ≤ p from min'_le _ _ hp).eq_or_lt with he|ht
      · subst p
        exact mem_Ico.mpr ⟨le_rfl,by omega⟩
      obtain ⟨h₁,h₂⟩ := hg x p hx hp ht
      exact mem_Ico.mpr ⟨h₁.le,h₂⟩
    have hinj : Set.InjOn exponent ↑T := by
      intro p hp q hq he
      rcases lt_trichotomy p q with h|h|h
      · exact ((hg _ _ hp hq h).1.ne he).elim
      · exact h
      · exact ((hg _ _ hq hp h).1.ne he.symm).elim
    simpa using card_le_card_of_injOn _ hmap hinj
  rw [not_nonempty_iff_eq_empty.mp hT]
  simp

theorem count {N : ℕ} {S : Finset ℕ} {h : ℕ → ℕ}
    (hs : ∀ p ∈ S, p ∈ hits h) (hu : ∀ p ∈ S, p ≤ N) :
    #S ≤ ∑ n ∈ range (Nat.log 2 N + 1), h n := by
  have hm (p : ℕ) (hp : p ∈ S) : Nat.log 2 p ∈ range (Nat.log 2 N + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_monotone (hu p hp)))
  have he := sum_fiberwise_of_maps_to (g:=Nat.log 2) hm (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at he
  exact he ▸ sum_le_sum (fun n _ => interval hs n)

/-- The general dyadic estimate also controls weighted sums. -/
theorem summable {h : ℕ → ℕ} {P : Set ℕ} (hP : P ⊆ hits h)
    (t : ℝ) (ht : 0 < t)
    (hsum : Summable fun n : ℕ => (h n : ℝ) * ((2:ℝ)^(-t))^n) :
    Summable (fun p : P => (p.1:ℝ)^(-t)) := by
  classical
  let f (p : ℕ) := (p:ℝ)^(-t)
  change Summable (f ∘ (Subtype.val : P → ℕ))
  rw [summable_subtype_iff_indicator]
  let B (n : ℕ) := (h n : ℝ) * ((2:ℝ)^(-t))^n
  refine summable_of_sum_le (c:=∑' n, B n) ?_ ?_
  · intro p
    change 0 ≤ P.indicator f p
    by_cases hp : p ∈ P
    · rw [Set.indicator_of_mem hp]
      unfold f
      positivity
    rw [Set.indicator_of_notMem hp]
  intro U
  let S := U.filter (fun p => p ∈ P)
  have hm (p : ℕ) (hp : p ∈ S) : p ∈ hits h := hP (mem_filter.mp hp).2
  let J := S.image (Nat.log 2)
  have hmaps (p : ℕ) (hp : p ∈ S) : Nat.log 2 p ∈ J := mem_image_of_mem _ hp
  have he : ∑ p ∈ U, P.indicator f p = ∑ p ∈ S, f p := by
    unfold S
    rw [sum_filter]
    exact sum_congr rfl fun p _ => by simp only [Set.indicator]
  rw [he,← sum_fiberwise_of_maps_to hmaps f]
  refine le_trans ?_ (hsum.sum_le_tsum J (by intros; positivity))
  refine sum_le_sum fun n _ => ?_
  let T := S.filter (fun p => Nat.log 2 p = n)
  calc
    _ ≤ ∑ _p ∈ T, ((2:ℝ)^(-t))^n := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp',hpn⟩ := mem_filter.mp hp
      have h₀ := Nat.pow_log_le_self 2 (hm _ hp').1.ne_zero
      rw [hpn] at h₀
      rw [← Real.rpow_mul_natCast (by norm_num),mul_comm (-t),
        Real.rpow_natCast_mul (by norm_num)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast h₀) (by linarith)
    _ ≤ (h n : ℝ) * ((2:ℝ)^(-t))^n := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast interval hm n) (by positivity)

/-- The coefficient C and degree d are arbitrary natural numbers. -/
def polynomial (C d : ℕ) : Set ℕ :=
  {p | p.Prime ∧ 3 ≤ p ∧ (∃ j : ℕ, a p = 4^j) ∧
      a (p-1) ≤ C * p^d * a ((p-1)/2)}

private def budget (C d n : ℕ) := Nat.log 4 C + 1 + (d*(n+1)+1)/2

private theorem polynomial_subset (C d : ℕ) : polynomial C d ⊆ hits (budget C d) := by
  intro p hp
  obtain ⟨h1,h2,h3,h4⟩ := hp
  refine ⟨h1,h2,h3,h4.trans (Nat.mul_le_mul_right _ ?_)⟩
  unfold budget
  rw [pow_add]
  refine Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide : 1 < 4) C).le ?_
  have hb := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le d
  rw [← pow_mul, mul_comm _ d,Nat.succ_eq_add_one] at hb
  refine hb.trans ?_
  rw [show 4 = (2:ℕ)^2 by decide,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem polynomial_count {C d N : ℕ} {S : Finset ℕ} (hs : ∀ p ∈ S, p ∈ polynomial C d)
    (hu : ∀ p ∈ S, p ≤ N) :
    let L := Nat.log 2 N + 1
    4 * #S ≤ (4*(Nat.log 4 C + 1)+2)*L + d*L*(L+1) := by
  have hsum (L : ℕ) : 4 * ∑ n ∈ range L, budget C d n ≤
      (4*(Nat.log 4 C + 1)+2)*L + d*L*(L+1) := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ,mul_add]
      have h₁ : 4 * budget C d L ≤ 4*(Nat.log 4 C + 1)+2 + 2*(d*(L+1)) := by
        unfold budget
        omega
      exact (Nat.add_le_add ih h₁).trans (le_of_eq (by ring))
  exact (Nat.mul_le_mul_left _ (count (fun p hp => polynomial_subset C d (hs p hp)) hu)).trans
    (hsum _)

theorem polynomial_summable (C d : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun p : polynomial C d => (p.1:ℝ)^(-t)) := by
  let r := (2:ℝ)^(-t)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h₀ := summable_geometric_of_lt_one hr hr'
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖r‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg hr])
  apply summable (polynomial_subset C d) t ht
  refine Summable.of_nonneg_of_le (by intros; positivity) ?_
    ((h₀.mul_left ((Nat.log 4 C : ℝ) + 2 + d)).add (h₁.mul_left (d:ℝ)))
  intro n
  change (budget C d n : ℝ) * r^n ≤ _ * r^n + (d:ℝ)*((n:ℝ)^1 * r^n)
  rw [pow_one,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : budget C d n ≤ Nat.log 4 C + 2 + d + d*n := by
    unfold budget
    rw [mul_add,mul_one]
    omega
  exact_mod_cast h

end A211384Sparse
