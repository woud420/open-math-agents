import A211384GrowthTripleSeeds

/-!
# Propagation of the doubling and tripling floors below a first strict decrease
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}


theorem triple_floor (he : ¬SmallDrop N) (hn : 1290 ≤ n) (hl : 3*n < N) :
    512*511*59 < mult 3 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hu : n ≤ 1664100
    · exact triple_seed hn hu
    have inherit (d v : ℕ) (hv : 0 < v) (hd : 1290 ≤ d) (hd' : d < n) (heq : n=d*v) :
        512*511*59 < mult 3 n := by
      have ht := ih d hd' hd (by omega)
      rw [heq] at hl ⊢
      exact ht.trans_le (small_mono he (.inr rfl) (by omega) hv (.inl rfl) hl)
    by_cases hp : n.Prime
    · have h₀ := ih (n-1) (by omega) (by omega) (by omega)
      have h₁ := Nat.mul_le_mul_right (a (n-1)) h₀
      rw [Nat.succ_mul,←mult_eq] at h₁
      have h₂ := increasing (show 3*(n-1)<3*n by omega)
      have h₃ := large_seed.trans_le (increasing.monotone (show 1000 ≤ n-1 by omega))
      have h₄ := OMA.A211384.prime_increment n (by omega) hp
      by_contra! hx
      have h₅ := Nat.mul_le_mul_right (a n) hx
      rw [←mult_eq] at h₅
      omega
    obtain ⟨d,⟨v,hv⟩,h₀,h₁⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2≤n)).mp hp
    have h₂ := Nat.pos_of_mul_pos_left (show 0<d*v by omega)
    have h₃ : v<n := by rw [hv]; simpa using Nat.mul_lt_mul_of_pos_right h₀ h₂
    by_cases ha : 1290 ≤ d
    · exact inherit d v h₂ ha h₁ hv
    exact inherit v d (by omega) (by
      by_contra! hh
      have := Nat.mul_le_mul (show d ≤ 1290 by omega) hh.le
      omega) h₃ (hv.trans (mul_comm ..))

theorem modulus_bound (hn : 250000 < n)
    (ha : ∀ q z : ℕ, q.Prime → q≠2 → n=q*z → z<500) :
    ∃ m, n=2*m ∧ M n ≤ 59*a m ∨ n.Prime := by
  by_cases hp : n.Prime
  · exact ⟨0,.inr hp⟩
  by_cases h : ∃ q : ℕ, q.Prime ∧ q∣n ∧ q≠2
  · obtain ⟨q,hq,⟨d,hd⟩,hne⟩ := h
    have hl := ha q d hq hne hd
    have hd₀ := Nat.pos_of_mul_pos_left (show 0<q*d by omega)
    have hq' : 500 ≤ q := by
      by_contra! hh
      have := Nat.mul_le_mul hh.le hl.le
      omega
    have h₂ : d=2^d.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd hd₀.ne'
      intro t ht htd
      by_contra ht'
      obtain ⟨s,hs⟩ := htd
      have hc := ha t (q*s) ht ht' (by rw [hd,hs,mul_left_comm q])
      have := Nat.le_mul_of_pos_right q (Nat.pos_of_mul_pos_left (show 0<t*s by omega))
      omega
    cases he : d.primeFactorsList.length with
    | zero =>
      rw [he,pow_zero] at h₂
      exact (hp (by rwa [hd,h₂,mul_one])).elim
    | succ k =>
      rw [he,pow_succ'] at h₂
      have ht : n=2*(2^k*q) := by rw [hd,h₂];ring
      have hc := (cover_pow_prime hq k).modulus (Nat.mul_pos (by positivity) hq.pos)
      have hb := pow_cap (r:=k) (by omega)
      have hb₀ := mult_lower (show 0 < 2^k by positivity) 2
      refine ⟨2^k*q,.inl ⟨ht,?_⟩⟩
      rw [ht]
      exact (Nat.le_of_dvd (Nat.mul_pos (by omega) (pos _ (by omega))) hc).trans
        (Nat.mul_le_mul_right _ hb)
  have h₂ : n=2^n.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro t ht htd
    exact Classical.byContradiction fun ht' => h ⟨t,ht,htd,ht'⟩
  cases he : n.primeFactorsList.length with
  | zero => rw [he,pow_zero] at h₂;omega
  | succ k =>
    rw [he] at h₂
    refine ⟨2^k,.inl ⟨h₂.trans (pow_succ' ..),?_⟩⟩
    rw [h₂]
    exact (power_modulus Nat.prime_two k).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem double_floor (he : ¬SmallDrop N) (hn : 500 ≤ n) (hl : 2*n < N) :
    512 ≤ mult 2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hu : n ≤ 250000
    · exact double_seed hn hu
    by_contra! h
    have h₀ := ih (n-1) (by omega) (by omega) (by omega)
    have h₁ := Nat.mul_le_mul_right (a (n-1)) h₀
    have h₂ := Nat.mul_le_mul_right (a n) (show mult 2 n ≤ 511 by omega)
    rw [←mult_eq] at h₁ h₂
    have h₃ := increasing (show 2*(n-1) < 2*n by omega)
    have ha : ∀ q z : ℕ, q.Prime → q≠2 → n=q*z → z<500 := by
      intro q z hq hr hz
      by_contra! hs
      have h₄ : z<n := by
        rw [hz]
        simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (show 0<z by omega)
      have h₅ := ih z h₄ hs (by omega)
      rw [hz,mul_comm q z] at h hl
      exact h.not_ge (h₅.trans (small_mono he (.inl rfl) (by omega) hq.pos
        (.inr (fun h => hr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm)) hl))
    obtain ⟨m,⟨hm,hb⟩|hp⟩ := modulus_bound (by omega) ha
    · have h₄ := greedy n (by omega)
      have h₅ := Nat.mul_le_mul_right (a m) (triple_floor he (n:=m) (by omega) (by omega))
      rw [Nat.succ_mul,←mult_eq] at h₅
      have h₆ := increasing (show 3*m < 2*n by omega)
      omega
    have h₄ := OMA.A211384.prime_increment n (by omega) hp
    have h₅ : n-1 ≤ a (n-1) := increasing.id_le _
    omega

end A211384GrowthTriple
#print axioms A211384GrowthTriple.triple_floor
#print axioms A211384GrowthTriple.modulus_bound
#print axioms A211384GrowthTriple.double_floor
