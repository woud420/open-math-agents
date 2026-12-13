import A211384ABCDiagonalGap

/-!
# Cancelling the common factors at the doubled index

Every odd prime divisor r of q costs only a(2q/r)/a(q/r) at 2q,
since a(q/r) already divides a(q). For q=2^k times an odd prime
the remaining factor depends only on k.
-/

namespace A211384Bridge
open A211384ABC OAI.NumberTheory.ABC Filter Finset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 10000000000000

def doubleRatio (q : ℕ) := a (2*q)/a q

def ratioModulus (q : ℕ) :=
  (q.primeFactors.erase 2).lcm (fun r => doubleRatio (q/r))

theorem ratio_pos {q : ℕ} (hq : 0<q) : 0<doubleRatio q :=
  Nat.div_pos (increasing.monotone (by omega)) (pos _ hq)

theorem modulus_pos (q : ℕ) : 0<ratioModulus q := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro r hr
  obtain ⟨hpr,hd,hq⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hr).2
  exact (ratio_pos (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpr.pos)).ne'

theorem relative_ratio {p q : ℕ} (hp : p.Prime) (hq : 3≤q) (hpq : p+1=2*q) :
    a (p+1)≤a (p-1)+(ratioModulus q+1)*a q := by
  have he := pos q (by omega)
  have hU := Nat.mul_pos he (modulus_pos q)
  have h : ∀ r ∈ q.primeFactors, a (gapDivisor q r) ∣ a q * ratioModulus q := by
    intro r hr
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have ht := term_dvd (Nat.div_dvd_of_dvd hd)
    by_cases h : r=2
    · rw [gapDivisor,ite_eq_left h]
      exact dvd_mul_of_dvd_left ht _
    rw [gapDivisor,ite_eq_right h]
    have h₁ : doubleRatio (q/r) ∣ ratioModulus q :=
      Finset.dvd_lcm (f:=fun t => doubleRatio (q/t)) (mem_erase.mpr ⟨h,hr⟩)
    have h₂ := Nat.mul_dvd_mul ht h₁
    rw [doubleRatio,Nat.mul_div_cancel' (term_dvd (dvd_mul_left _ 2))] at h₂
    exact h₂
  have hu := (relative_increment hp hq hpq hU h).2
  rwa [Nat.gcd_mul_right_right,Nat.mul_div_cancel_left _ he] at hu

theorem ratio_power_two {k : ℕ} : ratioModulus (2^k)=1 := by
  cases k with
  | zero => simp [ratioModulus]
  | succ k =>
    rw [ratioModulus,Nat.primeFactors_pow _ (by omega),Nat.prime_two.primeFactors]
    simp

theorem ratio_binary_prime {k r : ℕ} (hr : r.Prime) (hr' : r≠2) :
    ratioModulus (2^k*r)=doubleRatio (2^k) := by
  have h : ((2^k*r).primeFactors.erase 2)={r} := by
    rw [Nat.primeFactors_mul (by positivity) hr.ne_zero,hr.primeFactors]
    cases k with
    | zero => simp [Ne.symm hr']
    | succ k =>
      rw [Nat.primeFactors_pow _ (by omega),Nat.prime_two.primeFactors]
      ext s
      simp only [mem_erase,mem_union,mem_singleton]
      grind
  rw [ratioModulus,h,Finset.lcm_singleton,Nat.mul_div_cancel _ hr.pos]
  simp

theorem repeated_ratio :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, p+1=2*q →
      let E := a q
      let W := a (p+1)/E
      let H := (a (p^2)-a p)/(a p*a (p-1))
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 10000000000000 ∨
        ((E-a (q-1))^100000000≤H → (ratioModulus q+1)^100000000≤H →
          (radical E * radical W)^500000000 < (a p)^499999999) := by
  filter_upwards [repeated_gap,eventually_ge_atTop 20] with p h hp₀ hp hu q hpq E W H
  rcases h hp hu q hpq with hm|h₀
  · exact .inl hm
  exact .inr fun hg hj => h₀ _ hg hj (relative_ratio hp (by omega) hpq)

#print axioms repeated_ratio

theorem repeated_polynomial (t : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, p+1=2*q →
      let E := a q
      let W := a (p+1)/E
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 10000000000000 ∨
        (E-a (q-1)≤p^t → ratioModulus q+1≤p^t →
          (radical E * radical W)^500000000 < (a p)^499999999) := by
  filter_upwards [repeated_ratio,uniform_scale,SuperGrowth.superpolynomial (t*100000000*4)]
    with p h hu₀ hl hp hu q hpq E W
  rcases h hp hu q hpq with hm|h₀
  · exact .inl hm
  rcases hu₀ hp hu with hm|⟨N,D,Q,f,I,c,hn,hn',_,_,_,_,_,_,_,hxu,_⟩
  · exact .inl hm
  right
  intro hg hj
  let H := (a (p^2)-a p)/(a p*a (p-1))
  have hH : p^(t*100000000)≤H := by
    have hN : N≤H := (Nat.le_self_pow (by decide) N).trans hn'
    have hX : a p≤H^4 := hxu.trans ((Nat.mul_le_mul_right (H^3) hN).trans_eq (by ring))
    rw [pow_mul] at hl
    exact (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp (hl.le.trans hX)
  rw [pow_mul] at hH
  exact h₀ ((Nat.pow_le_pow_left hg _).trans hH) ((Nat.pow_le_pow_left hj _).trans hH)

theorem repeated_two (t : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ k : ℕ, p+1=2*(2^k) →
      let q := 2^k
      let E := a q
      let W := a (p+1)/E
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 10000000000000 ∨
        (E-a (q-1)≤p^t → (radical E * radical W)^500000000 < (a p)^499999999) := by
  filter_upwards [repeated_polynomial (t+1)] with p h hp hu k hpq q E W
  rcases h hp hu q hpq with hm|h₀
  · exact .inl hm
  right
  intro hg
  apply h₀ (hg.trans (Nat.pow_le_pow_right hp.pos (Nat.le_succ _)))
  unfold q
  rw [ratio_power_two]
  exact hp.two_le.trans (Nat.le_self_pow (by omega) p)

#print axioms repeated_two

/-- On a fixed binary multiple of an odd prime, any fixed polynomial
bound on the half-index increment suffices. -/
theorem repeated_binary (k t : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ r : ℕ, r.Prime → r≠2 → p+1=2*(2^k*r) →
      let q := 2^k*r
      let E := a q
      let W := a (p+1)/E
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 10000000000000 ∨
        (E-a (q-1)≤p^t → (radical E * radical W)^500000000 < (a p)^499999999) := by
  filter_upwards [repeated_polynomial (t+1),eventually_ge_atTop (doubleRatio (2^k)+1)]
    with p h hp₀ hp hu r hr hr' hpq q E W
  rcases h hp hu q hpq with hm|h₀
  · exact .inl hm
  right
  intro hg
  apply h₀ (hg.trans (Nat.pow_le_pow_right hp.pos (Nat.le_succ _)))
  unfold q
  rw [ratio_binary_prime hr hr']
  exact hp₀.trans (Nat.le_self_pow (by omega) p)

#print axioms repeated_binary

theorem ratio_small {p d : ℕ} (hp : 2≤p) (hd : 0<d)
    (hs : (d:ℝ)^3≤(L p)^2) : doubleRatio d+1≤p^301 := by
  have h₀ : A211384BoxUpper.w (2*d)≤3*L p := by
    have h₁ := A211384BoxUpper.w2 (2*d)
    push_cast at h₁
    nlinarith only [h₁,hs,lpos (show 1<p by omega),sq_nonneg (A211384BoxUpper.w (2*d)-3*L p)]
  have h₁ : L (a (2*d))≤100*A211384BoxUpper.w (2*d) := A211384BoxUpper.growth _
  have h₂ := pos (2*d) (by omega)
  have h₃ : a (2*d)<p^301 := by
    by_contra! h
    have h₄ := lmono (pow_pos (show 0<p by omega) _) h
    rw [lpow] at h₄
    norm_num at h₄
    linarith only [h₀,h₁,h₄,lpos hp]
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) h₃)

theorem repeated_binary_vary (t : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ k r : ℕ, r.Prime → r≠2 → p+1=2*(2^k*r) → ((2:ℝ)^k)^3≤(L p)^2 →
      let q := 2^k*r
      let E := a q
      let W := a (p+1)/E
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 10000000000000 ∨
        (E-a (q-1)≤p^t → (radical E * radical W)^500000000 < (a p)^499999999) := by
  filter_upwards [repeated_polynomial (t+301)]
    with p h hp hu k r hr hr' hpq hs q E W
  rcases h hp hu q hpq with hm|h₀
  · exact .inl hm
  right
  intro hg
  apply h₀ (hg.trans (Nat.pow_le_pow_right hp.pos (Nat.le_add_right ..)))
  unfold q
  rw [ratio_binary_prime hr hr']
  have h₁ := ratio_small (d:=2^k) hp.two_le (by positivity) (by push_cast; exact hs)
  exact h₁.trans (Nat.pow_le_pow_right hp.pos (Nat.le_add_left ..))

#print axioms repeated_binary_vary

end A211384Bridge
