import A211384BoxVariable

/-!
# Growth beyond every fixed power on a short final interval

At scale k ≍ p^(1/400), repeatedly applying the fixed-scale fivefold
growth estimate gives a(kp) > p^D a(p) for each fixed D. This step is
independent of the prime-box hypothesis. Combining it with variable_scale
forces either a large square term or a large increase in the last p steps.
-/

namespace A211384Box
open Filter SuperGrowth A211384Vaughan
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

private theorem iterate_five (r : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ j : ℕ, (5^j)^r * a p ≤ a (5^j*p) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (fivefold (5^r))
  filter_upwards [eventually_ge_atTop N] with p hp
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hN (5^j*p) (hp.trans (Nat.le_mul_of_pos_left p (by positivity)))
    rw [pow_succ', mul_pow, mul_assoc, mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans h.le

set_option exponentiation.threshold 512 in
private theorem scale_compare :
    ∀ᶠ p : ℕ in atTop, p ≤ (5^(Nat.log 5 (k p)))^(20*20*2) := by
  filter_upwards [k_atTop.eventually (eventually_ge_atTop 100), scale_pos] with p hk hp
  let z := 5^(Nat.log 5 (k p))
  have hkz : k p < 5*z := by
    unfold z
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  have h₁ : 4 * k p ≤ z^2 := by
    have hz : 20 ≤ z := by omega
    exact (show 4*k p ≤ 20*z by omega).trans
      (by rw [sq]; exact Nat.mul_le_mul_right z hz)
  have ht : p ≤ (4*k p)^(20*20) := by
    exact_mod_cast k_upper (by omega : 0 < k p) hp
  rw [pow_mul']
  exact ht.trans (Nat.pow_le_pow_left h₁ (20*20))

theorem growing_quotient (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, p^D * a p < a (k p*p) := by
  let r := (20*20*2)*D + 1
  filter_upwards [iterate_five r, scale_compare, k_atTop.eventually (eventually_ge_atTop 100),
    eventually_gt_atTop 0] with p hi hs hk hp
  let j := Nat.log 5 (k p)
  have hz : 1 < 5^j := by
    have ht : k p < 5*5^j := by
      rw [← pow_succ']
      exact Nat.lt_pow_succ_log_self (by decide) _
    omega
  have hq : p^D < (5^j)^r := by
    apply (Nat.pow_le_pow_left hs D).trans_lt
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right hz (Nat.lt_succ_self _)
  have h₀ : 0 < a p := (Nat.zero_le _).trans_lt (increasing hp)
  have h₁ := Nat.pow_log_le_self 5 (by omega : k p ≠ 0)
  exact (Nat.mul_lt_mul_of_pos_right hq h₀).trans_le ((hi j).trans
    (increasing.monotone (Nat.mul_le_mul_right p h₁)))

theorem super_scale (hcanc : Uniform) (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, (p^D * a p)^2 < a (p^2) ∨ p^D * a p < a (p^2)-a (p*(p-1)) := by
  filter_upwards [variable_scale hcanc,growing_quotient D] with p hp hg
  exact hp.imp (fun h => (Nat.pow_le_pow_left hg.le 2).trans_lt h) (fun h => hg.trans h)

private theorem quotient_gt (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, p^D < a (k p*p) / a p := by
  filter_upwards [growing_quotient D] with p hg
  have hh := Nat.mul_div_cancel' (term_dvd (dvd_mul_left p (k p)))
  rw [← hh,mul_comm (a p)] at hg
  exact Nat.lt_of_mul_lt_mul_right hg

/-- No bounded or polynomially growing multiplier can occur on the
short final interval, even if the last increment is not assumed to be one. -/
theorem super_short (hcanc : Uniform) (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)-a (p*(p-1)) ≤ a p →
      ∀ H : ℕ, a (p^2) = a p * (a (p-1)*H+1) → p^(2*D) < H := by
  filter_upwards [variable_four hcanc,k_large,quotient_gt D] with p hp hk hq
  intro hprime hw H hH
  obtain ⟨t,u,v,w,h⟩ := hp
  have h₀ := (short hk.1 hk.2 h hw hH hprime).2
  rw [pow_mul']
  exact (Nat.pow_le_pow_left hq.le 2).trans_lt h₀

theorem super_unit (hcanc : Uniform) (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      (a p)^2 ≤ a (p^2)-a (p*(p-1)) ∨
      (a (p^2)-a (p*(p-1)) = a p ∧ (p^D * a p)^2 < a (p^2) ∧
        ∃ H : ℕ, a (p^2) = a p * (a (p-1)*H+1) ∧ p^(2*D) < H) := by
  filter_upwards [super_scale hcanc D, super_short hcanc D, eventually_ge_atTop 3]
    with p hs ht hp3
  intro hp hu
  rcases unit_width hp hp3 hu with hw | hw
  · have h₁ := Nat.le_mul_of_pos_left (a p) (show 0 < p^D by positivity)
    have h₂ := hs.resolve_right (by omega)
    have h₃ : (a (p-1)).Coprime (a p) := by
      rw [OMA.A211384.prime_increment p hp3 hp,Nat.coprime_self_add_right]
      exact Nat.coprime_one_right _
    obtain ⟨H,hH⟩ := h₃.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_left (p-1) p))
      (term_dvd (dvd_mul_right p (p-1)))
    have he : a (p^2) = a p * (a (p-1)*H+1) := by
      have h₄ : 0 < a p := (Nat.zero_le _).trans_lt (increasing hp.pos)
      have h₅ : a (p^2) = a (p*(p-1)) + a p := by omega
      rw [h₅,hH]
      ring
    exact .inr ⟨hw,h₂,H,he,ht hp hw.le H he⟩
  · exact .inl hw

end A211384Box
