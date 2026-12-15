import A211384DilationExchange

/-!
# A prime quotient decrease across a large dilation
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {u v p m d s t P : ℕ}

private theorem factor_step (hm : 0 < m) (hd : 0 < d) (hv : 0 < v)
    (hl : mult m v < mult m d) :
    ∃ p s : ℕ, p.Prime ∧ p*s ∣ m ∧ 0 < s ∧ mult p (s*v) < mult p (s*d) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have h₀ : m ≠ 1 := by
      rintro rfl
      simp only [mult,one_mul,Nat.div_self (pos _ hd),Nat.div_self (pos _ hv)] at hl
      omega
    obtain ⟨p,hp,q,hq⟩ := Nat.exists_prime_and_dvd h₀
    have h₁ : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hm)
    have h₂ : q < m := by rw [hq];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt h₁
    rcases lt_or_ge (mult q v) (mult q d) with h|h
    · obtain ⟨p',s,hp',hs,h₃,h₄⟩ := ih q h₂ h₁ h
      exact ⟨p',s,hp',hs.trans (by rw [hq];exact dvd_mul_left ..),h₃,h₄⟩
    refine ⟨p,q,hp,dvd_of_eq hq.symm,h₁,?_⟩
    have comp (z : ℕ) (hz : 0 < z) : mult m z = mult p (q*z)*mult q z := by
      apply Nat.eq_of_mul_eq_mul_right (pos _ hz)
      rw [←mult_eq,mul_assoc,←mult_eq,←mult_eq,hq,mul_assoc]
    rw [comp v hv,comp d hd] at hl
    exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ h).trans_lt hl)

theorem FirstBelow.separated (h : FirstBelow u v P) (hP : 1 < P) :
    ∃ p b c : ℕ, p.Prime ∧ 2 ≤ b ∧ p*b ∣ u ∧ p*c ∣ u*v ∧
      p*b ≤ c ∧ (p*b)*b^2 ≤ c^2 ∧ mult p c < mult p b := by
  obtain ⟨hu,hc⟩ := (h.threshold.dropAt hP).composite
  let r := u.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m,hm'⟩ := Nat.minFac_dvd u
  rw [mul_comm] at hm'
  change u=m*r at hm'
  have hm : r ≤ m := Nat.le_of_mul_le_mul_right
    (by rw [←hm',←sq];exact Nat.minFac_sq_le_self h.left hc) hr.pos
  have hm₂ := hr.two_le.trans hm
  obtain ⟨p,s,hp,hs,hs',hh⟩ := factor_step (by omega) hr.pos h.right (h.exchange hm' hm₂)
  have h₁ : p*(s*r) ∣ u := by rw [hm',←mul_assoc];exact Nat.mul_dvd_mul_right hs r
  have h₂ : p*(s*v) ∣ u*v := by
    rw [←mul_assoc]
    exact Nat.mul_dvd_mul_right (hs.trans (by rw [hm'];exact dvd_mul_right ..)) v
  have h₃ : p*(s*r) ≤ u := Nat.le_of_dvd h.left h₁
  have h₄ : m*(s*r) ≤ s*v := by rw [mul_left_comm,←hm'];exact Nat.mul_le_mul_left _ h.order
  have h₅ : u ≤ m^2 := by rw [hm',sq];exact Nat.mul_le_mul_left _ hm
  have h₆ := Nat.pow_le_pow_left h₄ 2
  rw [mul_pow] at h₆
  exact ⟨p,s*r,s*v,hp,hr.two_le.trans (Nat.le_mul_of_pos_left _ hs'),h₁,h₂,
    h₃.trans (h.order.trans (Nat.le_mul_of_pos_left _ hs')),
    (Nat.mul_le_mul_right _ (h₃.trans h₅)).trans h₆,hh⟩

end A211384Global
#print axioms A211384Global.FirstBelow.separated
