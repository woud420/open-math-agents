import A211384BridgeCover

/-!
# Perfect powers at prime upper half-indices

The seventh-power bound holds for both adjacent sequence terms together.
A prime power a(q) at p+1=2q with exponent at least three must have
exponent three through six. Its prime is new, occurs exactly six times
in the predecessor, and does not divide H²−1.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 30000

structure Covered (p H G P R D : ℕ) : Prop extends Early p H,
    PowerCover (a (p^2)*a (p^2-1)) (a p*a (p-1)) H G P R D where
  ha : a (p^2)=a p*(a (p-1)*H+1)
  hb : a (p^2-1)=a (p-1)*(a p*H+1)
  avoid : Avoid (a p) H
  high : 100000*L 2≤L H
  big : 3456≤H
  lt : (a p)^32 < H^100
  gt : H^100 < (a p)^35

theorem covered :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      large_five p ∨ ∃ H G P R D : ℕ, Covered p H G P R D := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [early_avoid,
    h.eventually (eventually_ge_atTop (heightThreshold (1/20000) : ℝ)),
    h.eventually (eventually_ge_atTop (50000*L 2)),eventually_ge_atTop 5]
    with p he ht hl hp₀ hp hu
  by_cases hm : large_five p
  · exact .inl hm
  obtain ⟨H,h₀,hb,h₁,h₂⟩ := (he hp hu).resolve_left hm
  obtain ⟨_,_,_,_,_,z⟩ := h₀.twist
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hX := A211384ABC.pos p hp.pos
  have hy := A211384ABC.pos (p-1) (by omega)
  have h₃ := lmono hp.pos (increasing.id_le p)
  have ha : a (p^2)=a p*(a (p-1)*H+1) := by rw [hu,hb,hx];ring
  obtain ⟨G,P,R,D,hw⟩ := power_cover hx hy z.hh ha hb (ht.trans h₃) (hl.trans h₃) hm
  have hH := Nat.lt_trans Nat.zero_lt_one z.hh
  refine .inr ⟨H,G,P,R,D,h₀,hw,ha,hb,h₁,h₂,?_,?_,?_⟩
  · by_contra! hn
    have h₄ := lmono hH (hn.le.trans (by decide : 3456≤(2:ℕ)^12))
    rw [lpow] at h₄
    norm_num at h₄
    linarith only [h₂,h₄,lpos z.hh]
  · by_contra! hn
    have h₄ := lmono (pow_pos hH 100) hn
    rw [lpow,lpow] at h₄
    norm_num at h₄
    linarith only [h₄,h₀.lower,lpos z.hh]
  · by_contra! hn
    have h₄ := lmono (pow_pos hX 35) hn
    rw [lpow,lpow] at h₄
    norm_num at h₄
    linarith only [h₄,h₀.upper,lpos z.hh]

namespace Covered
variable {p H G P R D q r k : ℕ}

theorem half_dvd (hpq : p+1=2*q) : a q ∣ a (p^2-1) := by
  apply term_dvd
  rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,hpq]
  exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

theorem half_size (h : Covered p H G P R D) (hp : p.Prime)
    (hq : q.Prime) (hq₀ : 3≤q) (hpq : p+1=2*q) : H < (a q)^2 := by
  have h₁ := h.toEarly.half_lower hp hq hq₀ hpq h.hb h.high
  by_contra! hn
  have h₂ := Nat.pow_le_pow_left hn 50
  rw [←pow_mul] at h₂
  have h₃ := lmono (pow_pos (A211384ABC.pos p hp.pos) 33) (h₁.le.trans h₂)
  rw [lpow,lpow] at h₃
  norm_num at h₃
  linarith only [h₃,h.upper,lpos h.hh]

theorem half_fresh (h : Covered p H G P R D) (hp : p.Prime)
    (hq : q.Prime) (hq₀ : 3≤q) (hpq : p+1=2*q) (hr : r.Prime)
    (hk : 3≤k) (he : a q=r^k) :
    k≤6 ∧ ¬r ∣ a p*a (p-1) ∧ r ∣ P ∧ (a (p^2)*a (p^2-1)).factorization r=6 ∧
      ¬r ∣ R*D ∧ ¬r ∣ H^2-1 ∧ (a (p^2-1)).factorization r=6 ∧
      (a p*H+1).factorization r=6 := by
  have h₁ := h.half_size hp hq hq₀ hpq
  have h₂ : r^k ∣ a (p^2-1) := by rw [←he];exact half_dvd hpq
  have h₃ : H≤(r^k)^8 := by
    rw [←he]
    exact h₁.le.trans (Nat.pow_le_pow_right (A211384ABC.pos q hq.pos) (by decide))
  obtain ⟨hk₁,h₄,h₅,h₆,h₇,h₈⟩ := h.toPowerCover.fresh hr (dvd_mul_of_dvd_right h₂ _) hk h₃
  refine ⟨hk₁,h₄,h₅,h₆,h₇,h₈,?_⟩
  have hy := A211384ABC.pos (p-1) (by omega)
  have hv := Nat.succ_pos (a p*H)
  have hb : 0<a (p^2-1) := by rw [h.hb];exact Nat.mul_pos hy hv
  have ha : 0<a (p^2) := A211384ABC.pos _ (pow_pos hp.pos _)
  have h₉ : a (p^2)=a (p^2-1)+1 := by
    rw [h.ha,h.hb,OMA.A211384.prime_increment p (by omega) hp]
    ring
  have h₁₀ : ¬r ∣ a (p^2) := by
    rw [h₉]
    exact fun hd => hr.not_dvd_one ((Nat.dvd_add_right
      ((dvd_pow_self _ (show k≠0 by omega)).trans h₂)).mp hd)
  have h₁₁ : ¬r ∣ a (p-1) := fun hd => h₄ (dvd_mul_of_dvd_right hd _)
  rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h₁₀,zero_add] at h₆
  refine ⟨h₆,?_⟩
  rw [h.hb,Nat.factorization_mul hy.ne' hv.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h₁₁,zero_add] at h₆
  exact h₆

end Covered

theorem power_half :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, q.Prime → p+1=2*q →
        large_five p ∨
        (∀ x k : ℕ, a q=x^k → k≤6) ∧
        (∀ r k : ℕ, r.Prime → 3≤k → a q=r^k →
          ¬r ∣ a p*a (p-1) ∧ (a (p^2-1)).factorization r=6) := by
  filter_upwards [covered,eventually_ge_atTop 5] with p hc hp₀ hp hu q hq hpq
  rcases hc hp hu with h|⟨H,G,P,R,D,h⟩
  · exact .inl h
  right
  constructor
  · intro x k he
    by_contra! hn
    have h₁ : x^k ∣ a (p^2)*a (p^2-1) := by
      rw [←he];exact dvd_mul_of_dvd_right (Covered.half_dvd hpq) _
    have h₂ := h.toPowerCover.seventh h₁ hn
    rw [←he] at h₂
    exact h₂.not_ge ((h.half_size hp hq (by omega) hpq).le.trans
      (Nat.pow_le_pow_right (A211384ABC.pos q hq.pos) (by decide)))
  intro r k hr hk he
  obtain ⟨_,h₁,_,_,_,_,h₂,_⟩ := h.half_fresh hp hq (by omega) hpq hr hk he
  exact ⟨h₁,h₂⟩

#print axioms power_half

end A211384Bridge
