import A211384BridgeHalfSize
import A211384BridgePaired

/-!
# The cofactor of the upper-half term

When p+1=2q with both p and q prime, small multiplicity-five mass forces
a(q) to contribute a power-sized cofactor outside a(p−1). A squarefree
part of a(q) coprime to a(p−1) must be small. This applies in particular
to a(q) itself when prime.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 250000

theorem half_pair_modulus {q : ℕ} (hq : q.Prime) :
    (2*q).properDivisors.lcm a ≤ 3*a q := by
  apply Nat.le_of_dvd (Nat.mul_pos (by decide) (A211384ABC.pos q hq.pos))
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hd
  by_cases h : q ∣ d
  · obtain ⟨k,rfl⟩ := h
    rw [mul_comm 2] at hd hl
    have hk := Nat.dvd_of_mul_dvd_mul_left hq.pos hd
    have hk' := Nat.lt_of_mul_lt_mul_left hl
    rw [((Nat.dvd_prime Nat.prime_two).mp hk).resolve_right hk'.ne,mul_one]
    exact dvd_mul_left ..
  have h₂ := (hq.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hd
  exact dvd_mul_of_dvd_left (show a d ∣ 3 from term_dvd h₂) _

theorem Early.small_part {p H T : ℕ} (hp : Early p H)
    (hb : a (p^2-1)=(a p-1)*(a p*H+1)) (hs : Squarefree T)
    (hd : T ∣ a (p^2-1)) (ht : T.Coprime (a p-1)) :
    T^40 < (a p)^7 := by
  obtain ⟨D,A,B,c,f,s⟩ := hp.twist
  rw [hb] at hd
  have h : T ∣ B*f := (hs.dvd_pow_iff_dvd (by decide : 6≠0)).mp
    (((ht.pow_right 2).dvd_of_dvd_mul_left (hd.trans (sixth_clear s))).trans
      (by rw [mul_pow]; exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 6≠0)) dvd_rfl))
  obtain ⟨hx,_,hb,_,hf⟩ := s.pos
  have h₁ := lmono (Nat.pos_of_ne_zero hs.ne_zero) (Nat.le_of_dvd (Nat.mul_pos hb hf) h)
  by_contra! h'
  have h₂ := lmono (pow_pos (Nat.lt_trans Nat.zero_lt_one hx) 7) h'
  rw [lpow,lpow] at h₂
  norm_num at h₂
  linarith only [h₁,h₂,sixth_scale s hp.large hp.upper]


theorem early_avoid :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      large_five p ∨
      ∃ H : ℕ, Early p H ∧ a (p^2-1)=a (p-1)*(a p*H+1) ∧
        Avoid (a p) H ∧ 100000*L 2≤L H := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [early_five,avoid_cubic,h.eventually (eventually_ge_atTop (400000*L 2)),
    eventually_ge_atTop 10] with p he hs hl hp₀ hp hu
  rcases he hp hu with h₁|⟨H,h₁,hb⟩
  · exact .inl h₁
  by_cases hm : large_five p
  · exact .inl hm
  have hx := OMA.A211384.prime_increment p (by omega) hp
  rw [show a p-1=a (p-1) by omega] at hb
  have ha : a (p^2)=a p*(a (p-1)*H+1) := by rw [hu,hb,hx]; ring
  have h₂ := ((hs hp hu H ha).resolve_left hm).2.2
  change 400000*L 2≤L p at hl
  have h₃ : 100000*L 2≤L H := by
    linarith only [hl,h₁.lower,lmono hp.pos (increasing.id_le p),lpos (by decide : 1<(2:ℕ))]
  exact .inr ⟨H,h₁,hb,h₂,h₃⟩

theorem scale_dvd {p q s : ℕ} (hq : q.Prime) (hq₀ : 3≤q) (hpq : p+1=2*q)
    (hd : a q ∣ s*a (p-1)) : a q ∣ s*(a (p-1)/a (q-1)) := by
  have h₀ : (a q).Coprime (a (q-1)) := by
    rw [OMA.A211384.prime_increment q hq₀ hq,Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  apply h₀.dvd_of_dvd_mul_right
  rw [mul_assoc,Nat.div_mul_cancel (term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩))]
  exact hd

theorem early_half :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, q.Prime → p+1=2*q →
        large_five p ∨
        (∀ s : ℕ, 0<s → a q ∣ s*a (p-1) → a q < (4*s)^100000) ∧
        (¬a q ∣ a (p-1)) ∧
        (∀ T : ℕ, Squarefree T → T ∣ a q → T.Coprime (a (p-1)) → T^40 < (a p)^7) ∧
        ((a q).Prime → (a q)^40 < (a p)^7) := by
  filter_upwards [early_avoid,eventually_ge_atTop (2*4^100000)] with p he hp₀ hp hu q hq hpq
  rcases he hp hu with h₁|⟨H,h₁,hb,h₂,h₃⟩
  · exact .inl h₁
  have hq₀ : 4^100000≤q := by omega
  have h₀ : 2^20≤4^100000 := by
    rw [show (4:ℕ)=2^2 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have hq₁ : 3≤q := by omega
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hE := OMA.A211384.prime_increment q hq₁ hq
  have hq₂ := A211384ABC.pos q hq.pos
  have h₆ : a (p+1)≤a (p-1)+4*a q := by
    have h₇ : a (p+1)≤a p+3*a q := by
      apply le_trans _ (Nat.add_le_add_left (half_pair_modulus hq) (a p))
      rw [←hpq,recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    omega
  have h₇ (s : ℕ) (hs : 0<s) (hd : a q ∣ s*a (p-1)) : a q < (4*s)^100000 :=
    h₁.half_size hp hq₁ hpq h₃ hb h₂ hs (scale_dvd hq hq₁ hpq hd)
      ((h₀.trans hq₀).trans (increasing.id_le q)) (by decide) h₆ (by omega) (by omega)
  have hd : ¬a q ∣ a (p-1) := by
    intro hd
    have h := h₇ 1 (by decide) (by simpa using hd)
    rw [mul_one] at h
    exact h.not_ge (hq₀.trans (increasing.id_le q))
  have h₄ := term_dvd (show q ∣ p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,hpq]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have h₅ (T : ℕ) (hs : Squarefree T) (ht : T ∣ a q) (hc : T.Coprime (a (p-1))) :
      T^40 < (a p)^7 :=
    h₁.small_part (by rwa [show a p-1=a (p-1) by omega]) hs (ht.trans h₄)
      (by rwa [show a p-1=a (p-1) by omega])
  exact .inr ⟨h₇,hd,h₅,fun hq' => h₅ _ hq'.squarefree dvd_rfl (hq'.coprime_iff_not_dvd.mpr hd)⟩

#print axioms early_half

end A211384Bridge
