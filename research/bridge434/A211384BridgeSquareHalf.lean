import A211384BridgeCubeIncrement

/-!
# Restrictions on a prime square at the upper half

If p+1=2q with q prime and a(q)=r², the large product at multiplicity
five is forced unless r occurs in both a(p−1) and H+1, and is absent
from the entire upper sixth power after clearing the denominator.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2200000

theorem Early.no_upper_cube {p H q D A B c f r : ℕ} (h : Early p H)
    (hp : p.Prime) (hq : q.Prime) (hq₀ : 3≤q) (hpq : p+1=2*q)
    (hr : r.Prime) (he : a q=r^2) (hb : a (p^2-1)=a (p-1)*(a p*H+1))
    (hl : 100000*L 2≤L H) (z : Twisted H (a p) D A B c f) :
    ¬r ∣ B*f^6 := by
  have h₀ := h.half_lower hp hq hq₀ hpq hb hl
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hq₂ := OMA.A211384.prime_increment q hq₀ hq
  have h₁ : a q-1 ∣ a p-1 := by
    rw [hx,hq₂,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
  have h₂ : 1<a q := (show 1<q by omega).trans_le (increasing.id_le q)
  have h₃ : a (p+1)≤a (p-1)+4*a q := by
    have h₄ : a (p+1)≤a p+3*a q := by
      apply le_trans _ (Nat.add_le_add_left (half_pair_modulus hq) (a p))
      rw [←hpq,recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    omega
  have h₄ : a (p+1) ∣ a (p-1)*(a p*H+1) := by
    rw [←hb]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  have h₅ : ¬r ∣ B := by
    intro hd
    have h₆ := Nat.le_of_dvd z.pos.2.2.1 hd
    have h₇ := Nat.pow_le_pow_left (h₆.trans (Nat.le_mul_of_pos_left B z.pos.2.1)) 100
    have h₈ := Nat.pow_le_pow_left (h₇.trans z.hs) 2
    rw [he,←pow_mul] at h₀
    rw [←pow_mul] at h₈
    have ha := lmono (pow_pos (A211384ABC.pos p hp.pos) 33) (h₀.le.trans h₈)
    rw [lpow,lpow] at ha
    norm_num at ha
    linarith only [h.upper,ha,lpos z.hh]
  intro hd
  obtain ⟨t,ht⟩ := hr.dvd_of_dvd_pow ((hr.dvd_mul.mp hd).resolve_left h₅)
  have h₆ : B*f^6=(B*t^6)*(a q)^3 := by rw [he,ht];ring
  have h₇ := UpperCube.fixed z h₆ h₁ h₂ h.upper h.lower hl h₀
  have h₈ : a p*H+1=(H+1)*(a q)^3 := by
    apply Nat.eq_of_mul_eq_mul_left z.hd
    rw [z.hv,h₆,h₇]
    ring
  obtain ⟨u,hu⟩ := UpperCube.cube_square z.hh hl h.upper h.lower hr he h₀ hx
    (increasing (show p<p+1 by omega)) h₃ h₄ h₈
  have h₉ : H+1 ∣ a (p-1) := by
    have ha : H+1 ∣ a p*H+1 := ⟨_,h₈⟩
    have hb' : a p*(H+1)=a p*H+1+a (p-1) := by rw [hx];ring
    exact (Nat.dvd_add_right ha).mp (by rw [←hb'];exact dvd_mul_left ..)
  rw [hu] at h₉
  have ha := h.squares u 1 (dvd_mul_of_dvd_right h₉ _) (by simp)
  rw [mul_one] at ha
  have hu₀ : 0<u := Nat.pos_of_ne_zero (by rintro rfl;simp at hu)
  exact ha.not_ge ((show H≤u^2 by omega).trans (Nat.pow_le_pow_right hu₀ (by decide : 2≤200)))

theorem square_half :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q r : ℕ, q.Prime → p+1=2*q → r.Prime → a q=r^2 →
        large_five p ∨ ∃ H : ℕ, Early p H ∧ a (p^2-1)=a (p-1)*(a p*H+1) ∧
          Avoid (a p) H ∧ 100000*L 2≤L H ∧ r ∣ a (p-1) ∧ ¬r^2 ∣ a (p-1) ∧
          r ∣ H+1 ∧ ∀ D A B c f : ℕ, Twisted H (a p) D A B c f → ¬r ∣ B*f^6 := by
  filter_upwards [early_half,early_avoid,eventually_ge_atTop 5] with p he ha hp₀ hp hu q r hq hpq hr her
  rcases ha hp hu with hl|⟨H,h₀,hb,h₁,h₂⟩
  · exact .inl hl
  rcases he hp hu q hq hpq with hl|⟨_,h₃,_⟩
  · exact .inl hl
  rw [her] at h₃
  have h₄ := fun {D A B c f : ℕ} (z : Twisted H (a p) D A B c f) =>
    h₀.no_upper_cube hp hq (by omega) hpq hr her hb h₂ z
  have h₅ : r^2 ∣ a (p-1)*(a p*H+1) := by
    rw [←her,←hb]
    exact term_dvd (show q ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,hpq]
      exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have h₆ : r ∣ a p*H+1 := by
    by_contra hn
    exact h₃ (((hr.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_right h₅)
  obtain ⟨_,_,_,_,_,z⟩ := h₀.twist
  have h₇ : r ∣ H+1 :=
    (hr.dvd_mul.mp (show r ∣ (H+1)*_ by rw [←z.hv];exact dvd_mul_of_dvd_right h₆ _)).resolve_right (h₄ z)
  have h₈ : r ∣ a (p-1) := by
    have h₉ : a p*(H+1)=a p*H+1+a (p-1) := by
      rw [OMA.A211384.prime_increment p (by omega) hp];ring
    exact (Nat.dvd_add_right h₆).mp (by rw [←h₉];exact dvd_mul_of_dvd_right h₇ _)
  exact .inr ⟨H,h₀,hb,h₁,h₂,h₈,h₃,h₇,fun _ _ _ _ _ z' => h₄ z'⟩

#print axioms square_half

end A211384Bridge
