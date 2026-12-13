import A211384BridgeUpperNext

/-!
# The upper cube at a prime half-index

When a(q)=r³ is large, either r occurs in a(p−1) and H+1,
or the upper power has no residual factor after dividing by H+1.
In the latter case the two consecutive doubling ratios are equal.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000

namespace UpperPower
variable {p q r H D A B c f : ℕ}

theorem shared (h : Early p H) (hp : p.Prime) (hq : q.Prime) (hq₀ : 3≤q)
    (hpq : p+1=2*q) (hr : r.Prime) (he : a q=r^3)
    (hb : a (p^2-1)=a (p-1)*(a p*H+1)) (hl : 100000*L 2≤L H)
    (z : Twisted H (a p) D A B c f) :
    (r ∣ a (p-1) ∧ r ∣ H+1 ∧ ¬r^2 ∣ a (p-1)) ∨ (a q)^2 ∣ B*f^6 := by
  have h₀ := h.half_lower hp hq hq₀ hpq hb hl
  rw [he,←pow_mul] at h₀
  have h₁ : H<r^100 := by
    by_contra! hn
    have h₂ := Nat.pow_le_pow_left hn 3
    rw [←pow_mul] at h₂
    have h₃ := lmono (pow_pos (A211384ABC.pos p hp.pos) 33) (h₀.le.trans h₂)
    rw [lpow,lpow] at h₃
    norm_num at h₃
    linarith only [h₃,h.upper,lpos z.hh]
  have h₂ : ¬r^2 ∣ a (p-1) := by
    intro hd
    have h₃ := h.squares r 1 (dvd_mul_of_dvd_right hd _) (by simp)
    rw [mul_one] at h₃
    exact h₁.not_ge (h₃.le.trans' (Nat.pow_le_pow_right hr.pos (by decide)))
  have h₃ : r^3 ∣ a (p-1)*(a p*H+1) := by
    rw [←he,←hb]
    exact term_dvd (show q ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,hpq]
      exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have h₄ : r ∣ a p*H+1 := by
    by_contra hn
    have h₄ := ((hr.coprime_iff_not_dvd.mpr hn).pow_left 3).dvd_of_dvd_mul_right h₃
    exact h₂ ((pow_dvd_pow _ (by decide : 2≤3)).trans h₄)
  have h₅ : ¬r ∣ B := fun hd => h₁.not_ge
    ((Nat.pow_le_pow_left ((Nat.le_of_dvd z.pos.2.2.1 hd).trans
      (Nat.le_mul_of_pos_left _ z.pos.2.1)) 100).trans z.hs)
  rcases hr.dvd_mul.mp (show r ∣ (H+1)*(B*f^6) by rw [←z.hv];exact dvd_mul_of_dvd_right h₄ _) with ht|ht
  · left
    refine ⟨?_,ht,h₂⟩
    apply (Nat.dvd_add_right h₄).mp
    rw [show a p*H+1+a (p-1)=a p*(H+1) by
      rw [OMA.A211384.prime_increment p (by omega) hp];ring]
    exact dvd_mul_of_dvd_right ht _
  right
  have h₆ := hr.dvd_of_dvd_pow ((hr.dvd_mul.mp ht).resolve_left h₅)
  rw [he,←pow_mul]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h₆ 6) _

theorem pattern (h : Early p H) (hp : p.Prime) (hq : q.Prime) (hq₀ : 3≤q)
    (hpq : p+1=2*q) (hb : a (p^2-1)=a (p-1)*(a p*H+1))
    (hl : 100000*L 2≤L H) (z : Twisted H (a p) D A B c f) (hd : (a q)^2 ∣ B*f^6) :
    let E := a q
    let K := a (p-1)/a (q-1)
    E^20<(a p)^9 ∨ ∃ m : ℕ, 0 < m ∧ E+1=m*H ∧ K=m*(H+1) ∧ K=E+m+1 ∧
      E^2≤a p ∧ a p*H+1=(H+1)*E^2 ∧ 48*L H<100*L m ∧ 100*L m<51*L H ∧
      a (p+1)=K*E ∧ 3 ∣ K := by
  intro E K
  have he : E=a (q-1)+1 := OMA.A211384.prime_increment q hq₀ hq
  have hf := A211384ABC.pos (q-1) (by omega)
  have hK : K*a (q-1)=a (p-1) :=
    Nat.div_mul_cancel (term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩))
  have hx : a p=K*a (q-1)+1 := by rw [hK];exact OMA.A211384.prime_increment p (by omega) hp
  rcases large_structure z he hf hx hd hl h.upper h.lower with h₀|⟨m,hm,hmH,hK₁,hK₂,hs,hv,h₁,h₂⟩
  · exact .inl h₀
  obtain ⟨W,hW⟩ := term_dvd (show q ∣ p+1 by rw [hpq];exact dvd_mul_left ..)
  rw [mul_comm _ W] at hW
  change a (p+1)=W*E at hW
  have h₃ : a (p+1)≤a p+3*E := by
    apply le_trans _ (Nat.add_le_add_left (half_pair_modulus hq) (a p))
    rw [←hpq,recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have h₄ : W*E ∣ K*a (q-1)*((H+1)*E^2) := by
    rw [hK,←hv,←hb,←hW]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  have h₅ := next_eq he hf hx hm hmH hK₁ hK₂ hl z.hh h₂
    (by rw [←hW];exact increasing (by omega)) (by rwa [←hW]) h₄
  rw [h₅] at hW
  have h₆ : 3 ∣ a (q-1) := by
    have h₇ := hq.odd_of_ne_two (by omega)
    obtain ⟨i,hi⟩ := h₇
    exact (show 3 ∣ a 2 by decide).trans (term_dvd (show 2 ∣ q-1 from ⟨i,by omega⟩))
  have h₇ : 3 ∣ K*E := by
    rw [←hW]
    exact (show 3 ∣ a 2 by decide).trans (term_dvd (show 2 ∣ p+1 from ⟨q,hpq⟩))
  exact .inr ⟨m,hm,hmH,hK₁,hK₂,hs,hv,h₁,h₂,hW,(Nat.prime_three.dvd_mul.mp h₇).resolve_right (by omega)⟩

end UpperPower

theorem cube_half :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q r : ℕ, q.Prime → p+1=2*q → r.Prime → a q=r^3 →
        let E := a q
        let K := a (p-1)/a (q-1)
        large_five p ∨ ∃ H : ℕ, Early p H ∧ a (p^2-1)=a (p-1)*(a p*H+1) ∧
          Avoid (a p) H ∧ 100000*L 2≤L H ∧
          ((r ∣ a (p-1) ∧ r ∣ H+1 ∧ ¬r^2 ∣ a (p-1)) ∨ E^20<(a p)^9 ∨
            ∃ m : ℕ, 0 < m ∧ E+1=m*H ∧ K=m*(H+1) ∧ K=E+m+1 ∧
              E^2≤a p ∧ a p*H+1=(H+1)*E^2 ∧ 48*L H<100*L m ∧ 100*L m<51*L H ∧
              a (p+1)=K*E ∧ 3 ∣ K) := by
  filter_upwards [early_avoid,eventually_ge_atTop 5] with p ha hp₀ hp hu q r hq hpq hr her E K
  rcases ha hp hu with h|⟨H,h₀,hb,h₁,h₂⟩
  · exact .inl h
  refine .inr ⟨H,h₀,hb,h₁,h₂,?_⟩
  obtain ⟨_,_,_,_,_,z⟩ := h₀.twist
  rcases UpperPower.shared h₀ hp hq (by omega) hpq hr her hb h₂ z with hs|hs
  · exact .inl hs
  exact .inr (UpperPower.pattern h₀ hp hq (by omega) hpq hb h₂ z hs)

#print axioms cube_half

end A211384Bridge
