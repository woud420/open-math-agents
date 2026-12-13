import A211384BridgeSquareSize

/-!
# The prime in a square half-index term occurs exactly twice at p+1

The factor r occurs once in a(p−1), once in H+1 and once in V.
When K=a(p−1)/a(q−1) is smaller than a(q), the next ratio is
either K+1 or K+2. It cannot equal K.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2200000

namespace SharedSquare
variable {p q r H D A B c f : ℕ}

theorem exact_power (h : Early p H) (hp : p.Prime) (hq : q.Prime) (hq₀ : 3≤q)
    (hpq : p+1=2*q) (hr : r.Prime) (he : a q=r^2)
    (hb : a (p^2-1)=a (p-1)*(a p*H+1)) (hl : 100000*L 2≤L H)
    (hd : r ∣ a (p-1)) (hd' : ¬r^2 ∣ a (p-1)) (_ht : r ∣ H+1) :
    (¬r^2 ∣ H+1) ∧ (¬r^2 ∣ a p*H+1) ∧ (¬r^3 ∣ a (p^2-1)) ∧
      ¬r ∣ a (p+1)/a q := by
  obtain ⟨D,A,B,c,f,z⟩ := h.twist
  have h₀ := h.half_lower hp hq hq₀ hpq hb hl
  rw [he,←pow_mul] at h₀
  have h₁ : ¬r ∣ D := by
    intro hn
    have h₂ := Nat.pow_le_pow_left (Nat.le_of_dvd z.hd hn) 100
    have h₃ := Nat.pow_le_pow_left (h₂.trans z.ht) 2
    rw [←pow_mul] at h₃
    have h₄ := lmono (pow_pos (A211384ABC.pos p hp.pos) 33) (h₀.le.trans h₃)
    rw [lpow,lpow] at h₄
    norm_num at h₄
    linarith only [h.upper,h₄,lpos z.hh]
  have h₂ : H+1 ∣ D*a (p-1) := by
    have h₃ : H+1 ∣ D*(a p*H+1) := ⟨_,z.hv⟩
    apply (Nat.dvd_add_right h₃).mp
    rw [show D*(a p*H+1)+D*a (p-1)=D*a p*(H+1) by
      rw [OMA.A211384.prime_increment p (by omega) hp];ring]
    exact dvd_mul_left ..
  have h₃ : ¬r^2 ∣ H+1 := fun hn =>
    hd' (((hr.coprime_iff_not_dvd.mpr h₁).pow_left 2).dvd_of_dvd_mul_left (hn.trans h₂))
  have h₄ : ¬r^2 ∣ a p*H+1 := by
    intro hn
    have h₅ := h.no_upper_cube hp hq hq₀ hpq hr he hb hl z
    have h₆ := dvd_mul_of_dvd_right hn D
    rw [z.hv] at h₆
    exact h₃ (((hr.coprime_iff_not_dvd.mpr h₅).pow_left 2).dvd_of_dvd_mul_right h₆)
  have h₅ : ¬r^3 ∣ a (p^2-1) := by
    obtain ⟨m,hm⟩ := hd
    intro hn
    rw [hb,hm,mul_assoc,show r^3=r*r^2 by ring] at hn
    have h₆ := Nat.dvd_of_mul_dvd_mul_left hr.pos hn
    have h₇ : ¬r ∣ m := fun hd => hd' (by
      rw [hm,sq];exact Nat.mul_dvd_mul_left r hd)
    exact h₄ (((hr.coprime_iff_not_dvd.mpr h₇).pow_left 2).dvd_of_dvd_mul_left h₆)
  refine ⟨h₃,h₄,h₅,?_⟩
  intro hn
  have h₆ := Nat.mul_dvd_mul_left (a q) hn
  rw [Nat.mul_div_cancel' (term_dvd (show q ∣ p+1 by rw [hpq];exact dvd_mul_left ..)),
    he,←pow_succ] at h₆
  exact h₅ (h₆.trans (term_dvd (show p+1 ∣ p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)))

theorem narrow (h : Early p H) (hp : p.Prime) (hq : q.Prime) (hq₀ : 3≤q)
    (hpq : p+1=2*q) (hr : r.Prime) (he : a q=r^2)
    (hb : a (p^2-1)=a (p-1)*(a p*H+1)) (hl : 100000*L 2≤L H)
    (hd : r ∣ a (p-1)) (hd' : ¬r^2 ∣ a (p-1)) (ht : r ∣ H+1)
    (hK : a (p-1)/a (q-1)<a q) :
    let K := a (p-1)/a (q-1)
    a (p+1)=(K+1)*a q ∨ a (p+1)=(K+2)*a q := by
  intro K
  have h₀ := (exact_power h hp hq hq₀ hpq hr he hb hl hd hd' ht).2.2.2
  obtain ⟨j,hj,hx,hK'⟩ := split hp hq hq₀ hpq hr he hd
  change K=r*j at hK'
  rw [←he,←hK'] at hx
  have h₁ : 2≤K := by rw [hK'];exact hr.two_le.trans (Nat.le_mul_of_pos_right _ hj)
  have h₂ : a (p+1)≤a p+3*a q := by
    apply le_trans _ (Nat.add_le_add_left (half_pair_modulus hq) (a p))
    rw [←hpq,recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have h₃ := increasing (show p<p+1 by omega)
  have h₄ := term_dvd (show q ∣ p+1 by rw [hpq];exact dvd_mul_left ..)
  have h₅ := Nat.div_mul_cancel h₄
  let W := a (p+1)/a q
  change W*a q=a (p+1) at h₅
  have h₆ : K≤W := by
    by_contra! hn
    have h₇ := Nat.mul_le_mul_right (a q) (show W+1≤K by omega)
    rw [add_mul,one_mul] at h₇
    change K<a q at hK
    omega
  have h₇ : K≠W := by
    intro hn
    apply h₀
    change r ∣ W
    rw [←hn,hK']
    exact dvd_mul_right ..
  have h₈ : W≤K+2 := by
    by_contra! hn
    have h₉ := Nat.mul_le_mul_right (a q) (show K+3≤W by omega)
    rw [add_mul] at h₉
    omega
  rcases show W=K+1 ∨ W=K+2 by omega with e|e
  · exact .inl (by rw [←e,h₅])
  exact .inr (by rw [←e,h₅])

end SharedSquare

#print axioms SharedSquare.narrow

end A211384Bridge
