import A211384Track22FinitePowerProductLimit

/-!
# Simultaneous strict decreases on both sides

At h=1 and a unit step at Φ the (p−1) quotients at
p², p(p+1), Φ are X−1, X−2, X−1. On every nontrivial
proper scale c of p−1 these force two strict decreases.
-/

namespace A211384Rounding.PowerLoss

variable {p h c j S L R : ℕ}

theorem scaled_gt_one (hc : 1<c) (hj : 0 < j) : 1 < Q c j := by
  have h₁ := q_pos (show 0 < 1 by decide) hj
  exact lt_of_le_of_lt h₁ (quotient_strict hj hc)

theorem cube_two_falls (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+1)
    (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hd : a (cyclo p)=a (p*(p+1))+1)
    (hc : c*j=p-1) (hm : 1<c) (hj : 1<j)
    (hS : S=j*p^2) (hL : L=j*(p*(p+1))) (hR : R=j*cyclo p) :
    Q c R < Q c L ∧ Q c L < Q c S ∧
    Q c S ∣ a p-1 ∧ Q c L ∣ a p-2 ∧ Q c R ∣ a p-1 ∧
    (∃ t, BandWitness c S L t) ∧ (∃ t, BandWitness c L R t) := by
  have hx := above hp.one_lt
  have hs : 1^2 ≤ a p := by omega
  have h₀ := near_prev hp hl ht hs hu
  obtain ⟨B,hB⟩ := divides (dvd_pow_self p (by decide : 2 ≠ 0))
  obtain ⟨Z,hZ⟩ := divides (Nat.dvd_mul_right p (p+1))
  obtain ⟨J,hJ⟩ := Nat.exists_eq_add_of_le (term_mono (Nat.sub_le (p^2) 1))
  obtain ⟨_,_,_,_,hb,hv,_⟩ := cube_prime_price hp hl ht hs hu hn hd hB hZ hJ
  have h₁ := scaled_quotient_dvd hc (Nat.pow_pos hp.pos (n:=2))
  have h₂ := scaled_quotient_dvd hc (Nat.mul_pos hp.pos (show 0<p+1 by omega))
  have h₃ := scaled_quotient_dvd hc (show 0<cyclo p by unfold cyclo;omega)
  have he : Q (p-1) (p^2)=a (p-1) := Nat.eq_of_mul_eq_mul_right
    (positive (Nat.pow_pos hp.pos)) ((quot _ _).trans h₀)
  have h₄ := prime_step (prime_iff.mpr hp) (by omega)
  rw [←hS,he,show a (p-1)=a p-1 by omega] at h₁
  rw [←hL,show Q (p-1) (p*(p+1))=a p-2 by omega] at h₂
  rw [←hR,show Q (p-1) (cyclo p)=a p-1 by omega] at h₃
  have h₅ : 2 ≤ S := by
    have := Nat.le_mul_of_pos_left (p^2) (show 0<j by omega)
    have := Nat.pow_le_pow_left hl 2
    omega
  have h₆ : S<L := by
    rw [hS,hL]
    exact Nat.mul_lt_mul_of_pos_left (by rw [sq,Nat.mul_succ];omega) (by omega)
  have h₇ : L<R := by rw [hL,hR,cyclo,Nat.mul_add j,Nat.mul_one];omega
  have h₈ := scaled_gt_one hm (by omega : 0<L)
  have h₉ := cube_band_width hp hl ht hs hu hn hc (hj.trans (above hj)) hL hR
  have h₁₀ : a (c*L) ≤ a (c*S)+a S := by
    have hg := cube_near hp hl ht hs hu hn
    have H := (cube_scaled_rows hp hl hc).2.1
    have hs' := term_mono (show p^2 ≤ S by
      rw [hS];exact Nat.le_mul_of_pos_left _ (by omega))
    have h₁₁ := Nat.mul_le_mul_left (a p) (term_mono (Nat.sub_le (p^2) 1))
    rw [hL,H,←quot,hg,show c*S=(p-1)*p^2 by rw [hS,←Nat.mul_assoc,hc],h₀]
    rw [h₄,Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul] at h₁₁
    rw [h₄,Nat.add_mul,Nat.one_mul]
    omega
  have ha : Q c R < Q c L := by
    apply lt_of_le_of_ne (band_antitone h₉ le_rfl h₇ le_rfl)
    intro H
    rw [H] at h₃
    have := Nat.dvd_sub h₃ h₂
    rw [show a p-1-(a p-2)=1 by omega] at this
    have := Nat.eq_one_of_dvd_one this
    omega
  have he' : Q c L < Q c S := by
    apply lt_of_le_of_ne (band_antitone h₁₀ le_rfl h₆ le_rfl)
    intro H
    rw [←H] at h₁
    have := Nat.dvd_sub h₁ h₂
    rw [show a p-1-(a p-2)=1 by omega] at this
    have := Nat.eq_one_of_dvd_one this
    omega
  exact ⟨ha,he',h₁,h₂,h₃,band_witness (by omega) h₅ h₆ h₁₀ he',
    band_witness (by omega) (by omega) h₇ h₉ ha⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_two_falls
