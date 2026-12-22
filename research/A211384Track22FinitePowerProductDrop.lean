import A211384Track22FinitePowerProductStrict

/-!
# Many simultaneous large jumps

Suppose the jump at Φ is one. For every splitting cj=p−1
with a(j)>h and c>h there must be a composite t in
(jp(p+1),jΦ] where Q_c strictly decreases to its final
value. In fact Q_c(jΦ) need only fail to divide h.
-/

namespace A211384Rounding.PowerLoss

variable {p h c j i r L R : ℕ}

theorem cube_band_fall (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h^2 ≤ a p)
    (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hd : a (cyclo p)=a (p*(p+1))+1)
    (hc : c*j=p-1) (hj : h < a j)
    (hL : L=j*(p*(p+1))) (hR : R=j*cyclo p)
    (he : ¬ Q c R ∣ h) :
    ∃ t, BandWitness c L R t ∧ ¬ t.Prime ∧ a j*Q p p < a t-a (t-1) := by
  obtain ⟨B,hB⟩ := divides (dvd_pow_self p (by decide : 2 ≠ 0))
  obtain ⟨Z,hZ⟩ := divides (Nat.dvd_mul_right p (p+1))
  obtain ⟨J,hJ⟩ := Nat.exists_eq_add_of_le (term_mono (Nat.sub_le (p^2) 1))
  obtain ⟨_,_,_,_,hb,hv,_⟩ := cube_prime_price hp hl ht hs hu hn hd hB hZ hJ
  obtain ⟨h₁,_,_,h₂⟩ := cube_scaled_rows hp hl hc
  rw [←hL] at h₁
  rw [←hR,←hL] at h₂
  have hc' := Nat.pos_of_mul_pos_right (by omega : 0<c*j)
  have hj' := Nat.pos_of_mul_pos_left (by omega : 0<c*j)
  have hw := cube_band_width hp hl ht hs hu hn hc hj hL hR
  have h₀ := Nat.pow_le_pow_left hl 2
  have h₃ := scaled_quotient_dvd hc (Nat.mul_pos hp.pos (show 0<p+1 by omega))
  have h₄ := scaled_quotient_dvd hc (show 0<cyclo p by unfold cyclo;omega)
  rw [←hL] at h₃
  rw [←hR] at h₄
  have h₅ : Q c R < Q c L := by
    apply lt_of_le_of_ne (band_antitone hw le_rfl (by omega : L<R) le_rfl)
    intro h
    rw [←h] at h₃
    rw [←hv] at h₄
    exact he ((Nat.dvd_add_iff_right h₃).mpr h₄)
  obtain ⟨t,hw'⟩ := band_witness hc' (by omega) (by omega) hw h₅
  have h₆ := Nat.le_of_dvd (q_pos (by omega : 0<p-1)
    (show 0<cyclo p by unfold cyclo;omega)) h₄
  have h₇ := strict_index ((power_index hp.one_lt (by decide : 2 ≤ 2)).trans h₁)
  refine ⟨t,hw',hw'.composite (by omega) (by omega),?_⟩
  have h₈ := hw'.left
  have h₉ := (lower_row_cost hp hu hc).trans (term_mono (by
    have h₁₀ := Nat.mul_le_mul_left j (show p^2 ≤ p*(p+1) by rw [sq,Nat.mul_succ];omega)
    omega : j*p^2 ≤ t-1))
  have h₁₀ := hw'.cost
  have h₁₁ := Nat.mul_le_mul_right (a t-a (t-1)) (show Q c R ≤ a p by omega)
  apply Nat.lt_of_mul_lt_mul_left (a:=a p)
  rw [Nat.mul_left_comm,Nat.mul_comm (a p),quot,←sq]
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_band_fall
