import A211384ProngPack

/-!
# Crossings with a common quotient difference are strictly nested

For t<r, the crossing corresponding to r must strictly contain the
one corresponding to t if their quotient differences agree. Thus
strict ordering of the lower endpoints already implies a bound by H.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem ordered_centers {U Z P W c Y T : ℕ}
    (hz : Y<Z) (hw : Z<W) (hc : 0<c)
    (h₁ : U<c*Z)
    (h₃ : U*Z+U<P*W+P) (h₄ : P*W+c*W≤U*Z+U+Y)
    (h₅ : T∣c*(U*Z)) (h₆ : T∣c*(P*W)) :
    T<c*Y := by
  have h₇ : P≤U := by
    by_contra! h
    have h₈ := Nat.mul_lt_mul_of_pos_left hw hc
    have h₉ := Nat.mul_le_mul (show U+1≤P by omega) hw.le
    rw [add_mul,one_mul] at h₉
    omega
  have h₈ := Nat.mul_lt_mul_of_pos_left hw hc
  have h₉ := Nat.mul_lt_mul_of_pos_left (show U*Z<P*W by omega) hc
  have h₁₀ := Nat.mul_lt_mul_of_pos_left (show P*W<U*Z+Y by omega) hc
  rw [mul_add] at h₁₀
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₉) (Nat.dvd_sub h₆ h₅)
  omega

theorem ordered_difference_ne {p t k r f d : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hw : a (p*(p-1))+a p=a (p^2))
    (ht : t.Prime) (hpt : p<t)
    (hr : r.Prime) (htr : t<r)
    (hk : 2∣k) (hf : 2∣f)
    (hl : p*(p-1)≤k*t) (hm : k*t<(k+1)*(t-1))
    (hsep : k*t<f*r) (hsep' : (k+1)*(t-1)≤(f+1)*(r-1)) (hm' : f*r<(f+1)*(r-1))
    (hu' : (f+1)*(r-1)<p^2)
    (hd : scale p*a (p-1)<d^2)
    (hall : ∀ n, k*t≤2*n → 2*n≤(f+1)*(r-1) → mult 2 n=d) :
    difference k t≠difference f r := by
  have hpr := hpt.trans htr
  have h₀ : 2∣t-1 := by obtain ⟨m,hm⟩ := ht.odd_of_ne_two (by omega);omega
  have h₁ : 2∣r-1 := by obtain ⟨m,hm⟩ := hr.odd_of_ne_two (by omega);omega
  obtain ⟨x,hx⟩ := dvd_mul_of_dvd_left hk t
  obtain ⟨y,hy⟩ := dvd_mul_of_dvd_right h₀ (k+1)
  obtain ⟨z,hz⟩ := dvd_mul_of_dvd_left hf r
  obtain ⟨w,hw'⟩ := dvd_mul_of_dvd_right h₁ (f+1)
  obtain ⟨hl₁,hc,h₂,h₃,h₄,h₅⟩ := center hp hp₀ hu ht hw hpt hl hm
    (by omega) hk hx hy (hall _ (by omega) (by omega)) (hall _ (by omega) (by omega))
  obtain ⟨_,_,h₆,h₇,h₈,h₉⟩ := center hp hp₀ hu hr hw hpr (by omega) hm'
    hu' hf hz hw' (hall _ (by omega) (by omega)) (hall _ (by omega) (by omega))
  have h₁₀ := increasing hsep
  have h₁₁ := increasing.monotone hl
  have h₁₂ := increasing hu'
  have h₁₃ := OMA.A211384.prime_increment p hp₀ hp
  intro he
  unfold difference at he
  rw [←he] at h₆ h₇ h₉
  have h₁₄ := ordered_centers (increasing (show p-1<t-1 by omega))
    (increasing (show t-1<r-1 by omega)) (Nat.sub_pos_of_lt hl₁) h₂
    (by omega) (by omega) h₃ h₇
  exact (h₁₄.trans_le (Nat.mul_le_mul_right _ hc)).not_ge hd.le

#print axioms ordered_difference_ne
end A211384Prong
