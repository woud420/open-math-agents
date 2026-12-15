import A211384ProngCenter

/-!
# Two disjoint prime crossings on a high plateau have distinct differences

The difference c in the quotients belongs to [1,H]. Multiplying the
two terms by c expresses them as AB+A and AB+B with A<B. If the next
crossing has the same c and endpoints CD+C, CD+D with C<D, then
AB+B≤CD+C implies AB<CD, B>C and D>A under the width bound.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem disjoint_centers {U Z P W c Y T : ℕ}
    (hz : Y<Z) (hw : Y<W) (hc : 0<c)
    (h₁ : U<c*Z) (h₂ : P<c*W)
    (h₃ : U*Z+c*Z≤P*W+P) (h₄ : P*W+c*W≤U*Z+U+Y)
    (h₅ : T∣c*(U*Z)) (h₆ : T∣c*(P*W)) :
    T<c*Y := by
  have h₇ : P<c*Z := by
    by_contra! h
    have h₈ := Nat.mul_lt_mul_of_pos_left
      (show Z<W from Nat.lt_of_mul_lt_mul_left (h.trans_lt h₂)) hc
    have h₉ := Nat.mul_le_mul (show U+1≤P by omega) (show Z≤W by
      exact Nat.le_of_mul_le_mul_left h₈.le hc)
    rw [add_mul,one_mul] at h₉
    omega
  have h₈ : U<c*W := by
    by_contra! h
    have h₉ := Nat.mul_le_mul (show P+1≤U by omega)
      (show W≤Z from Nat.le_of_mul_le_mul_left (h.trans h₁.le) hc)
    rw [add_mul,one_mul] at h₉
    omega
  have h₉ := Nat.mul_lt_mul_of_pos_left (show U*Z<P*W by omega) hc
  have h₁₀ := Nat.mul_lt_mul_of_pos_left (show P*W<U*Z+Y by omega) hc
  rw [mul_add] at h₁₀
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₉) (Nat.dvd_sub h₆ h₅)
  omega

def difference (k t : ℕ) := mult (k+1) (t-1)-mult k t

theorem difference_ne {p t k r f d : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hw : a (p*(p-1))+a p=a (p^2))
    (ht : t.Prime) (hpt : p<t)
    (hr : r.Prime) (hpr : p<r)
    (hk : 2∣k) (hf : 2∣f)
    (hl : p*(p-1)≤k*t) (hm : k*t<(k+1)*(t-1))
    (hsep : (k+1)*(t-1)≤f*r) (hm' : f*r<(f+1)*(r-1))
    (hu' : (f+1)*(r-1)<p^2)
    (hd : scale p*a (p-1)<d^2)
    (hall : ∀ n, k*t≤2*n → 2*n≤(f+1)*(r-1) → mult 2 n=d) :
    difference k t≠difference f r := by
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
  have h₁₀ := increasing.monotone hsep
  have h₁₁ := increasing.monotone hl
  have h₁₂ := increasing hu'
  have h₁₃ := OMA.A211384.prime_increment p hp₀ hp
  intro he
  unfold difference at he
  rw [←he] at h₆ h₇ h₉
  have h₁₄ := disjoint_centers (increasing (show p-1<t-1 by omega))
    (increasing (show p-1<r-1 by omega)) (Nat.sub_pos_of_lt hl₁) h₂ h₆
    (by omega) (by omega) h₃ h₇
  exact (h₁₄.trans_le (Nat.mul_le_mul_right _ hc)).not_ge hd.le

#print axioms difference_ne
end A211384Prong
