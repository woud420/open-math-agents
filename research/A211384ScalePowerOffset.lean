import A211384ScalePowerProduct

/-!
# Quantifying the multiplier for a prime power times an odd prime

Let k be composite, p an odd prime and k−1 a divisor of p−1.
At a least bad kp write U=a(kp)/a(p)=m a(k−1)+1, C=gcd(a(k),a(p))
and G=a(k)−a(k−1). The congruence C(mG−1)≡0 modulo a(k) gives
m C G≥a(k)+C. If k is a power of an odd prime r, divisibility also
gives a(k)≥a(r) a(k/r), while G≤a(k/r). Consequently m C>a(r).
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {k p r j : ℕ}

theorem offset_product (hu : Bad (k*p)) (hk : 26≤k) (hc : ¬k.Prime)
    (hp : 3≤p) (hp' : p.Prime) (he : k-1∣p-1) (hmin : ¬Earlier (k*p)) :
    let C := (a k).gcd (a p)
    let G := a k-a (k-1)
    ∃ m, 2≤m ∧ mult k p=m*a (k-1)+1 ∧ a k∣C*(m*G-1) ∧ a k+C≤m*C*G := by
  intro C G
  have h₀ := factor_predecessor (by omega) hp he
  have h₁ := (Nat.modEq_zero_iff_dvd.mpr (term_dvd h₀)).add_right 1
  rw [←hu.2.2.2.2,zero_add,mult_eq] at h₁
  have h₂ := (Nat.modEq_zero_iff_dvd.mpr (term_dvd he)).add_right 1
  rw [←OMA.A211384.prime_increment _ hp hp',zero_add] at h₂
  have h₃ := h₂.mul_left (mult k p)
  rw [mul_one] at h₃
  have h₄ : 2*a (k-1)<mult k p :=
    lt_of_not_ge (fun h => hmin (first_descent hu hk hc hp hp' he h).2)
  obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' (show 1≤mult k p by omega)).mp (h₁.symm.trans h₃)
  rw [mul_comm] at hm
  have h₅ : 2≤m := by
    by_contra! h
    have h₆ := Nat.mul_le_mul_right (a (k-1)) (show m≤1 by omega)
    rw [one_mul] at h₆
    have := pos (k-1) (by omega)
    omega
  have h₆ : mult k p=m*a (k-1)+1 := by omega
  have h₇ := increasing (show k-1<k by omega)
  have h₈ : 1<m*G := by
    have := Nat.le_mul_of_pos_right m (show 0<G by unfold G;omega)
    omega
  have h₉ : a k∣C*(m*G-1) := by
    obtain ⟨B,hB,_⟩ := product_congruence hu (by omega) hp hp' dvd_rfl he
    have h₁₀ : a k∣C*mult k p := by rw [mul_comm,←hB];exact dvd_mul_right ..
    have h₁₁ : mult k p+(m*G-1)=m*a k := by
      have h₁₂ : a k=a (k-1)+G := (Nat.add_sub_of_le h₇.le).symm
      conv => rhs;rw [h₁₂,mul_add]
      omega
    apply (Nat.dvd_add_iff_right h₁₀).mpr
    rw [←mul_add,h₁₁]
    exact dvd_mul_of_dvd_right (dvd_mul_left ..) _
  have h₁₀ : 0<C := Nat.gcd_pos_of_pos_left _ (pos _ (by omega))
  have h₁₁ := Nat.le_of_dvd (Nat.mul_pos h₁₀ (Nat.sub_pos_of_lt h₈)) h₉
  rw [Nat.mul_sub,mul_one,←mul_assoc,mul_comm C] at h₁₁
  have := pos k (by omega)
  exact ⟨m,h₅,h₆,h₉,by omega⟩

theorem power_offset (hu : Bad (k*p)) (hk : 26≤k) (hc : ¬k.Prime)
    (hp : 3≤p) (hp' : p.Prime) (he : k-1∣p-1) (hmin : ¬Earlier (k*p))
    (hr : r.Prime) (hr' : 3≤r) (h : k=r^(j+1)) :
    ∃ m, 2≤m ∧ mult k p=m*a (k-1)+1 ∧ a r<m*(a k).gcd (a p) := by
  obtain ⟨m,hm,hq,_,hg⟩ := offset_product hu hk hc hp hp' he hmin
  have h₀ : r-1∣k*p-1 := by
    apply dvd_trans _ (factor_predecessor (by omega) hp he)
    rw [h]
    exact Nat.sub_one_dvd_pow_sub_one ..
  have h₁ : r^j ∣ k*p := by
    rw [h,pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  obtain ⟨h₂,h₃⟩ := lifted hr.two_le (pow_pos hr.pos _) hu h₀ h₁
  have h₄ : a r*a (r^j)≤a k := by
    rw [h,pow_succ',h₃,OMA.A211384.prime_increment r hr' hr,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₅ := greedy k (by omega)
  have h₆ : M k≤a (r^j) := by rw [h];exact A211384Prong.power_modulus hr j
  have h₇ := Nat.mul_le_mul_left (m*(a k).gcd (a p)) (h₅.trans h₆)
  have h₈ := Nat.gcd_pos_of_pos_left (a p) (pos k (by omega))
  exact ⟨m,hm,hq,Nat.lt_of_mul_lt_mul_right (by omega :
    a r*a (r^j)<m*(a k).gcd (a p)*a (r^j))⟩

end A211384Global
#print axioms A211384Global.power_offset
