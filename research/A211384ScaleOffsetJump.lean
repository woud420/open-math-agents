import A211384ScalePowerOffset

/-!
# An exceptional jump when the offset is at most a(r)

Let k be a power of the odd prime r. At a least bad kp, with p an
odd prime and k−1 dividing p−1, write a(kp)=U a(p) and
U=m a(k−1)+1. If m≤a(r) then a(k) does not divide U.
The difference a(kp)−a(k(p−1)) is congruent to U modulo a(p−1).
It is positive and divisible by a(k), so it cannot equal U.
Thus either U>a(p) or the difference is at least U+a(p−1).
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {k p r j m : ℕ}

theorem short_offset (hu : Bad (k*p)) (hk : 26≤k) (hp : 3≤p)
    (he : k-1∣p-1) (hr : r.Prime) (hr' : 3≤r) (h : k=r^(j+1))
    (hm : 2≤m) (hs : m≤a r) (hq : mult k p=m*a (k-1)+1) :
    ¬a k ∣ mult k p := by
  intro hd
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
  let G := a k-a (k-1)
  have h₇ := increasing (show k-1<k by omega)
  have h₈ : 1<m*G := by
    have := Nat.le_mul_of_pos_right m (show 0<G by unfold G;omega)
    omega
  have h₉ : a k∣m*G-1 := by
    apply (Nat.dvd_add_iff_right hd).mpr
    have h₁₀ : mult k p+(m*G-1)=m*a k := by
      have h₁₁ : a k=a (k-1)+G := (Nat.add_sub_of_le h₇.le).symm
      conv => rhs;rw [h₁₁,mul_add]
      omega
    rw [h₁₀]
    exact dvd_mul_left ..
  have h₁₀ : m*G≤a k := (Nat.mul_le_mul hs (h₅.trans h₆)).trans h₄
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₈) h₉
  omega

theorem offset_jump (hu : Bad (k*p)) (hk : 26≤k) (hc : ¬k.Prime)
    (hp : 3≤p) (hp' : p.Prime) (he : k-1∣p-1) (hmin : ¬Earlier (k*p))
    (hr : r.Prime) (hr' : 3≤r) (h : k=r^(j+1))
    (hs : mult k p≤a r*a (k-1)+1) :
    a p<mult k p ∨
      mult k p+a (p-1)≤a (k*p)-a (k*(p-1)) := by
  obtain ⟨m,hm,hq,_,_⟩ := offset_product hu hk hc hp hp' he hmin
  have h₀ := Nat.le_of_mul_le_mul_right
    (by omega : m*a (k-1)≤a r*a (k-1)) (pos _ (by omega))
  have h₁ := short_offset hu hk hp he hr hr' h hm h₀ hq
  have h₂ := Nat.dvd_sub (term_dvd (dvd_mul_right k p)) (term_dvd (dvd_mul_right k (p-1)))
  have h₃ := OMA.A211384.prime_increment p hp hp'
  have h₄ := increasing (show k*(p-1)<k*p-1 by
    have := Nat.le_mul_of_pos_right k (show 0<p by omega)
    rw [Nat.mul_sub,mul_one];omega)
  have h₅ := hu.2.2.2.2
  have h₆ : a (k*(p-1))+1<a (k*p) := by omega
  have h₇ : mult k (p-1)≠mult k p := by
    intro h'
    rw [mult_eq k p,mult_eq k (p-1),h',h₃,mul_add,mul_one,Nat.add_sub_cancel_left] at h₂
    exact h₁ h₂
  rw [mult_eq k (p-1),mult_eq k p,h₃,mul_add,mul_one] at h₆
  rw [mult_eq k (p-1),mult_eq k p,h₃,mul_add,mul_one]
  rcases lt_or_gt_of_ne h₇ with hh|hh
  · have h₈ := Nat.mul_le_mul_right (a (p-1)) hh
    rw [Nat.succ_mul] at h₈
    omega
  have h₈ := Nat.mul_le_mul_right (a (p-1)) hh
  rw [Nat.succ_mul] at h₈
  omega

end A211384Global
#print axioms A211384Global.offset_jump
