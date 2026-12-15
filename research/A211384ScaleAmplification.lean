import A211384GreedyFactorChain

/-!
# A product bound for a multiple of an odd prime

Write n=kp with p an odd prime and k−1 dividing p−1. Set U=a(n)/a(p),
C=gcd(a(k),a(p)) and B=C U/a(k). For a unit step, B is integral and
B times the increment G at k is congruent to C modulo a(k−1).
If k is composite and at least 26, then at a least bad index G≥2.
The strict lower bound U>a(k−1) now gives BG>C, hence BG≥C+a(k−1).

The argument applies to arbitrary common divisors d of k−1 and p−1
provided U≥a(k), and then gives BG≥C+a(d).
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {k p d : ℕ}

private theorem common_pred (hk : 2≤k) (hp : 3≤p) (hd : d∣k-1) (he : d∣p-1) :
    d∣k*p-1 := by
  have := Nat.le_mul_of_pos_left p (show 0<k by omega)
  have h := dvd_add (dvd_mul_of_dvd_left hd p) he
  rw [Nat.sub_mul,one_mul] at h
  rwa [show k*p-1=k*p-p+(p-1) by omega]

theorem product_congruence (hu : Bad (k*p)) (hk : 2≤k)
    (hp : 3≤p) (hp' : p.Prime) (hd : d∣k-1) (he : d∣p-1) :
    let C := (a k).gcd (a p)
    ∃ B, a k*B=mult k p*C ∧
      (a k-a (k-1))*B ≡ C [MOD a d] := by
  intro C
  have h₀ : missing (a k) (a p)∣mult k p := by
    apply (lift_iff (pos _ (by omega : 0<k))).mp
    rw [mul_comm,←mult_eq]
    exact term_dvd (dvd_mul_right ..)
  obtain ⟨B,hB⟩ := h₀
  have h₁ : a k*B=mult k p*C := by
    rw [hB,mul_right_comm,missing,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
  have h₂ := (Nat.modEq_zero_iff_dvd.mpr
    (term_dvd (common_pred hk hp hd he))).add_right 1
  rw [←hu.2.2.2.2,zero_add,mult_eq] at h₂
  have h₃ := (Nat.modEq_zero_iff_dvd.mpr (term_dvd he)).add_right 1
  rw [←OMA.A211384.prime_increment _ hp hp',zero_add] at h₃
  have h₄ := h₃.mul_left (mult k p)
  rw [mul_one] at h₄
  have h₅ := (h₄.symm.trans h₂).mul_right C
  rw [←h₁,one_mul] at h₅
  have h₆ := (Nat.modEq_zero_iff_dvd.mpr (term_dvd hd)).add_right (a k-a (k-1))
  rw [Nat.add_sub_of_le (increasing.monotone (show k-1≤k by omega)),zero_add] at h₆
  exact ⟨B,h₁,(h₆.symm.mul_right B).trans h₅⟩

theorem amplification (hu : Bad (k*p)) (hk : 26≤k) (hc : ¬k.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hd : d∣k-1) (he : d∣p-1)
    (hs : a (k-1)<mult k p) (hmin : ¬Earlier (k*p)) :
    let C := (a k).gcd (a p)
    let G := a k-a (k-1)
    a k*(a d+C) ≤ mult k p*C*G := by
  intro C G
  obtain ⟨B,hB,hm⟩ := product_congruence hu (by omega) hp hp' hd he
  have h₀ := increasing (show k-1<k by omega)
  have h₁ : 2≤G := by
    by_contra! h
    have h₂ : k<k*p := by
      simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (by omega : 0<k)
    exact hmin ⟨k,h₂,by omega,hc,by omega,by omega,by unfold G at *;omega⟩
  have h₂ : 0<C := Nat.gcd_pos_of_pos_left _ (pos k (by omega))
  have h₃ : a k<mult k p*G := by
    have h₄ := Nat.mul_le_mul_right G (show a (k-1)+1≤mult k p by omega)
    rw [add_mul,one_mul] at h₄
    have h₅ := Nat.mul_le_mul_left (a (k-1)) h₁
    have := pos (k-1) (by omega)
    rw [mul_two] at h₅
    unfold G at *
    omega
  have h₄ : C<G*B := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a k)
    rw [mul_left_comm,mul_comm G,hB,mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right h₃ h₂
  have h₅ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₄)
    ((Nat.modEq_iff_dvd' h₄.le).mp hm.symm)
  rw [←hB,mul_assoc,mul_comm B]
  exact Nat.mul_le_mul_left _ (by omega)

theorem aligned_amplification (hu : Bad (k*p)) (hk : 26≤k) (hc : ¬k.Prime)
    (hp : 3≤p) (hp' : p.Prime) (he : k-1∣p-1) (hmin : ¬Earlier (k*p)) :
    let C := (a k).gcd (a p)
    a k*(a (k-1)+C) ≤ mult k p*C*(a k-a (k-1)) := by
  have h := (lifted (by omega : 2≤k) hp'.pos hu
    (common_pred (by omega) hp dvd_rfl he) (dvd_mul_left ..)).1
  exact amplification hu hk hc hp hp' dvd_rfl he (Nat.lt_of_sub_pos h) hmin

theorem aligned_descent (hu : Bad (k*p)) (hk : 26≤k) (hc : ¬k.Prime)
    (hp : 3≤p) (hp' : p.Prime) (he : k-1∣p-1)
    (hs : let C := (a k).gcd (a p)
          mult k p*C*M k < a k*(a (k-1)+C)) : Earlier (k*p) := by
  by_contra h
  exact hs.not_ge ((aligned_amplification hu hk hc hp hp' he h).trans
    (Nat.mul_le_mul_left _ (greedy k (by omega))))

end A211384Global
#print axioms A211384Global.aligned_amplification
#print axioms A211384Global.aligned_descent
