import A211384BoxEffectiveIntervals

/-!
# An explicit cutoff for strict square growth

For every integer p ≥ 10^3600 either a(p²) > a(2p)² or the final
p steps have total increase greater than a(2p). If p is prime then
a(p²) > a(p)². This leaves a finite gap above the verified range.
-/

namespace A211384Effective
open A211384Box SuperGrowth OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 5000

theorem compare {p t d e u j k B m : ℕ} (hp : 2 ≤ p)
    (ht : Pair p t d e) (hu : Pair p u j k) (hm : 0 < m) (h : 2*t*m ≤ u)
    (hB : B ≤ a (t-1)) (hA : a (p^2) ≤ B^2) (hW : a (p^2)-a (p*(p-1)) ≤ B) :
    3*m*(a k-a j) ≤ a e-a d := by
  have ht₀ := ht.large
  have ht₁ : 2*t ≤ u := (Nat.le_mul_of_pos_right _ hm).trans h
  have hx := width hp ht hB hA hW
  have hy := width hp hu (hB.trans (increasing.monotone (by omega))) hA hW
  have h₀ := increasing (show t-1 < t by omega)
  have h₁ := increasing.monotone ht.left
  have h₂ := increasing.monotone hu.right
  have h₃ := increasing ht.ordered
  have h₅ : 3*m*a t ≤ a u := by
    rw [mul_comm 3,mul_assoc]
    exact (Nat.mul_le_mul_left m (double_prime ht.prime (by omega))).trans
      ((multiples (by omega : 0<2*t) m).trans (increasing.monotone (by rwa [mul_comm m])))
  by_contra! hn
  have h₆ := Nat.mul_le_mul_left (a t) (show a e-a d+1 ≤ 3*m*(a k-a j) by omega)
  rw [mul_add,mul_one,hx,← mul_assoc,mul_comm (a t) (3*m)] at h₆
  have h₇ := Nat.mul_le_mul_right (a k-a j) h₅
  omega

theorem cover {p B : ℕ} (hp : Large p) (hb : B ≤ a (2*p)) :
    B^2 < a (p^2) ∨ B < a (p^2)-a (p*(p-1)) := by
  by_contra! hn
  obtain ⟨t,r,q,ht,ht',hr,hr',hq,h₀⟩ := first hp
  obtain ⟨b,hb'⟩ := dense hp
  obtain ⟨m,h,hm,hm',hq',hh⟩ := grid hp ht ht' hq hb'
  have hp₀ := hp.size
  let x (i : ℕ) := p^2-(r+min (h*i) q)
  let z := a (p^2-r)-a (p^2-(r+q))
  have hz : 0 < z := Nat.sub_pos_of_lt (increasing h₀.ordered)
  have hstep (i : ℕ) : 3*m*(a (x i) - a (x (i+1))) ≤ z := by
    let Y := r+min (h*i) q
    obtain ⟨u,j,k,hu,h₁,h₂,h₃⟩ :=
      cover_index (Y:=Y) hp hb' hm' hh (by unfold Y;omega) (by unfold Y;omega)
    have h₄ : j ≤ x (i+1) := by
      unfold Y at h₂
      unfold x
      rw [Nat.mul_succ]
      omega
    have h₅ := increasing.monotone h₄
    have h₆ : a (x i) ≤ a k := increasing.monotone h₃
    have h₇ := compare (by omega) h₀ h₁ (by omega) hu
      (hb.trans (increasing.monotone (by omega))) hn.1 hn.2
    exact (Nat.mul_le_mul_left (3*m) (by omega : a (x i)-a (x (i+1)) ≤ a k-a j)).trans h₇
  have hsum (i : ℕ) : 3*m*(a (x 0)-a (x i)) ≤ i*z := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul i z]
      apply le_trans _ (Nat.add_le_add ih (hstep i))
      rw [←Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
  have hx₀ : x 0=p^2-r := by simp [x]
  have hx₁ : x (3*m-1)=p^2-(r+q) := by unfold x;rw [min_eq_right hq']
  have he := hsum (3*m-1)
  rw [hx₀,hx₁] at he
  exact (Nat.mul_lt_mul_of_pos_right (by omega : 3*m-1<3*m) hz).not_ge he

theorem growth {p : ℕ} (hp : 10^3600 ≤ p) :
    a (2*p)^2 < a (p^2) ∨ a (2*p) < a (p^2)-a (p*(p-1)) :=
  cover (large hp) (le_refl _)

theorem prime_square {p : ℕ} (hp : 10^3600 ≤ p) (hprime : p.Prime) :
    a p ^ 2 < a (p^2) := by
  have hp₀ : 3 ≤ p := (show 3 ≤ 10 by decide).trans
    ((Nat.le_self_pow (by decide : 3600≠0) _).trans hp)
  rcases growth hp with h|h
  · exact (Nat.pow_le_pow_left (increasing.monotone (by omega : p ≤ 2*p)) _).trans_lt h
  have h₁ := product hprime hp₀
  have h₂ := increasing.monotone (by omega : p ≤ 2*p)
  rw [show a p ^ 2 = a p*a (p-1)+a p by
    nth_rw 1 [sq];nth_rw 2 [OMA.A211384.prime_increment p hp₀ hprime]
    rw [mul_add,mul_one]]
  omega
where
  product {p : ℕ} (h : p.Prime) (hp : 3 ≤ p) : a p*a (p-1) ≤ a (p*(p-1)) := by
    have h₁ : (a (p-1)).Coprime (a p) := by
      rw [OMA.A211384.prime_increment p hp h,Nat.coprime_self_add_right]
      exact Nat.coprime_one_right _
    exact Nat.le_of_dvd ((Nat.zero_le _).trans_lt (increasing
      (by exact (Nat.mul_pos (by omega : 0<p) (by omega : 0<p-1)))))
      (h₁.symm.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))

end A211384Effective

#print axioms A211384Effective.growth
#print axioms A211384Effective.prime_square
