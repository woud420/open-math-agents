import A211384ExactCover

/-!
# Reversed crossings with an unrestricted square term

Here p may be composite. Four primes suffice to force a lower bound on
at least one of the values A = a(p²), W = A − a(p(p−1)). The coefficient
can be chosen by placing the first prime above the corresponding multiple
of p. For prime p, doubling before applying the bound supplies a gain.
-/

namespace A211384ExactScale
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384Reverse A211384ExactCover

set_option maxHeartbeats 1500000

theorem multiples {p : ℕ} (hp : 0 < p) (k : ℕ) :
    k*a p ≤ a (k*p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := increasing (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) hp)
    obtain ⟨m,hm⟩ := term_dvd (dvd_mul_left p (k+1))
    have hl : k < m := Nat.lt_of_mul_lt_mul_right
      (show k*a p < m*a p by rw [mul_comm m,← hm]; exact ih.trans_lt h)
    rw [hm,mul_comm (a p)]
    exact Nat.mul_le_mul_right _ hl

theorem width {p t d e B : ℕ} (hp : 2 ≤ p) (h : Pair p t d e)
    (hB : B ≤ a (t-1)) (hA : a (p^2) ≤ B^2) (hW : a (p^2)-a (p*(p-1)) ≤ B) :
    a t * (a e - a d) = a e := by
  have ht := OMA.A211384.prime_increment _ (by have := h.large; omega) h.prime
  have h₁ := increasing.monotone h.left
  have h₂ := increasing h.ordered
  have h₃ := increasing.monotone h.right
  have h₀ := positive t h.prime.pos
  obtain ⟨u,hu⟩ := term_dvd h.first
  obtain ⟨v,hv⟩ := term_dvd h.second
  have hv₀ := Nat.pos_of_mul_pos_left (show 0 < a t*v by omega)
  have hvB : v < B := by
    by_contra! hn
    have hs := Nat.mul_lt_mul_of_pos_right (show B < a t by omega) hv₀
    have hh := Nat.mul_le_mul_left B hn
    rw [sq B] at hA
    omega
  have hve : v = u := by
    rcases lt_trichotomy u v with hlt|hmid|hgt
    · have hh := Nat.mul_le_mul_left (a (t-1)) (show u+1 ≤ v by omega)
      rw [Nat.mul_succ,← hu] at hh
      rw [ht,add_mul,one_mul] at hv
      omega
    · exact hmid.symm
    · have hh := Nat.mul_le_mul_left (a (t-1)) (show v+1 ≤ u by omega)
      rw [Nat.mul_succ,← hu] at hh
      rw [ht,add_mul,one_mul] at hv
      omega
  rw [← hve] at hu
  have hd : a e - a d = v := by rw [ht,add_mul,one_mul] at hv; omega
  rw [hd,← hv]

theorem compare {p t d e u j k B : ℕ} (hp : 2 ≤ p)
    (ht : Pair p t d e) (hu : Pair p u j k) (h : 2*t ≤ u)
    (hB : B ≤ a (t-1)) (hA : a (p^2) ≤ B^2) (hW : a (p^2)-a (p*(p-1)) ≤ B) :
    3*(a k-a j) ≤ a e-a d := by
  have hx := width hp ht hB hA hW
  have hy := width hp hu (hB.trans (increasing.monotone (by omega))) hA hW
  have h₀ := increasing (show t-1 < t by have := ht.large; omega)
  have h₁ := increasing.monotone ht.left
  have h₂ := increasing.monotone hu.right
  have h₃ := increasing ht.ordered
  have h₅ := (double_prime ht.prime (by have := ht.large; omega)).trans
    (increasing.monotone h)
  by_contra! hn
  have h₆ := Nat.mul_le_mul_left (a t) (show a e-a d+1 ≤ 3*(a k-a j) by omega)
  rw [mul_add,mul_one,hx,← mul_assoc,mul_comm (a t) 3] at h₆
  have h₇ := Nat.mul_le_mul_right (a k-a j) h₅
  omega

theorem cover {p t d e u j k v l m w r s B : ℕ} (hp : 2 ≤ p)
    (ht : Pair p t d e) (hu : Pair p u j k) (hv : Pair p v l m) (hw : Pair p w r s)
    (hj : j ≤ d) (hl : l < k) (hr : r ≤ m) (he : e ≤ s)
    (htu : 2*t ≤ u) (htv : 2*t ≤ v) (htw : 2*t ≤ w)
    (hB : B ≤ a (t-1)) :
    B^2 < a (p^2) ∨ B < a (p^2)-a (p*(p-1)) := by
  by_contra! hn
  have h₁ := compare hp ht hu htu hB hn.1 hn.2
  have h₂ := compare hp ht hv htv hB hn.1 hn.2
  have h₃ := compare hp ht hw htw hB hn.1 hn.2
  have h₄ := increasing.monotone hj
  have h₅ := increasing hl
  have h₆ := increasing.monotone hr
  have h₇ := increasing.monotone he
  have h₈ := increasing ht.ordered
  omega

private theorem pair {p t : ℕ} (ht : t.Prime) (hlt : p < t)
    (h₀ : 0 < p^2/t) (h₁ : p^2%t + p^2/t ≤ p) :
    Pair p t (p^2-(p^2%t + p^2/t)) (p^2-p^2%t) := by
  have h := Nat.div_add_mod (p^2) t
  have h₂ := Nat.le_mul_of_pos_left (p^2/t) ht.pos
  have hd : p^2-(p^2%t + p^2/t) = (t-1)*(p^2/t) := by
    rw [Nat.sub_mul,one_mul]
    omega
  have he : p^2-p^2%t = t*(p^2/t) := by omega
  exact ⟨ht,hlt,by rw [Nat.mul_sub,mul_one,← sq]; omega,by omega,by omega,
    by rw [hd]; exact dvd_mul_right ..,by rw [he]; exact dvd_mul_right ..⟩

theorem offsets {p t u v w B : ℕ} (hp : 2 ≤ p) (hB : B ≤ a (t-1))
    (ht : t.Prime) (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (hp₁ : p < t) (htu : 2*t ≤ u) (htv : 2*t ≤ v) (htw : 2*t ≤ w)
    (ht₀ : 0 < p^2/t) (hu₀ : 0 < p^2/u) (hv₀ : 0 < p^2/v) (hw₀ : 0 < p^2/w)
    (hu₁ : p^2%u + p^2/u ≤ p) (hv₁ : p^2%v + p^2/v ≤ p) (hw₁ : p^2%w + p^2/w ≤ p)
    (h₁ : p^2%t + p^2/t ≤ p^2%u + p^2/u)
    (h₂ : p^2%u < p^2%v + p^2/v) (h₃ : p^2%v ≤ p^2%w + p^2/w)
    (h₄ : p^2%w ≤ p^2%t) :
    B^2 < a (p^2) ∨ B < a (p^2)-a (p*(p-1)) := by
  have hp₂ : p ≤ p^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  exact cover hp (pair ht hp₁ ht₀ (h₁.trans hu₁))
    (pair hu (by omega) hu₀ hu₁) (pair hv (by omega) hv₀ hv₁) (pair hw (by omega) hw₀ hw₁)
    (by omega) (by omega) (by omega) (by omega) htu htv htw hB

private theorem quotient {p t a b c d k : ℕ} (hp : 0 < p) (ht : 0 < t)
    (hc : 0 < c) (hk : 0 < k)
    (h₁ : a*(k*p) ≤ b*t) (h₂ : c*t ≤ d*(k*p)) :
    a*(k*(p^2/t)) ≤ b*p ∧ c*p < d*(k*(p^2/t)+k) := by
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hp
    calc
      a*(k*(p^2/t))*p = a*(k*p)*(p^2/t) := by ring
      _ ≤ b*t*(p^2/t) := Nat.mul_le_mul_right _ h₁
      _ ≤ b*p*p := by
        rw [mul_assoc,mul_assoc b p p,← sq]
        exact Nat.mul_le_mul_left b (Nat.mul_div_le _ _)
  · have hd : 0 < d := Nat.pos_of_mul_pos_right ((Nat.mul_pos hc ht).trans_le h₂)
    suffices c*p*t < d*(k*(p^2/t)+k)*t from Nat.lt_of_mul_lt_mul_right this
    calc
      c*p*t = c*t*p := by ring
      _ ≤ d*(k*p)*p := Nat.mul_le_mul_right p h₂
      _ = (d*k)*p^2 := by ring
      _ < (d*k)*((p^2/t+1)*t) :=
        Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)) (Nat.mul_pos hd hk)
      _ = d*(k*(p^2/t)+k)*t := by ring

structure Boxes (p k t u v w : ℕ) : Prop where
  pt : t.Prime
  pu : u.Prime
  pv : v.Prime
  pw : w.Prime
  tl : k*p < t
  th : 10*t ≤ 11*(k*p)
  trl : 4*p ≤ 100*(k*(p^2%t))
  trh : 100*(k*(p^2%t)) ≤ 9*p
  ul : 22*(k*p) ≤ 10*u
  uh : 10*u ≤ 23*(k*p)
  url : 70*p ≤ 100*(k*(p^2%u))
  urh : 100*(k*(p^2%u)) ≤ 75*p
  vl : 22*(k*p) ≤ 10*v
  vh : 10*v ≤ 23*(k*p)
  vrl : 33*p ≤ 100*(k*(p^2%v))
  vrh : 100*(k*(p^2%v)) ≤ 40*p
  wl : 22*(k*p) ≤ 10*w
  wh : 10*w ≤ 23*(k*p)
  wrl : p ≤ 100*(k*(p^2%w))
  wrh : 100*(k*(p^2%w)) ≤ 3*p

/-- In coordinates (t/(kp), k(p² mod t)/p), take the first prime from
(1,1.1) × (.04,.09), and three from (2.2,2.3) × J, where J ranges over
(.70,.75), (.33,.40), and (.01,.03). -/
theorem boxes {p k t u v w B : ℕ} (hk : 2 ≤ k) (hp : 100*k ≤ p)
    (h : Boxes p k t u v w) (hB : B ≤ a (k*p)) :
    B^2 < a (p^2) ∨ B < a (p^2)-a (p*(p-1)) := by
  obtain ⟨ht,hu,hv,hw,ht₁,ht₂,ht₃,ht₄,hu₁,hu₂,hu₃,hu₄,hv₁,hv₂,hv₃,hv₄,hw₁,hw₂,hw₃,hw₄⟩ := h
  have hp₀ : 0 < p := by omega
  have hk₀ : 0 < k := by omega
  have hp₂ := Nat.mul_le_mul_right p hk
  obtain ⟨ht₅,ht₆⟩ := quotient hp₀ ht.pos (by decide : 0 < 10) hk₀
    (by omega : 1*(k*p) ≤ 1*t) ht₂
  obtain ⟨hu₅,hu₆⟩ := quotient hp₀ hu.pos (by decide : 0 < 10) hk₀ hu₁ hu₂
  obtain ⟨hv₅,hv₆⟩ := quotient hp₀ hv.pos (by decide : 0 < 10) hk₀ hv₁ hv₂
  obtain ⟨hw₅,hw₆⟩ := quotient hp₀ hw.pos (by decide : 0 < 10) hk₀ hw₁ hw₂
  have pos {x : ℕ} (hx : 0 < k*x) : 0 < x := Nat.pos_of_mul_pos_left hx
  have le {x y : ℕ} (hxy : k*x ≤ k*y) : x ≤ y := Nat.le_of_mul_le_mul_left hxy hk₀
  exact offsets (by omega : 2 ≤ p) (hB.trans (increasing.monotone (show k*p ≤ t-1 by omega)))
    ht hu hv hw (by omega) (by omega) (by omega) (by omega)
    (pos (by omega)) (pos (by omega)) (pos (by omega)) (pos (by omega))
    (le (by rw [mul_add]; omega)) (le (by rw [mul_add]; omega)) (le (by rw [mul_add]; omega))
    (le (by rw [mul_add,mul_add]; omega))
    (Nat.lt_of_mul_lt_mul_left (show k*(p^2%u) < k*(p^2%v+p^2/v) by rw [mul_add]; omega))
    (le (by rw [mul_add]; omega)) (le (by omega))

theorem scale {p k t u v w : ℕ} (hk : 2 ≤ k) (hp : 100*k ≤ p)
    (h : Boxes p k t u v w) :
    (k*a p)^2 < a (p^2) ∨ k*a p < a (p^2)-a (p*(p-1)) :=
  boxes hk hp h (multiples (by omega) k)

/-- On the short interval, a unit step forces the square term past
the square of the earlier term at kp. -/
theorem short {p k t u v w H : ℕ} (hk : 2 ≤ k) (hp : 100*k ≤ p)
    (h : Boxes p k t u v w) (hW : a (p^2)-a (p*(p-1)) ≤ a p)
    (hA : a (p^2) = a p * (a (p-1)*H+1))
    (hprime : p.Prime) :
    (a (k*p))^2 < a (p^2) ∧ (a (k*p)/a p)^2 < H := by
  have h₁ := increasing (show p < k*p by have := Nat.mul_le_mul_right p hk; omega)
  have h₂ := (boxes hk hp h (le_refl _)).resolve_right (by omega)
  refine ⟨h₂,?_⟩
  have h₃ := Nat.mul_div_cancel' (term_dvd (dvd_mul_left p k))
  have h₀ := OMA.A211384.prime_increment p (by omega) hprime
  have h₄ : (a (k*p) / a p)^2 > 0 := by
    apply pow_pos
    exact Nat.div_pos h₁.le (positive p hprime.pos)
  rw [← h₃, mul_pow, hA, sq (a p), mul_assoc] at h₂
  have h₅ := Nat.lt_of_mul_lt_mul_left h₂
  by_contra! hn
  have h₆ := Nat.mul_le_mul_left (a (p-1)) hn
  nth_rw 1 [h₀] at h₅
  rw [add_mul, one_mul] at h₅
  omega

theorem nine {p t u v w H : ℕ} (hp : 200 ≤ p)
    (h : Boxes p 2 t u v w) (hW : a (p^2)-a (p*(p-1)) ≤ a p)
    (hA : a (p^2) = a p * (a (p-1)*H+1))
    (hprime : p.Prime) : 9 < H := by
  have h₁ := (short (le_refl 2) hp h hW hA hprime).2
  have h₂ := (Nat.le_div_iff_mul_le (positive p hprime.pos)).mpr (double_prime hprime (by omega))
  exact (Nat.pow_le_pow_left h₂ 2).trans_lt h₁

end A211384ExactScale
