import A211384BoxScale
import A211384Super

/-!
# Consequences of cancellation for A211384 at square indices

The finite crossing lemmas are adapted from A211384Reverse, A211384ExactCover
and A211384ExactScale for the standalone sequence in A211384Super.
The sequence conclusions are conditional on A211384Box.Cancellation.
-/

namespace A211384Box

open Filter SuperGrowth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1500000

private theorem positive (n : ℕ) (hn : 0 < n) : 0 < a n :=
  (Nat.zero_le (a 0)).trans_lt (increasing hn)

structure Pair (p t d e : ℕ) : Prop where
  prime : t.Prime
  large : p < t
  left : p*(p-1) ≤ d
  ordered : d < e
  right : e ≤ p^2
  first : t-1 ∣ d
  second : t ∣ e

theorem double_prime {t : ℕ} (ht : t.Prime) (ht3 : 3 ≤ t) :
    3 * a t ≤ a (2*t) := by
  have h₂ : 2 ∣ t-1 := by obtain ⟨m,hm⟩ := ht.odd_of_ne_two (by omega); omega
  have h₃ := (show 3 ∣ a 2 by decide).trans (term_dvd h₂)
  have hu := OMA.A211384.prime_increment t ht3 ht
  have hc := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ a t by omega)
  have hd := (show 3 ∣ a 2 by decide).trans (term_dvd (dvd_mul_right 2 t))
  exact Nat.le_of_dvd (positive _ (by omega)) (hc.mul_dvd_of_dvd_of_dvd hd (term_dvd (dvd_mul_left ..)))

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

private theorem left_multiple {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ L : ℕ, 0 < L ∧ a (p*(p-1)) = a (p-1) * (a p*L) := by
  have hcop : (a (p-1)).Coprime (a p) := by
    rw [OMA.A211384.prime_increment p hp3 hp,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  obtain ⟨L,hL⟩ := hcop.mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_left (p-1) p)) (term_dvd (dvd_mul_right p (p-1)))
  have ht := positive _ (Nat.mul_pos hp.pos (show 0 < p-1 by omega))
  rw [hL] at ht
  exact ⟨L,Nat.pos_of_mul_pos_left ht,by rwa [← mul_assoc]⟩

/-- The square term or the total increase on the final interval dominates
the corresponding value at every fixed multiple of the base index. -/
theorem eventual_scale (hcanc : Cancellation) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ p : ℕ in atTop,
      (a (k*p))^2 < a (p^2) ∨ a (k*p) < a (p^2)-a (p*(p-1)) := by
  filter_upwards [four hcanc (show 0 < k by omega), eventually_ge_atTop (100*k)]
    with p hp hp'
  obtain ⟨t,u,v,w,h⟩ := hp
  exact boxes hk hp' h (le_refl _)

private theorem left_bound {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    a p ^ 2 ≤ a (p*(p-1)) + a p := by
  obtain ⟨L,hL,h⟩ := left_multiple hp hp3
  rw [h, sq]
  have h₁ := Nat.mul_le_mul_left (a (p-1)) (Nat.le_mul_of_pos_right (a p) hL)
  rw [OMA.A211384.prime_increment p hp3 hp] at *
  nlinarith

/-- In particular, the total increase after p(p−1) cannot fit inside
the gap between the lower bound X(X−1) and X². -/
theorem eventual_strict (hcanc : Cancellation) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a p ^ 2 < a (p^2) := by
  filter_upwards [eventual_scale hcanc (le_refl 2), eventually_ge_atTop 3] with p hp hp3
  intro hprime
  have h₂ := increasing (show p < 2*p by omega)
  rcases hp with h|h
  · exact (Nat.pow_le_pow_left h₂.le 2).trans_lt h
  · have := left_bound hprime hp3
    omega

private theorem tight {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hw : a (p^2)-a (p*(p-1)) ≤ a p) :
    ∃ H : ℕ, 0 < H ∧ a (p^2) = a p * (a (p-1)*H+1) := by
  obtain ⟨L,hL,h⟩ := left_multiple hp hp3
  have hlt := increasing (show p*(p-1) < p^2 by
    rw [Nat.mul_sub, mul_one, sq]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega)
  have hd := Nat.dvd_sub (term_dvd (show p ∣ p^2 from dvd_pow_self _ (by decide)))
    (term_dvd (dvd_mul_right p (p-1)))
  have hw' := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
  refine ⟨L,hL,?_⟩
  have he : a (p^2) = a (p*(p-1)) + a p := by omega
  rw [he,h]
  ring

/-- A narrow final interval already forces the multiplier to dominate
the square of the quotient at every fixed multiple kp, without assuming
a unit step at p². -/
theorem eventual_short (hcanc : Cancellation) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)-a (p*(p-1)) ≤ a p →
      ∃ H : ℕ, a (p^2) = a p * (a (p-1)*H+1) ∧
        (a (k*p))^2 < a (p^2) ∧ (a (k*p)/a p)^2 < H ∧ k^2 < H := by
  filter_upwards [four hcanc (show 0 < k by omega), eventually_ge_atTop (100*k)]
    with p hp hp'
  intro hprime hw
  obtain ⟨t,u,v,w,h⟩ := hp
  obtain ⟨H,_,hH⟩ := tight hprime (by omega) hw
  obtain ⟨ha,hb⟩ := short hk hp' h hw hH hprime
  have hq := (Nat.le_div_iff_mul_le (positive p hprime.pos)).mpr (multiples hprime.pos k)
  exact ⟨H,hH,ha,hb,(Nat.pow_le_pow_left hq 2).trans_lt hb⟩

/-- For a unit step at a prime square the only alternative to a narrow
interval is one of width at least X². -/
theorem unit_width {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) :
    a (p^2)-a (p*(p-1)) = a p ∨ a p ^ 2 ≤ a (p^2)-a (p*(p-1)) := by
  have h₁ : p*(p-1) < p^2-1 ∧ p^2-1 = (p-1)*(p+1) := by
    rw [Nat.mul_sub,mul_one,Nat.sub_mul,one_mul,mul_add,mul_one,sq]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega
  have hi := increasing h₁.1
  have hd := term_dvd (show p-1 ∣ p^2-1 from ⟨p+1,h₁.2⟩)
  obtain ⟨T,hT⟩ := Nat.dvd_sub hd (term_dvd (dvd_mul_left (p-1) p))
  have ht : 0 < T := Nat.pos_of_mul_pos_left (by omega : 0 < a (p-1)*T)
  have hX := OMA.A211384.prime_increment p hp3 hp
  have hd' := Nat.dvd_sub (term_dvd (show p ∣ p^2 from dvd_pow_self _ (by decide)))
    (term_dvd (dvd_mul_right p (p-1)))
  have ht' : a p ∣ T-1 := by
    apply (Nat.dvd_add_right hd').mp
    rw [show a (p^2) - a (p*(p-1)) + (T-1) = a p * T by rw [hX,add_mul,one_mul]; omega]
    exact dvd_mul_right ..
  rcases eq_or_ne T 1 with rfl|hne
  · rw [mul_one] at hT
    omega
  · have h₀ := Nat.le_of_dvd (show 0 < T-1 by omega) ht'
    have hm := Nat.mul_le_mul_left (a (p-1)) (show a p+1 ≤ T by omega)
    rw [hX] at hm
    rw [hX]
    right
    have he : a (p^2) - a (p*(p-1)) = a (p-1)*T + 1 := by omega
    rw [he]
    nlinarith

theorem eventual_unit (hcanc : Cancellation) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      (a p)^2 ≤ a (p^2)-a (p*(p-1)) ∨
      (a (p^2)-a (p*(p-1)) = a p ∧
        ∃ H : ℕ, a (p^2) = a p * (a (p-1)*H+1) ∧
          (a (k*p))^2 < a (p^2) ∧ (a (k*p)/a p)^2 < H ∧ k^2 < H) := by
  filter_upwards [eventual_short hcanc hk, eventually_ge_atTop 3] with p ht hp3
  intro hp hu
  rcases unit_width hp hp3 hu with h|h
  · exact .inr ⟨h,ht hp h.le⟩
  · exact .inl h

end A211384Box
