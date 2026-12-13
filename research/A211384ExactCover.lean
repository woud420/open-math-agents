import A211384Reverse

/-!
# An elementary comparison of reversed crossings

If t is an odd prime, a(2t) ≥ 3a(t). Therefore in the last p indices
before a putative exact square, the increase across a reversed crossing
for a prime u ≥ 2t is at most one third of the increase for t. Three such
crossings with strict overlap cannot cover the crossing for t. This avoids
a forward crossing, a growth hypothesis, and an asymptotic lower cutoff.
-/

namespace A211384ExactCover
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384Reverse
set_option maxHeartbeats 1400000

theorem double_prime {t : ℕ} (ht : t.Prime) (ht3 : 3 ≤ t) :
    3 * a t ≤ a (2*t) := by
  have h₂ : 2 ∣ t-1 := by obtain ⟨m,hm⟩ := ht.odd_of_ne_two (by omega); omega
  have h₃ := (show 3 ∣ a 2 by decide).trans (term_dvd h₂)
  have hu := OMA.A211384.prime_increment t ht3 ht
  have hc := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ a t by omega)
  have hd := (show 3 ∣ a 2 by decide).trans (term_dvd (dvd_mul_right 2 t))
  exact Nat.le_of_dvd (positive _ (by omega)) (hc.mul_dvd_of_dvd_of_dvd hd (term_dvd (dvd_mul_left ..)))

theorem width_comparison {p t d e u j k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) (ht : Pair p t d e) (hu : Pair p u j k)
    (h : 2*t ≤ u) : 3*(a k-a j) ≤ a e-a d := by
  have hx := exact_width hp hp3 he ht
  have hy := exact_width hp hp3 he hu
  have h₀ := increasing ht.large
  have h₁ := increasing.monotone ht.left
  have h₂ := increasing.monotone hu.right
  have h₃ := increasing ht.ordered
  have h₄ := (A211384SquareInterval.equality hp hp3
    (A211384GapDescent.equality hp hp3 he) he).1
  have hw : a (p^2) = a (p*(p-1)) + a p := by
    rw [he,h₄,OMA.A211384.prime_increment p hp3 hp]
    ring
  have h₅ := (double_prime ht.prime (by have := ht.large; omega)).trans
    (increasing.monotone h)
  by_contra! hn
  have h₆ := Nat.mul_le_mul_left (a t) (show a e-a d+1 ≤ 3*(a k-a j) by omega)
  rw [mul_add,mul_one,hx,← mul_assoc,mul_comm (a t) 3] at h₆
  have h₇ := Nat.mul_le_mul_right (a k-a j) h₅
  omega

theorem cover {p t d e u j k v l m w r s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ht : Pair p t d e) (hu : Pair p u j k) (hv : Pair p v l m) (hw : Pair p w r s)
    (hj : j ≤ d) (hl : l < k) (hr : r ≤ m) (he : e ≤ s)
    (htu : 2*t ≤ u) (htv : 2*t ≤ v) (htw : 2*t ≤ w) :
    (a p)^2 < a (p^2) := by
  have hbase := (A211384Strict.product hp.one_lt hp hp3 (dvd_refl _)).1
  rw [← sq,← sq] at hbase
  refine lt_of_le_of_ne hbase ?_
  intro heq
  have h₁ := width_comparison hp hp3 heq.symm ht hu htu
  have h₂ := width_comparison hp hp3 heq.symm ht hv htv
  have h₃ := width_comparison hp hp3 heq.symm ht hw htw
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

theorem offsets {p t u v w : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ht : t.Prime) (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (hp₁ : p < t) (htu : 2*t ≤ u) (htv : 2*t ≤ v) (htw : 2*t ≤ w)
    (ht₀ : 0 < p^2/t) (hu₀ : 0 < p^2/u) (hv₀ : 0 < p^2/v) (hw₀ : 0 < p^2/w)
    (hu₁ : p^2%u + p^2/u ≤ p) (hv₁ : p^2%v + p^2/v ≤ p) (hw₁ : p^2%w + p^2/w ≤ p)
    (h₁ : p^2%t + p^2/t ≤ p^2%u + p^2/u)
    (h₂ : p^2%u < p^2%v + p^2/v) (h₃ : p^2%v ≤ p^2%w + p^2/w)
    (h₄ : p^2%w ≤ p^2%t) : (a p)^2 < a (p^2) := by
  have hp₂ : p ≤ p^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hp.pos
  exact cover hp hp3 (pair ht hp₁ ht₀ (h₁.trans hu₁))
    (pair hu (by omega) hu₀ hu₁) (pair hv (by omega) hv₀ hv₁) (pair hw (by omega) hw₀ hw₁)
    (by omega) (by omega) (by omega) (by omega) htu htv htw

private theorem quotient {p t a b c d : ℕ} (hp : 0 < p) (ht : 0 < t) (hc : 0 < c)
    (h₁ : a*p ≤ b*t) (h₂ : c*t ≤ d*p) :
    a*(p^2/t) ≤ b*p ∧ c*p < d*(p^2/t+1) := by
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hp
    calc
      a*(p^2/t)*p = a*p*(p^2/t) := by ring
      _ ≤ b*t*(p^2/t) := Nat.mul_le_mul_right _ h₁
      _ ≤ b*p*p := by
        rw [mul_assoc,mul_assoc b p p,← sq]
        exact Nat.mul_le_mul_left b (Nat.mul_div_le _ _)
  · have hd : 0 < d := Nat.pos_of_mul_pos_right ((Nat.mul_pos hc ht).trans_le h₂)
    suffices c*p*t < d*(p^2/t+1)*t from Nat.lt_of_mul_lt_mul_right this
    calc
      c*p*t = c*t*p := by ring
      _ ≤ d*p*p := Nat.mul_le_mul_right p h₂
      _ = d*p^2 := by ring
      _ < d*(p^2/t+1)*t := by
        rw [mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)) hd

/-- Coordinates are the prime divided by p and the remainder (p² mod prime) divided by p.
Use (1.4,1.5) × (.13,.17) and (3,3.2) × J, with J = (.60,.66), (.37,.40), (.11,.12). -/
theorem four_boxes {p t u v w : ℕ} (hp : p.Prime) (hp' : 50 ≤ p)
    (ht : t.Prime) (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (ht₁ : 7*p ≤ 5*t) (ht₂ : 2*t ≤ 3*p)
    (ht₃ : 13*p ≤ 100*(p^2%t)) (ht₄ : 100*(p^2%t) ≤ 17*p)
    (hu₁ : 3*p ≤ u) (hu₂ : 5*u ≤ 16*p)
    (hu₃ : 60*p ≤ 100*(p^2%u)) (hu₄ : 100*(p^2%u) ≤ 66*p)
    (hv₁ : 3*p ≤ v) (hv₂ : 5*v ≤ 16*p)
    (hv₃ : 37*p ≤ 100*(p^2%v)) (hv₄ : 100*(p^2%v) ≤ 40*p)
    (hw₁ : 3*p ≤ w) (hw₂ : 5*w ≤ 16*p)
    (hw₃ : 11*p ≤ 100*(p^2%w)) (hw₄ : 100*(p^2%w) ≤ 12*p) :
    (a p)^2 < a (p^2) := by
  obtain ⟨ht₅,ht₆⟩ := quotient hp.pos ht.pos (by decide : 0 < 2) ht₁ ht₂
  obtain ⟨hu₅,hu₆⟩ := quotient hp.pos hu.pos (by decide : 0 < 5) (b:=1) (by omega : 3*p ≤ 1*u) hu₂
  obtain ⟨hv₅,hv₆⟩ := quotient hp.pos hv.pos (by decide : 0 < 5) (b:=1) (by omega : 3*p ≤ 1*v) hv₂
  obtain ⟨hw₅,hw₆⟩ := quotient hp.pos hw.pos (by decide : 0 < 5) (b:=1) (by omega : 3*p ≤ 1*w) hw₂
  exact offsets hp (by omega) ht hu hv hw (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

end A211384ExactCover
