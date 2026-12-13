import A211384Crossing
import A211384GapDescent

/-!
# A cover by reversed crossings

In the interval [p(p−1),p²] suppose the total increase is X = a(p)
and the last value is X². For a prime t > p, a multiple of t−1
followed by a multiple of t forces the two term quotients to agree.
Hence the increase is exactly the quotient at the right endpoint.

One such interval for a small prime cannot be covered by two overlapping
intervals for large primes if a forward crossing bounds the small term.
-/

namespace A211384Reverse
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1200000

structure Pair (p t d e : ℕ) : Prop where
  prime : t.Prime
  large : p < t
  left : p*(p-1) ≤ d
  ordered : d < e
  right : e ≤ p^2
  first : t-1 ∣ d
  second : t ∣ e

theorem exact_width {p t d e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) (h : Pair p t d e) :
    a t * (a e - a d) = a e := by
  have ht := OMA.A211384.prime_increment _ (by have := h.large; omega) h.prime
  have hx := increasing h.large
  have hm := increasing.monotone (show p ≤ t-1 by have := h.large; omega)
  have h₁ := increasing.monotone h.left
  have h₂ := increasing h.ordered
  have h₃ := increasing.monotone h.right
  have h₄ := (A211384SquareInterval.equality hp hp3
    (A211384GapDescent.equality hp hp3 he) he).1
  have hw : a (p^2) = a (p*(p-1)) + a p := by
    rw [he,h₄,OMA.A211384.prime_increment p hp3 hp]
    ring
  obtain ⟨u,hu⟩ := term_dvd h.first
  obtain ⟨v,hv⟩ := term_dvd h.second
  have hlow : v ≤ u := by
    by_contra! hn
    have hh := Nat.mul_le_mul_left (a t) hn
    rw [Nat.mul_succ,← hv] at hh
    have hle := Nat.mul_le_mul_right u (show a (t-1) ≤ a t by omega)
    omega
  have hvx : v < a p := by
    by_contra! hn
    have hs := Nat.mul_lt_mul_of_pos_right hx (positive p hp.pos)
    rw [sq (a p)] at he
    have hh' := Nat.mul_le_mul_left (a t) hn
    omega
  have hue : u = v := by
    by_contra hne
    have hh := Nat.mul_le_mul_left (a (t-1)) (show v+1 ≤ u by omega)
    rw [Nat.mul_succ,← hu] at hh
    rw [ht,add_mul,one_mul] at hv
    omega
  rw [hue] at hu
  have hd : a e - a d = v := by rw [ht,add_mul,one_mul] at hv; omega
  rw [hd,← hv]

theorem small_cost {p t d e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) (h : Pair p t d e) (hsize : 4*a p < a t) :
    4*(a e - a d) < a p := by
  have hw := exact_width hp hp3 he h
  have h₁ := increasing h.ordered
  have h₂ := increasing.monotone h.right
  have h₃ := Nat.mul_lt_mul_of_pos_right hsize (show 0 < a e-a d by omega)
  rw [hw,mul_comm 4 (a p),mul_assoc] at h₃
  rw [sq (a p)] at he
  exact Nat.lt_of_mul_lt_mul_left (h₃.trans_le (h₂.trans he.le))

theorem large_cost {p t d e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) (h : Pair p t d e) (hsize : a t < 2*a p) :
    a p ≤ 2*(a e - a d) := by
  have hw := exact_width hp hp3 he h
  have h₁ := increasing h.ordered
  have h₂ := increasing.monotone h.left
  have h₃ := Nat.mul_lt_mul_of_pos_right hsize (show 0 < a e-a d by omega)
  rw [hw,mul_comm 2 (a p),mul_assoc] at h₃
  have h₄ := (A211384SquareInterval.equality hp hp3
    (A211384GapDescent.equality hp hp3 he) he).1
  rw [h₄,mul_comm] at h₂
  have h₅ := Nat.lt_of_mul_lt_mul_left (h₂.trans_lt (h₁.trans h₃))
  rw [OMA.A211384.prime_increment p hp3 hp]
  exact h₅

theorem cover {p t d e u j k v l m q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ht : Pair p t d e) (hu : Pair p u j k) (hv : Pair p v l m)
    (hj : j ≤ d) (hl : l ≤ k) (hm : e ≤ m)
    (hq : q.Prime) (htq : t < q)
    (hr : p^2 % q ≤ p) (hc : q-1 < p^2/q + p^2 % q)
    (hs : 4*a p < a u) (hs' : 4*a p < a v) : (a p)^2 < a (p^2) := by
  have hbase := (A211384Strict.product hp.one_lt hp hp3 (dvd_refl _)).1
  rw [← sq,← sq] at hbase
  refine lt_of_le_of_ne hbase ?_
  intro he
  have hsmall : a t < 2*a p := by
    by_contra! hn
    have hh := hn.trans (increasing.monotone (show t ≤ q-1 by omega))
    exact (ne_of_lt (A211384Crossing.test hp hp3 hq (ht.large.trans htq) hr hc hh)) he
  have h₁ := large_cost hp hp3 he.symm ht hsmall
  have h₂ := small_cost hp hp3 he.symm hu hs
  have h₃ := small_cost hp hp3 he.symm hv hs'
  have h₄ := increasing.monotone hj
  have h₅ := increasing.monotone hl
  have h₆ := increasing.monotone hm
  omega

end A211384Reverse
