import A211384Reverse

/-!
# Four prime intervals sufficient for strict growth at a square

In each box the coordinates are t/p and (p² mod t)/p, where t is prime.
The result below is conditional on finding a prime in each box and on
the displayed growth condition. No estimates for exponential sums are used.
-/

namespace A211384Reverse
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix

set_option maxHeartbeats 1400000

private theorem reverse_pair {p t : ℕ} (ht : t.Prime) (hlt : p < t)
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

private theorem bounds {p t : ℕ} (ht : 0 < t) :
    ∀ a b : ℕ, a*t ≤ b*p → a*p < b*(p^2/t+1) ∨ b=0 := by
  intro a b h
  by_cases h' : b = 0
  · exact Or.inr h'
  left
  suffices a*p*t < b*(p^2/t+1)*t from Nat.lt_of_mul_lt_mul_right this
  calc
    a*p*t = a*t*p := by ring
    _ ≤ b*p*p := Nat.mul_le_mul_right p h
    _ = b*p^2 := by ring
    _ < b*(p^2/t+1)*t := by
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)) (by omega)

private theorem upper {p t a b : ℕ} (hp : 0 < p) (h : b*p ≤ a*t) :
    b*(p^2/t) ≤ a*p := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    b*(p^2/t)*p = b*p*(p^2/t) := by ring
    _ ≤ a*t*(p^2/t) := Nat.mul_le_mul_right _ h
    _ ≤ a*p*p := by rw [mul_assoc,mul_assoc a p p,← sq]; exact Nat.mul_le_mul_left a (Nat.mul_div_le _ _)

theorem four_boxes {p t q u v : ℕ} (hp : p.Prime) (hp' : 100 ≤ p)
    (ht : t.Prime) (hq : q.Prime) (hu : u.Prime) (hv : v.Prime)
    (ht₁ : 4*p < 3*t) (ht₂ : 2*t < 3*p)
    (ht₃ : p < 10*(p^2%t)) (ht₄ : 8*(p^2%t) < p)
    (hq₁ : 3*p < 2*q) (hq₂ : 20*q < 31*p)
    (hq₃ : 93*p < 100*(p^2%q)) (hq₄ : 100*(p^2%q) < 99*p)
    (hu₁ : 21*p < 10*u) (hu₂ : 5*u < 11*p)
    (hu₃ : 45*p < 100*(p^2%u)) (hu₄ : 2*(p^2%u) < p)
    (hv₁ : 21*p < 10*v) (hv₂ : 5*v < 11*p)
    (hv₃ : 6*p < 100*(p^2%v)) (hv₄ : 100*(p^2%v) < 9*p)
    (hg : 4*a p < a (21*p/10)) : (a p)^2 < a (p^2) := by
  have ht₅ := upper hp.pos ht₁.le
  have ht₆ := bounds ht.pos 2 3 ht₂.le
  have hq₅ := bounds hq.pos 20 31 hq₂.le
  have hu₅ := upper hp.pos hu₁.le
  have hu₆ := bounds hu.pos 5 11 hu₂.le
  have hv₅ := upper hp.pos hv₁.le
  have hv₆ := bounds hv.pos 5 11 hv₂.le
  have hr := reverse_pair (p:=p) ht (by omega) (by omega) (by omega)
  have hm := reverse_pair (p:=p) hu (by omega) (by omega) (by omega)
  have hl := reverse_pair (p:=p) hv (by omega) (by omega) (by omega)
  exact cover hp (by omega) hr hm hl (by omega) (by omega) (by omega)
    hq (by omega) (by omega) (by omega)
    (hg.trans_le (increasing.monotone (by omega))) (hg.trans_le (increasing.monotone (by omega)))

end A211384Reverse
