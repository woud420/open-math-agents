import A211384Reflect19PrimeGap

/-!
# Relative growth near the geometric mean

Suppose 6 divides a(n), a(n)=a(n−1)+1 and 5a(n−2)<4a(n−1).
Write n−1=pq with p,q prime and g=gcd(a(p),a(q)). A prime at t
with p≤t and t(t−1)<pq forces (5g−1)a(t)² < 4a(p)a(q).
Consequently a(q)>6a(t), even when the two indices are close.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


variable {s t : ℕ}

theorem product_cap (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (hs : 0<s) (ht : 0<t) (hl : s*t≤n-2)
    (hc : (a s).Coprime (a t)) :
    5*(a p).gcd (a q)*a s*a t<4*a p*a q := by
  have h₀ := near_gcd hs ht hl hj
  rw [Nat.Coprime.gcd_eq_one hc,mul_one] at h₀
  have h₁ := (reset_of_jump hn hu h₆ hj).1
  rw [he] at h₁
  have h₂ := Nat.gcd_mul_lcm (a p) (a q)
  rw [←(semi_exact hp hq h₁).1,←he] at h₂
  have h₃ := Nat.mul_lt_mul_of_pos_left h₀ (Nat.gcd_pos_of_pos_left (a q) (pos _ hp.pos))
  rw [mul_left_comm _ 4,h₂] at h₃
  simpa only [mul_comm,mul_assoc,mul_left_comm] using h₃

theorem unit_growth (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (hs : 2 ≤ t) (ht : a t=a (t-1)+1)
    (hl : (t-1)*t≤n-2) (hx : p ≤ t) :
    let g := (a p).gcd (a q)
    (5*g-1)*a t^2 < 4*a p*a q ∧ 6*a t<a q := by
  intro g
  have h₀ := product_cap hn hu h₆ hj hp hq he (show 0<t-1 by omega)
    (show 0<t by omega) hl (by rw [ht];simp)
  obtain ⟨hg,h₁,_⟩ := all_splits hn hu h₆ hj hp hq he
  have h₂ := increasing.monotone hx
  have h₃ : 5*g≤a t := by unfold g;omega
  have h₄ : (5*g-1)*a t ≤ 5*g*a (t-1) := by
    rw [Nat.sub_mul,one_mul]
    have : 5*g*a t=5*g*a (t-1)+5*g := by rw [ht,mul_add,mul_one]
    omega
  have h₅ : (5*g-1)*a t^2<4*a p*a q := by
    rw [sq,←mul_assoc]
    exact (Nat.mul_le_mul_right _ h₄).trans_lt h₀
  have h₇ := Nat.mul_le_mul (show 24≤5*g-1 by unfold g;omega)
    (Nat.mul_le_mul_right (a t) h₂)
  rw [←sq] at h₇
  refine ⟨h₅,Nat.lt_of_mul_lt_mul_left (a:=4*a p) ?_⟩
  exact lt_of_eq_of_lt (by ring : 4*a p*(6*a t)=24*(a p*a t)) (h₇.trans_lt h₅)

theorem divisor_growth (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (hs : 0<s) (hl : s≤p) (hr : s∣q-1) :
    5*(a p).gcd (a q)*a s<4*a p := by
  have h₀ : ¬2∣q := by
    intro hh
    have := (by decide : 3∣a 2).trans (term_dvd (show 2∣n-1 by
      rw [he];exact dvd_mul_of_dvd_right hh p))
    omega
  have h₁ := hq.two_le
  have h₂ : (a s).Coprime (a q) := (show (a (q-1)).Coprime (a q) by
    rw [OMA.A211384.prime_increment _ (by omega) hq];simp).of_dvd_left (term_dvd hr)
  have h₃ : s<p := by
    by_contra! hh
    have : s=p := by omega
    rw [this] at h₂
    have h₄ := (all_splits hn hu h₆ hj hp hq he).1
    rw [Nat.Coprime.gcd_eq_one h₂] at h₄
    omega
  exact Nat.lt_of_mul_lt_mul_right (product_cap hn hu h₆ hj hp hq he hs hq.pos
    (by have := Nat.mul_lt_mul_of_pos_right h₃ hq.pos;omega) h₂)

end A211384Reflect19
#print axioms A211384Reflect19.product_cap
#print axioms A211384Reflect19.unit_growth
#print axioms A211384Reflect19.divisor_growth
