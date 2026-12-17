import A211384Reflect19UnitGrowth
import A211384GreedySquareWidth

/-!
# Comparable prime factors of a semiprime predecessor

A large jump before a unit step at n=pq+1 forces 5g a(p)<4a(q),
where g=gcd(a(p),a(q)) is at least five. If s divides q−1 and
s≤p then the quotient a(q−1)/a(s) exceeds 38. For q≤2p this
applies to (q−1)/2. A nearby prime above q gives the same bound
throughout the resulting interval of half-indices.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


variable {s t k i j : ℕ}

private theorem cut_info (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (ho : p≤q) :
    3≤p ∧ p<q ∧ ¬2∣q ∧ 5≤(a p).gcd (a q) ∧
    (a p).gcd (a q)*a (n-1)=a p*a q := by
  have h₀ := (reset_of_jump hn hu h₆ hj).1
  rw [he] at h₀
  have h₁ := Nat.gcd_mul_lcm (a p) (a q)
  rw [←(semi_exact hp hq h₀).1,←he] at h₁
  have h₂ : ¬2∣n-1 := fun h => by
    have := (show 3∣a 2 by decide).trans (term_dvd h);omega
  have h₃ := (large_previous hn hu h₆ hj h₂ hp hq he ho).1
  have h₄ := (all_splits hn hu h₆ hj hp hq he).1
  exact ⟨by omega,(large_previous hn hu h₆ hj h₂ hp hq he ho).2.1,
    fun h => h₂ (by rw [he];exact dvd_mul_of_dvd_right h p),by omega,h₁⟩

theorem major (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (ho : p≤q) :
    5*(a p).gcd (a q)*a p<4*a q := by
  obtain ⟨hp',ho',_,_,hg⟩ := cut_info hn hu h₆ hj hp hq he ho
  have h₀ := Nat.mul_lt_mul_of_pos_left ho' hp.pos
  have h₁ := (prime_square_minimum hp hp').trans
    (increasing.monotone (show p^2≤n-2 by rw [sq];omega))
  have h₂ := Nat.mul_lt_mul_of_pos_left ((Nat.mul_le_mul_left 5 h₁).trans_lt hj)
    (Nat.gcd_pos_of_pos_left (a q) (pos p hp.pos))
  rw [mul_left_comm _ 4,hg,sq] at h₂
  apply Nat.lt_of_mul_lt_mul_right (a:=a p)
  nlinarith only [h₂]

theorem before_major (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (ho : p≤q)
    (hs : 0<s) (hh : 5*(a p).gcd (a q)*a s<4*a p) :
    38*a s<a (q-1) := by
  obtain ⟨hp',_,_,hg,_⟩ := cut_info hn hu h₆ hj hp hq he ho
  have h₀ := major hn hu h₆ hj hp hq he ho
  have h₁ := Nat.mul_le_mul_right (a s) (show 25≤5*(a p).gcd (a q) by omega)
  have h₂ := Nat.mul_le_mul_right (a p) (show 25≤5*(a p).gcd (a q) by omega)
  have h₃ := OMA.A211384.prime_increment q (by omega) hq
  have h₄ := pos _ hs
  omega

theorem through_half (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (ho : p≤q)
    (ht : q ≤ t) (ht' : t.Prime) (hd : s∣t-1) (hs : 0<s)
    (hz : s*t≤n-2) (hi : i ≤ s) (hi' : q-1≤k*i) :
    38< mult k i := by
  have h₀ := (cut_info hn hu h₆ hj hp hq he ho).1
  have h₁ : (a s).Coprime (a t) := (show (a (t-1)).Coprime (a t) by
    rw [OMA.A211384.prime_increment _ (by omega) ht'];simp).of_dvd_left (term_dvd hd)
  have h₂ := product_cap hn hu h₆ hj hp hq he hs ht'.pos hz h₁
  have h₃ : 5*(a p).gcd (a q)*a s<4*a p := Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_le_mul_left _ (increasing.monotone ht)).trans_lt h₂)
  have h₄ := before_major hn hu h₆ hj hp hq he ho hs h₃
  have h₅ := (Nat.mul_le_mul_left 38 (increasing.monotone hi)).trans_lt
    (h₄.trans_le (increasing.monotone hi'))
  rw [mult_eq k i] at h₅
  exact Nat.lt_of_mul_lt_mul_right h₅

theorem comparable (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (ho : p≤q)
    (hh : q≤2*p) :
    39≤ mult 2 ((q-1)/2) ∧ q<2*p-1 := by
  obtain ⟨hp',_,h₀,hg,_⟩ := cut_info hn hu h₆ hj hp hq he ho
  have h₁ : (q-1)/2 ∣ q-1 := ⟨2,by omega⟩
  have h₂ := divisor_growth hn hu h₆ hj hp hq he (show 0<(q-1)/2 by omega)
    (by omega) h₁
  have h₃ := before_major hn hu h₆ hj hp hq he ho (show 0<(q-1)/2 by omega) h₂
  rw [show a (q-1)=mult 2 ((q-1)/2)*a ((q-1)/2) by rw [←mult_eq,show 2*((q-1)/2)=q-1 by omega]] at h₃
  refine ⟨Nat.lt_of_mul_lt_mul_right h₃,?_⟩
  by_contra! h
  rw [show (q-1)/2=p-1 by omega] at h₂
  have := OMA.A211384.prime_increment p hp' hp
  have := Nat.mul_le_mul_right (a (p-1)) (show 25≤5*(a p).gcd (a q) by omega)
  have := pos (p-1) (by omega)
  omega

end A211384Reflect19
#print axioms A211384Reflect19.major
#print axioms A211384Reflect19.through_half
#print axioms A211384Reflect19.comparable
