import A211384SuperTripleDualSemi
import A211384SuperTripleDualGap

/-!
# An effective prime gap at a semiprime crossing

Compare the final term to both neighboring prime squares. If Q₂(pq)≤3,
the preceding quotient is larger and p<q≤2p, then the interval (p²,pq]
contains at most 40 primes 257 modulo 432. If the singleton terms have
a common factor, the bound drops to nine and both residue classes work.
-/
namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter Finset
open PairWindow
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {m n p q k D K C G x y : ℕ}

theorem square_cap (hp : p.Prime) (hq : q.Prime) (hl : 3≤p) (ho : p<q)
    (hu : q≤2*p) (h : G*a (2*(p*q)) ≤ C*(a p*a q)) :
    G^2*a (2*(p*q)) ≤ C^2*a (p^2) ∧ G^2*Q 2 (p^2)<C^2 ∨ G=0 ∧ C=0 := by
  by_cases hG : 0<G
  · left
    have h₁ := (Plateau.square (hl.trans ho.le) hq).trans
      (increasing.monotone (show q^2 ≤ 2*(p*q) by rw [sq,←mul_assoc];exact Nat.mul_le_mul_right _ hu))
    have h₂ : G^2*a (2*(p*q)) ≤ C^2*a (p^2) := by
      have hn : 0<2*(p*q) := Nat.mul_pos (by decide) (Nat.mul_pos hp.pos hq.pos)
      apply Nat.le_of_mul_le_mul_right _ (apos hn)
      have hs := Nat.pow_le_pow_left h 2
      rw [mul_pow,mul_pow,mul_pow,←mul_assoc (C^2),sq (a (2*(p*q))),←mul_assoc (G^2)] at hs
      exact hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Plateau.square hl hp)) h₁)
    have h₃ : 2*(p^2) < 2*(p*q) := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left ho hp.pos) (by decide)
    refine ⟨h₂,Nat.lt_of_mul_lt_mul_right (a:=a (p^2)) ?_⟩
    rw [mul_assoc,mul_Q]
    exact (Nat.mul_lt_mul_of_pos_left (increasing h₃) (pow_pos hG _)).trans_le h₂
  by_cases hC : C=0
  · exact .inr ⟨by omega,hC⟩
  left
  rw [show G=0 by omega,zero_pow (by decide : 2≠0),zero_mul,zero_mul]
  exact ⟨Nat.zero_le _,pow_pos (by omega) _⟩

theorem before_three (hp : p.Prime) (hq : q.Prime) (hl : 3≤p) (ho : p<q)
    (hu : q≤2*p) (hv : Q 2 (p*q)≤3) (hw : Q 2 (p*q)<Q 2 (p*q-1)) :
    (a p).gcd (a q)^2*a (2*(p*q)) ≤ 81*a (p^2) ∧
    (a p).gcd (a q)^2*Q 2 (p^2)<81 :=
  (square_cap hp hq hl ho hu (semi_cap hp hq hv hw).1).resolve_right (fun h => (by decide : (3:ℕ)^2≠0) h.2)

theorem sparse_at (hx : 0<x) (ho : x≤y) (h : a (2*y)≤C*a x)
    (S : Finset ℕ) (hs : ∀ p∈S, x<p ∧ p≤y ∧ Hit C p) :
    1947*(S.card+Q 2 x/3) < 1000*C := by
  have h₁ := count hx ho S (by
    intro p hp
    obtain ⟨hl,hu,ht⟩ := hs p hp
    refine ⟨hl,hu,ht.1,ht.2.1,hit_raises ht ?_⟩
    apply Nat.le_of_mul_le_mul_right _ (apos ht.1.pos)
    rw [mul_Q]
    exact ((increasing.monotone (Nat.mul_le_mul_left 2 hu)).trans h).trans
      (Nat.mul_le_mul_left _ (increasing.monotone hl.le)))
  have h₂ := (h₁.bound hx).trans_le (Nat.mul_le_mul_left 1000 h)
  rw [←mul_assoc 1000 C] at h₂
  exact Nat.lt_of_mul_lt_mul_right h₂

theorem forty (hp : p.Prime) (hq : q.Prime) (hl : 3≤p) (ho : p<q)
    (hu : q≤2*p) (hv : Q 2 (p*q)≤3) (hw : Q 2 (p*q)<Q 2 (p*q-1))
    (h₀ : 4≤Q 2 (p^2)) (S : Finset ℕ)
    (hs : ∀ t∈S, p^2<t ∧ t≤p*q ∧ t.Prime ∧ t%432=257) :
    S.card≤40 ∧ (a p).gcd (a q) ≤ 4 ∧ Q 2 (p^2)≤80 := by
  obtain ⟨h₁,h₂⟩ := before_three hp hq hl ho hu hv hw
  have hg := Nat.gcd_pos_of_pos_left (a q) (apos hp.pos)
  have h₃ := (Nat.le_mul_of_pos_left _ (pow_pos hg 2)).trans h₁
  have h₄ := (Nat.le_mul_of_pos_left _ (pow_pos hg 2)).trans_lt h₂
  have h₅ := sparse_at (pow_pos hp.pos 2)
    (by rw [sq];exact Nat.mul_le_mul_left _ ho.le) h₃ S (by
    intro t ht
    obtain ⟨hl,hu,hp,hr⟩ := hs t ht
    refine ⟨hl,hu,hp,by omega,?_⟩
    have h₆ := (show 120∣a 32 by decide +kernel).trans (term_dvd (show 32∣2*(t-1) by omega))
    have h₇ := (show 120∣a 27 by decide +kernel).trans (term_dvd (show 27∣2*t-1 by omega))
    exact le_trans (by decide : 81≤120)
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (apos (by omega))) (Nat.dvd_gcd h₆ h₇)))
  refine ⟨by omega,?_,by omega⟩
  by_contra! h
  have := Nat.mul_le_mul (Nat.pow_le_pow_left (show 5≤(a p).gcd (a q) by omega) 2) h₀
  omega

theorem nine (hp : p.Prime) (hq : q.Prime) (hl : 3≤p) (ho : p<q)
    (hu : q≤2*p) (hv : Q 2 (p*q)≤3) (hw : Q 2 (p*q)<Q 2 (p*q-1))
    (h₀ : 4≤Q 2 (p^2)) (hg : 2≤(a p).gcd (a q))
    (S : Finset ℕ) (hs : ∀ t∈S, p^2<t ∧ t≤p*q ∧ Mark t) : S.card≤9 := by
  obtain ⟨h₁,h₂⟩ := before_three hp hq hl ho hu hv hw
  have h₃ := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg 2)).trans h₁
  have h₄ := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg 2)).trans_lt h₂
  have h₅ := sparse_at (pow_pos hp.pos 2)
    (by rw [sq];exact Nat.mul_le_mul_left _ ho.le)
    (by omega : a (2*(p*q))≤21*a (p^2)) S (by
      intro t ht
      obtain ⟨hl,hu,hm⟩ := hs t ht
      obtain ⟨hp,ht,hg⟩ := marked hm
      exact ⟨hl,hu,hp,ht,by omega⟩)
  omega

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.forty
#print axioms SuperGrowth.Triple.Dual.nine
