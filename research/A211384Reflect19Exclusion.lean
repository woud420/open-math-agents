import A211384Reflect19PreviousJump

/-!
# A criterion using the index alone and a descent test

If n−1=pq, the divisibility p−1 | q+1 suffices.  No bound on p or q
is needed. When n=2d is a unit step with a(2d)=2a(d), a large enough
ratio between a(d) and a(2(d−1)) therefore excludes this factorization.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}

theorem aligned_index (hn : 4 ≤ n) (he : n-1=p*q) (hd : p-1∣q+1) (hp : 1≤p) :
    p-1∣n := by
  have h₀ := Nat.dvd_add (dvd_mul_right (p-1) q) hd
  rw [Nat.sub_mul,one_mul,show p*q-q+(q+1)=n by
    have := Nat.le_mul_of_pos_left q hp;omega] at h₀
  exact h₀

theorem fifth_both (hn : 4 ≤ n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (hd : p-1∣q+1 ∨ q-1∣p+1) :
    4*a (n-1) ≤ 5*a (n-2) := by
  rcases hd with h|h
  · exact previous_aligned hn hu h₆ hp hq he (aligned_index hn he h hp.pos)
  rw [mul_comm] at he
  exact previous_aligned hn hu h₆ hq hp he (aligned_index hn he h hq.pos)

theorem double_fifth (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (hp : p.Prime) (hq : q.Prime) (he : 2*d-1=p*q)
    (ha : p-1∣q+1 ∨ q-1∣p+1) :
    8*a d ≤ 5*(mult 2 (d-1)*a (d-1))+4 := by
  have h₀ := hu.2.2.2.2
  have h₁ := (by decide : 3∣a 2).trans (term_dvd (dvd_mul_right 2 d))
  have h₂ := mult_eq 2 d
  rw [hv] at h₂
  have h₃ := fifth_both (by omega) h₀ (by omega) hp hq he ha
  rw [←mult_eq,show 2*(d-1)=2*d-2 by omega]
  omega

theorem no_edge (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (hp : p.Prime) (hq : q.Prime) (he : 2*d-1=p*q)
    (ha : p-1∣q+1 ∨ q-1∣p+1)
    (hr : a d=2*a (d-1)+1) : False := by
  have hs := (exact_before hd hu hv hr).2.2.1
  have h₀ := double_fifth hd hu hv hp hq he ha
  rw [hr,hs] at h₀
  omega

end A211384Reflect19
#print axioms A211384Reflect19.fifth_both
#print axioms A211384Reflect19.double_fifth
#print axioms A211384Reflect19.no_edge
