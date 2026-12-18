import A211384Odd23Core

namespace A211384Odd23
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

open A211384Tri A211384Odd22
variable {s : ℕ}

/-- For primes p below 27 use the previous multiple of four even when
p is three modulo four. -/
theorem factor (hp : p.Prime) (hp' : 5≤p) (hl : p<27 ∨ 4∣p-1) :
    6*a p≤13*a (4*((p-1)/4)) := by
  by_cases h : 4∣p-1
  · rw [Nat.mul_div_cancel' h,OMA.A211384.prime_increment _ (by omega) hp]
    have := pos _ (by omega : 0<p-1)
    omega
  have ho := hp.eq_two_or_odd
  have hf : ∀ j : Fin 27, 5≤j.val → j.val%2=1 → j.val≠15 →
      6*table5 j.val≤13*table5 (4*((j.val-1)/4)) := by decide +kernel
  have hn : p≠15 := fun he => (by decide : ¬Nat.Prime 15) (he ▸ hp)
  have h₀ := hf ⟨p,by omega⟩ hp' (by change p%2=1;omega) hn
  change 6*table5 p≤13*table5 (4*((p-1)/4)) at h₀
  rwa [table_eq p (by omega) (by omega),table_eq _ (by omega) (by omega)] at h₀

theorem right_gain (hp : p.Prime) (hq : q.Prime) (hp' : 5≤p) (hq' : 41≤q)
    (hl : p<27 ∨ 4∣p-1) (hx : 4*x=4*((p-1)/4)) (hy : 2*y=u)
    (hu : u=q-1 ∨ u=q+1) (hm : 14≤ mult 2 (q-1)) :
    (a p*a q)*a 4<a (x*4)*a (y*4) := by
  have h₀ : q-1≤a (q-1) := increasing.id_le _
  have h₁ : 13*a q<a (y*4) := by
    rw [OMA.A211384.prime_increment _ (by omega) hq]
    have h₂ := Nat.mul_le_mul_right (a (q-1)) hm
    rw [←mult_eq] at h₂
    have := increasing.monotone (by omega : 2*(q-1)≤y*4)
    omega
  have h₃ := (Nat.mul_lt_mul_of_pos_left h₁ (Nat.mul_pos (by decide : 0<6) (pos _ hp.pos))).trans_le
    (Nat.mul_le_mul_right _ (factor hp hp' hl))
  rw [←hx,mul_comm 4 x] at h₃
  refine Nat.lt_of_mul_lt_mul_left (show 13*(a p*a q*a 4) < 13*(a (x*4)*a (y*4)) from ?_)
  rw [show a 4=6 by decide]
  rw [show 13*(a p*a q*6)=6*a p*(13*a q) by ring,←mul_assoc 13]
  exact h₃

theorem left_gain (hp : p.Prime) (hq : q.Prime) (hp' : 27≤p) (ho : p≤q)
    (hx : 2*x=p-1) (hy : 4*y=u) (hu : u=q-1 ∨ u=q+1)
    (hm : 8≤ mult 2 (p-1)) :
    (a p*a q)*a 4<a (x*4)*a (y*4) := by
  have h₀ := Nat.mul_le_mul_right (a (p-1)) hm
  rw [←mult_eq] at h₀
  have h₁ := Nat.mul_le_mul h₀ (increasing.monotone (by omega : q-1≤u))
  rw [mul_assoc 8,show 2*(p-1)=x*4 by omega,show u=y*4 by omega] at h₁
  have h₂ := pair_bound hp hq (by omega) ho
  rw [show a 8=18 by decide +kernel] at h₂
  rw [show a 4=6 by decide]
  omega

end A211384Odd23
#print axioms A211384Odd23.factor
#print axioms A211384Odd23.right_gain
#print axioms A211384Odd23.left_gain
