import A211384EdgeHalfResidue
import A211384EdgeHalfGrowth

/-!
# Descent for unaligned multiples with a small residue
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {k d p q w : ℕ}

theorem semi_edge_descent (hd : 26 ≤ d) (hk : 2 ≤ k)
    (hv : mult 2 d=2) (ha : a d=2*a (d-1)+1)
    (hw : mult 2 (d-1)=3) (he : 2∣d)
    (hp : p.Prime) (hq : q.Prime) (hs : d=p*q) : Earlier (k*d) := by
  obtain ⟨m,h⟩ := he
  have hm : m.Prime := by
    rw [hs] at h
    rcases Nat.prime_two.dvd_mul.mp (show 2∣p*q from ⟨m,h⟩) with h'|h'
    · rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h' |>.symm] at h
      rwa [←Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h]
    rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h' |>.symm,mul_comm p] at h
    rwa [←Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h]
  clear hs
  subst d
  by_contra hn
  have hl := Nat.mul_le_mul_right (2*m) hk
  have h₀ := (seven_floor (by omega) ha hw (by omega : 4*m-2 < k*(2*m)) hn).1
  have h₁ := (A211384Prong.twice_prime hm (by omega) hv (by omega)).1
  omega

theorem residue_descent (hd : 26 ≤ d) (hk : 2 ≤ k) (hu : Bad (k*d))
    (hv : mult 2 d=2) (hb : a (d-1) ∣ 2*(a (k*d-1)-a ((k-1)*d)))
    (hr : 2*rise k d ≡ 2*w [MOD a (d-1)]) (hw : w ≤ 2)
    (hl : 2*a d ≤ 5*a (d-1))
    (hs : (∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ d=p*q) ∨
      (d ≤ 2^129 ∧ (mult 2 (d/2) < 83 ∨ mult 3 (d/2) < 84)) ∨ d ≤ 5000000) :
    Earlier (k*d) ∨ (w=2 ∧ 4*a d=7*a (d-1)+2 ∧ a (d-1)%12=10 ∧
      mult 2 (d-1)=3 ∧ 2∣d ∧ ¬3∣d-1) := by
  have hi := partial_inverse hk (by omega : 1 < d) hu hb hr
  rcases partial_double hd hv hi hw hl with ⟨_,ha,_,h₀,he⟩|h
  · left
    rcases hs with ⟨p,q,hp,hq,h⟩|⟨h,h'⟩|h
    · exact semi_edge_descent hd hk hv ha h₀ he hp hq h
    · obtain ⟨m,hm⟩ := he
      subst d
      rw [show 2*m/2=m by omega] at h'
      obtain ⟨_,_⟩ := eighty_three (by omega) ha h₀ (by norm_num at h ⊢;omega)
      omega
    exact (no_edge (by omega) h ha).elim
  exact .inr h

end A211384Edge
#print axioms A211384Edge.semi_edge_descent
#print axioms A211384Edge.residue_descent
