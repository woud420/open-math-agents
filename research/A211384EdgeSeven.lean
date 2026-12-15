import A211384EdgeTripleBound
import A211384EdgeBertrand

/-!
# The doubling quotient at the half index is at least seven
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {m N : ℕ}

theorem triple_between (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) :
    let T := mult 2 m
    let V := mult 3 m
    T<V ∧ 2*V<3*T ∧ 4∣V := by
  intro T V
  have h₀ := increasing (show 2*m<3*m by omega)
  have h₁ := increasing (show 3*m<2*(2*m-1) by omega)
  rw [mult_eq 2 (2*m-1),hw] at h₁
  have h₂ : 2*a (3*m)<3*a (2*m) := by omega
  have h₃ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 m))
  have h₄ : ¬2∣a m := fun h =>
    (show ¬2∣a (2*m) by omega) (h.trans (term_dvd (dvd_mul_left ..)))
  rw [mult_eq 2 m,mult_eq 3 m] at h₀
  rw [mult_eq 2 m,mult_eq 3 m,←mul_assoc,←mul_assoc] at h₂
  rw [mult_eq 3 m] at h₃
  exact ⟨Nat.lt_of_mul_lt_mul_right h₀,Nat.lt_of_mul_lt_mul_right h₂,
    ((Nat.prime_two.coprime_iff_not_dvd.mpr h₄).pow_left 2).dvd_of_dvd_mul_right h₃⟩

theorem not_five (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) : mult 2 m≠5 := by
  obtain ⟨_,_,_⟩ := triple_between hm ha hw
  omega

theorem no_three (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (hn : 4*m-2<N) (he : ¬Earlier N) :
    mult 2 m≠3 := by
  have hd : 5000000<2*m := lt_of_not_ge fun h => no_edge (by omega) h ha
  obtain ⟨t,hp,hl,hu⟩ := A211384EdgeBertrand.between (show 2250000≤ m-1 by omega)
  intro ht
  have hl' : m<t := by
    by_contra! h
    have h' : t=m := by omega
    subst t
    have h₀ := prime_triple (by omega) hp (by omega) he
    have h₁ := increasing (show 3*m<2*(2*m-1) by omega)
    rw [mult_eq 2 (2*m-1),hw] at h₁
    rw [mult_eq 2 m,ht] at ha
    omega
  have := three_interval hm ha hw ht hn he hp hl'
  omega

theorem seven_floor (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (hn : 4*m-2<N) (he : ¬Earlier N) :
    7 ≤ mult 2 m ∧ 8 ≤ mult 3 m ∧ (mult 2 m=7 → mult 3 m=8) := by
  have h₀ := (half_facts hm ha).2.2.1
  have h₁ := mult_lower (show 0< m by omega) 2
  have h₂ := no_three hm ha hw hn he
  have h₃ := not_five hm ha hw
  obtain ⟨_,_,_⟩ := triple_between hm ha hw
  omega

end A211384Edge
#print axioms A211384Edge.triple_between
#print axioms A211384Edge.not_five
#print axioms A211384Edge.no_three
#print axioms A211384Edge.seven_floor
