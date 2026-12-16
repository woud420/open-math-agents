import A211384Jump17Reduction
import A211384EvenTripleTwice

/-!
# What remains at the first doubling quotient below four
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800
variable {N n p q r d u v z m x y k C H i B : ℕ}

theorem four_times (hl : FirstLow (4*q)) (hq : q.Prime) (he : ¬Earlier (8*q)) :
    mult 2 (4*q)=3 ∧ mult 2 (2*q)=6 ∧ mult 2 (4*q-1)=4 ∧
    a (8*q)=18*a (2*q) ∧ ¬2∣a (2*q) := by
  have hn := hl.large
  have hv := hl.2.1
  have hw := hl.prev
  have hh := (three_jump hl.1 hv hw).2.1
  have hc := cover_pow_prime hq 1
  rw [show 2^1=2 by decide,show mult 2 2=2 by decide] at hc
  have hd : M (4*q)∣2*a (2*q) := by
    rw [show 4*q=2*(2*q) by omega]
    exact hc.modulus (by omega)
  have hm := Nat.le_of_dvd (show 0<2*a (2*q) from Nat.mul_pos (by decide) (pos _ (by omega))) hd
  have hf := Nat.mul_le_mul_right (a (2*q)) (four_eighteen (by omega : 200≤2*q) (by omega) he)
  have hs := Nat.mul_le_mul_right (a (4*q)) hv
  rw [←mult_eq,show 4*(2*q)=8*q by omega] at hf
  rw [←mult_eq,show 2*(4*q)=8*q by omega] at hs
  have h₁ : a (4*q)=6*a (2*q) := by omega
  have h₂ : a (8*q)=18*a (2*q) := by omega
  have h₃ : mult 2 (4*q)=3 := by
    apply Nat.eq_of_mul_eq_mul_right (pos (4*q) (by omega))
    rw [←mult_eq,show 2*(4*q)=8*q by omega];omega
  have h₄ : mult 2 (2*q)=6 := by
    apply Nat.eq_of_mul_eq_mul_right (pos (2*q) (by omega))
    rw [←mult_eq,show 2*(2*q)=4*q by omega,h₁]
  have hg := greedy (4*q) (by omega)
  have h₅ : mult 2 (4*q-1)=4 := by
    by_contra! h
    have := Nat.mul_le_mul_right (a (4*q-1)) (show 5≤ mult 2 (4*q-1) by omega)
    rw [←mult_eq] at this
    have h₆ := increasing (show 2*(4*q-1)<8*q by omega)
    omega
  refine ⟨h₃,h₄,h₅,h₂,?_⟩
  intro h
  have h₆ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 q))
  have h₇ : a 4 ∣ a (2*q) := by rw [show a 4=6 by decide];omega
  have hx : M (4*q)∣a (2*q) := by
    apply A211384Drop.from_cofactors (by omega)
    intro p hp
    obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    rcases hp.dvd_mul.mp hpd with h|h
    · have h' : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p∣2^2 from h))
      rw [h',show 4*q/2=2*q by omega]
    rw [(Nat.prime_dvd_prime_iff_eq hp hq).mp h,Nat.mul_div_cancel _ hq.pos]
    exact h₇
  have := Nat.le_of_dvd (pos _ (show 0<2*q by omega)) hx
  have := pos (2*q) (by omega)
  omega

def IsolatedBinary (d : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ mult 2 d=3 ∧ mult 2 (d-1)=4 ∧
  ((d=2*q ∧ mult 2 q=9 ∧ q%12=11) ∨ (d=4*q ∧ mult 2 (2*q)=6 ∧ ¬2∣a (2*q)))

theorem first_four (hl : FirstLow d) (he : ¬Earlier (2*d)) :
    Simultaneous 8 d ∨ IsolatedBinary d := by
  have hn := hl.large
  rcases classify (H:=8) (by omega) (by omega) hl.composite with h|⟨p,h⟩
  · exact .inl h
  have hp := Nat.prime_of_mem_primeFactors h.1
  have hp₀ := hp.two_le
  rcases h.shape (by omega) with ⟨i,hi⟩|⟨i,q,hq,_,hd,hb⟩
  · cases i with
    | zero => exact (hl.composite (by rwa [hi,pow_one])).elim
    | succ i => exact (three_no_power hl.1 hl.2.1 hl.prev he hp i hi).elim
  have h₀ : p≤p^(i+1) := Nat.le_self_pow (by omega) _
  have h₁ : p^(i+1)=2 ∨ p^(i+1)=4 ∨ (i=0 ∧ 3≤p) := by
    by_cases hi : i=0
    · rw [hi,pow_one]
      omega
    have h₁ := Nat.pow_le_pow_right hp.pos (show 2≤ i+1 by omega)
    have h₂ : p=2 := by
      by_contra! h'
      have := Nat.pow_le_pow_left (show 3≤p by omega) 2
      omega
    subst p
    have hi' : i=1 := by
      by_contra! hh
      have := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤ i+1 by omega)
      omega
    rw [hi']
    omega
  rcases h₁ with h₁|h₁|⟨rfl,h₁⟩
  · rw [h₁] at hd
    subst d
    obtain ⟨_,hv,hx,_,hr,hw,_⟩ := hl.twice hq (by rwa [show 4*q=2*(2*q) by omega])
    exact .inr ⟨q,hq,hv,hw,.inl ⟨rfl,hx,hr⟩⟩
  · rw [h₁] at hd
    subst d
    obtain ⟨hv,hx,hw,_,hr⟩ := four_times hl hq (by rwa [show 8*q=2*(4*q) by omega])
    exact .inr ⟨q,hq,hv,hw,.inr ⟨rfl,hx,hr⟩⟩
  rw [pow_one] at hd
  subst d
  have := three_semi hp hq h₁ hl.1 hl.2.1 hl.prev he
  omega

end A211384Jump17
#print axioms A211384Jump17.four_times
#print axioms A211384Jump17.first_four
