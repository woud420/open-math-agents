import A211384Dual18Semi

/-!
# The first low index, with no hypothesis on earlier counterexamples
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem first_four_impossible (hl : FirstLow (4*q)) (hq : q.Prime) : False := by
  have h₀ := hq.pos
  have hc := cover_pow_prime hq 1
  rw [show mult 2 (2^1)=2 by decide,show 2^1=2 by decide] at hc
  rw [show 4*q=2*(2*q) by omega] at hl
  have := A211384Low18.first_twice_modulus hl
  have := Nat.le_of_dvd (by have := pos (2*q) (by omega);omega : 0<2*a (2*q))
    (hc.modulus (by omega))
  omega

theorem first_no_power (hl : FirstLow d) (hp : p.Prime) (k : ℕ) (heq : d=p^(k+2)) :
    False := by
  have hd := hl.large
  let m := p^(k+1)
  have h₁ : d=p*m := by rw [heq,pow_succ']
  have hm : 600≤ m := by
    have hx : p≤ m := Nat.le_self_pow (by omega) _
    by_contra! hh
    have := Nat.mul_le_mul (hx.trans hh.le) hh.le
    omega
  have h₂ := Nat.mul_le_mul_right m hp.two_le
  have h₃ := A211384Edge18.short_growth hm (by omega) hl le_rfl
  have h₄ := (three_jump hl.1 hl.2.1 hl.prev).2.2
  have h₅ : M d≤a m := by rw [heq];exact power_modulus hp (k+1)
  omega

def Special (d : ℕ) := ∃ q : ℕ, q.Prime ∧
  (d=16*q ∨ d=32*q ∨ d=49*q ∨ d=64*q ∨ d=81*q)

theorem first_factors (hl : FirstLow d) :
    Simultaneous 121 d ∨ Special d := by
  have hn := hl.large
  rcases classify (H:=121) (by omega) (by omega) hl.composite with h|⟨p,h⟩
  · exact .inl h
  have hp := Nat.prime_of_mem_primeFactors h.1
  have hp₀ := hp.two_le
  rcases h.shape (by omega) with ⟨i,hi⟩|⟨i,q,hq,_,hd,hb⟩
  · cases i with
    | zero => exact (hl.composite (by rwa [hi,pow_one])).elim
    | succ i => exact (first_no_power hl hp i hi).elim
  by_cases hi : i=0
  · rw [hi,pow_one] at hd hb
    subst d
    have := first_semiprime hl hp hq
    omega
  have h₀ := Nat.pow_le_pow_right hp.pos (show 2≤ i+1 by omega)
  have h₁ : p≤10 := by
    by_contra! hx
    have := Nat.pow_le_pow_left (show 11≤p by omega) 2
    omega
  have h₂ : i≤5 := by
    by_contra! hx
    have h₄ := Nat.pow_le_pow_left hp₀ 7
    have := Nat.pow_le_pow_right hp.pos (show 7≤ i+1 by omega)
    omega
  have hp' : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
    exact (by decide : ∀ i : Fin 11, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7)
      ⟨p,by omega⟩ hp
  have hh : p^(i+1)=4 ∨ p^(i+1)=8 ∨ p^(i+1)=9 ∨ p^(i+1)=25 ∨ p^(i+1)=27 ∨ p^(i+1)=16 ∨
      p^(i+1)=32 ∨ p^(i+1)=49 ∨ p^(i+1)=64 ∨ p^(i+1)=81 := by
    rcases hp' with rfl|rfl|rfl|rfl <;> interval_cases i <;> omega
  rcases hh with h|h|h|h|h|h
  · rw [h] at hd
    exact (first_four_impossible (by rwa [←hd]) hq).elim
  · rw [h] at hd
    exact (A211384Low18.first_eight hq (by rwa [←hd])).elim
  · rw [h] at hd
    exact (first_nine_impossible (by rwa [←hd]) hq).elim
  · rw [h] at hd
    exact (first_twenty_five_impossible (by rwa [←hd]) hq).elim
  · rw [h] at hd
    exact (first_twenty_seven_impossible (by rwa [←hd]) hq).elim
  right
  refine ⟨q,hq,?_⟩
  rcases h with h|h|h|h|h <;> rw [h] at hd <;> omega

end A211384Dual18
#print axioms A211384Dual18.first_factors
