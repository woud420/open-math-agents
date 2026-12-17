import A211384Dual18Shift
import A211384Dual18Triple
import A211384GrowthTripleTwinLoss

/-!
# Earlier binary losses on odd proper divisors

At the first quotient two below four with all pair gains below seven,
two odd factors at least eight of the same deletion must have doubling
quotients six and six, or six and nine, unless there is an earlier
binary loss exceeding the factor three.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

variable {u w z : ℕ}

theorem binary_bound (hx : 1<x) (hy : 1<y) (ho : ¬2∣x) (ho' : ¬2∣y)
    (hl : x*y<d) (he : ¬BinaryLoss (2*d)) :
    mult 2 x * mult 2 y ≤ 9*mult 2 (x*y) := by
  have h₀ : termPairs 2 x y ≤ 3*amount 2 x y := le_of_not_gt fun hh =>
    he ⟨x,y,hx,hy,ho,ho',by rw [mul_assoc];omega,hh⟩
  have hp := pos x (by omega)
  have hq := pos y (by omega)
  have hr := pos _ (Nat.mul_pos (by omega : 0<x) (by omega : 0<y))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos hp hq) hr)
  rw [termPairs,A211384Short.Triple.pairs,amount,A211384Short.Triple.singles,
    show a 2=3 by decide,mul_assoc 2 x y,mult_eq 2 x,mult_eq 2 y,mult_eq 2 (x*y)] at h₀
  convert h₀ using 1 <;> ring

theorem odd_six_start (hx : 8≤x) (ho : ¬2∣x) (hu : x≤2500000) :
    6≤ mult 2 x := by
  by_cases h : 155≤x
  · have := initial_forty h hu
    rw [mult_eq] at this
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  unfold mult
  rw [←table_eq (2*x) (by omega) (by omega),←table_eq x (by omega) (by omega)]
  exact (by decide +kernel : ∀ i : Fin 155, 8≤ i.val → ¬2∣i.val →
    6≤table5 (2*i.val)/table5 i.val) ⟨x,by omega⟩ hx ho

theorem odd_prime_start (hf : A211384Jump17.Failure 2 8 4 d)
    (hp : p.Prime) (hs : 8≤p) (hl : p<d) :
    6≤ mult 2 p ∧ (mult 2 p≤9 → 2500000<p ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23) := by
  have h₀ := prime_multiple hp (by omega)
  have h₁ := hf.prior p hs hl
  refine ⟨by omega,fun hh => ?_⟩
  by_cases hb : 2500000<p
  · exact .inl hb
  right
  by_cases hu : 155≤p
  · have := initial_forty hu (le_of_not_gt hb)
    rw [mult_eq 2 p] at this
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  unfold mult at hh
  rw [←table_eq (2*p) (by omega) (by omega),←table_eq p (by omega) (by omega)] at hh
  exact (by decide +kernel : ∀ i : Fin 155, 8≤ i.val → i.val.Prime →
    table5 (2*i.val)/table5 i.val≤9 →
    i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23)
    ⟨p,by omega⟩ hs hp hh

theorem binary_prime_pair (hf : A211384Jump17.Failure 2 8 4 d)
    (hp : p.Prime) (hq : q.Prime) (hs : 8≤p) (ht : 8≤q)
    (hl : p*q<d) (he : ¬BinaryLoss (2*d)) (hu : mult 2 (p*q)≤6) :
    (mult 2 p=6 ∧ mult 2 q=6) ∨
    (mult 2 (p*q)=6 ∧ ((mult 2 p=6 ∧ mult 2 q=9) ∨ (mult 2 p=9 ∧ mult 2 q=6))) := by
  have hp' : ¬2∣p := by have := hp.eq_two_or_odd;omega
  have hq' : ¬2∣q := by have := hq.eq_two_or_odd;omega
  have hh := binary_bound hp.one_lt hq.one_lt hp' hq' hl he
  have hp₀ := (odd_prime_start hf hp hs ((Nat.le_mul_of_pos_right _ hq.pos).trans_lt hl)).1
  have hq₀ := (odd_prime_start hf hq ht ((Nat.le_mul_of_pos_left _ hp.pos).trans_lt hl)).1
  have hp₁ := Nat.mul_le_mul_left (mult 2 p) hq₀
  have hq₁ := Nat.mul_le_mul_right (mult 2 q) hp₀
  have hp₂ := prime_multiple hp (by omega)
  have hq₂ := prime_multiple hq (by omega)
  by_cases hp₃ : mult 2 p=6
  · rw [hp₃] at hh;omega
  have hp₄ : mult 2 p=9 := by omega
  rw [hp₄] at hh
  omega

end A211384Dual18
#print axioms A211384Dual18.binary_prime_pair
#print axioms A211384Dual18.odd_six_start
