import A211384Jump17Double
import A211384MidRatio

/-!
# A forbidden tripling quotient and a count of the necessary jumps
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

/-- Divisibility at the penultimate point forces a strict jump on this class. -/
theorem residue_jump (ht : 3≤t) (hp : t.Prime) (hc : t%16=11)
    (hv : mult 3 t<20) : mult 3 (t-1)≠mult 3 t := by
  intro hs
  have h₀ := scale_constant_dvd ht hp hs
  rw [show a 3=4 by decide] at h₀
  have h₁ := (by decide : 72∣a 16).trans (term_dvd (show 16∣3*t-1 by omega))
  have h₂ := (by decide : 12∣a 6).trans (term_dvd (show 6∣3*(t-1) by omega))
  have h₃ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₄ := increasing (show 3*t-1<3*t by omega)
  have h₅ : a (3*t) = a (3*(t-1)) + mult 3 t := by
    rw [mult_eq 3 t,mult_eq 3 (t-1),hs,OMA.A211384.prime_increment t ht hp,mul_add,mul_one]
  have he : mult 3 t=16 := by omega
  have hg := mult_eq 3 (t-1)
  rw [hs,he] at hg
  omega

/-- Each exceptional prime consumes at least a whole copy of the starting value. -/
theorem tripling_gap (hm : 2^128≤ m) (hp : t.Prime) (hc : t%16=11)
    (hl : m<t) (hu : 3*t<n) (hx : a n≤20*a m) :
    a (3*(t-1))+a m ≤ a (3*t) := by
  have h₁ := increasing hl
  have h₂ := increasing hu
  have h₃ := Nat.lt_of_mul_lt_mul_right (show mult 3 t*a t<20*a t by rw [←mult_eq];omega)
  by_contra! h
  exact residue_jump (by norm_num at hm;omega) hp hc h₃
    (bounded_steady (by decide) hm hp hl hu hx (by decide : 1≤3) le_rfl h)

def special (m n : ℕ) : Finset ℕ :=
  (Ioc m n).filter fun t ↦ t.Prime ∧ t%16=11 ∧ 3*t<n

theorem special_bound (hm : 2^128≤ m) (hn : 3*m≤n) (hx : a n≤20*a m) :
    a (3*m) + (special m n).card*a m ≤ a n := by
  let S := special m n
  suffices ∀ T : Finset ℕ, T⊆S → ∀ j, m≤j → (∀ i ∈ T, i≤j) →
      a (3*m) + T.card*a m ≤ a (3*j) by
    exact (this S le_rfl (n/3) (by omega) (fun i hi => by
      have := (mem_filter.mp hi).2.2.2;omega)).trans (increasing.monotone (by omega))
  intro T
  induction T using Finset.induction_on_max with
  | empty =>
    intro _ j hj _
    simpa using increasing.monotone (Nat.mul_le_mul_left 3 hj)
  | @insert i T hmax ih =>
    intro ht j _ hb
    have hi := ht (mem_insert_self i T)
    obtain ⟨⟨hl,_⟩,hp,hr,hu⟩ := (mem_filter.mp hi).imp_left mem_Ioc.mp
    have h₀ : i∉T := fun h => (hmax i h).false
    have h₁ := ih ((subset_insert i T).trans ht) (i-1) (by omega) fun l hh => by
      have := hmax l hh
      omega
    have h₂ := tripling_gap hm hp hr hl hu hx
    have h₃ := increasing.monotone (Nat.mul_le_mul_left 3 (hb i (mem_insert_self i T)))
    rw [card_insert_of_notMem h₀,add_mul,one_mul]
    omega

theorem at_most_nine (hm : 2^128≤ m) (hv : 10*a m≤a (2*m)) (hx : a (4*m)≤20*a m) :
    (special m (4*m)).card≤9 := by
  have h := special_bound hm (by omega) hx
  have h₁ := increasing (show 2*m<3*m by norm_num at hm;omega)
  by_contra! h₂
  have := Nat.mul_le_mul_right (a m) (show 10≤ (special m (4*m)).card by omega)
  omega

end A211384Edge18
#print axioms A211384Edge18.residue_jump
#print axioms A211384Edge18.tripling_gap
#print axioms A211384Edge18.special_bound
#print axioms A211384Edge18.at_most_nine
