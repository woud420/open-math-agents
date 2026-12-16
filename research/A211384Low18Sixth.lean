import A211384Low18Gap
import A211384MidRatio

/-!
# The sixth quotient before the first low index and descent at nine times a prime
-/
namespace A211384Low18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k H i : ℕ}


theorem sixth_prior (h : A211384Six18.window 0 15000) (hm : 600≤ m)
    (hlow : ∀ i, m≤ i → i<3*m → 4≤ mult 2 i) (he : ¬Earlier (6*m)) :
    49*a m < a (6*m) := by
  rcases le_total m (2^128) with hh|hh
  · have := A211384Universal.Budget.effective (z:=6*m) hm hh (by omega)
    omega
  by_contra! hb
  obtain ⟨f,hf⟩ := Rotate.seven h (m:=m) (by norm_num at hh ⊢;omega)
    (k:=3000) (by decide)
  let r (i : Fin 3000) := (5*f i-1)/2
  let b (i : Fin 3000) := a (5*f i)+49*a (r i)
  have hc (i : Fin 3000) : a (5*(f i-1))+49*a (r i-1)+a m ≤ b i := by
    obtain ⟨hp,hl,hu,ht⟩ := hf i
    exact fifth_cost hh hb he hlow hp hl hu ht (by unfold r;omega)
  have h₀ (i : Fin 3000) : (i.val+1)*a m ≤ b i := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero =>
      simp only [zero_add,one_mul]
      exact (Nat.le_add_left ..).trans (hc ⟨0,hi⟩)
    | succ i ih =>
      have hi' : i < 3000 := by omega
      have h₁ := f.strictMono (show (⟨i,hi'⟩ : Fin 3000) < ⟨i+1,hi⟩ by simp)
      have h₂ := (ih hi').trans (Nat.add_le_add
        (increasing.monotone (show 5*f ⟨i,hi'⟩ ≤ 5*(f ⟨i+1,hi⟩-1) by omega))
        (Nat.mul_le_mul_left 49 (increasing.monotone
          (show r ⟨i,hi'⟩ ≤ r ⟨i+1,hi⟩-1 by unfold r;omega))))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right h₂ _).trans (hc ⟨i+1,hi⟩)
  have h₁ := h₀ 2451
  change 2452*a m ≤ a (5*f 2451)+49*a (r 2451) at h₁
  have h₂ := (hf 2451).2.2.1
  have h₃ := increasing h₂
  have h₄ := increasing (show r 2451<6*m by unfold r;omega)
  omega

theorem first_triple_modulus (h : A211384Six18.window 0 15000)
    (hl : FirstLow (3*m)) (he : ¬Earlier (6*m)) : 49*a m < 9*M (3*m) := by
  have hd := hl.large
  have h₀ := sixth_prior (m:=m) h (by omega)
    (fun i hi hu => before_low hl (by omega) hu) he
  rw [show 6*m=2*(3*m) by omega] at h₀
  exact h₀.trans_le (three_jump hl.1 hl.2.1 hl.prev).2.2

theorem nine_descent (h : A211384Six18.window 0 15000)
    (hl : FirstLow (9*q)) (hq : q.Prime) : Earlier (18*q) := by
  by_contra he
  have h₀ := (first_nine hl hq he).1
  have h₁ := first_triple_modulus (m:=3*q) h (by rwa [show 3*(3*q)=9*q by omega])
    (by rwa [show 6*(3*q)=18*q by omega])
  rw [show 3*(3*q)=9*q by omega] at h₁
  omega

end A211384Low18
#print axioms A211384Low18.sixth_prior
#print axioms A211384Low18.first_triple_modulus
#print axioms A211384Low18.nine_descent
