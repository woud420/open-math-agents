import A211384SuperTripleWalk

/-!
# Replacing powers by a product of bounded factors
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Walk
open Finset
variable {n k L H D u v i : ℕ}

theorem replace_factor (ht : 1 < t) (hu : 0 < u) (hv : 0 < v) (hv' : v ≤ D)
    (hs : u*v < n) (hi : n ≤ u*t^i) (hj : u*t^i < n*t) :
    ∃ j m, u*t^i ∣ m ∧ u*v*t^j ∣ m ∧ 0 < m ∧ m ≤ n*t*D ∧
      n ≤ u*v*t^j ∧ u*v*t^j < n*t := by
  have hh : ∃ j, n ≤ u*v*t^j := ⟨i,hi.trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right u hv))⟩
  let j := Nat.find hh
  have hj₀ : n ≤ u*v*t^j := Nat.find_spec hh
  have hj₁ : j ≤ i := Nat.find_min' hh (hi.trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right u hv)))
  have hj₂ : 0 < j := by
    by_contra! h
    rw [show j=0 by omega,pow_zero,mul_one] at hj₀
    omega
  have hx : u*v*t^(j-1)<n := lt_of_not_ge (Nat.find_min hh (show j-1<j by omega))
  have ht₀ : 0<t := by omega
  refine ⟨j,u*v*t^i,?_,Nat.mul_dvd_mul_left _ (pow_dvd_pow t hj₁),by positivity,?_,hj₀,?_⟩
  · rw [mul_right_comm u v]; exact dvd_mul_right ..
  · rw [mul_right_comm u v]; exact Nat.mul_le_mul hj.le hv'
  have := Nat.mul_lt_mul_of_pos_right hx ht₀
  rwa [mul_assoc,←pow_succ,Nat.sub_add_cancel hj₂] at this

theorem replace_all (ht : 1 < t) (hu : 0 < u) (hd : 1 ≤ D)
    (hi : n ≤ u*t^i) (hj : u*t^i < n*t)
    (s : Finset ℕ) (f : ℕ → ℕ) (hp : ∀ d ∈ s, 0 < f d ∧ f d ≤ D)
    (hs : u * (∏ d ∈ s, f d) + 1 = n) :
    Route (n-1) (n*t*D) (u*t^i) (n-1) (#s+1) := by
  induction s using Finset.induction_on generalizing u i with
  | empty =>
    simp only [prod_empty,mul_one] at hs
    have he : n-1=u := by omega
    simp only [card_empty]
    refine .cons (j:=u*t^i) (dvd_refl _) (by rw [he];exact dvd_mul_right ..)
      (by omega) (hj.le.trans (Nat.le_mul_of_pos_right _ hd)) le_rfl (.nil _)
  | @insert d s hds ih =>
    rw [prod_insert hds,←mul_assoc] at hs
    obtain ⟨hv,hv'⟩ := hp d (mem_insert_self ..)
    have hp' : ∀ b ∈ s, 0 < f b ∧ f b ≤ D := fun b hb => hp b (mem_insert_of_mem hb)
    have hpos := Finset.prod_pos (fun b hb => (hp' b hb).1)
    have hlt := Nat.le_mul_of_pos_right (u*f d) hpos
    obtain ⟨j,m,h₁,h₂,h₃,h₄,h₅,h₆⟩ := replace_factor ht hu hv hv' (by omega) hi hj
    rw [card_insert_of_notMem hds]
    exact .cons h₁ h₂ h₃ h₄ (by omega) (ih (Nat.mul_pos hu hv) h₅ h₆ hp' hs)

end Walk

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Walk.replace_all
