import A211384Dual18Rows

/-!
# A necessary cycle at the first drop. A lone reduced row is possible
only at multiplier two, with a doubling quotient of four.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {d p q r x y u v t k : ℕ} {S : Finset ℕ}

structure Obstruction (d t C : ℕ) (S : Finset ℕ) : Prop extends MinimalFamily d t S where
  large : S ⊆ largeRows d
  low : ∀ p∈S, C≤ mult 2 (d/p)
  needed : ∀ p∈S, 1<need t (d/p)
  circuit : ∃ k row label, Cycle d t S k row label

theorem witness (hd : 2500000<d) (hv : mult 2 d=2) (hw : 2 < mult 2 (d-1))
    (he : ¬Earlier (2*d)) (ht : 0<t) (ha : a (2*d)∣t*M d) {C : ℕ}
    (hU : ∀ p∈largeRows d, C≤ mult 2 (d/p)) (hl : ∀ p∈largeRows d, 1<need t (d/p)) :
    ∃ S, Obstruction d t C S := by
  obtain ⟨S,hS,hf⟩ := (stripped hd hv hw he ha).minimal
  have h₀ (p) (hp : p∈S) := hl p (hS hp)
  exact ⟨S,hf,hS,fun p hp => hU p (hS hp),h₀,hf.cycle ht (hf.toFamily.nontrivial h₀)⟩

theorem low_rows {H C : ℕ} (hf : A211384Jump17.Failure 2 H C d)
    (hh : H≤8) (p) (hp : p∈largeRows d) : C≤ mult 2 (d/p) := by
  obtain ⟨hp,h⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp,_,hd⟩ := Nat.mem_primeFactors.mp hp
  exact hf.prior _ (hh.trans h) (Nat.div_lt_self (Nat.pos_of_ne_zero hd) hp.one_lt)

theorem exact_drop {H C : ℕ} (hf : A211384Jump17.Failure 2 H C d)
    (hh : H≤8) (hc : 3≤C) (hd : 2500000<d) (hv : mult 2 d=2)
    (he : ¬Earlier (2*d)) (ha : a d=M d) : ∃ S, Obstruction d 2 C S := by
  have hw := hf.prior (d-1) (by omega) (by omega)
  exact witness hd hv (by omega) he (by decide) (by rw [mult_eq,hv,ha]) (low_rows hf hh)
    (fun p hp => need_large (by decide) (lt_of_lt_of_le (by omega) (low_rows hf hh p hp)))

def Lone (d : ℕ) : Prop := ∃ p ∈ d.primeFactors, mult 2 (d/p)=4 ∧
    (d/p=18 ∨ (2500000<d/p ∧ ¬(d/p).Prime))

theorem second_drop (hf : A211384Jump17.Failure 2 7 3 d)
    (hd : 2500000<d) (hv : mult 2 d=2)
    (he : ¬Earlier (2*d)) (ha : a d=2*M d) :
    Lone d ∨ ∃ S, Obstruction d 4 3 S := by
  have hw := hf.prior (d-1) (by omega) (by omega)
  by_cases hl : ∀ p∈largeRows d, 1<need 4 (d/p)
  · exact .inr (witness hd hv (by omega) he (by decide)
      (by rw [mult_eq,hv,ha,←mul_assoc];exact dvd_refl _) (low_rows hf (by decide)) hl)
  push Not at hl
  obtain ⟨p,hp,hp'⟩ := hl
  have hu := low_rows hf (by decide) p hp
  obtain ⟨hp,h₀⟩ := Finset.mem_filter.mp hp
  have h₁ := need_pos (row_pos hp) 4
  have h₂ : (mult 2 (d/p)).gcd 4 * need 4 (d/p) = mult 2 (d/p) :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  rw [show need 4 (d/p)=1 by omega,mul_one] at h₂
  have h₃ := Nat.gcd_dvd_right (mult 2 (d/p)) 4
  rw [h₂] at h₃
  have h₄ : mult 2 (d/p)=4 := by
    have := Nat.le_of_dvd (by decide : 0<4) h₃
    by_contra hh
    rw [show mult 2 (d/p)=3 by omega] at h₃
    omega
  refine .inl ⟨p,hp,h₄,?_⟩
  rcases four_option h₀ h₄ with hh|hh
  · have h₅ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    rw [hh,mul_comm] at h₅
    have h₆ := Nat.prime_of_mem_primeFactors hp
    subst d
    apply False.elim
    apply he
    rw [show 2*(8*p)=4*(2^2*p) by omega]
    rw [show 8*p=2*(2^2*p) by omega] at hv hw
    exact binary_descent h₆ (by decide) (by omega) hv hw
  exact hh

theorem first_case (hf : A211384Jump17.Failure 2 8 4 d)
    (hv : mult 2 d=2) (he : ¬Earlier (2*d)) :
    a d=M d ∧ 2*a (d-1)<a d ∧ ∃ S, Obstruction d 2 4 S := by
  have h₀ := low_double (le_trans (by decide : 7≤8) hf.start) hv
  have hw := hf.prior (d-1) (by omega) (by omega)
  have h₁ := increasing (show 2*(d-1)<2*d by omega)
  have h₂ := Nat.mul_le_mul_right (a (d-1)) hw
  rw [←mult_eq] at h₂
  rw [mult_eq 2 d,hv] at h₁
  have hg := greedy d (by omega)
  rcases (drop_two (by omega) hv (by omega)).2.1 with hh|hh
  · exact ⟨hh,by omega,exact_drop hf le_rfl (by decide) h₀ hv he hh⟩
  omega

theorem first (hf : A211384Jump17.Failure 2 7 3 d)
    (hv : mult 2 d=2) (he : ¬Earlier (2*d)) :
    (a d=M d ∧ ∃ S, Obstruction d 2 3 S) ∨
    (a d=2*M d ∧ mult 2 (d-1)=3 ∧ (Lone d ∨ ∃ S, Obstruction d 4 3 S)) := by
  have h₀ := low_double hf.start hv
  have hw := hf.prior (d-1) (by omega) (by omega)
  rcases (drop_two (by omega) hv (by omega)).2.1 with hh|hh
  · exact .inl ⟨hh,exact_drop hf (by decide) le_rfl h₀ hv he hh⟩
  have h₁ := increasing (show 2*(d-1)<2*d by omega)
  have h₂ := greedy d (by omega)
  rw [mult_eq 2 d,hv] at h₁
  refine .inr ⟨hh,?_,second_drop hf h₀ hv he hh⟩
  by_contra! hx
  have h₃ := Nat.mul_le_mul_right (a (d-1)) (show 4≤ mult 2 (d-1) by omega)
  rw [←mult_eq] at h₃
  omega

end A211384Dual18
#print axioms A211384Dual18.first_case
#print axioms A211384Dual18.first
