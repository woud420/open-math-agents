import A211384Jump17Cap

/-!
# Excluding the two solitary binary first losses from a short progression
-/
namespace A211384Low18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k H i : ℕ}

/-- The gap between successive even terms around a steady prime can only
be twelve. A common doubling quotient across the two half-indices would
divide twelve and would have to be odd. -/
theorem residue_half (hlow : FirstLow (2*m)) (hp : t.Prime) (_hl : m<t)
    (hu : 3*t<4*m) (ht : t%16=11) (hr : 2*r=3*t-1)
    (hv : mult 3 t<28) (hs : mult 3 (t-1)=mult 3 t) :
    mult 2 (r-1)≠mult 2 r := by
  intro heq
  have hm := hlow.large
  have hr₂ : 2*(r-1)=3*(t-1) := by omega
  have h₀ := scale_constant_dvd (by omega) hp hs
  rw [show a 3=4 by decide] at h₀
  have h₁ := (by decide : 72∣a 16).trans (term_dvd (show 16∣3*t-1 by omega))
  have h₂ := (by decide : 12∣a 6).trans (term_dvd (show 6∣3*(t-1) by omega))
  have h₃ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₄ := increasing (show 3*t-1<3*t by omega)
  have h₅ : a (3*t) = a (3*(t-1)) + mult 3 t := by
    rw [mult_eq 3 t,mult_eq 3 (t-1),hs,OMA.A211384.prime_increment t (by omega) hp,mul_add,mul_one]
  have h₆ := mult_eq 3 (t-1)
  rw [hs] at h₆
  have h₇ : a (3*t-1) = a (3*(t-1))+12 := by
    rcases (show mult 3 t=16 ∨ mult 3 t=20 ∨ mult 3 t=24 by omega) with e|e|e <;>
      rw [e] at h₆ <;> omega
  have h₈ := mult_eq 2 (r-1)
  rw [hr₂,heq] at h₈
  have h₉ := mult_eq 2 r
  rw [hr] at h₉
  have h₁₀ : mult 2 r ∣ 12 := by
    apply (Nat.dvd_add_right (show mult 2 r∣a (3*(t-1)) by rw [h₈];exact dvd_mul_right ..)).mp
    rw [←h₇,h₉]
    exact dvd_mul_right ..
  have h₁₁ := before_low hlow (n:=r) (by omega) (by omega)
  have h₁₂ := Nat.le_of_dvd (by decide : 0<12) h₁₀
  have h₁₃ : 2∣mult 2 r := by
    have : ∀ i : Fin 13, 4 ≤ i.val → i.val ∣ 12 → 2 ∣ i.val := by decide
    exact this ⟨mult 2 r,by omega⟩ h₁₁ h₁₀
  have h₁₄ := (by decide : 4∣a 3).trans (term_dvd (show 3∣r-1 by omega))
  have h₁₅ : 8∣a (3*(t-1)) := by rw [h₈];exact Nat.mul_dvd_mul h₁₃ h₁₄
  omega

/-- Quantitative cost at every prime in the selected residue class. -/
theorem half_cost (hm : 2^128≤ m) (hlow : FirstLow (2*m)) (hb : a (4*m) ≤ 28*a m)
    (hp : t.Prime) (hl : m<t) (hu : 3*t<4*m) (ht : t%16=11) (hr : 2*r=3*t-1) :
    a (3*(t-1))+28*a (r-1)+a m ≤ a (3*t)+28*a r := by
  have hm₀ := hlow.large
  have hm₁ : m ≤ a m := increasing.id_le _
  have h₀ := increasing hl
  have h₁ := increasing hu
  have h₂ := increasing (show 3*(t-1)<3*t by omega)
  have h₃ := increasing (show r-1<r by omega)
  have h₄ := increasing.monotone (show m≤r-1 by omega)
  have h₅ := increasing (show 2*(r-1)<2*r by omega)
  have h₆ := increasing (show 3*(t-1)<2*r by omega)
  have h₇ := increasing (show 2*r<3*t by omega)
  have h₈ : a (2*(r-1))=a (3*(t-1)) := by rw [show 2*(r-1)=3*(t-1) by omega]
  have hv := Nat.lt_of_mul_lt_mul_right (show mult 3 t*a t<28*a t by rw [←mult_eq];omega)
  by_contra! h
  have hs := bounded_steady (by decide) hm hp hl hu hb (by decide : 1≤3) le_rfl (by omega)
  apply residue_half hlow hp hl hu ht hr hv hs
  have h₉ : mult 2 r ≤ 28 :=
    Nat.le_of_mul_le_mul_right (show mult 2 r*a r≤28*a r by rw [←mult_eq];omega)
      (pos _ (by omega))
  apply le_antisymm
  · by_contra! h'
    have hx := Nat.mul_le_mul_right (a (r-1)) h'
    rw [Nat.succ_mul,←mult_eq] at hx
    have hy := Nat.mul_le_mul_right (a r-a (r-1)) h₉
    rw [Nat.mul_sub,←mult_eq] at hy
    omega
  by_contra! h'
  have hx := Nat.mul_le_mul_right (a r) h'
  rw [Nat.succ_mul,←mult_eq] at hx
  have hy := Nat.mul_le_mul_left (mult 2 (r-1)) h₃.le
  rw [←mult_eq] at hy
  omega


abbrev Supply (m : ℕ) : Prop :=
  ∃ f : Fin 10001 ↪o ℕ, ∀ i, (f i).Prime ∧ m < f i ∧ 3*f i < 4*m ∧ f i%16=11

/-- A common fourth quotient of at most 28 is impossible at the first loss
of the factor four in a doubling quotient. -/
theorem first_gap (hm : 2^128≤ m) (hlow : FirstLow (2*m)) (hs : Supply m) :
    28*a m < a (4*m) := by
  by_contra! hb
  obtain ⟨f,hf⟩ := hs
  let r (i : Fin 10001) := (3*f i-1)/2
  let b (i : Fin 10001) := a (3*f i)+28*a (r i)
  have hc (i : Fin 10001) : a (3*(f i-1))+28*a (r i-1)+a m ≤ b i := by
    obtain ⟨hp,hl,hu,ht⟩ := hf i
    exact half_cost hm hlow hb hp hl hu ht (by unfold r;omega)
  have h₀ (i : Fin 10001) : (i.val+1)*a m ≤ b i := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero =>
      simp only [zero_add,one_mul]
      exact (Nat.le_add_left ..).trans (hc ⟨0,hi⟩)
    | succ i ih =>
      have hi' : i < 10001 := by omega
      have h₁ := f.strictMono (show (⟨i,hi'⟩ : Fin 10001) < ⟨i+1,hi⟩ by simp)
      have h₂ := (ih hi').trans (Nat.add_le_add
        (increasing.monotone (show 3*f ⟨i,hi'⟩ ≤ 3*(f ⟨i+1,hi⟩-1) by omega))
        (Nat.mul_le_mul_left 28 (increasing.monotone
          (show r ⟨i,hi'⟩ ≤ r ⟨i+1,hi⟩-1 by unfold r;omega))))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right h₂ _).trans (hc ⟨i+1,hi⟩)
  have h₁ := h₀ 811
  change 812*a m ≤ a (3*f 811)+28*a (r 811) at h₁
  have h₂ := (hf 811).2.2.1
  have h₃ := increasing h₂
  have h₄ := increasing (show r 811<4*m by unfold r;omega)
  omega

theorem isolated_descent (hS : ∀ m : ℕ, 2^128 ≤ m → Supply m)
    (hl : FirstLow d) (hi : IsolatedBinary d) : Earlier (2*d) := by
  by_contra he
  obtain ⟨q,hq,_,_,h|h⟩ := hi
  · obtain ⟨rfl,_⟩ := h
    rw [show 2*(2*q)=4*q by omega] at he
    obtain ⟨hm,_,_,hv,_⟩ := hl.twice hq he
    have := first_gap hm.le hl (hS q hm.le)
    omega
  obtain ⟨rfl,_⟩ := h
  rw [show 2*(4*q)=8*q by omega] at he
  obtain ⟨hm,_⟩ := binary_four_cap hl hq he
  obtain ⟨_,_,_,hv,_⟩ := four_times hl hq he
  rw [show 4*q=2*(2*q) by omega] at hl
  have hh := first_gap hm.le hl (hS (2*q) hm.le)
  rw [show 4*(2*q)=8*q by omega] at hh
  omega

theorem first_joint (hS : ∀ m : ℕ, 2^128 ≤ m → Supply m)
    (hl : FirstLow d) (he : ¬Earlier (2*d)) : Simultaneous 8 d :=
  (first_four hl he).resolve_right fun hi => he (isolated_descent hS hl hi)

end A211384Low18
#print axioms A211384Low18.first_joint
#print axioms A211384Low18.residue_half
#print axioms A211384Low18.half_cost
