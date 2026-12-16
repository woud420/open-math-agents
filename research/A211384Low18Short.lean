import A211384Edge18Interior
import A211384MidRatio

/-!
# Growth by twenty-eight on the shorter interval of ratio eighteen fifths
-/
namespace A211384Low18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k H i : ℕ}


private theorem short_cost (hm : 2^128≤ m) (hb : a n ≤ 28*a m)
    (hₙ : 18*m ≤ 5*n) (hlow : ∀ i, m≤ i → 2*i<n → 4≤ mult 2 i)
    (hp : t.Prime) (hl : m<t) (hu : 5*t<6*m) (ht : t%16=11) (hr : 2*r=3*t-1) :
    a (3*(t-1))+28*a (r-1)+a m ≤ a (3*t)+28*a r := by
  have hm₀ : 200≤ m := (by decide : 200≤2^128).trans hm
  have hu₀ : 3*t<n := by omega
  have hm₁ : m ≤ a m := increasing.id_le _
  have h₀ := increasing hl
  have h₁ := increasing hu₀
  have h₂ := increasing (show 3*(t-1)<3*t by omega)
  have h₃ := increasing (show r-1<r by omega)
  have h₄ := increasing.monotone (show m≤r-1 by omega)
  have h₅ := increasing (show 2*(r-1)<2*r by omega)
  have h₆ := increasing (show 3*(t-1)<2*r by omega)
  have h₇ := increasing (show 2*r<3*t by omega)
  have h₈ : a (2*(r-1))=a (3*(t-1)) := by rw [show 2*(r-1)=3*(t-1) by omega]
  have hv := Nat.lt_of_mul_lt_mul_right (show mult 3 t*a t<28*a t by rw [←mult_eq];omega)
  by_contra! h
  have hs := bounded_steady (by decide) hm hp hl hu₀ hb (by decide : 1≤3) le_rfl (by omega)
  apply A211384Edge18.split_half (hlow r (by omega) (by omega)) hp ht hr hv hs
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


theorem short_big (h : A211384Six18.window 0 15000) (hm : 2^128≤ m)
    (hₙ : 18*m ≤ 5*n) (hlow : ∀ i, m≤ i → 2*i<n → 4≤ mult 2 i) : 28*a m < a n := by
  by_contra! hb
  obtain ⟨f,hf⟩ := A211384Six18.supply h (m:=m) (by norm_num at hm ⊢;omega)
    (k:=10001) (by decide)
  let r (i : Fin 10001) := (3*f i-1)/2
  let b (i : Fin 10001) := a (3*f i)+28*a (r i)
  have hc (i : Fin 10001) : a (3*(f i-1))+28*a (r i-1)+a m ≤ b i := by
    obtain ⟨hp,hl,hu,ht⟩ := hf i
    exact short_cost hm hb hₙ hlow hp hl hu ht (by unfold r;omega)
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
  have h₃ := increasing (show 3*f 811<n by omega)
  have h₄ := increasing (show r 811<n by unfold r;omega)
  omega

theorem short_prior (h : A211384Six18.window 0 15000) (hm : 600≤ m)
    (hₙ : 18*m ≤ 5*n) (hl : FirstLow d) (hu : n ≤ 2*d) : 28*a m < a n := by
  rcases le_total m (2^128) with hh|hh
  · have := A211384Universal.Budget.effective hm hh (by omega : 10*m ≤ 3*n+6)
    omega
  exact short_big h hh hₙ (fun i hh₁ hh₂ => before_low hl (by omega) (by omega))

theorem short_four (h : A211384Six18.window 0 15000) (hm : 600≤ m)
    (hl : FirstLow d) (hu : 85*m≤d) : 614656*a m < a (2*d) := by
  let x := (18*m+4)/5
  let y := (18*x+4)/5
  let z := (18*y+4)/5
  have hx : 18*m≤5*x ∧ 5*x≤18*m+4 := by unfold x;omega
  have hy : 18*x≤5*y ∧ 5*y≤18*x+4 := by unfold y;omega
  have hz : 18*y≤5*z ∧ 5*z≤18*y+4 := by unfold z;omega
  have h₁ := short_prior h hm hx.1 hl (by omega)
  have h₂ := short_prior h (by omega) hy.1 hl (by omega)
  have h₃ := short_prior h (by omega) hz.1 hl (by omega)
  have h₄ := short_prior h (m:=z) (by omega) (by omega) hl le_rfl
  omega

end A211384Low18
#print axioms A211384Low18.short_prior
#print axioms A211384Low18.short_four
