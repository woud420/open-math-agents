import A211384Low18Pattern
import A211384MidRatio

/-!
# Very small increments at multiples of eight forced by a first loss at 16q
-/
namespace A211384Low18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k H i : ℕ}


private theorem pattern_cost (hm : 2^128≤ m) (hb : a n ≤ 36*a m)
    (hₙ : 4*m ≤ n) (he : ¬Earlier n) (hlow : ∀ i, m≤ i → 2*i<n → 4≤ mult 2 i)
    (hp : t.Prime) (hl : m<t) (hu : 5*t<6*m) (ht : t%16=11) (hr : 2*r=3*t-1)
    (hbad : ¬Pattern t r) :
    a (3*(t-1))+36*a (r-1)+a m ≤ a (3*t)+36*a r := by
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
  have hv := Nat.lt_of_mul_lt_mul_right (show mult 3 t*a t<36*a t by rw [←mult_eq];omega)
  by_contra! h
  have hs := bounded_steady (by decide) hm hp hl hu₀ hb (by decide : 1≤3) le_rfl (by omega)
  apply hbad
  have heq : mult 2 (r-1)=mult 2 r := by
    have h₉ : mult 2 r ≤ 36 :=
      Nat.le_of_mul_le_mul_right (show mult 2 r*a r≤36*a r by rw [←mult_eq];omega)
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
  have h₁₀ := hlow r (by omega) (by omega)
  have h₁₁ : 28≤ mult 3 t := le_of_not_gt
    (fun hh => A211384Edge18.split_half h₁₀ hp ht hr hh hs heq)
  have hu' : 5≤ mult 2 r := by
    by_contra! hu'
    have hr' := Mid.double_tenth (m:=r) (by norm_num at hm ⊢;omega) (by omega) le_rfl he
    have hh := Nat.mul_le_mul_right (a (t-1)) h₁₁
    rw [←hs,←mult_eq] at hh
    have hq := mult_eq 2 r
    rw [show mult 2 r=4 by omega] at hq
    have := increasing.monotone (show m≤t-1 by omega)
    omega
  exact forced_pattern (by omega) hu' hp ht hr hv hs heq

/-- A cap on the number of primes failing the necessary pattern. -/
theorem pattern_bound (hm : 2^128≤ m) (hb : a n ≤ 36*a m)
    (hₙ : 4*m ≤ n) (he : ¬Earlier n) (hlow : ∀ i, m≤ i → 2*i<n → 4≤ mult 2 i)
    (f : Fin 1332 ↪o ℕ) (hf : ∀ i, (f i).Prime ∧ m<f i ∧ 5*f i<6*m ∧ f i%16=11) :
    ∃ i, Pattern (f i) ((3*f i-1)/2) := by
  by_contra! hh
  let r (i : Fin 1332) := (3*f i-1)/2
  let b (i : Fin 1332) := a (3*f i)+36*a (r i)
  have hc (i : Fin 1332) : a (3*(f i-1))+36*a (r i-1)+a m ≤ b i := by
    obtain ⟨hp,hl,hu,ht⟩ := hf i
    exact pattern_cost hm hb hₙ he hlow hp hl hu ht (by unfold r;omega) (hh i)
  have h₀ (i : Fin 1332) : (i.val+1)*a m ≤ b i := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero =>
      simp only [zero_add,one_mul]
      exact (Nat.le_add_left ..).trans (hc ⟨0,hi⟩)
    | succ i ih =>
      have hi' : i < 1332 := by omega
      have h₁ := f.strictMono (show (⟨i,hi'⟩ : Fin 1332) < ⟨i+1,hi⟩ by simp)
      have h₂ := (ih hi').trans (Nat.add_le_add
        (increasing.monotone (show 3*f ⟨i,hi'⟩ ≤ 3*(f ⟨i+1,hi⟩-1) by omega))
        (Nat.mul_le_mul_left 36 (increasing.monotone
          (show r ⟨i,hi'⟩ ≤ r ⟨i+1,hi⟩-1 by unfold r;omega))))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right h₂ _).trans (hc ⟨i+1,hi⟩)
  have h₁ := h₀ 1331
  change 1332*a m ≤ a (3*f 1331)+36*a (r 1331) at h₁
  have h₂ := (hf 1331).2.2.1
  have h₃ := increasing (show 3*f 1331<n by omega)
  have h₄ := increasing (show r 1331<n by unfold r;omega)
  omega

theorem sixteen_patterns (h : A211384Six18.window 0 15000)
    (hl : FirstLow (16*q)) (hq : q.Prime) (he : ¬Earlier (32*q)) :
    ∃ g : Fin 100001 ↪o ℕ, (∀ i, (g i).Prime ∧ 8*q<g i ∧ 5*g i<48*q ∧ g i%16=11) ∧
      ∀ b : Fin 1332 ↪o Fin 100001, ∃ i, Pattern (g (b i)) ((3*g (b i)-1)/2) := by
  have hd := hl.large
  have ha := (first_sixteen hq hl).2.2.1
  have hm : 2^128≤8*q := by
    by_contra! hh
    have := A211384Universal.Budget.effective (m:=8*q) (z:=32*q) (by omega) hh.le (by omega)
    omega
  obtain ⟨f,hf⟩ := A211384Six18.supply h (m:=8*q) (by norm_num at hm ⊢;omega)
    (k:=100001) (by decide)
  refine ⟨f,by rwa [show 48*q=6*(8*q) by omega],fun b => ?_⟩
  exact pattern_bound hm ha.le (by omega) he
    (fun i hh hu => before_low hl (by omega) (by omega)) (b.trans f) (fun i => hf (b i))

end A211384Low18
#print axioms A211384Low18.pattern_bound
#print axioms A211384Low18.sixteen_patterns
