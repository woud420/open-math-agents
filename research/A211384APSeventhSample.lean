import A211384APSeventhCheck
import A211384DilationSteady47

/-!
# Primes congruent to three modulo four in the interval from m to 7m/6
-/
namespace A211384AP.Seventh
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global
open Finset Chebyshev
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {m n k t d H : ℕ}

private theorem stable (hH : H≤100000) (hm : 2^127 ≤ m) (hp : t.Prime) (hl : m < t)
    (hb : d*t < n) (hx : a n ≤ H*a m) (hk : 1 ≤ k) (hu : k ≤ d)
    (hg : a (k*t) < a (k*(t-1))+a m) :
    mult k (t-1)=mult k t := by
  have h₀ : 100001 ≤ m := by norm_num at hm;omega
  have h₁ := increasing ((Nat.mul_le_mul_right t hu).trans_lt hb)
  have h₂ := increasing.monotone (show m≤t-1 by omega)
  have h₃ := increasing (Nat.mul_lt_mul_of_pos_left (show t-1<t by omega) hk)
  have h₄ := OMA.A211384.prime_increment t (by omega) hp
  have h₅ : m≤a m := increasing.id_le _
  rw [mult_eq k t,h₄,mul_add,mul_one] at h₁ hg h₃
  rw [mult_eq k (t-1)] at hg h₃
  have h₆ : mult k t≤H :=
    Nat.le_of_mul_le_mul_right (show mult k t*a m≤H*a m from
      (Nat.mul_le_mul_left _ h₂).trans (by omega)) (by omega)
  rcases lt_trichotomy (mult k (t-1)) (mult k t) with hh|hh|hh
  · have := Nat.mul_le_mul_right (a (t-1)) hh
    rw [Nat.succ_mul] at this;omega
  · exact hh
  have := Nat.mul_le_mul_right (a (t-1)) hh
  rw [Nat.succ_mul] at this;omega

theorem many_four (hm : 2^127 ≤ m) :
    ∃ f : Fin 100001 ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 6*f i<7*m ∧ f i%4=3 := by
  obtain ⟨f,hf⟩ := A211384AP.splitMany data checked Four.norm (by decide) (by decide) hm
  refine ⟨f,fun i => ?_⟩
  obtain ⟨hp,hl,hu,hh⟩ := hf i
  exact ⟨hp,hl,hu,Four.prime_residue (by norm_num at hm;omega) hp hh⟩

theorem steady_half (hm : 2^127 ≤ m) (n : ℕ) (hb : 7*m ≤ 2*n)
    (hx : a n ≤ 12*a m) :
    ∃ t, t.Prime ∧ t%4=3 ∧ m<t ∧ 3*t<n ∧ 6*t<7*m ∧
      mult 3 (t-1)=mult 3 t ∧ a ((3*t-1)/2) < a ((3*t-1)/2-1) + a m/20 := by
  have h₀ : 10000 ≤ m := by norm_num at hm;omega
  have h₁ : m ≤ a m := increasing.id_le _
  obtain ⟨f,hf⟩ := many_four hm
  let r (i : Fin 100001) := (3*f i-1)/2
  let b (i : Fin 100001) := a (3*f i)+a (r i)
  have h₂ (i : Fin 100001) : 3*f i < n := by have := (hf i).2.2.1;omega
  by_contra! h
  have h₄ (i : Fin 100001) : a (3*(f i-1))+a (r i-1)+a m/20 ≤ b i := by
    obtain ⟨hp,hl,hu,hr⟩ := hf i
    have h₅ := increasing (show 3*(f i-1)<3*f i by omega)
    have h₆ := increasing (show r i-1<r i by unfold r;omega)
    unfold b
    by_contra! hg
    have h₇ := stable (by decide : 12≤100000) hm hp hl (h₂ i) hx
      (by decide : 1≤3) le_rfl (by omega)
    have h₈ := h (f i) hp hr hl (h₂ i) hu h₇
    change a (r i-1)+a m/20 ≤ a (r i) at h₈
    omega
  have h₅ (i : Fin 100001) : (i.val+1)*(a m/20) ≤ b i := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero =>
      simp only [zero_add,one_mul]
      exact (Nat.le_add_left ..).trans (h₄ ⟨0,hi⟩)
    | succ i ih =>
      have hi' : i < 100001 := by omega
      have h₆ := f.strictMono (show (⟨i,hi'⟩ : Fin 100001) < ⟨i+1,hi⟩ by simp)
      have h₇ := (ih hi').trans (Nat.add_le_add
        (increasing.monotone (show 3*f ⟨i,hi'⟩ ≤ 3*(f ⟨i+1,hi⟩-1) by omega))
        (increasing.monotone (show r ⟨i,hi'⟩ ≤ r ⟨i+1,hi⟩-1 by unfold r;omega)))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right h₇ _).trans (h₄ ⟨i+1,hi⟩)
  have h₆ := h₅ 999
  change 1000*(a m/20) ≤ a (3*f 999)+a (r 999) at h₆
  have h₇ := increasing (h₂ 999)
  have h₈ := increasing (show r 999 < n by unfold r;have := h₂ 999;omega)
  omega

end A211384AP.Seventh
#print axioms A211384AP.Seventh.many_four
#print axioms A211384AP.Seventh.steady_half
