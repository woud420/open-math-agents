import A211384APQuarter

/-!
# At least seventeen times the value at one quarter of the index
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
variable {m n N t r : ℕ}

namespace Seventh
variable {k d H : ℕ}

private theorem stable16 (hH : H≤100000) (hm : 2^127 ≤ m) (hp : t.Prime) (hl : m < t)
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

theorem steady_half_16 (hm : 2^127 ≤ m) (n : ℕ) (hb : 7*m ≤ 2*n)
    (hx : a n ≤ 16*a m) :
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
    have h₇ := stable16 (by decide : 16≤100000) hm hp hl (h₂ i) hx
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

end Seventh

private theorem forced_even16 (hm : 1000 ≤ m) (hr : m < r) (hr' : 2∣r)
    (hn : r<N) (he : ¬Earlier N)
    (hb : a (2*r) ≤ 16*a m) (hl : 8*a m < a (2*r)) (hu : 3*a r < 8*a m)
    (hs : a r < a (r-1)+a m/20)
    (hg : a (2*r)=a (2*(r-1))+6) : False := by
  have h₀ : m ≤ a m := increasing.id_le _
  have h₁ := increasing (show r-1<r by omega)
  have h₂ := increasing.monotone (show m≤r-1 by omega)
  have h₃ := pos r (by omega)
  have h₄ : 4 ≤ mult 2 r := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (a r) (show mult 2 r ≤ 3 by omega)
    rw [←mult_eq] at h'
    omega
  have h₅ : mult 2 r ≤ 16 := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (a r) (show 17 ≤ mult 2 r by omega)
    rw [←mult_eq] at h'
    omega
  have h₆ : mult 2 (r-1) ≤ mult 2 r := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (a (r-1)) h
    rw [Nat.succ_mul,←mult_eq] at h'
    have hx := Nat.mul_le_mul_left (mult 2 r) (show a r ≤ a (r-1)+a m/20 by omega)
    rw [←mult_eq 2 r,mul_add] at hx
    have := Nat.mul_le_mul_right (a m/20) h₅
    omega
  have h₇ := Nat.mul_le_mul_right (a (r-1)) h₆
  rw [←mult_eq] at h₇
  have h₈ : a (r-1)+2 ≤ a r := by
    by_contra! h
    apply he
    refine ⟨r,hn,by omega,?_,by omega,by omega,by omega⟩
    intro hp
    rcases (Nat.dvd_prime hp).mp hr' with h|h <;> omega
  have h₉ := Nat.mul_le_mul_left (mult 2 r) h₈
  rw [mul_add,←mult_eq 2 r,mul_comm _ 2] at h₉
  omega

theorem sixteen_big (hm : 2^127 ≤ m) (hb : 63*m≤16*n)
    (hn : n≤N) (he : ¬Earlier N) : 16*a m < a n := by
  by_contra! hx
  obtain ⟨t,hp,hr,hl,hu,ht,hs,ha⟩ := Seventh.steady_half_16 hm n (by omega) hx
  have ht₀ := (show 1000≤2^127 by decide).trans hm
  let r := (3*t-1)/2
  have hr₀ : m < r := by unfold r;omega
  have hr₁ : 2∣r := by unfold r;omega
  have hr₂ : 2*r=3*t-1 := by unfold r;omega
  have hr₃ : 2*(r-1)=3*(t-1) := by omega
  have h₀ := two_ninth (hm.trans hr₀.le) (by omega) hn he
  have h₁ := Four.triple_gap (by omega) hp hr hs
  have h₂ := scale_constant_dvd (by omega) hp hs
  rw [show a 3=4 by decide] at h₂
  have h₃ := increasing hl
  have h₄ := increasing hu
  have h₅ := Nat.lt_of_mul_lt_mul_right (show mult 3 t * a t < 16*a t by rw [←mult_eq];omega)
  have h₆ : mult 3 t=8 ∨ mult 3 t=12 := by omega
  have h₇ := (by decide : 6∣a 4).trans (term_dvd (show 4∣3*t-1 by omega))
  have h₈ := (by decide : 6∣a 6).trans (term_dvd (show 6∣3*(t-1) by omega))
  have h₉ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₁₀ := increasing (show 3*t-1<3*t by omega)
  have h₁₁ : a (3*t) = a (3*(t-1)) + mult 3 t := by
    rw [mult_eq 3 t,mult_eq 3 (t-1),hs,OMA.A211384.prime_increment t (by omega) hp,mul_add,mul_one]
  have h₁₂ : 8*a m < a (3*t-1) := by
    have h := mult_eq 3 t
    rcases h₆ with h₆|h₆ <;> rw [h₆] at h <;> omega
  exact forced_even16 ht₀ hr₀ hr₁ (by omega) he (by rw [hr₂];omega) (by rw [hr₂];omega)
    (by omega) ha (by rw [hr₂,hr₃];omega)

theorem sixteen_growth (hm : 200 ≤ m) (hn : 4*m≤N) (he : ¬Earlier N) : 17 ≤ mult 4 m := by
  by_cases h : 2^127 ≤ m
  · have h₀ := sixteen_big h (by omega) hn he
    rw [mult_eq 4 m] at h₀
    exact Nat.lt_of_mul_lt_mul_right h₀
  have h₀ := forty_three hm (by norm_num at *;omega)
  rw [mult_eq 4 m] at h₀
  exact (by decide : 17 ≤ 43).trans (Nat.le_of_mul_le_mul_right h₀ (pos m (by omega)))

end A211384AP
#print axioms A211384AP.sixteen_big
#print axioms A211384AP.sixteen_growth
