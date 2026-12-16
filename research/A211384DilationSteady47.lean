import A211384DilationMany47
import A211384DilationSixthGlobal

/-!
# A steady prime simultaneously for arbitrarily many prescribed dilations
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

open Finset
variable {m n k t d H : ℕ}

theorem bounded_steady (hH : H≤100000) (hm : 2^128 ≤ m) (hp : t.Prime) (hl : m < t)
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


def bandMass (d i : ℕ) := ∑ j ∈ range d, a ((j+1)*i)

theorem bandMass_mono {x y : ℕ} (h : x≤y) : bandMass d x≤bandMass d y :=
  sum_le_sum fun j _ => increasing.monotone (Nat.mul_le_mul_left (j+1) h)

theorem bandMass_jump (ht : 0<t) (h : ∃ k, k≤d ∧ 1≤k ∧ a (k*(t-1))+a m ≤ a (k*t)) :
    bandMass d (t-1)+a m ≤ bandMass d t := by
  obtain ⟨_|j,hj,_,h⟩ := h
  · omega
  have hj' : j ∈ range d := mem_range.mpr (by omega)
  unfold bandMass
  rw [←add_sum_erase _ _ hj',←add_sum_erase _ (fun i => a ((i+1)*t)) hj',add_right_comm]
  exact Nat.add_le_add h (sum_le_sum fun i _ =>
    increasing.monotone (Nat.mul_le_mul_left _ (by omega)))

theorem bandMass_top (h : d*t<n) : bandMass d t ≤ d*a n := by
  unfold bandMass
  calc
    _ ≤ ∑ _j ∈ range d, a n := sum_le_sum fun j hj => increasing.monotone
      ((Nat.mul_le_mul_right t (mem_range.mp hj)).trans h.le)
    _ = _ := by simp


theorem steady_sample (hH : d*H≤100000) (hd : 1≤d) (hm : 2^128 ≤ m)
    (hb : 47*d*m ≤ 40*n) (hx : a n ≤ H*a m) :
    ∃ t, t.Prime ∧ m<t ∧ d*t<n ∧ ∀ k, 1≤k → k≤d →
      mult k (t-1)=mult k t := by
  have h₀ : 0 < m := by norm_num at hm;omega
  have h₁ := pos _ h₀
  obtain ⟨f,hf⟩ := A211384SixthBand.many47 hm
  have h₂ := (Nat.le_mul_of_pos_left H hd).trans hH
  have h₃ (i : Fin 100001) : d*f i < n := by
    have h := Nat.mul_lt_mul_of_pos_left (hf i).2.2 hd
    rw [mul_left_comm d 40,←mul_assoc d 47,mul_comm d 47] at h
    omega
  by_contra! h
  have h₄ (i : Fin 100001) : bandMass d (f i-1)+a m ≤ bandMass d (f i) := by
    obtain ⟨hp,hl,_⟩ := hf i
    obtain ⟨k,hk,hu,hne⟩ := h (f i) hp hl (h₃ i)
    exact bandMass_jump hp.pos ⟨k,hu,hk,le_of_not_gt (fun hg =>
      hne (bounded_steady h₂ hm hp hl (h₃ i) hx hk hu hg))⟩
  have h₅ (i : Fin 100001) : (i.val+1)*a m ≤ bandMass d (f i) := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero =>
      simp only [zero_add,one_mul]
      exact (Nat.le_add_left ..).trans (h₄ ⟨0,hi⟩)
    | succ i ih =>
      have hi' : i < 100001 := by omega
      have h₆ := f.strictMono (show (⟨i,hi'⟩ : Fin 100001) < ⟨i+1,hi⟩ by simp)
      have h₇ := (ih hi').trans (bandMass_mono
        (show f ⟨i,hi'⟩ ≤ f ⟨i+1,hi⟩-1 by omega))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right h₇ _).trans (h₄ ⟨i+1,hi⟩)
  have h₆ := (h₅ 100000).trans ((bandMass_top (h₃ 100000)).trans
    (Nat.mul_le_mul_left d hx))
  rw [← mul_assoc] at h₆
  have h₇ := Nat.le_of_mul_le_mul_right h₆ h₁
  exact (show ¬100001≤100000 by decide) (h₇.trans hH)

end A211384Global
#print axioms A211384Global.steady_sample
#print axioms A211384Global.bounded_steady
#print axioms A211384Global.bandMass_jump
#print axioms A211384Global.bandMass_top
