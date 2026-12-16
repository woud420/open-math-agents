import A211384DilationSixthMiddle

/-!
# An increase at every interior prime on at least one of three scales
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m t k : ℕ}

theorem fifth_low_impossible (hl : 2^128≤t) (hp : t.Prime)
    (hb : mult 2 (t-1)=mult 2 t) (hd : mult 4 (t-1)=mult 4 t)
    (he : mult 5 (t-1)=mult 5 t) (hx : a (5*t)<21*a t) : False := by
  have h₀ : 20≤t := by norm_num at hl;omega
  have h₁ := scale_constant_dvd (by omega) hp he
  have h₂ := scale_constant_dvd (by omega) hp hd
  have h₃ := scale_constant_dvd (by omega) hp hb
  rw [show a 5=7 by decide] at h₁
  rw [show a 4=6 by decide] at h₂
  rw [show a 2=3 by decide] at h₃
  have h₄ := increasing (show 4*t<5*t by omega)
  rw [mult_eq 5 t] at h₄ hx
  rw [mult_eq 4 t] at h₄
  have h₅ := Nat.lt_of_mul_lt_mul_right h₄
  have h₆ := Nat.lt_of_mul_lt_mul_right hx
  have h₇ := mult_lower hp.pos 4
  have h₈ := mult_lower hp.pos 2
  obtain ⟨f,hf⟩ := A211384SixthBand.many (show 2^128≤2*t by omega)
  obtain ⟨hr,ht,hu⟩ := hf 0
  have h₉ := increasing ht
  have h₁₀ := increasing (show 2*f 0<5*t by omega)
  have h₁₁ := mult_lower hr.pos 2
  have h₁₂ := prime_multiple hr (by omega)
  have h₁₃ := Nat.mul_le_mul_right (a (f 0)) (show 3 ≤ mult 2 (f 0) by omega)
  have h₁₄ := Nat.mul_le_mul_right (a t) (show mult 5 t≤14 by omega)
  rw [←mult_eq] at h₁₃ h₁₄
  have h₁₅ : mult 2 t=3 := by
    by_contra! hh
    have h₁₆ := Nat.mul_le_mul_right (a t) (show 6 ≤ mult 2 t by omega)
    rw [←mult_eq] at h₁₆
    omega
  exact fourth_middle h₀ hp h₁₅ hb (by omega) hd

theorem sixth_steady (hm : 2^128 ≤ m) (hp : t.Prime) (hl : m < t)
    (hb : 5*t < 6*m) (hx : a (6*m) ≤ 21*a m) (hk : 1 ≤ k) (hu : k ≤ 5)
    (hg : a (k*t) < a (k*(t-1))+a m) :
    mult k (t-1)=mult k t := by
  have h₀ : 30 ≤ m := by norm_num at hm;omega
  have h₁ := increasing ((Nat.mul_le_mul_right t hu).trans_lt hb)
  have h₂ := increasing.monotone (show m≤t-1 by omega)
  have h₃ := increasing (Nat.mul_lt_mul_of_pos_left (show t-1<t by omega) hk)
  have h₄ := OMA.A211384.prime_increment t (by omega) hp
  have h₅ : m≤a m := increasing.id_le _
  rw [mult_eq k t,h₄,mul_add,mul_one] at h₁ hg h₃
  rw [mult_eq k (t-1)] at hg h₃
  have h₆ : mult k t≤21 :=
    Nat.le_of_mul_le_mul_right (show mult k t*a m≤21*a m from
      (Nat.mul_le_mul_left _ h₂).trans (by omega)) (by omega)
  rcases lt_trichotomy (mult k (t-1)) (mult k t) with hh|hh|hh
  · have := Nat.mul_le_mul_right (a (t-1)) hh
    rw [Nat.succ_mul] at this;omega
  · exact hh
  have := Nat.mul_le_mul_right (a (t-1)) hh
  rw [Nat.succ_mul] at this;omega

end A211384Global
#print axioms A211384Global.fifth_low_impossible
#print axioms A211384Global.sixth_steady
