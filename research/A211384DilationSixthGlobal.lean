import A211384DilationSixthStable

/-!
# An unconditional bound at scale six for every integer from 200 on
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m t x y : ℕ}

def tripleMass (x : ℕ) := a (2*x)+a (4*x)+a (5*x)

theorem tripleMass_mono (h : x≤y) : tripleMass x≤tripleMass y :=
  Nat.add_le_add (Nat.add_le_add (increasing.monotone (Nat.mul_le_mul_left 2 h))
    (increasing.monotone (Nat.mul_le_mul_left 4 h)))
    (increasing.monotone (Nat.mul_le_mul_left 5 h))

theorem sixth_jump (hm : 2^128 ≤ m) (hp : t.Prime) (hl : m < t)
    (hb : 5*t < 6*m) (hx : a (6*m) ≤ 21*a m) :
    tripleMass (t-1)+a m ≤ tripleMass t := by
  have h₂ := increasing.monotone (show 2*(t-1)≤2*t by omega)
  have h₄ := increasing.monotone (show 4*(t-1)≤4*t by omega)
  have h₅ := increasing.monotone (show 5*(t-1)≤5*t by omega)
  unfold tripleMass
  by_contra! h
  have hf := increasing hb
  have hg := Nat.mul_lt_mul_of_pos_left (increasing hl) (by decide : 0<21)
  exact fifth_low_impossible (hm.trans hl.le) hp
    (sixth_steady hm hp hl hb hx (by decide : 1≤2) (by decide) (by omega))
    (sixth_steady hm hp hl hb hx (by decide : 1≤4) (by decide) (by omega))
    (sixth_steady hm hp hl hb hx (by decide : 1≤5) (by decide) (by omega)) (by omega)

theorem six_global (hm : 200 ≤ m) :
    21*a m < a (6*m) := by
  have hm' : 0 < m := by omega
  have ha := pos _ hm'
  by_cases hl : m ≤ 2^128
  · have h₀ := A211384Edge.forty_three hm hl
    have h₁ := increasing (show 4*m<6*m by omega)
    omega
  by_contra! hx
  obtain ⟨f,hf⟩ := A211384SixthBand.many (le_of_not_ge hl)
  have h₀ (i : Fin 201) : (i.val+1)*a m ≤ tripleMass (f i) := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero =>
      obtain ⟨hp,hl',hb⟩ := hf ⟨0,hi⟩
      have := sixth_jump (le_of_not_ge hl) hp hl' hb hx
      simp only [zero_add,one_mul]
      exact (Nat.le_add_left ..).trans this
    | succ i ih =>
      have hi' : i < 201 := by omega
      obtain ⟨hp,hl',hb⟩ := hf ⟨i+1,hi⟩
      have h₁ := sixth_jump (le_of_not_ge hl) hp hl' hb hx
      have h₂ := f.strictMono (show (⟨i,hi'⟩ : Fin 201) < ⟨i+1,hi⟩ by simp)
      have h₃ := (ih hi').trans (tripleMass_mono
        (show f ⟨i,hi'⟩ ≤ f ⟨i+1,hi⟩-1 by omega))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right h₃ _).trans h₁
  have h₁ := h₀ 63
  change 64*a m ≤ a (2*f 63)+a (4*f 63)+a (5*f 63) at h₁
  have h₂ := (hf 63).2.2
  have h₃ := increasing h₂
  have h₄ := increasing (show 4*f 63<6*m by omega)
  have h₅ := increasing (show 2*f 63<6*m by omega)
  omega

end A211384Global
#print axioms A211384Global.sixth_jump
#print axioms A211384Global.six_global
