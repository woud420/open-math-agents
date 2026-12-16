import A211384DilationSteady47

/-!
# A grid of divisibility lower bounds at any steady prime
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m n k t d H : ℕ}

def Grid (t d : ℕ) : Prop := 2^128 ≤ t ∧ t.Prime ∧
  ∀ k, 1≤k → k≤d → mult k (t-1)=mult k t

theorem Grid.short (g : Grid t d) (h : k≤d) : Grid t k :=
  ⟨g.1,g.2.1,fun i hi hl => g.2.2 i hi (hl.trans h)⟩

theorem Grid.dvd (g : Grid t d) (hd : 1≤d) : a d ∣ mult d t :=
  scale_constant_dvd ((show 3≤2^128 by decide).trans g.1) g.2.1 (g.2.2 d hd le_rfl)

theorem Grid.lt (g : Grid t d) (h : k<d) : mult k t < mult d t := by
  have := increasing (Nat.mul_lt_mul_of_pos_right h g.2.1.pos)
  rw [mult_eq k t,mult_eq d t] at this
  exact Nat.lt_of_mul_lt_mul_right this

theorem Grid.transfer (g : Grid t d) (h : k∣d) : mult k t ∣ mult d t := by
  have := term_dvd (Nat.mul_dvd_mul_right h t)
  rw [mult_eq k t,mult_eq d t] at this
  exact Nat.dvd_of_mul_dvd_mul_right (pos _ g.2.1.pos) this

theorem Grid.bound {H : ℕ} (hx : ∀ t, Grid t d → H ≤ mult d t)
    (hH : d*H≤100000) (hd : 1≤d) (hm : 2^128 ≤ m)
    (hb : 47*d*m ≤ 40*n) : H*a m < a n := by
  by_contra! h
  obtain ⟨t,hp,hl,ht,hs⟩ := steady_sample hH hd hm hb h
  have h₁ := Nat.mul_le_mul_right (a t) (hx t ⟨hm.trans hl.le,hp,hs⟩)
  rw [←mult_eq] at h₁
  exact (not_lt_of_ge h) (((Nat.mul_le_mul_left H (increasing.monotone hl.le)).trans h₁).trans_lt
    (increasing ht))

theorem grid_four (t : ℕ) (g : Grid t 4) : 12 ≤ mult 4 t := by
  have h₀ := (show 20≤2^128 by decide).trans g.1
  have h₁ := g.dvd (by decide)
  have h₂ := g.lt (by decide : 2<4)
  have h₃ := prime_multiple g.2.1 (by omega)
  have h₄ := mult_lower g.2.1.pos 2
  rw [show a 4=6 by decide] at h₁
  by_contra! h
  exact fourth_middle h₀ g.2.1 (by omega) (g.2.2 2 (by decide) (by decide)) (.inl (by omega))
    (g.2.2 4 (by decide) le_rfl)

theorem grid_five (t : ℕ) (g : Grid t 5) : 21 ≤ mult 5 t := by
  by_contra! h
  have h₁ := Nat.mul_lt_mul_of_pos_right h (pos _ g.2.1.pos)
  rw [←mult_eq] at h₁
  exact fifth_low_impossible g.1 g.2.1 (g.2.2 2 (by decide) (by decide))
    (g.2.2 4 (by decide) (by decide)) (g.2.2 5 (by decide) le_rfl) h₁

end A211384Global
#print axioms A211384Global.Grid.bound
#print axioms A211384Global.Grid.transfer
#print axioms A211384Global.grid_four
#print axioms A211384Global.grid_five
