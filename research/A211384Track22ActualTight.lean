import A211384Track22ActualClose

/-!
# Certifying a supplied table for the original greedy sequence
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {hint f : ℕ → ℕ}

theorem pitch_sound (hn : 0 < n) (hf : ∀ i, 0 < i → i < n → f i = a i)
    (hh : pitchCheck hint f n k n ≠ 0) :
    pitchCheck hint f n k n = modulus n := by
  obtain ⟨hl,hr⟩ := pitch_spec hn hf (Nat.dvd_refl _) hh
  apply Nat.dvd_antisymm hl
  apply (part_spec n n _).mpr
  intro i hi hi' hd
  obtain ⟨c,hc⟩ := hd
  have hc' : c ≠ 1 := by intro e; rw [e,Nat.mul_one] at hc;omega
  obtain ⟨p,hp,m,hm⟩ := Nat.exists_prime_and_dvd hc'
  have he : n = p*(i*m) := by rw [hc,hm,Nat.mul_left_comm]
  refine Nat.dvd_trans (divides ?_) (hr p hp ⟨_,he⟩)
  rw [he,Nat.mul_div_cancel_left _ hp.pos]
  exact Nat.dvd_mul_right ..

def valid (hint f : ℕ → ℕ) (i : ℕ) : Bool :=
  let m := pitchCheck hint f i 13 i
  m != 0 && f i == (f (i-1)/m+1)*m

def block (hint f : ℕ → ℕ) (x : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => block hint f x k && valid hint f (x+k+1)

theorem valid_at (hi : x < i) (hl : i ≤ x+k) (hh : block hint f x k = true) :
    valid hint f i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [block,Bool.and_eq_true] at hh
    by_cases he : i=x+k+1
    · rw [he];exact hh.2
    exact ih (by omega) hh.1

def Table (f : ℕ → ℕ) (n : ℕ) := ∀ i, 0 < i → i ≤ n → f i = a i

theorem Table.more (hs : Table f x) (hx : 2 ≤ x) (hh : block hint f x k = true) :
    Table f (x+k) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hl
    by_cases he : i ≤ x
    · exact hs i hi he
    have hu := valid_at (by omega : x < i) hl hh
    have hf (j : ℕ) (hj : 0 < j) (hh' : j < i) : f j = a j := ih j hh' hj (by omega)
    simp only [valid,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hu
    have hm := pitch_sound hi hf hu.1
    rw [hu.2,hm,hf _ (by omega) (by omega)]
    exact (recurrence (by omega)).symm

theorem Table.start (h₁ : f 1 = 1) (h₂ : f 2 = 3) : Table f 2 := by
  intro i h h'
  rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
  · exact h₁
  exact h₂

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.pitch_sound
#print axioms A211384Rounding.LastFall.Table.more
#print axioms A211384Rounding.LastFall.Table.start
