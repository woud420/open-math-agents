import A211384Track22Neighbor

/-!
# Bounds for repeated odd primes dividing an index with small doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem TripleGrowth.square_class (hg : TripleGrowth) (b : Nat) :
    ∃ t, ∀ n x p, Prior n → t≤p → IsPrime p → ¬2∣x → p^2∣x →
      2*x<n → Q 2 x≤b → p%12=7 := by
  obtain ⟨w,hw⟩ := hg.isolated b
  obtain ⟨u,hu⟩ := hg b
  refine ⟨20+2*w+u,?_⟩
  intro n x p h hp hpr ho hd hl hc
  have hr := square_lower (by omega : 20≤p)
  have hx := Nat.le_of_dvd (by omega : 0<x) hd
  have h₁ := Nat.le_trans (h.odd_divisor (by omega : 1<p) ho
    (Nat.dvd_trans (by rw [Nat.pow_two];exact Nat.dvd_mul_right .. : p∣p^2) hd) hl) hc
  have h₂ := Nat.le_trans (h.odd_divisor (by omega : 1<p^2) ho hd hl) hc
  have hb : Q 2 (p^2-1)≤b := by
    rw [Nat.pow_succ'] at h₂ ⊢
    exact back_power hpr (by omega) h₂ (hu _ (by rw [Nat.pow_one];omega))
  apply Classical.byContradiction
  intro he
  obtain ⟨y,hy,hv⟩ := h.square_neighbor hpr (by omega) (by omega) hb he
  rcases hy with hi|hi
  · exact hw n y p h (by omega) (by omega) (by omega) (by omega) hv h₁
  exact hw n p y h (by omega) (by omega) (by omega) (by omega) h₁ hv

theorem TripleGrowth.cube_bound (hg : TripleGrowth) (b : Nat) :
    ∃ t, ∀ n x p, Prior n → IsPrime p → ¬2∣x → p^3∣x →
      2*x<n → Q 2 x≤b → p<t := by
  obtain ⟨w,hw⟩ := hg.isolated b
  obtain ⟨u,hu⟩ := hg b
  obtain ⟨v,hv⟩ := hg.square_class b
  refine ⟨20+2*w+u+v,?_⟩
  intro n x p h hpr ho hd hl hc
  apply Nat.lt_of_not_ge
  intro hp
  have hr := square_lower (by omega : 20≤p)
  have h₂ := Nat.dvd_trans (Nat.pow_dvd_pow p (by decide : 2≤3)) hd
  have hs := hv n x p h (by omega) hpr ho h₂ hl hc
  have hq := Nat.le_trans (h.odd_divisor (by omega : 1<p^2) ho h₂ hl) hc
  rw [Nat.pow_succ'] at hd
  have hx := Nat.le_of_dvd (by omega : 0<x) hd
  have hi := Nat.le_mul_of_pos_left (p^2) (by omega : 0<p)
  have hz := Nat.le_trans (h.odd_divisor (by omega : 1<p*p^2) ho hd hl) hc
  have hb := back_power hpr (by omega) hz (hu _ (by omega))
  obtain ⟨y,hy,ha⟩ := h.cube_neighbor hpr (by omega) (by omega) hb hs
  exact hw n y (p^2) h (by omega) (by omega) (by omega) (by omega) ha hq

end A211384Rounding
#print axioms A211384Rounding.TripleGrowth.square_class
#print axioms A211384Rounding.TripleGrowth.cube_bound
