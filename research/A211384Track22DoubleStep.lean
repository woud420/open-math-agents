import A211384Track22SixtyFour

/-!
# The forced jump immediately after twice a prime in the square case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem TripleGrowth.large_step (hg : TripleGrowth) (b c : Nat) :
    ∃ t, ∀ n x p, Prior n → t≤p → IsPrime p → ¬2∣x → p^2∣x →
      2*x<n → Q 2 x≤b →
      p%192=127 ∧ Q 2 (2*(p+1))≤b ∧ Q 2 (6*(p+1))≤b ∧
      c*a (2*p+1)<a (2*(p+1)) := by
  obtain ⟨w,hw⟩ := hg.isolated (b+b*c)
  obtain ⟨u,hu⟩ := hg b
  obtain ⟨v,hv⟩ := hg.square_sixtyfour b
  refine ⟨20+2*w+u+v,?_⟩
  intro n x p h hp hpr ho hd hl hc
  have hr := square_lower (by omega : 20≤p)
  have hx := Nat.le_of_dvd (by omega : 0<x) hd
  have hs := hv n x p h (by omega) hpr ho hd hl hc
  have h₁ := Nat.le_trans (h.odd_divisor (by omega : 1<p) ho
    (Nat.dvd_trans (by rw [Nat.pow_two];exact Nat.dvd_mul_right .. : p∣p^2) hd) hl) hc
  have h₂ := Nat.le_trans (h.odd_divisor (by omega : 1<p^2) ho hd hl) hc
  have hb : Q 2 (p^2-1)≤b := by
    rw [Nat.pow_succ'] at h₂ ⊢
    exact back_power hpr (by omega) h₂ (hu _ (by rw [Nat.pow_one];omega))
  have hn := h.six_neighbor hpr (by omega) (by omega) hb (by omega)
  have he : Q 2 (2*(p+1))≤b := by
    have hu' : ¬2∣((p-1)/2) := by omega
    have hv' : p^2-1=2*((p-1)/2)*(p+1) := by
      rw [square_split hpr.large,show 2*((p-1)/2)=p-1 by omega]
    exact h.split_two hu' (by omega) (by omega) hv' (by omega) hb
  refine ⟨hs,he,hn,?_⟩
  apply Nat.lt_of_not_ge
  intro hj
  have ht : Q 2 (2*p+1)≤b*c := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<2*p+1))
    have hh := Nat.mul_le_mul_right (a (2*(p+1))) he
    rw [quot] at hh
    rw [quot,Nat.mul_assoc]
    exact Nat.le_trans (term_mono (by omega)) (Nat.le_trans hh (Nat.mul_le_mul_left b hj))
  have hi := h.low_div (by omega : 3∣2*p+1) (by decide) (by omega) (by omega) ht
  exact hw n ((2*p+1)/3) p h (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.TripleGrowth.large_step
