import A211384Track22FixAllClose

/-!
# An interval of ratio above two at distant primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem fix_away_place (hp : 17≤p) (hq : p<q) (hr : 3*q≤r) :
    ∃ i j, 0<i ∧ ¬2∣i ∧ 0<j ∧ p*q≤i*(2*q) ∧ r≤j*(2*q) ∧
      51*(i*(j*(2*q)))≤50*(p*r) := by
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by decide : 0<2) (by omega : 0<p)
  obtain ⟨j,hj,hu,hv⟩ := ceil_mul (by omega : 0<2*q) (by omega : 0<r)
  have hh := Nat.mul_le_mul (show 17*i≤10*p by omega) (show 3*(j*(2*q))≤5*r by omega)
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 10] at hh
  have hl := Nat.mul_le_mul_right q h₁
  rw [Nat.mul_assoc] at hl
  exact ⟨i,j,hi,ho,hj,hl,hu,by omega⟩

theorem Prior.fix_all_away (h : Prior n) (hh : 17≤p)
    (hl : p<q) (hr : 3*q≤r) (hn : 2*(p*r)<n)
    (h₁ : Q 2 q≤b) (h₄ : Q 2 (p*r)≤b) (hs : Q p r≤b^k*Q p q) :
    ∃ z, r≤z ∧ 51*z≤50*(p*r) ∧ a (2*(p*r))≤b^(k+2)*a z := by
  obtain ⟨i,j,hi,ho,hj,h₅,hu,hv⟩ := fix_away_place hh hl hr
  have ht := h.row hi hj (by omega : 1<2*q) (.inl ho) (by omega)
  have hu' := Nat.mul_le_mul_right (a q) h₁
  rw [quot] at hu'
  have hv' := Nat.mul_le_mul ht hu'
  rw [quot,Nat.mul_left_comm _ b,←Nat.mul_assoc _ (Q i (j*(2*q)))] at hv'
  have hw : Q p q≤b*Q i (j*(2*q)) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
    rw [quot]
    exact Nat.le_trans (term_mono h₅) hv'
  have hd := Nat.le_trans hs (Nat.mul_le_mul_left _ hw)
  have hg := Nat.mul_le_mul_left (Q i (j*(2*q))) (term_mono hu)
  rw [quot] at hg
  have hh' := Nat.mul_le_mul_right (a r) hd
  rw [quot,Nat.mul_assoc,Nat.mul_assoc] at hh'
  have h₆ := Nat.mul_le_mul_right (a (p*r)) h₄
  rw [quot] at h₆
  have h₇ := Nat.le_trans hh' (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hg))
  refine ⟨_,Nat.le_trans hu (Nat.le_mul_of_pos_left _ hi),hv,?_⟩
  exact Nat.le_trans h₆ (Nat.le_trans (Nat.mul_le_mul_left b h₇)
    (Nat.le_of_eq (by rw [Nat.pow_succ b (k+1),Nat.pow_succ b k];ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.fix_away_place
#print axioms A211384Rounding.Prior.fix_all_away
