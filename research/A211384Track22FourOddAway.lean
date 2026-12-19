import A211384Track22FourOddClose

/-!
# Transferring an odd or even multiplier when the indices are far apart
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fo_away_place (hp : 7≤p) (ho : ¬2∣p) (hq : p<q) (hr : ¬ FoNear p q r) :
    ∃ i j, 0<i ∧ (¬2∣i ∨ ¬2∣j) ∧ 0<j ∧ p*q≤i*(2*q) ∧ r≤j*(2*q) ∧
      51*(i*(j*(2*q)))≤50*(p*r) := by
  unfold FoNear at hr
  split at hr
  case isFalse he =>
    obtain ⟨i,j,h₁,h₂,h₃,h₄,h₅,h₆⟩ := fix_away_place (by omega : 17≤p) hq (by omega : 3*q≤r)
    exact ⟨i,j,h₁,.inl h₂,h₃,h₄,h₅,h₆⟩
  case isTrue he =>
    obtain ⟨j,hj,h₁,h₂⟩ := ceil_mul (by omega : 0<2*q) (by omega : 0<r)
    obtain ⟨l,hl,h₃,h₄,h₅⟩ := odd_above (by omega : 0<2*q) (by omega : 0<r)
    have : p=7 ∨ p=9 ∨ p=11 ∨ p=13 ∨ p=15 := by omega
    rcases this with he|he|he|he|he <;> subst p
    · by_cases hr' : r≤6*q
      · exact ⟨4,3,by decide,.inr (by decide),by decide,by omega,by omega,by omega⟩
      exact ⟨4,l,by decide,.inr h₃,hl,by omega,h₄,by omega⟩
    · exact ⟨5,j,by decide,.inl (by decide),hj,by omega,h₁,by omega⟩
    · by_cases hr' : r≤6*q
      · exact ⟨6,3,by decide,.inr (by decide),by decide,by omega,by omega,by omega⟩
      exact ⟨6,l,by decide,.inr h₃,hl,by omega,h₄,by omega⟩
    · exact ⟨7,j,by decide,.inl (by decide),hj,by omega,h₁,by omega⟩
    · exact ⟨9,j,by decide,.inl (by decide),hj,by omega,h₁,by omega⟩

theorem Prior.fo_away (h : Prior n) (hh : 7≤p) (ho : ¬2∣p)
    (hl : p<q) (hr : ¬ FoNear p q r) (hn : 2*(p*r)<n)
    (h₁ : Q 2 q≤b) (h₄ : Q 2 (p*r)≤b) (hs : Q p r≤b^k*Q p q) :
    ∃ z, r≤z ∧ 51*z≤50*(p*r) ∧ a (2*(p*r))≤b^(k+2)*a z := by
  obtain ⟨i,j,hi,ho',hj,h₅,hu,hv⟩ := fo_away_place hh ho hl hr
  have ht := h.row hi hj (by omega : 1<2*q) ho' (by omega)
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
#print axioms A211384Rounding.fo_away_place
#print axioms A211384Rounding.Prior.fo_away
