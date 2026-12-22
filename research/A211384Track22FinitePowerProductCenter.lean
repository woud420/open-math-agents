import A211384Track22FinitePowerProductScaled

/-!
# The two doubling comparisons at p−1 and p

The first doubling quotient divides X(X−2)/4, the second
divides X−1. The second quotient lies below X,
so monotonicity gives a weak rise and coprimality makes it strict.
-/

namespace A211384Rounding.PowerLoss

variable {p h x y z : ℕ}

theorem SmallCube.twice (s : SmallCube p h x y z) (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2)=a p+1)
    (hu : a (p^3) = a (p^3-1)+1)
    (hx : Q 2 (p^2)=x) :
    Q 2 (p-1) < Q 2 p ∧ Q 2 p ∣ x ∧
    (Q 2 (p-1)).Coprime x ∧ Q 2 (p-1) ∣ (a p-2)*(a p/4) := by
  have h₁ := prime_step (prime_iff.mpr hp) (by omega)
  have h₂ := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have h₃ := s.retain hp hl hu ht h₂
  rw [hx] at h₃
  have h₄ := above hp.one_lt
  have h₅ := quot p p
  rw [←sq,Nat.mul_comm (Q p p)] at h₅
  have h₆ := s.jump
  have h₇ := s.next
  have h₈ := s.square
  have h₉ : a (p^2-1)=(a p-2)*Q (p+1) p := by
    have h₁₀ := term_mono (Nat.sub_le (p^2) 1)
    have h₁₁ := congrArg (a p*·) h₈
    have h₁₂ := congrArg ((a p-2)*·) h₇
    have h₁₃ : a p*(4*Q p p+3*a p)=4*a (p^2)+3*a p^2 := by rw [←h₅];ring
    have h₁₄ : a p*(a p^2+4)=a p^3+4*a p := by ring
    have h₁₅ : (a p-2)*(a p*(a p-1))+3*a p^2=a p^3+2*a p := by
      have hy : 2 ≤ a p := by omega
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hy
      rw [hk,show 2+k-2=k by omega,show 2+k-1=k+1 by omega];ring
    rw [Nat.mul_left_comm (a p-2) 4] at h₁₂
    omega
  obtain ⟨ha,hb⟩ := s.cancel hp hl h₉ h₇ (by omega : 2 ∣ p+1)
  have hc := hb.of_dvd_right h₃.2
  have hd := scaled_gt_one (by decide : 1<2) (by omega : 0<p-1)
  have he := strict_index (Nat.mul_lt_mul_of_pos_left
    (show p-1<p by omega) (by decide : 0<2))
  rw [←quot,←quot 2 p] at he
  have hf := Nat.le_of_dvd (by omega : 0<a p-1) (h₃.1.trans h₃.2)
  have hg : Q 2 (p-1) ≤ Q 2 p := by
    by_contra! H
    have := Nat.mul_le_mul_right (a (p-1)) H
    rw [Nat.succ_mul] at this
    rw [h₁,Nat.mul_add,Nat.mul_one] at he
    omega
  refine ⟨lt_of_le_of_ne hg ?_,h₃.1,hc,ha⟩
  intro H
  have := Nat.eq_one_of_dvd_coprimes hc (Nat.dvd_refl _) (by rw [H];exact h₃.1)
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.SmallCube.twice
