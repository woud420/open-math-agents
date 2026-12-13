import A211384ABCPellDivConic

/-!
# The residue equation for short rational multiples

The signed variables allow the same proof for each side of a
unit square. The residue is nonzero even at T=b. A size comparison
then rules out |T|≤2b and shows that the quotient is positive.
-/

namespace A211384ABC.DivGap
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 120000000

variable {N H X Y t s b : ℕ} {E W T : ℤ}

private theorem estimate {P k : ℤ}
    (hk : 0<k) (ha : 1≤(s:ℤ)) (hs : (s:ℤ)≤k)
    (hb : 1≤(b:ℤ)) (hb' : (b:ℤ)≤k)
    (ht : |T|≤P) (ht' : k≤P)
    (hw : 2≤|W|) :
    |s*T*(W*T-b*(W+1))|≤3*k*P^2*|W| := by
  have hP : 0<P := by omega
  have h₀ : |W+1|≤2*|W| := by
    have := abs_add_le W 1
    rw [abs_one] at this;omega
  rw [abs_mul,abs_mul,abs_of_pos (by omega : 0<(s:ℤ))]
  apply (mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity : 0≤(s:ℤ)*|T|)).trans
  rw [abs_mul,abs_mul (b:ℤ),abs_of_pos (by omega : 0<(b:ℤ))]
  calc
    _ ≤ k*P*(|W| *P+P*(2*|W|)) := by gcongr;omega
    _ = _ := by ring

theorem rational_residue (hn : 100≤N) (hh : N^100000000≤H)
    (hx : X=Y+1) (hx' : H^3≤N*X)
    (hb : 0<b) (hb' : b≤N) (hs : 0<s) (hs' : s≤N)
    (ht : 1≤t) (ht' : t≤N*H) (hT : T.natAbs=t)
    (hEW : (E=(Y:ℤ) ∧ W=(H:ℤ)) ∨ (E= -(X:ℤ) ∧ W= -(H:ℤ)))
    (hdiv : b*E+T∣s*E*((E+1)*W+1)) :
    ∃ R : ℕ, 0<R ∧ R≤N^8 ∧ (b*E+T)*R+s*b*T*(W+1)=s*W*T^2 := by
  have hH : N^4≤H := (Nat.pow_le_pow_right (by omega) (by decide)).trans hh
  have hH₀ : N<H := by
    simpa using (Nat.pow_lt_pow_right (by omega : 1<N) (by decide : 1<4)).trans_le hH
  have hh₀ : 0<H := by omega
  have h₀ : 24*N^3*H<X := by
    apply lt_of_mul_lt_mul_left _ (show 0≤N by omega)
    calc
      _ = 24*N^4*H := by ring
      _ ≤ 24*H*H := by gcongr
      _ < H*H*H := by gcongr;omega
      _ = H^3 := by ring
      _ ≤ _ := hx'
  have h₁ : 4*t<X := calc
    _ ≤ 4*(N*H) := Nat.mul_le_mul_left _ ht'
    _ ≤ 24*N^3*H := by
      rw [←mul_assoc]
      gcongr
      · decide
      exact Nat.le_self_pow (by decide) _
    _ < _ := h₀
  have hW : |W|=H := by rw [←Int.natCast_natAbs];rcases hEW with h|h <;> omega
  have hw : 2≤|W| := by omega
  have hP : (X:ℤ)≤2*|b*E+T| := by
    have h₂ : |E|≤|(b:ℤ)*E| := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤(b:ℤ))]
      exact le_mul_of_one_le_left (abs_nonneg _) (by omega)
    have h₃ := abs_sub ((b:ℤ)*E+T) T
    rw [add_sub_cancel_right,←Int.natCast_natAbs T,hT] at h₃
    rw [←Int.natCast_natAbs E] at h₂
    rcases hEW with h|h <;> omega
  have h₂ : b*E+T∣s*T*(W*T-b*(W+1)) := by
    apply (dvd_sub_left (dvd_mul_of_dvd_right hdiv ((b:ℤ)^2))).mp
    exact ⟨s*(W*(T-b*E)-b*(W+1)),by ring⟩
  obtain ⟨R,hR⟩ := h₂
  have hr : R≠0 := by
    intro hr
    rw [hr,mul_zero] at hR
    have h₃ := (mul_eq_zero.mp hR).resolve_left (mul_ne_zero (by positivity) (by omega))
    have h₄ : W∣(b:ℤ) := ⟨T-b,by linear_combination -h₃⟩
    have h₅ := Int.natAbs_le_of_dvd_ne_zero h₄ (by positivity : (b:ℤ)≠0)
    rw [←Int.natCast_natAbs] at hW
    omega
  have h₃ := congrArg abs hR
  rw [abs_mul ((b:ℤ)*E+T)] at h₃
  have h₄ : 2*(b:ℤ)< |T| := by
    by_contra! h
    have h₅ := estimate (s:=s) (b:=b) (T:=T) (k:=N) (P:=2*(N:ℤ)) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hw
    rw [h₃,hW] at h₅
    have h₆ := le_mul_of_one_le_right (abs_nonneg ((b:ℤ)*E+T)) (show 1≤|R| by rw [←Int.natCast_natAbs];omega)
    have h₇ : 24*(N:ℤ)^3*H<X := by exact_mod_cast h₀
    linarith only [h₅,h₆,h₇,hP]
  have h₅ : 0<R := by
    have h₆ : 0<(s:ℤ) := by omega
    have h₇ : 0<(b:ℤ) := by omega
    rw [←Int.natCast_natAbs T] at h₄
    rcases hEW with ⟨hE,hW'⟩|⟨hE,hW'⟩
    · have h₈ : 0<b*E+T := by
        have h₈ := le_mul_of_one_le_left (show 0≤E by omega) (show 1≤(b:ℤ) by omega)
        omega
      apply pos_of_mul_pos_right _ h₈.le
      rw [←hR]
      rcases (show T<0 ∨ 2*(b:ℤ)<T by omega) with h|h
      · apply mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h₆ h)
        exact sub_neg.mpr (lt_trans (mul_neg_of_pos_of_neg (by omega) h) (mul_pos h₇ (by omega)))
      apply mul_pos (mul_pos h₆ (by omega))
      nlinarith only [h,h₇,show 2≤W by omega]
    have h₈ : b*E+T<0 := by
      have h₉ := le_mul_of_one_le_left (show 0≤-E by omega) (show 1≤(b:ℤ) by omega)
      have h₁₀ : E+T<0 := by omega
      linarith only [h₉,h₁₀]
    apply pos_of_mul_neg_right _ h₈.le
    rw [←hR]
    rcases (show T<0 ∨ 2*(b:ℤ)<T by omega) with h|h
    · apply mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h₆ h)
      exact sub_pos.mpr (lt_trans (mul_neg_of_pos_of_neg h₇ (by omega))
        (mul_pos_of_neg_of_neg (by omega) h))
    apply mul_neg_of_pos_of_neg (mul_pos h₆ (by omega))
    nlinarith only [h,h₇,show W≤-2 by omega]
  have h₆ : |T|≤(N:ℤ)*H := by rw [←Int.natCast_natAbs,hT];exact_mod_cast ht'
  have h₇ := estimate (s:=s) (b:=b) (T:=T) (k:=N) (by omega) (by omega) (by omega) (by omega) (by omega)
    h₆ (le_mul_of_one_le_right (by positivity) (by omega)) hw
  rw [h₃,hW,abs_of_pos h₅] at h₇
  lift R to ℕ using h₅.le
  refine ⟨R,by omega,?_,by linear_combination -hR⟩
  have h₈ : X*R≤6*N^3*H^3 := by
    have h₈ : (X:ℤ)*R≤6*(N:ℤ)^3*H^3 := by
      linarith only [h₇,mul_le_mul_of_nonneg_right hP h₅.le]
    exact_mod_cast h₈
  apply Nat.le_of_mul_le_mul_left _ (show 0<H^3 by positivity)
  calc
    _ ≤ N*X*R := Nat.mul_le_mul_right _ hx'
    _ = N*(X*R) := by ring
    _ ≤ N*(6*N^3*H^3) := Nat.mul_le_mul_left _ h₈
    _ = H^3*(6*N^4) := by ring
    _ ≤ _ := by
      have h₉ : N≤N^4 := Nat.le_self_pow (by decide) _
      rw [show N^8=N^4*N^4 by ring]
      gcongr;omega

end A211384ABC.DivGap

#print axioms A211384ABC.DivGap.rational_residue
