import A211384ExactMiddle

/-!
# Integer comparison for both upper prime half cases

The first OrderPair branch has (W,c)=(E+2,1) and the second has
(W,c)=(3E,3), with Z=c·a(p+1) in either case.
-/

namespace A211384ExactSecond
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 2400000

theorem compare {A B W Z X F U V c : ℕ}
    (hA : A ∣ c*W) (hB : B ∣ W-1) (hAB : B < A)
    (hA₀ : 0 < A) (hB₀ : 0 < B) (hW : 1 < W) (hF : 0 < F)
    (hZ : c*X < Z) (hU : U*A=c*W*F*X) (hV : V*B=(W-1)*F*Z)
    (hc : 0 < c) :
    U+F*X < V ∨ (U=c*F*X ∧ V=F*Z ∧ A=W ∧ B=W-1) := by
  obtain ⟨r,hr⟩ := hA
  obtain ⟨s,hs⟩ := hB
  have hs₀ := Nat.pos_of_mul_pos_left (show 0 < B*s by omega)
  have hu : U = r*F*X := by
    apply Nat.eq_of_mul_eq_mul_right hA₀
    rw [hU,hr]; ring
  have hv : V = s*F*Z := by
    apply Nat.eq_of_mul_eq_mul_right hB₀
    rw [hV,hs]; ring
  have h₁ : c*W = B*(c*s)+c := by
    rw [← mul_left_comm c B s,← hs,← Nat.mul_succ,show (W-1).succ=W by omega]
  have h₂ : r ≤ c*s := by
    by_contra! hn
    have h₃ := Nat.mul_le_mul (show B+1 ≤ A by omega) (show c*s+1 ≤ r by omega)
    rw [add_mul,one_mul,mul_add,mul_one] at h₃
    have := Nat.le_mul_of_pos_right c hs₀
    omega
  rcases eq_or_lt_of_le h₂ with h|h
  · right
    rw [h] at hr
    have h₄ : W = A*s := Nat.eq_of_mul_eq_mul_left hc
      (by rw [hr,mul_left_comm A])
    have h₅ := Nat.mul_le_mul_right s (show B+1 ≤ A by omega)
    rw [add_mul,one_mul] at h₅
    have hs₁ : s = 1 := by omega
    simp only [hs₁,mul_one,one_mul] at h₄ hs h hv
    exact ⟨by rw [hu,h],hv,h₄.symm,hs.symm⟩
  left
  rw [hu,hv]
  calc
    _ = (r+1)*F*X := by ring
    _ ≤ (c*s)*F*X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ = s*F*(c*X) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hZ (Nat.mul_pos hs₀ hF)

theorem second {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 3 ≤ q) (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (hplus : a (p+1)=(9*a q-6)*a q) (hodd : ¬2 ∣ a q)
    (hl : a (p-1)=9*a q*a (q-1)) :
    a ((q-1)*p)+a (q-1)*a p < a (q*(p-1)) ∨
    (a ((q-1)*p)=3*a (q-1)*a p ∧ a (q*(p-1))=a (q-1)*(3*a (p+1))) := by
  obtain ⟨A,B,hA,hB,ha,hb,hu,hv,ht⟩ := A211384ExactMiddle.middle hp hq hq₀ h he hl
  have hAB : B < A := by
    rcases ht with ⟨h₂,_⟩|⟨h₂,_⟩
    · subst A; omega
    exact h₂
  have hq' := OMA.A211384.prime_increment q hq₀ hq
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  obtain ⟨hx,hy,_⟩ := A211384SquareInterval.equality hp (by omega)
    (A211384GapDescent.equality hp (by omega) he) he
  rw [hl] at hx hy hp'
  have hh : a (p+1) ∣ a (q*(p-1)) := term_dvd (show p+1 ∣ q*(p-1) by
    rw [h,show p-1=2*(q-1) by omega,mul_left_comm q 2,← mul_assoc]
    exact dvd_mul_right ..)
  have hpb : a p+1=(3*a q-1)*(3*a q-2) := by
    rw [hp',hq',show 3*(a (q-1)+1)-1=3*a (q-1)+2 by omega,
      show 3*(a (q-1)+1)-2=3*a (q-1)+1 by omega]
    ring
  have h₀ : a (p^2-1)=(3*a q-1)*a (q-1)*(3*a (p+1)) := by
    rw [hy,hpb,hplus,show 9*a q-6=3*(3*a q-2) by omega]
    ring
  have hb' : B ∣ 3*a q-1 := by
    have h₁ : B ∣ (3*a q-1)*(3*a (q-1)) := by
      apply Nat.dvd_of_mul_dvd_mul_left (positive _ (by omega : 0 < p+1))
      rw [show a (p+1)*((3*a q-1)*(3*a (q-1))) = a (p^2-1) by rw [h₀]; ring,hv]
      exact Nat.mul_dvd_mul hh dvd_rfl
    rw [hpb] at hb
    have h₂ := Nat.dvd_sub hb h₁
    rw [← Nat.mul_sub,show 3*a q-2-3*a (q-1)=1 by omega,mul_one] at h₂
    exact h₂
  rw [show 9*a q=3*(3*a q) by omega] at ha hx
  have hz := Nat.mul_lt_mul_of_pos_left (increasing (show p<p+1 by omega))
    (by decide : 0 < 3)
  rcases compare ha hb' hAB (by omega) (by omega) (by omega) (positive _ (by omega))
    hz (hu.symm.trans hx) (hv.symm.trans h₀) (by decide) with h₂|⟨h₂,h₃,_⟩
  · exact Or.inl h₂
  exact Or.inr ⟨h₂,h₃⟩

end A211384ExactSecond
