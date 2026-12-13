import A211384ExactMiddle

/-!
# A large increase or a prescribed multiplier at the lower half

For p=2q−1 a prime pair with E=a(q) prime, F=E−1 and X=a(p), put
I=(q−1)p and J=q(p−1). In the branch K=E+2, exact equality implies
either the increase from I to J exceeds FX, or the two terms at I,J
are fixed by E (and in particular a(I)=FX).
-/

namespace A211384ExactDrop
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 2400000

private theorem compare {A B W X F U V : ℕ}
    (hA : A ∣ W) (hB : B ∣ (W-1)) (hAB : B < A)
    (hA₀ : 0 < A) (hB₀ : 0 < B) (hF : 0 < F)
    (hX : X=W*F+1) (hU : U*A=W*F*X) (hV : V*B=W*F*(X+1))
    (hf : W=F+3) :
    U+F*X < V ∨ (U=F*X ∧ A=W ∧ B=W-1) := by
  obtain ⟨r,hr⟩ := hA
  obtain ⟨s,hs⟩ := hB
  have hr₀ := Nat.pos_of_mul_pos_left (show 0 < A*r by omega)
  have hu : U = r*F*X := by
    apply Nat.eq_of_mul_eq_mul_right hA₀
    rw [hU,hr]; ring
  have hx : X+1=(W-1)*(F+1) := by
    rw [hX,hf,show F+3-1=F+2 by omega]
    ring
  have hv : V=s*F*(W*(F+1)) := by
    apply Nat.eq_of_mul_eq_mul_right hB₀
    calc
      _ = V*B := by ring
      _ = (W-1)*F*(W*(F+1)) := by rw [hV,hx]; ring
      _ = _ := by rw [hs]; ring
  have h₀ := Nat.mul_le_mul_right r (show B+1 ≤ A by omega)
  rw [add_mul,one_mul] at h₀
  have h₁ : r ≤ s := by
    by_contra! hn
    have h₂ := Nat.mul_lt_mul_of_pos_left hn hB₀
    omega
  rcases eq_or_lt_of_le h₁ with h|h
  · right
    rw [← h] at hs
    have hr₁ : r=1 := by omega
    rw [hr₁,mul_one] at hr h₀
    rw [hr₁,mul_one] at hs
    exact ⟨by rw [hu,hr₁,one_mul],hr.symm,by omega⟩
  left
  rw [hu,hv]
  calc
    _ = (r+1)*F*X := by ring
    _ ≤ s*F*X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ < _ := Nat.mul_lt_mul_of_pos_left (by rw [mul_add,mul_one]; omega)
      (Nat.mul_pos (by omega) hF)

theorem first {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 3 ≤ q) (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (hplus : a (p+1)=(a q+2)*a q) (hodd : ¬2 ∣ a q) (hl : a (p-1)=(a q+2)*a (q-1)) :
    a ((q-1)*p)+a (q-1)*a p < a (q*(p-1)) ∨
    (a ((q-1)*p)=a (q-1)*a p ∧ a (q*(p-1))*(a q+1)=a (p^2-1)) := by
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
  have hpb : a p+1=a q*(a q+1) := by rw [hp',hq']; ring
  have hb' : B ∣ a q+2-1 := by
    have h₀ : B ∣ a (q-1)*(a q+1) := by
      apply Nat.dvd_of_mul_dvd_mul_left (positive _ (by omega : 0 < p+1))
      rw [hplus]
      have h₁ : (a q+2)*a q * (a (q-1)*(a q+1))=a (p^2-1) := by rw [hy,hpb];ring
      rw [h₁,hv]
      rw [hplus] at hh
      exact Nat.mul_dvd_mul hh dvd_rfl
    rw [show a q+2-1=a q+1 by omega]
    rw [hpb] at hb
    have h₁ := Nat.dvd_sub hb h₀
    rw [← Nat.sub_mul,show a q-a (q-1)=1 by omega,one_mul] at h₁
    exact h₁
  rcases compare ha hb' hAB (by omega) (by omega) (positive _ (by omega))
    hp' (hu.symm.trans hx) (hv.symm.trans hy) (by omega) with h₂|⟨h₂,_,h₃⟩
  · exact Or.inl h₂
  exact Or.inr ⟨h₂,by rw [hv,h₃,show a q+2-1=a q+1 by omega]⟩

end A211384ExactDrop
