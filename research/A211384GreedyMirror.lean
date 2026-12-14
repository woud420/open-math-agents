import A211384ABCSequence

/-!
# A descent using the two neighbors of a divisor

If X divides the upper term A and both Y=X-D and P=X+E divide
B=A-1, write B=k*lcm(Y,P). Then kDE is congruent to gcd(Y,P)
modulo X. Equality forces both gaps to be one.
-/

namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem equality {X Y P D E g k : ℕ}
    (hd : 0<D) (he : 0<E) (hx : X=Y+D) (hp : P=X+E)
    (hg : g∣Y) (hg' : g∣P) (hc : X.Coprime Y) (ht : g=k*D*E) :
    D=1 ∧ E=1 := by
  have h₀ : g∣D+E := by
    have := Nat.dvd_sub hg' hg
    rwa [show P-Y=D+E by omega] at this
  have h₁ : D∣g := ht.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left ..) E
  have h₂ : E∣g := ht.symm ▸ dvd_mul_left ..
  have h₃ := (Nat.dvd_add_right (dvd_refl D)).mp (h₁.trans h₀)
  have h₄ := (Nat.dvd_add_left (dvd_refl E)).mp (h₂.trans h₀)
  have h₅ := h₁.trans hg
  have h₆ : D=1 := (hc.of_dvd_left (show D∣X by rw [hx];exact dvd_add h₅ dvd_rfl)).eq_one_of_dvd h₅
  exact ⟨h₆,(Nat.dvd_antisymm h₃ h₄).symm.trans h₆⟩

theorem mirror {A B X Y P D E k : ℕ}
    (hu : A=B+1) (hd : 0<D) (he : 0<E) (hx : X=Y+D) (hp : P=X+E)
    (ha : X∣A) (hb : B=Y.lcm P*k) (hy : 0<Y) :
    (D=1 ∧ E=1 ∧ A=X^2) ∨ X+Y.gcd P≤k*D*E := by
  let g := Y.gcd P
  have hg : g∣Y := Nat.gcd_dvd_left ..
  have hg' : g∣P := Nat.gcd_dvd_right ..
  have hg₀ : 0<g := Nat.gcd_pos_of_pos_left _ hy
  have h₀ : g*B=Y*P*k := by rw [hb,←mul_assoc,Nat.gcd_mul_lcm]
  have hc : X.Coprime Y := by
    have h : A.Coprime B := by simp [hu]
    exact (h.of_dvd_left ha).of_dvd_right (by rw [hb];exact dvd_mul_of_dvd_left (Nat.dvd_lcm_left ..) _)
  have h₁ : g*A+k*D*E=X*(k*(Y+E))+g := by
    rw [hu,mul_add,mul_one,h₀,hp,hx];ring
  have h₂ : k*D*E ≡ g [MOD X] := by
    have h₃ := (dvd_mul_of_dvd_right ha g).modEq_zero_nat.add_right (k*D*E)
    rw [h₁,zero_add] at h₃
    exact h₃.symm.trans (by simp [Nat.ModEq])
  have h₃ : g<X := (Nat.le_of_dvd hy hg).trans_lt (by omega)
  have h₄ : g≤k*D*E := by
    by_contra! hl
    exact hl.ne (h₂.eq_of_lt_of_lt (hl.trans h₃) h₃)
  rcases h₄.eq_or_lt with hh|hh
  · obtain ⟨rfl,rfl⟩ := equality hd he hx hp hg hg' hc hh
    have h₅ : g=k := by simpa using hh
    have h₆ : B=Y*P := by
      apply Nat.eq_of_mul_eq_mul_left hg₀
      rw [h₀,h₅,mul_comm]
    exact Or.inl ⟨rfl,rfl,by rw [hu,h₆,hp,hx];ring⟩
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) ((Nat.modEq_iff_dvd' hh.le).mp h₂.symm)
  right
  change X+g≤_
  omega

#print axioms mirror
end A211384Greedy
