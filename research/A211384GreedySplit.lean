import A211384GreedyClassify

/-!
# Two factors whose product is exactly nine times the square of the half term
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem factor_nine {D E L : ℕ} (hD : D^2=L*E+1) (hL : L+2=D+3*E) (he : 5≤E)
    (hl : 3∣L) (h₁ : E%3=1) :
    ∃ u v, 3*u+3*E=2*(D+1) ∧ 3*v+2=2*D+E ∧
      u*v=E^2 ∧ 0<u ∧ u<E ∧ E<v ∧ v<2*E ∧ E<2*u := by
  have h₀ : L*E+2*E=D*E+3*E^2 := by
    have h := congrArg (fun x => x*E) hL
    nlinarith only [h]
  have h₂ : 9*E<4*D+4 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right D h,Nat.mul_le_mul_right E h,Nat.mul_le_mul_right 4 h]
  have h₃ : 2*D≤5*E := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right D h.le,Nat.mul_le_mul_right E h.le]
  obtain ⟨u,hu⟩ : ∃ u, 3*u+3*E=2*(D+1) := ⟨(2*(D+1)-3*E)/3,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, 3*v+2=2*D+E := ⟨(2*D+E-2)/3,by omega⟩
  refine ⟨u,v,hu,hv,?_,by omega,by omega,by omega,by omega,by omega⟩
  have h₄ := congrArg (fun x => x*(3*v)) hu
  have h₅ := congrArg (fun x => x*(2*(D+1))) hv
  have h₆ := congrArg (fun x => x*(3*E)) hv
  nlinarith only [h₄,h₅,h₆,h₀,hD]

theorem coprime_split {u v E : ℕ} (h : u*v=E^2)
    (h₁ : 3*v+4=3*u+4*E) (h₂ : E%2=1) : u.Coprime v := by
  apply Nat.coprime_of_dvd
  intro p hp hu hv
  have h₃ := hp.dvd_of_dvd_pow (show p∣E^2 by rw [←h];exact dvd_mul_of_dvd_left hu v)
  have h₄ := dvd_add (dvd_mul_of_dvd_right hu 3) (dvd_mul_of_dvd_right h₃ 4)
  rw [←h₁] at h₄
  have h₅ := (Nat.dvd_add_right (dvd_mul_of_dvd_right hv 3)).mp h₄
  have h₆ := hp.dvd_of_dvd_pow (show p∣2^2 from h₅)
  have := (Nat.dvd_prime Nat.prime_two).mp h₆
  rcases this with h|h
  · exact hp.ne_one h
  subst p
  omega

#print axioms factor_nine
#print axioms coprime_split
end A211384Greedy
