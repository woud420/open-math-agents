import A211384ProngQuartic

/-!
# Narrow interior value intervals for the adjacent quotient case
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem interior {p j n : ℕ} (hp : p.Prime) (hj₀ : 5≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hl : p*j<n) (hr : n<p*j+j) :
    let K := mult 2 j
    let F := a j
    ∃ t, 0<t ∧ t<K ∧
      (a n=F*(K*F+1)+t ∨ a n+t=K*F*(F+1)) := by
  intro K F
  have hp₀ : 3≤p := by omega
  obtain ⟨hx,hy,hU,hV,hKH⟩ := bracket hp hp₀ hu hj hw hne hs hs'
  have h₀ := OMA.A211384.prime_increment p hp₀ hp
  have h₁ := hu.2.2.2.2
  obtain ⟨h₂,h₃⟩ := scale_eq hp hp₀ hu
  have h₄ : a (p*(p-1))=a (p-1)*(a p*scale p) := by
    rw [mul_add,mul_one] at h₃
    omega
  have h₅ : a (p-1)=K*F := by rw [hj];exact mult_eq ..
  let v := mult 2 (p*j+j)
  have h₆ : F<v := by unfold F v;omega
  have h₇ : 3≤v := by have : 5≤F := hj₀.trans (increasing.id_le _);omega
  obtain ⟨hb,he,_⟩ := half_indices hp₀ hj
  have hk : 0<K := lt_of_lt_of_le (by decide) (mult_lower (by omega) 2)
  have h₈ : a (p-1)/v<K :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<v)).mpr
      (by rw [h₅];exact Nat.mul_lt_mul_of_pos_left h₆ hk)
  have h₉ : a (p-1)/(v+1)<K :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<v+1)).mpr
      (by rw [h₅];exact Nat.mul_lt_mul_of_pos_left (by omega) hk)
  have h₁₀ := increasing hl
  have h₁₁ := increasing hr
  have h₁₂ : mult 2 (p*j)=v+1 := hU.trans hV.symm
  rcases middle_bound hb he hp₀ h₄ h₃ h₁₂ rfl h₇ hl.le hr.le with ⟨_,h⟩|⟨_,h⟩
  · refine ⟨a n-a (p*j),by omega,by omega,.inl ?_⟩
    have : a (p*j)=F*(K*F+1) := by rw [←h₅,←h₀];exact hx
    omega
  refine ⟨a (p*j+j)-a n,by omega,by omega,.inr ?_⟩
  have : a (p*j+j)=K*F*(F+1) := by rw [←h₅];exact hy
  omega

theorem before_index {p j : ℕ} (hj₀ : 5≤j) (hj : p-1=2*j) (hp₀ : 3≤p) :
    p*j<(p+3)*(j-1) ∧ (p+3)*(j-1)<p*j+j := by
  rw [Nat.mul_sub,mul_one,add_mul]
  have := Nat.le_mul_of_pos_right p (show 0<j by omega)
  omega

#print axioms interior
#print axioms before_index
end A211384Prong
