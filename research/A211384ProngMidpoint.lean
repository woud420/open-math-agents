import A211384ProngPair

/-!
# A bound on the scale from the midpoint when j is even

The term at twice the midpoint is divisible by F. The multiplier there
is either KH or KH−1. Thus for some 0<t<K, either F divides (H+2)t
or F divides (H+1)t. Multiplication by K−1 gives a bound independent
of H and hence H ≤ 2K+1.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem midpoint {p j : ℕ} (hp : p.Prime) (hj₀ : 25≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (heven : 2∣j) :
    let K := mult 2 j
    let F := a j
    let H := scale p
    ∃ t, 0<t ∧ t<K ∧ a (j/2)∣t ∧ (F∣(H+2)*t ∨ F∣(H+1)*t) := by
  intro K F H
  let n := p*j+j/2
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
  have h₆ : v=F+(H+1) := by unfold F v H;omega
  have h₇ : 3≤v := by have : 25≤F := hj₀.trans (increasing.id_le _);omega
  obtain ⟨hb,he,_⟩ := half_indices hp₀ hj
  have hk : 0<K := lt_of_lt_of_le (by decide) (mult_lower (by omega) 2)
  have h₈ : a (p-1)/v<K :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<v)).mpr
      (by rw [h₅];exact Nat.mul_lt_mul_of_pos_left (by omega) hk)
  have h₉ : a (p-1)/(v+1)<K :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<v+1)).mpr
      (by rw [h₅];exact Nat.mul_lt_mul_of_pos_left (by omega) hk)
  have hl : p*j<n := by unfold n;omega
  have hr : n<p*j+j := by unfold n;omega
  have h₁₀ := increasing hl
  have h₁₁ := increasing hr
  have h₁₂ : mult 2 (p*j)=v+1 := hU.trans hV.symm
  have h₁₃ : F∣a (2*n) := by
    apply term_dvd
    rw [show 2*n=2*(p*j)+j by unfold n;omega]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left ..) _) dvd_rfl
  rw [mult_eq 2 n] at h₁₃
  have h₁₄ : j/2∣j := ⟨2,by omega⟩
  have h₁₅ := term_dvd (show j/2∣n from dvd_add (dvd_mul_of_dvd_right h₁₄ _) dvd_rfl)
  have h₁₆ : F∣a (p*j) := term_dvd (dvd_mul_left ..)
  have h₁₇ : F∣a (p*j+j) := term_dvd (dvd_add (dvd_mul_left ..) dvd_rfl)
  rcases middle_bound hb he hp₀ h₄ h₃ h₁₂ rfl h₇ hl.le hr.le with ⟨hv,h⟩|⟨hv,h⟩
  · refine ⟨a n-a (p*j),by omega,by omega,Nat.dvd_sub h₁₅ ((term_dvd h₁₄).trans h₁₆),.inl ?_⟩
    rw [hv,show v+1=F+(H+2) by omega,add_mul,Nat.dvd_add_right (dvd_mul_right ..)] at h₁₃
    rw [Nat.mul_sub]
    exact Nat.dvd_sub h₁₃ (dvd_mul_of_dvd_right h₁₆ _)
  refine ⟨a (p*j+j)-a n,by omega,by omega,Nat.dvd_sub ((term_dvd h₁₄).trans h₁₇) h₁₅,.inr ?_⟩
  rw [hv,h₆,add_mul,Nat.dvd_add_right (dvd_mul_right ..)] at h₁₃
  rw [Nat.mul_sub]
  exact Nat.dvd_sub (dvd_mul_of_dvd_right h₁₇ _) h₁₃

theorem midpoint_bound {K F H t : ℕ} (hk : 3≤K)
    (hK : K*H=F+H+2) (ht : 0<t) (ht' : t<K)
    (hd : F∣(H+2)*t ∨ F∣(H+1)*t) : F≤2*K*(K-1) ∧ H≤2*K+1 := by
  have h : F≤2*K*(K-1) := by
    rcases hd with h|h
    · have h₀ : (K-1)*(H+2)=F+2*K := by
        rw [Nat.sub_mul,one_mul,mul_add];omega
      have h₁ := dvd_mul_of_dvd_right h (K-1)
      rw [←mul_assoc,h₀,add_mul,Nat.dvd_add_right (dvd_mul_right ..)] at h₁
      exact (Nat.le_of_dvd (by positivity) h₁).trans (Nat.mul_le_mul_left _ (by omega))
    have h₀ : (K-1)*(H+1)=F+(K+1) := by
      rw [Nat.sub_mul,one_mul,mul_add,mul_one];omega
    have h₁ := dvd_mul_of_dvd_right h (K-1)
    rw [←mul_assoc,h₀,add_mul,Nat.dvd_add_right (dvd_mul_right ..)] at h₁
    exact (Nat.le_of_dvd (by positivity) h₁).trans (Nat.mul_le_mul (by omega) (by omega))
  refine ⟨h,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<K-1)
  rw [add_mul,one_mul,mul_comm H,Nat.sub_mul,one_mul]
  omega

#print axioms midpoint
#print axioms midpoint_bound
end A211384Prong
