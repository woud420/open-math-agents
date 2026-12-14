import A211384GreedyBranch

/-!
# A family of necessary divisibility conditions along the predecessor
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem cofactor_test {n p b d H : ℕ}
    (h₀ : 0<b) (h₁ : b∣p-1) (h₂ : b∣d) (h₃ : d∣n-1)
    (hp : p.Prime) (hp₀ : 3≤p)
    (he : a (n-1)=a (p-1)*(a p*H+1)) :
    let R := a d/a b
    let K := a (p-1)/a b
    ∀ t, t∣R → t∣a (p-1) → t∣K*(H+1) := by
  intro R K t ht ht'
  have h₄ : a d=a b*R := (Nat.mul_div_cancel' (term_dvd h₂)).symm
  have h₅ : a (p-1)=a b*K := (Nat.mul_div_cancel' (term_dvd h₁)).symm
  have h₆ := term_dvd h₃
  rw [h₄,he,h₅,mul_assoc] at h₆
  have h₇ := ht.trans (Nat.dvd_of_mul_dvd_mul_left (pos b h₀) h₆)
  have h₈ := OMA.A211384.prime_increment p hp₀ hp
  rw [h₈,add_mul,one_mul,add_assoc,mul_add] at h₇
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ht' H) K)).mp h₇

theorem whole_gain {n p b d H : ℕ}
    (h₀ : 0<b) (h₁ : b∣p-1) (h₂ : b∣d) (h₃ : d∣n-1)
    (hp : p.Prime) (hp₀ : 3≤p)
    (he : a (n-1)=a (p-1)*(a p*H+1)) :
    let R := a d/a b
    let K := a (p-1)/a b
    let g := R.gcd (a (p-1))
    missing g K ∣ H+1 := by
  intro R K g
  apply (lift_iff (Nat.gcd_pos_of_pos_right R (pos _ (by omega : 0<p-1)))).mp
  exact cofactor_test h₀ h₁ h₂ h₃ hp hp₀ he _ (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

theorem aligned_gain {p q d : ℕ} (hp : p.Prime) (hp₀ : 3≤p) (he : p+1=2*q)
    (hu : Bad (p^2)) (hd : q-1∣d) (hd' : d∣p^2-1) :
    let R := a d/a (q-1)
    let K := mult 2 (q-1)
    let g := R.gcd (a (p-1))
    missing g K ∣ scale p+1 := by
  have h₀ := whole_gain (b:=q-1) (by omega) ⟨2,by omega⟩ hd hd' hp hp₀
    (scale_eq hp hp₀ hu).2
  have h₁ : a (p-1)/a (q-1)=mult 2 (q-1) := by
    rw [show p-1=2*(q-1) by omega];rfl
  dsimp only at h₀
  rwa [h₁] at h₀

#print axioms whole_gain
#print axioms aligned_gain
end A211384Greedy
