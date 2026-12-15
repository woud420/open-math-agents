import A211384JumpNeighbors

/-!
# All divisors of the half interval constrain a short crossing
-/
namespace A211384Jump
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem outer_divisors {p j k D : ℕ} (hp : p.Prime) (hp₀ : 5≤p) (he : p-1=2*j)
    (hd : 5≤D) (hy : a (p-1)=(D+1)*(D-2)) (hP : a (p+1)=(D+1)*(D-1))
    (hx : a (p*j)=(D-2)*a p) (hz : a (p*j+j)=(D-1)*a (p-1))
    (hk : k∣j) (hk₀ : 0<k) :
    let B := mult k p
    let U := mult k (p+1)
    B∣D-2 ∧ U∣D-2 ∧ a k∣B ∧ a k∣3*U ∧ B≤U ∧
      (B=U ∨ (B*U≤(U-B)*(D-2) ∧ a k∣3*(U-B) ∧
        3*a (k*p)+a p*a k≤3*a (k*(p+1)))) := by
  intro B U
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ : D-1=D-2+1 := by omega
  have h₂ : a (p+1)=a p+D := by rw [hP,h₀,hy,h₁];ring
  have h₃ := term_dvd (show k*p∣p*j by rw [mul_comm p];exact Nat.mul_dvd_mul hk (dvd_refl _))
  rw [hx,mult_eq k p] at h₃
  have hb : B∣D-2 := Nat.dvd_of_mul_dvd_mul_right (pos _ hp.pos) h₃
  have h₄ := term_dvd (show k*(p+1)∣p*j+j by
    rw [←show j*(p+1)=p*j+j by ring];exact Nat.mul_dvd_mul hk (dvd_refl _))
  have h₅ : a (p*j+j)=(D-2)*a (p+1) := by rw [hz,hy,hP];ring
  rw [h₅,mult_eq k (p+1)] at h₄
  have hu : U∣D-2 := Nat.dvd_of_mul_dvd_mul_right (pos _ (by omega)) h₄
  have h₆ := term_dvd (hk.trans (show j∣p-1 by rw [he];exact dvd_mul_left ..))
  have h₇ := term_dvd (dvd_mul_right k p)
  rw [mult_eq k p] at h₇
  have hc : (a k).Coprime (a p) :=
    (show (a (p-1)).Coprime (a p) by rw [h₀];simp).of_dvd_left h₆
  have hb' : a k∣B := hc.dvd_of_dvd_mul_right h₇
  have hm := hb'.trans hb
  have h₈ := term_dvd (dvd_mul_right k (p+1))
  rw [mult_eq k (p+1),hP,show D+1=D-2+3 by omega,h₁] at h₈
  have hu' : a k∣3*U := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hm (U*(D-2+4)))).mp
    convert h₈ using 1
    unfold U;ring
  have hle := Nat.le_of_dvd (by omega : 0<D-2) hb
  have h₉ : B≤U := by
    have hlt := increasing (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self p) hk₀)
    rw [mult_eq k p,mult_eq k (p+1),h₂] at hlt
    change B*a p<U*(a p+D) at hlt
    by_contra! h
    have h₁₀ := Nat.mul_le_mul_right (a p) (show U+1≤B by omega)
    have h₁₁ := Nat.mul_le_mul_right D (show U≤D-2 by omega)
    rw [mul_add] at hlt
    rw [add_mul,one_mul] at h₁₀
    have : (D-2)*D<a p := by rw [h₀,hy];nlinarith
    omega
  refine ⟨hb,hu,hb',hu',h₉,?_⟩
  rcases h₉.eq_or_lt with h|h
  · exact .inl h
  have h₁₀ : a k∣3*(U-B) := by
    rw [Nat.mul_sub];exact Nat.dvd_sub hu' (dvd_mul_of_dvd_right hb' _)
  refine .inr ⟨close_divisors (by omega) hb hu h,h₁₀,?_⟩
  have h₁₁ := Nat.le_of_dvd (Nat.mul_pos (by decide : 0<3) (Nat.sub_pos_of_lt h)) h₁₀
  rw [mult_eq k p,mult_eq k (p+1),h₂]
  rw [Nat.mul_sub] at h₁₁
  change 3*(B*a p)+a p*a k≤3*(U*(a p+D))
  have h₁₄ := Nat.mul_le_mul_left (a p) (show a k+3*B≤3*U by omega)
  nlinarith only [h₁₄,Nat.zero_le (U*D)]

#print axioms outer_divisors
end A211384Jump
