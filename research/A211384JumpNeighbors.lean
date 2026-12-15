import A211384JumpSource

/-!
# Three successive doubling quotients at an exact prime square
-/
namespace A211384Jump
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem close_divisors {B U C : ℕ} (hc : 0<C) (hb : B∣C) (hu : U∣C) (h : B<U) :
    B*U ≤ (U-B)*C := by
  have hg := Nat.le_of_dvd (Nat.sub_pos_of_lt h)
    (Nat.dvd_sub (Nat.gcd_dvd_right B U) (Nat.gcd_dvd_left B U))
  rw [←Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul hg (Nat.le_of_dvd hc (Nat.lcm_dvd hb hu))

theorem left_divisor {B Z t D : ℕ} (_hz : 0<Z) (h : Z<B)
    (hD : D=B*t+2) (ha : Z∣D*(D-1)) :
    Z∣((B-Z)*t+2)*((B-Z)*t+1) ∧ Z≤((B-Z)*t+2)*((B-Z)*t+1) := by
  let v := (B-Z)*t
  have hv : D=v+2+Z*t := by
    have := Nat.mul_le_mul_right t h.le
    unfold v
    rw [Nat.sub_mul];omega
  have hm : D ≡ v+2 [MOD Z] := by
    symm
    apply (Nat.modEq_iff_dvd' (show v+2≤D by omega)).mpr
    rw [show D-(v+2)=Z*t by omega]
    exact dvd_mul_right ..
  have hn : D-1 ≡ v+1 [MOD Z] := by
    symm
    apply (Nat.modEq_iff_dvd' (show v+1≤D-1 by omega)).mpr
    rw [show D-1-(v+1)=Z*t by omega]
    exact dvd_mul_right ..
  have hd := Nat.modEq_zero_iff_dvd.mp ((hm.mul hn).symm.trans ha.modEq_zero_nat)
  exact ⟨hd,Nat.le_of_dvd (by positivity) hd⟩

theorem neighbors {p j D : ℕ} (hp : p.Prime) (hp₀ : 5≤p) (he : p-1=2*j)
    (hj : 2∣j) (hu : Bad (p^2)) (ha : a (p^2)=a p^2) (hd : 5≤D) (heven : 2∣D)
    (hy : a (p-1)=(D+1)*(D-2)) (hP : a (p+1)=(D+1)*(D-1))
    (hx : a (p*j)=(D-2)*a p) (hz : a (p*j+j)=(D-1)*a (p-1)) :
    let B := mult 2 p
    let Z := mult 2 (p-1)
    let U := mult 2 (p+1)
    3∣B ∧ 2∣U ∧ B∣D-2 ∧ U∣D-2 ∧ Z<B ∧ B≤U ∧
    (U=B ∨ B*U≤(U-B)*(D-2)) ∧
    ∃ t, 0<t ∧ D=B*t+2 ∧ Z∣((B-Z)*t+2)*((B-Z)*t+1) ∧
      Z≤((B-Z)*t+2)*((B-Z)*t+1) := by
  intro B Z U
  obtain ⟨hb,hZ,_,h₁,h₂,_⟩ := two_factors hp hp₀ hu ha
  have h₃ := OMA.A211384.prime_increment p (by omega) hp
  have h₄ : D-1=D-2+1 := by omega
  have h₅ : a (p+1)=a p+D := by rw [hP,h₃,hy,h₄];ring
  have h₆ := term_dvd (show 2*p∣p*j by rw [mul_comm p];exact Nat.mul_dvd_mul hj (dvd_refl _))
  rw [hx,mult_eq 2 p] at h₆
  have hB : B∣D-2 := Nat.dvd_of_mul_dvd_mul_right (pos p hp.pos) h₆
  have h₇ := term_dvd (show 2*(p+1)∣p*j+j by
    rw [←show j*(p+1)=p*j+j by ring];exact Nat.mul_dvd_mul hj (dvd_refl _))
  have h₈ : a (p*j+j)=(D-2)*a (p+1) := by rw [hz,hy,hP];ring
  rw [h₈,mult_eq 2 (p+1)] at h₇
  have hU : U∣D-2 := Nat.dvd_of_mul_dvd_mul_right (pos _ (by omega)) h₇
  have h₉ : 2∣a (2*(p+1)) :=
    (show 2∣a 4 by decide).trans (term_dvd (show 4∣2*(p+1) by omega))
  rw [mult_eq] at h₉
  have h₁₀ : ¬2∣a (p+1) := by
    rw [hP];intro h
    rcases Nat.prime_two.dvd_mul.mp h with h|h
    · omega
    · omega
  have h₁₁ : B≤U := by
    have hlt := increasing (show 2*p<2*(p+1) by omega)
    rw [mult_eq 2 p,mult_eq 2 (p+1),h₅] at hlt
    change B*a p<U*(a p+D) at hlt
    have hle := Nat.le_of_dvd (by omega : 0<D-2) hB
    by_contra! h
    have h₁₂ := Nat.mul_le_mul_right (a p) (show U+1≤B by omega)
    have h₁₃ := Nat.mul_le_mul_right D (show U≤D-2 by omega)
    rw [mul_add] at hlt
    rw [add_mul,one_mul] at h₁₂
    have : (D-2)*D<a p := by rw [h₃,hy];nlinarith
    omega
  refine ⟨hb,(Nat.prime_two.dvd_mul.mp h₉).resolve_right h₁₀,hB,hU,h₂,h₁₁,
    h₁₁.eq_or_lt.imp Eq.symm (close_divisors (by omega) hB hU),?_⟩
  obtain ⟨t,ht⟩ := hB
  have ht₀ := Nat.pos_of_mul_pos_left (show 0<B*t by omega)
  have h₁₄ : a (p-1)+2=D*(D-1) := by
    rw [hy,h₄];nlinarith only [show D-2+2=D by omega]
  rw [h₁₄] at h₁
  exact ⟨t,ht₀,by omega,left_divisor (by omega) h₂ (by omega : D=B*t+2) h₁⟩

#print axioms neighbors
end A211384Jump
