import A211384ABCSequence

/-!
# Splitting the predecessor at a prime square

For q=(p+1)/2, set V=XH+1, U=gcd(V,a(p+1)) and T=V/U.
Both U and T have lower bounds in terms of X and the earlier
modulus at q. The bound for T uses H≥2.
-/

namespace A211384Split
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2400000

variable {K E F G X P M N H U T : ℕ}

theorem either_side (hF : 0<F)
    (hE : E=F+G) (hX : X=K*F+1)
    (hN : 0<N) (h₀ : X≤2*N*M*E) (h₁ : X≤N*(K+M)*K*G) :
    X≤20*N^3*M^2*G := by
  rcases le_or_gt G F with hg|hg
  · have hk : K≤4*(N*M) := by
      apply Nat.le_of_mul_le_mul_right _ hF
      have := Nat.mul_le_mul_left (2*N*M) (show E≤2*F by omega)
      nlinarith only [this,h₀,hX]
    have h₃ : K+M≤5*(N*M) := by have := Nat.le_mul_of_pos_left M hN;omega
    calc
      X ≤ N*(K+M)*K*G := h₁
      _ ≤ N*(5*(N*M))*(4*(N*M))*G := by gcongr
      _ = _ := by ring
  calc
    X ≤ 2*N*M*E := h₀
    _ ≤ 2*N*M*(2*G) := Nat.mul_le_mul_left _ (by omega)
    _ = 4*N*M*G := by ring
    _ ≤ _ := by
      have h₂ : N≤N^3 := Nat.le_self_pow (by decide) _
      have h₃ : M≤M^2 := Nat.le_self_pow (by decide) _
      gcongr; decide

theorem inherited (hK : 2≤K) (hF : 0<F) (hG : 0<G)
    (hE : E=F+G) (hX : X=K*F+1) (hP : X<P) (hd : E∣P)
    (hN : 0<N) (hw : P≤X+M*E) (hp : P∣K*F*N) :
    X≤20*N^3*M^2*G := by
  obtain ⟨s,hs⟩ := hp
  have hs' : s<N := Nat.lt_of_mul_lt_mul_left
    (show P*s<P*N by rw [←hs]; exact Nat.mul_lt_mul_of_pos_right (by omega) hN)
  apply either_side hF hE hX hN
  · have h₁ := Nat.mul_le_mul_left P (show s+1≤N by omega)
    have h₂ := Nat.mul_le_mul_right N hw
    rw [mul_add,mul_one,←hs] at h₁
    rw [hX,add_mul,add_mul,one_mul] at h₂
    have h₃ := Nat.le_mul_of_pos_right N (show 0<M*E by omega)
    nlinarith only [h₁,h₂,h₃,hP]
  have h₁ : E∣K*G*N := by
    apply (Nat.dvd_add_right (show E∣K*F*N from hs ▸ hd.trans (dvd_mul_right ..))).mp
    rw [←add_mul,←mul_add,←hE]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have h₂ := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by omega) hG) hN) h₁
  calc
    X ≤ K*E := by rw [hE,mul_add];have := Nat.le_mul_of_pos_right K hG;omega
    _ ≤ (K+M)*(K*G*N) := Nat.mul_le_mul (by omega) h₂
    _ = _ := by ring

theorem complementary (hK : 2≤K) (hF : 0<F) (hG : 0<G)
    (hE : E=F+G) (hX : X=K*F+1) (hP : X<P) (hd : E∣P)
    (hh : 2≤H) (hw : P≤X+M*E) (hv : X*H+1=T*U) (hu : U∣P) :
    X≤20*T^3*M^2*G := by
  have ht := Nat.pos_of_mul_pos_right (show 0<T*U by omega)
  have hh' : 0<H := by omega
  have hv' : U∣X*H+1 := hv ▸ dvd_mul_left ..
  apply either_side hF hE hX ht
  · have hz : 1<(P-X)*H := hh.trans (Nat.le_mul_of_pos_left _ (by omega))
    have hi : U∣(P-X)*H-1 := by
      apply (Nat.dvd_add_right hv').mp
      have he := Nat.sub_add_cancel (show X≤P by omega)
      have h₁ := congrArg (· * H) he
      rw [add_mul] at h₁
      rw [show X*H+1+((P-X)*H-1)=P*H by omega]
      exact dvd_mul_of_dvd_left hu _
    have h₁ := Nat.le_of_dvd (show 0<(P-X)*H-1 by omega) hi
    apply Nat.le_of_mul_le_mul_right _ hh'
    calc
      X*H ≤ T*U := by omega
      _ ≤ T*((M*E)*H) := Nat.mul_le_mul_left _ (le_trans (by omega : U≤(P-X)*H)
        (Nat.mul_le_mul_right _ (by omega)))
      _ ≤ 2*T*M*E*H := by rw [show 2*T*M*E*H=2*(T*((M*E)*H)) by ring];omega
  have hk : 2≤K*G := hK.trans (Nat.le_mul_of_pos_right _ hG)
  have h₀ : 1<(K*G-1)*H := hh.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hi : U.gcd E ∣ (K*G-1)*H-1 := by
    apply (Nat.dvd_add_right ((Nat.gcd_dvd_left U E).trans hv')).mp
    have h₁ : X+(K*G-1)=K*E := by rw [hE,mul_add];omega
    have h₂ := congrArg (· * H) h₁
    rw [add_mul] at h₂
    rw [show X*H+1+((K*G-1)*H-1)=K*E*H by omega]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _) _
  have h₁ : U.gcd E≤K*G*H :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt h₀) hi).trans ((Nat.sub_le ..).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
  have h₂ : U≤(K+M)*(K*G*H) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<E by omega)
    have h₃ : P≤(K+M)*E := by
      rw [add_mul,show K*E=K*F+K*G by rw [hE,mul_add]];omega
    calc
      U*E = U.lcm E*U.gcd E := (Nat.lcm_mul_gcd ..).symm
      _ ≤ (K+M)*E*(K*G*H) := Nat.mul_le_mul
        ((Nat.le_of_dvd (by omega : 0<P) (Nat.lcm_dvd hu hd)).trans h₃) h₁
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ hh'
  calc
    X*H ≤ T*U := by omega
    _ ≤ T*((K+M)*(K*G*H)) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

#print axioms inherited
#print axioms complementary
end A211384Split
