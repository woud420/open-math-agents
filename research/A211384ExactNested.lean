import A211384ExactOrbit
import A211384ExactScale

/-!
# The lower square contributes a multiplier to the upper square

For p=2q−1 a prime pair, let F=a(q−1), E=F+1, X=a(p), X−1=KF.
At a unit step at p² we have a(p²−1)=(X−1)(XH+1), so

  H K² = R + C U V,

where C=a(q(q−1))/(FE), U and V are the next two doubling multipliers,
and R E = K (H (K−1)−1). Thus C is constrained by the earlier terms at p.
-/

namespace A211384ExactNested
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 2100000

private theorem identity {E F X Y K H A C U V R : ℕ}
    (he : E = F+1) (hx : X = Y+1) (hy : Y = K*F)
    (h₀ : 0 < F) (h₁ : A = Y*(X*H+1)) (h₂ : A = F*E*C*U*V)
    (h₃ : R*E + K*(H+1) = H*K^2) :
    C*U*V + R = H*K^2 := by
  have hm : E*(C*U*V)=K*(X*H+1) := by
    apply Nat.eq_of_mul_eq_mul_left h₀
    rw [h₁,hy] at h₂
    linear_combination -h₂
  apply Nat.eq_of_mul_eq_mul_left (show 0 < E by omega)
  rw [mul_add,hm,hx,hy]
  rw [he] at *
  linear_combination h₃

private theorem double {m : ℕ} (hm : 0 < m) :
    ∃ u, 2 ≤ u ∧ a (2*m) = a m*u := by
  obtain ⟨u,hu⟩ := term_dvd (dvd_mul_left m 2)
  have h₀ := increasing (show m < 2*m by omega)
  exact ⟨u,Nat.lt_of_mul_lt_mul_left (show a m*1 < a m*u by omega),hu⟩

theorem nested {p q K H : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 3 ≤ q)
    (h : p+1=2*q) (hK : a (p-1)=K*a (q-1)) (hH : 0 < H)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) :
    ∃ C U V R, 0 < C ∧ 2 ≤ U ∧ 2 ≤ V ∧
      a (q*(q-1)) = a (q-1)*a q*C ∧
      a (q*(p-1)) = a (q*(q-1))*U ∧
      a (p^2-1) = a (q*(p-1))*V ∧
      R*a q + K*(H+1) = H*K^2 ∧
      C*U*V + R = H*K^2 := by
  have hp₀ : 3 ≤ p := by omega
  have hq' := OMA.A211384.prime_increment q hq₀ hq
  have hp' := OMA.A211384.prime_increment p hp₀ hp
  have h₀ : 0 < q*(q-1) := Nat.mul_pos hq.pos (by omega)
  have h₁ : 2*(q*(q-1)) = q*(p-1) := by rw [mul_left_comm,show 2*(q-1)=p-1 by omega]
  have h₂ : 2*(q*(p-1)) = p^2-1 := by
    rw [← mul_assoc,← h]
    simpa using (Nat.pow_two_sub_pow_two p 1).symm
  obtain ⟨U,hU,h₃⟩ := double h₀
  rw [h₁] at h₃
  obtain ⟨V,hV,h₄⟩ := double (Nat.mul_pos hq.pos (show 0 < p-1 by omega))
  rw [h₂] at h₄
  have hc : (a (q-1)).Coprime (a q) := by
    rw [hq',Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  obtain ⟨C,hC⟩ := hc.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_left (q-1) q))
    (term_dvd (dvd_mul_right ..))
  have hc₀ := positive _ h₀
  rw [hC] at hc₀
  obtain ⟨hk,hd,_⟩ := A211384HalfMultiplier.residue hp hq.two_le h hH hK hb
  rw [show a q-a (q-1)=1 by omega,mul_one] at hd
  obtain ⟨R,hR⟩ := hd
  have hr : R*a q + K*(H+1) = H*K^2 := by
    have h₅ := Nat.mul_le_mul_left H (show 2 ≤ K by omega)
    have h₆ : 1 ≤ H*(K-1) := Nat.mul_pos hH (by omega)
    have h₇ : H*(K-1)-1 + (H+1) = H*K := by
      rw [Nat.mul_sub,mul_one] at h₆ ⊢
      omega
    rw [mul_comm R,← hR,← mul_add,h₇]
    ring
  refine ⟨C,U,V,R,Nat.pos_of_mul_pos_left hc₀,hU,hV,hC,h₃,h₄,hr,?_⟩
  exact identity hq' hp' hK (positive _ (by omega)) hb (by rw [h₄,h₃,hC]) hr

end A211384ExactNested
