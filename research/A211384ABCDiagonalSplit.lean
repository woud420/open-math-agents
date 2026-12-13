import A211384ABCFineScale
import A211384ABCDifference

/-!
# Reduction on the diagonal of the doubling ratios

When both ratios coincide, E divides G V with V=XH+1 and G=E−F. Away from the
common part with H+1 the radical of E must divide the sixth
root times its small coefficient and the increment.
-/

namespace A211384Bridge.Diagonal
open A211384ABC OAI.NumberTheory.ABC
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 100000000

variable {E F K G H X D Q f g r s j : ℕ}

theorem split (he : E=F+G) (hk : 0<K) (hx : X=K*F+1) (hG : 0<G)
    (hev : E ∣ G*(X*H+1)) (ht : D*(X*H+1)=(H+1)*Q*f^6) :
    ∃ g r s j : ℕ, 0<g ∧ 0<r ∧ 0<s ∧ 0<j ∧ E=g*r ∧ G*(K*G)=g*s ∧
      (H+1)*G=g*j ∧ radical r ∣ G*Q*f := by
  have he₀ : 0<E := by omega
  let g := E.gcd (H+1)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ he₀
  have hge : g ∣ E := Nat.gcd_dvd_left ..
  have hgh : g ∣ H+1 := Nat.gcd_dvd_right ..
  have hgk : g ∣ G*(K*G) := by
    have h₀ : g ∣ G*(K*F) := by
      apply (Nat.dvd_add_right (hge.trans hev)).mp
      rw [←mul_add,show X*H+1+K*F = X*(H+1) by rw [hx];ring]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hgh _) _
    apply (Nat.dvd_add_right h₀).mp
    rw [←mul_add,←mul_add,←he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hge _) _
  let r := E/g
  let s := G*(K*G)/g
  let j := (H+1)/g
  have her : g*r=E := Nat.mul_div_cancel' hge
  have hks : g*s=G*(K*G) := Nat.mul_div_cancel' hgk
  have hhj : g*j=H+1 := Nat.mul_div_cancel' hgh
  have hr : 0<r := Nat.pos_of_mul_pos_left (show 0<g*r by omega)
  have hs : 0<s := Nat.pos_of_mul_pos_left (show 0<g*s by rw [hks];positivity)
  have hj : 0<j := Nat.pos_of_mul_pos_left (show 0<g*j by omega)
  refine ⟨g,r,s,j*G,hg,hr,hs,Nat.mul_pos hj hG,her.symm,hks.symm,
    by rw [←mul_assoc,hhj],?_⟩
  have hc : r.Coprime j := Nat.coprime_div_gcd_div_gcd hg
  have h₀ : r ∣ G*Q*f^6 := by
    apply hc.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [her,←mul_assoc,hhj,show (H+1)*(G*Q*f^6)=G*((H+1)*Q*f^6) by ring,←ht,mul_left_comm]
    exact dvd_mul_of_dvd_right hev _
  have hs₀ : Squarefree (radical r) := by
    change Squarefree (∏ t ∈ r.primeFactors, t)
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
      fun _ hp => (Nat.prime_of_mem_primeFactors hp).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  apply (hs₀.dvd_pow_iff_dvd (by decide : (6:ℕ)≠0)).mp
  rw [mul_pow]
  exact ((rad_dvd r).trans h₀).trans (Nat.mul_dvd_mul (dvd_pow_self (G*Q) (by decide : 6≠0)) dvd_rfl)

theorem small_quotient (hx : X=K*F+1) (he : E=F+G) (hh : 1<H)
    (her : E=g*r) (hks : G*(K*G)=g*s) (hhj : (H+1)*G=g*j) (hg : 0<g) (hj : j≤r)
    (hd : 0<D) (hdiv : H-1 ∣ D*X) (hjp : 0<j) :
    ∃ z : ℕ, 0<z ∧ (H-1)*z+D*(2*j*s)=D*(4*r*s+j^2) ∧
      z*H≤2*D*(4*r*s+j^2) := by
  have h₀ : j^2*X+(H+1)*s*j = (H+1)^2*s*r+j^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg hg)
    rw [hx]
    linear_combination (g*j+(H+1)*G)*K*F*hhj.symm+
      (H+1)*g*s*hhj.symm+(H+1)^2*F*hks+(H+1)^2*g*s*(her-he)
  have h₁ : (H-1)*(H+3)+4=(H+1)^2 := by
    have h : H-1+1=H := by omega
    nlinarith [congrArg (fun t : ℕ => t*H) h]
  have h₂ : D*(2*j*s)+D*j^2*X+(H-1)*(D*s*j) =
      D*(4*r*s+j^2)+(H-1)*(D*(H+3)*s*r) := by
    have h : H-1+1=H := by omega
    linear_combination D*h₀-D*s*r*h₁+D*s*j*h
  have h₃ : 2*j*s<4*r*s+j^2 := by
    have := Nat.mul_le_mul_right s (show 2*j≤4*r by omega)
    have := pow_pos hjp 2
    omega
  have h₄ : H-1 ∣ D*(4*r*s+j^2)-D*(2*j*s) := by
    have hi := dvd_mul_of_dvd_right hdiv (j^2)
    rw [show j^2*(D*X)=D*j^2*X by ring] at hi
    have ht := dvd_add hi (dvd_mul_right (H-1) (D*s*j))
    have h₅ := Nat.mul_le_mul_left D h₃.le
    have hl : D*j^2*X+(H-1)*(D*s*j) =
        D*(4*r*s+j^2)-D*(2*j*s)+(H-1)*(D*(H+3)*s*r) := by omega
    rw [hl] at ht
    exact (Nat.dvd_add_left (dvd_mul_right ..)).mp ht
  obtain ⟨z,hz⟩ := h₄
  have hi := Nat.mul_lt_mul_of_pos_left h₃ hd
  have hz₀ : 0<z := Nat.pos_of_mul_pos_left (show 0<(H-1)*z by omega)
  refine ⟨z,hz₀,by omega,?_⟩
  have h₅ := Nat.mul_le_mul_left z (show H≤2*(H-1) by omega)
  rw [show z*(2*(H-1))=2*((H-1)*z) by ring] at h₅
  rw [mul_assoc 2 D]
  omega

end A211384Bridge.Diagonal
