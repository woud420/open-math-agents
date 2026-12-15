import A211384ScaleFlat
import A211384WideLinear
import A211384ABCFresh

/-!
# One weighted hypothesis suffices at every sufficiently large unit square
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

theorem weighted :
    ∀ᶠ p : ℕ in atTop, ∀ q c H R : ℕ,
      p.Prime → a (p^2)=a (p^2-1)+1 →
      a (p^2)=a (p*(p-1))+a p →
      a (p^2-1)=a (p-1)*(a p*H+1) →
      0<R → (2*q*R)^1601≤p → p-1=q*c →
      H*(a (c*(p+1))-a (c*p))≤R*a c^2 →
      ∃ v, q≤v ∧ a c*v∣a (p-1) ∧ (a (c*(p+1))-a (c*p))*v=a (p-1) ∧
        A211384Wide.Linear p q c v ∧ (q∣p+1 → v∣H+1) := by
  filter_upwards [flat 0,eventually_ge_atTop 3] with p h hp q c H R hp' hu hw ha hr hq hc hs
  have h₀ : 0<q*c := by omega
  have h₁ := Nat.pos_of_mul_pos_left h₀
  have h₂ := Nat.pos_of_mul_pos_right h₀
  have h₃ := OMA.A211384.prime_increment _ hp hp'
  have h₄ : 0<H := by
    have h₀' : p<p^2 := by nlinarith
    have h₅ := increasing (show p-1<p^2-1 by omega)
    by_contra! hz
    rw [show H=0 by omega,mul_zero,zero_add,mul_one] at ha
    omega
  have h₅ := Nat.le_mul_of_pos_left c h₂
  have h₆ := Nat.le_mul_of_pos_left p h₁
  have h₇ := increasing.monotone h₆
  have h₈ : (a c).Coprime (a p) := by
    refine Nat.Coprime.of_dvd_left (term_dvd (show c∣p-1 by rw [hc];exact dvd_mul_left ..)) ?_
    rw [h₃];simp
  have hx : a c*a p≤a (c*p) := Nat.le_of_dvd (pos _ (Nat.mul_pos h₁ hp'.pos))
    (h₈.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  have hu' := h q c H R (a c) hr hq hc h₄ ha (pos _ h₁)
    (increasing.monotone (by omega)) hx (by simp only [pow_zero,one_mul];omega) (by omega) hs
  let v := mult q (c*(p+1))
  have hv : A211384Wide.Linear p q c v := by
    intro n hl hh
    have h₉ := hu' n (by rwa [mul_comm c]) (by rwa [mul_add,mul_one,mul_comm c p])
    rw [mult_eq,h₉,mul_comm]
  obtain ⟨hg,hd⟩ := A211384Wide.linear_width hp hc
    (by unfold A211384Wide.window;omega) hu hv
  rw [h₃,Nat.add_sub_cancel] at hg hd
  refine ⟨v,mult_lower (by positivity) _,hd,by rwa [mul_add,mul_one,mul_comm c p],hv,?_⟩
  intro ht
  have h₉ := A211384Wide.linear_top hp hc ht hv
  rw [ha] at h₉
  have h₁₀ := Nat.dvd_of_mul_dvd_mul_left (pos _ (by omega)) h₉
  have h₁₂ : v∣a (p-1) := (dvd_mul_left ..).trans hd
  rw [h₃,add_mul,one_mul,add_assoc] at h₁₀
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h₁₂ H)).mp h₁₀

theorem half_flat :
    ∀ᶠ p : ℕ in atTop, ∀ j R : ℕ, p.Prime → Bad (p^2) →
      a (p^2)=a (p*(p-1))+a p → p-1=2*j →
      0<R → (4*R)^1601≤p →
      ∃ H, 0<H ∧ a (p^2-1)=a (p-1)*(a p*H+1) ∧
        ((∃ v, 2≤v ∧ v∣(mult 2 j).gcd (H+1) ∧ A211384Wide.Linear p 2 j v) ∨
         R*a j^2<H*(a (p*j+j)-a (p*j))) := by
  filter_upwards [weighted,eventually_ge_atTop 3] with p h hp j R hp' hu hw hj hr hR
  obtain ⟨H,hh,_,ha⟩ := split_square hp' hp hu.2.2.2.2
  refine ⟨H,hh,ha,or_iff_not_imp_right.mpr fun hs => ?_⟩
  obtain ⟨v,hv,hd,_,hl,ht⟩ := h 2 j H R hp' hu.2.2.2.2 hw ha hr hR hj
    (by rw [mul_add,mul_one,mul_comm j p];omega)
  rw [hj,mult_eq 2 j,mul_comm (mult 2 j)] at hd
  exact ⟨v,hv,Nat.dvd_gcd (Nat.dvd_of_mul_dvd_mul_left (pos j (by omega)) hd)
    (ht (by omega)),hl⟩

end A211384Scale
#print axioms A211384Scale.weighted
#print axioms A211384Scale.half_flat
