import A211384GreedyEgyptian

/-!
# The upper denominator is a multiple of the actual gap
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem denominators {E F G c r d f t H Y P : ℕ}
    (hr : 0<r) (hc : 0<c) (hd : 0<d) (ht : 0<t)
    (hg : 0<G) (hrc : r∣c) (hcg : c∣G) (hht : H∣t)
    (hm : r=missing E Y) (hcY : c∣Y) (hF : F=c*f) (hE : E=F+G)
    (hy : r*Y=E*(f*t)) (hp : r*P=r*Y+E*d) (hP : E∣P)
    (he : d*(t*(G*H))=t*(r*(H+1))+c*d^2*H) :
    ∃ D L : ℕ, 0<D ∧ 0<L ∧ D*L*H=(D+L)*(H+1) ∧ G∣L ∧ H∣D+L ∧
      G^2*Y=(D+L)*E*F ∧ G*P=G*Y+D*E := by
  obtain ⟨w,hw⟩ := hcg
  have h₀ : d<t*w := by
    by_contra! hn
    have h₁ := Nat.mul_le_mul_left (c*d*H) hn
    rw [hw] at he
    nlinarith only [h₁,he,Nat.mul_pos ht (Nat.mul_pos hr (Nat.succ_pos H))]
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h₀.le
  have h₁ : 0<b := by omega
  have h₂ : c*d*b*H=t*(r*(H+1)) := by
    rw [hw] at he
    nlinarith only [he,congrArg (fun x => c*d*H*x) hb]
  have h₃ : r∣b := by
    have h₄ : r∣f+w := by
      have h₅ : c∣E.gcd Y := Nat.dvd_gcd (by rw [hE,hF,hw];exact dvd_add (dvd_mul_right ..) (dvd_mul_right ..)) hcY
      have h₆ : E.gcd Y*r=E := by rw [hm];exact Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
      apply Nat.dvd_of_mul_dvd_mul_left hc
      rw [mul_add,←hF,←hw,←hE,←h₆]
      exact Nat.mul_dvd_mul h₅ dvd_rfl
    obtain ⟨Z,hZ⟩ := hP
    have h₆ : r*Z=f*t+d := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<E by omega)
      rw [mul_left_comm,←hZ,hp,hy,mul_add]
    have h₇ := dvd_mul_of_dvd_left h₄ t
    rw [add_mul,mul_comm w t,hb,←add_assoc,←h₆,Nat.dvd_add_right (dvd_mul_right ..)] at h₇
    exact h₇
  obtain ⟨g,hg'⟩ := hrc.trans (show c∣G from ⟨w,hw⟩)
  have hg₀ := Nat.pos_of_mul_pos_left (show 0<r*g by omega)
  refine ⟨g*d,g*b,Nat.mul_pos hg₀ hd,Nat.mul_pos hg₀ h₁,?_,?_,?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left hc
    have hs : c*(d+b)=t*(r*g) := by rw [←hb,←hg',hw];ring
    linear_combination g^2*h₂ - g*(H+1)*hs
  · rw [hg',mul_comm r]
    exact Nat.mul_dvd_mul dvd_rfl h₃
  · rw [←mul_add,←hb]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hht _) _
  · rw [←mul_add,←hb,hF]
    have h₄ : g*r=c*w := by rw [mul_comm,←hg',hw]
    rw [pow_two, hg']
    linear_combination r*g^2*hy + g*E*f*t*h₄
  rw [hg']
  linear_combination g*hp

#print axioms denominators
end A211384Greedy
