import Mathlib.Tactic

/-!
# A congruence for rational approximations to K/H

Suppose X=KF+1 and E=F+G divides KF(XH+1).
If vK=uH+w, put W=u+w. Then H−1 divides
  2D·[v²(v−W)R + W²(W−2v)] for the normalized K,R.
This also works for non-prime q.
-/

namespace A211384ABC.Slope
set_option maxHeartbeats 2000000

theorem initial {X F E G K H : ℕ}
    (hx : X=K*F+1) (he : E=F+G) (hk : 2≤K) (hg : 0<G) (hh : 1<H)
    (hd : E ∣ K*F*(X*H+1)) :
    ∃ R : ℕ, 0<R ∧ E*R+K*G*(H+1)=H*G^2*K^2 := by
  have h₀ : E ∣ K*G*(X*H+1) := by
    apply (Nat.dvd_add_right hd).mp
    rw [←add_mul,←mul_add,←he]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have h₁ : 2≤K*G := hk.trans (Nat.le_mul_of_pos_right _ hg)
  have h₂ : H+1<H*K*G := by nlinarith [Nat.mul_le_mul_left H h₁]
  have h₃ : E ∣ K*G*(H*K*G-(H+1)) := by
    apply (Nat.dvd_add_right h₀).mp
    rw [← mul_add,show X*H+1+(H*K*G-(H+1))=E*(K*H) by
      have h₄ : X*H+1+H*K*G=E*(K*H)+(H+1) := by rw [he,hx]; ring
      omega]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  obtain ⟨R,hR⟩ := h₃
  have h₄ : 0<K*G*(H*K*G-(H+1)) := Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt h₂)
  rw [hR] at h₄
  refine ⟨R,Nat.pos_of_mul_pos_left h₄,?_⟩
  rw [← hR,←mul_add,Nat.sub_add_cancel h₂.le]
  ring

variable {K G E F X H D R u v w W : ℤ}

theorem equation (hx : X=K*F+1) (he : E=F+G) (hr : E*R+K*G*(H+1)=H*G^2*K^2) :
    X*R=G^2*K^3*H-G*K^2*(H+1)+(1-K*G)*R := by
  linear_combination R*hx-K*R*he+K*hr

theorem normalized (hx : X=K*F+1) (he : E=F+G)
    (hr : E*R+K*G*(H+1)=H*G^2*K^2) :
    X*(G*R)=(G*K)^3*H-(G*K)^2*(H+1)+(1-G*K)*(G*R) := by
  linear_combination G*equation hx he hr

private theorem red {x y : ℤ} (h : H-1 ∣ x-y) :
    H-1 ∣ (x^3*H-v*x^2*(H+1)+v^2*(v-x)*R)-
          (y^3-2*v*y^2+v^2*(v-y)*R) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨x^3-v*x^2+k*((x^2+x*y+y^2)-2*v*(x+y)-v^2*R), ?_⟩
  linear_combination ((x^2+x*y+y^2)-2*v*(x+y)-v^2*R)*hk

def a (D W v : ℤ) := 2*D*v^2*(v-W)
def b (D W v : ℤ) := 2*D*W^2*(W-2*v)

theorem congruence (he : X*R=K^3*H-K^2*(H+1)+(1-K)*R)
    (hd : H-1 ∣ 2*D*X) (hk : v*K=u*H+w) (hw : W=u+w) :
    H-1 ∣ a D W v*R+b D W v := by
  have hm : H-1 ∣ v*K-W := ⟨u,by rw [hk,hw];ring⟩
  have h₁ := red (v:=v) (R:=R) hm
  have h₂ := dvd_mul_of_dvd_right h₁ (2*D)
  have h₃ := dvd_mul_of_dvd_left hd (v^3*R)
  convert dvd_sub h₃ h₂ using 1
  unfold a b
  linear_combination -2*D*v^3*he

theorem both {D W v : ℤ} (hd : 1≤D) (hv : 1≤v)
    (ha : a D W v=0) : b D W v≠0 := by
  unfold a at ha
  have h₀ := (mul_eq_zero.mp ha).resolve_left (by positivity)
  have h₁ : W=v := by omega
  have h₂ : W≠0 := by omega
  unfold b
  rw [h₁]
  exact mul_ne_zero (by positivity) (by omega)

end A211384ABC.Slope

#print axioms A211384ABC.Slope.initial
#print axioms A211384ABC.Slope.congruence
