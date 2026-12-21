import A211384Track22FiniteOrbitShareCost
import A211384Track22OrbitStep

/-!
# Covering the two side indices by multiples of a common earlier term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_round_fit (hc : 0<c) (hp : 8*((c+1)*(c+1))≤p)
    (hq : 8*((c+1)*(c+1))≤q) (hw : 4*(c+1)≤w) :
    ∃ u v, 0<u ∧ 0<v ∧ ¬2∣u ∧ p*(w+1)≤u*((c+1)*w) ∧
      q*(w+1)≤v*((c+1)*w) ∧ c*(u*(v*((c+1)*w))+2*w)≤p*q*(w+1) := by
  let j := c+1
  have hj : 1<j := by unfold j;omega
  change 8*(j*j)≤p at hp
  change 8*(j*j)≤q at hq
  change 4*j≤w at hw
  have hjj := Nat.le_mul_of_pos_left j (by omega : 0<j)
  obtain ⟨u,hu,ho,ha,ha'⟩ := odd_above (Nat.mul_pos (by omega : 0<j) (by omega : 0<w))
    (by have := Nat.le_mul_of_pos_right p (by omega : 0<w+1);omega : 0<p*(w+1))
  obtain ⟨v,hv,hb,hb'⟩ := ceil_mul (Nat.mul_pos (by omega : 0<j) (by omega : 0<w))
    (by have := Nat.le_mul_of_pos_right q (by omega : 0<w+1);omega : 0<q*(w+1))
  refine ⟨u,v,hu,hv,ho,ha,hb,?_⟩
  have h₁ : 2*j*(u*j)≤(2*j+1)*p := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<w)
    rw [Nat.mul_assoc (2*j) (u*j), Nat.mul_assoc u]
    have h₂ := Nat.mul_le_mul_left (2*j) ha'.le
    have h₃ := Nat.mul_le_mul_left p hw
    have h₄ := Nat.mul_le_mul_right w hp
    nlinarith only [h₂,h₃,h₄]
  have h₂ : 2*j*(v*(j*w)+2*w)≤(2*j+1)*(q*(w+1)) := by
    have h₃ := Nat.mul_le_mul_right w hq
    have h₄ := Nat.mul_le_mul_right w hjj
    nlinarith only [h₃,h₄,Nat.mul_le_mul_left (2*j) hb'.le,Nat.zero_le q]
  have h₃ := Nat.mul_le_mul h₁ h₂
  have h₄ : c*((2*j+1)*(2*j+1))≤2*j*(2*j)*j := by
    unfold j
    nlinarith
  have h₅ := Nat.mul_le_mul_left c h₃
  have h₆ := Nat.mul_le_mul_right (p*q*(w+1)) h₄
  have hl : c*(u*(v*(j*w)+2*w))≤p*q*(w+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*j*(2*j)*j by positivity)
    nlinarith only [h₅,h₆]
  change c*(u*(v*(j*w))+2*w)≤_
  rw [Nat.mul_add u] at hl
  exact le_trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hu) _)) hl

end A211384Rounding
#print axioms A211384Rounding.orbit_round_fit
