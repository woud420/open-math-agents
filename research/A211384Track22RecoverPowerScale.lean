import A211384Track22RecoverPowerSpace

/-!
# Using the same close fraction in both orientations of the cluster
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {P : Finset ℕ} {H E Y F G N A B M C : ℕ} {u v : ℕ → ℕ}

theorem power_weaken (hf : F ≤ C) (hx : C*x ≤ C*y+y) : F*x ≤ F*y+y := by
  have hh := Nat.mul_le_mul_right (x-y) hf
  rw [Nat.mul_sub,Nat.mul_sub] at hh
  omega

theorem Anchor.two_sided (h : Anchor A B F G Y M) (hf : 2 ≤ F)
    (hl : (2*G+1)*y ≤ (2*G+1)*x+x) (hv : F*x ≤ F*y+y) :
    24*G*(B*y)+12*(B*y) ≤ 24*G*(A*x) ∧ F*(A*x) ≤ F*(B*y)+4*(B*y) := by
  have ha := Nat.mul_le_mul_right x h.lower
  have hi := Nat.mul_le_mul_left B hl
  have hb : 2*x ≤ 3*y := by
    have := Nat.mul_le_mul_right (x-y) hf
    rw [Nat.mul_sub,Nat.mul_sub] at this
    omega
  have hc := Nat.mul_le_mul_left B hv
  have ht := Nat.mul_le_mul_left B hb
  have hd := Nat.mul_le_mul_right x h.upper
  constructor <;> linarith

theorem PowerMatch.scale (h : PowerMatch P H E C v u)
    (hp : StepPool P Y b) (ha : Anchor A B F G Y M) (hb : Y ≤ b)
    (hc : 2*G+1 ≤ C) (hc' : F ≤ C) (hf : 2 ≤ F) (hd : 4*N ≤ F*d)
    (hw : M*b^(H*E*#P)*N ≤ w) :
    StepScale (A*powerProd P H u) (B*powerProd P H v) (24*G) d b w N ∧
      A*powerProd P H u+B*powerProd P H v ≤ 2*(M*b^(H*E*#P)) := by
  obtain ⟨hu,hv⟩ := ha.two_sided hf (power_weaken hc h.down) (power_weaken hc' h.up)
  obtain ⟨hy,_,hl,hs⟩ := hp.powerBound h.bot H
  obtain ⟨_,_,hx,ht⟩ := hp.powerBound h.top H
  have hm := Nat.mul_le_mul ha.bound.1 hx
  have he := Nat.mul_le_mul ha.bound.2 hl
  have hh : stepSmooth b A := fun p hp' h' => (ha.smooth.1 p hp' h').trans hb
  have hh' : stepSmooth b B := fun p hp' h' => (ha.smooth.2 p hp' h').trans hb
  exact ⟨⟨Nat.mul_pos ha.den hy,hu,step_outer (by omega) hd hv,
    (Nat.mul_le_mul_right _ hm).trans hw,hh.mul ht,hh'.mul hs⟩,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.power_weaken
#print axioms A211384Rounding.LastFall.Anchor.two_sided
#print axioms A211384Rounding.LastFall.PowerMatch.scale
