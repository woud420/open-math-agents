import A211384ABCPellGapSmall
import A211384ABCPellGapExtra

/-!
# One coefficient test for every short orbit

The discriminant estimates cover all positive j=Gd, including
the two exceptional Bézout identities at (H,j)=(2,1) and (2,3).
-/

namespace A211384ABC
set_option maxHeartbeats 1800000

theorem gap_short_certificate {m A B α H j : ℕ}
    (hh : 2≤H) (hj : 0<j) (ha : A=H*j^2) (hb : B=A+j*(H+1))
    (hm : 3 ≤ m) (hα : (α=A ∧ m≤6) ∨ (α=B ∧ m≤7)) :
    OrbitCertificate m A B α := by
  have hh' : (2:ℤ)≤H := by exact_mod_cast hh
  by_cases ht : m=3
  · subst m
    rcases hα with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rw [hb,ha] <;> push_cast
    · exact gap_certificate3A hh' (by omega)
    exact gap_certificate3B hh' (by omega)
  by_cases h : j≤2
  · exact short_certificate hh hj h ha hb (by omega) hα
  have hj' : (3:ℤ)≤j := by omega
  have hm' : 4 ≤ m := by omega
  rcases hα with ⟨rfl,h'⟩|⟨rfl,h'⟩ <;> rw [hb,ha] <;> push_cast
  · interval_cases m
    · by_cases he : (H:ℤ)≠2 ∨ (j:ℤ)≠3
      · exact gap_certificate4A hh' hj' he
      rw [show H=2 by omega,show j=3 by omega]
      norm_num
      exact gap_certificate4Special
    · exact gap_certificate5A hh' hj'
    exact gap_certificate6A hh' hj'
  interval_cases m
  · exact gap_certificate4B hh' hj'
  · exact gap_certificate5B hh' hj'
  · exact gap_certificate6B hh' hj'
  exact gap_certificate7B hh' hj'

theorem orbit_value_scaled {m : ℕ} {P c A B α L J d V : ℤ} {z : ℕ → ℤ}
    (hm : 1 ≤ m) (h₀ : z 0=0) (h₁ : z 1=c*α)
    (hz : ∀ j : ℕ, z (j+2)=P*z (j+1)-c^2*z j+(A+B)*c^(j+2))
    (he : z m=J*c^m) (hl : z (m-1)=L*c^m)
    (hv : A*(d*V+c*L+J)=c*L*J+A*B) :
    orbitValue m P c A B α = A*d*c^(2*m-1)*V := by
  have h : ∀ j, orbitZ P c A B α j=z j := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => exact h₀.symm
    | one => exact h₁.symm
    | more j ih ih' => rw [orbitZ,ih,ih',hz]
  obtain ⟨i,rfl⟩ : ∃ i, m=i+1 := ⟨m-1,by omega⟩
  unfold orbitValue
  dsimp
  rw [Nat.add_sub_cancel] at hl
  rw [h,h,he,hl,show 2*(i+1)-1=i+(i+1) by omega,pow_add,pow_succ]
  linear_combination -c*(c^i)^2*hv

end A211384ABC

#print axioms A211384ABC.gap_short_certificate
#print axioms A211384ABC.orbit_value_scaled
