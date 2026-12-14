import A211384GreedyChainDescent

/-!
# Descent at composite squares with a small rounding gap
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem squared_bound {d : ℕ} (hd : 26≤d) (hc : ¬d.Prime)
    (hn : Bad (d^2)) (hm : ¬Earlier (d^2)) :
    let X := a d
    let Y := a (d-1)
    let g := X-Y
    ∃ w, 0<w ∧ a (d^2)=X*(Y+w) ∧ Y+1≤g*w ∧ g*w ≡ 1 [MOD Y] := by
  intro X Y g
  have h₀ : d-1∣d^2-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one d (one_dvd 2)
  have h₁ := lifted (by omega : 2≤d) (by omega : 0<d) hn h₀
    (dvd_pow_self d (by decide : 2≠0))
  have h₂ := offset_bound (by omega : 2≤d) (by decide : 0<1) (by decide : 0<2)
    (by rwa [mul_one]) (by rwa [mul_one])
  have h₃ : a d≠a (d-1)+1 := by
    intro h
    exact hm ⟨d,by nlinarith,by omega,hc,by omega,by omega,h⟩
  rw [show a 1=1 by decide,one_mul] at h₂
  have h₄ : offsets d 1 2=g*extra d d := by
    rw [offsets,offsets,offsets,one_mul,pow_one,pow_zero,mul_one,mul_one,first_extra]
  rw [h₄] at h₂
  exact ⟨_,h₁.1,by rw [sq];exact h₁.2,h₂.resolve_left (fun h => h₃ h.2.2)⟩

theorem squared_descent {d : ℕ} (hd : 26≤d) (hc : ¬d.Prime)
    (hn : Bad (d^2)) (hm : (a d-a (d-1))^2≤a (d-1))
    (ha : a (d^2)≤a d^2) :
    Earlier (d^2) := by
  by_contra h
  obtain ⟨w,_,hw,h₀,_⟩ := squared_bound hd hc hn h
  rw [hw,sq (a d)] at ha
  have h₁ := Nat.le_of_mul_le_mul_left ha (pos _ (by omega))
  have h₂ := Nat.mul_le_mul_left (a d-a (d-1)) (show w≤a d-a (d-1) by omega)
  rw [←sq] at h₂
  omega

#print axioms squared_bound
#print axioms squared_descent
end A211384Greedy
