import A211384Track22FiniteOrbitTrimTwo
import A211384Track22FiniteGreedyOriginWidePack

/-!
# Fitting many earlier terms below the growth interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_trim_run (h : Peak p q z) (hi : 0< i)
    (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (S : Finset Nat) (f : Nat → Nat) (hf : ∀ r∈S,0<f r ∧ ¬2∣f r)
    (h₀ : ∀ r∈S,a (q*(z/r))≤a (f r*(z-1)))
    (he : 3*(∏ r∈S,f r)≤q) :
    a z^i*(∏ r∈S,a (q*(z/r)))≤a (z-1)^(i+(S.card-1))*a (q*z) := by
  have hz := h.base
  have hp' := h.pair.left.large
  have hq' := h.pair.right.large
  let w := z-1
  let F := ∏ r∈S,f r
  have hw' : 1<w := by unfold w;omega
  have hl := Nat.le_mul_of_pos_left i hi
  have hv : F*w<p*q*z := by
    have h₁ : F≤q := by change 3*F≤q at he;omega
    apply lt_of_le_of_lt (Nat.mul_le_mul h₁ (Nat.sub_le z 1))
    rw [Nat.mul_assoc]
    exact lt_index hp' (by positivity)
  have hb : 2*(F*w)≤q*z := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (by change 3*F≤q at he;omega) (Nat.sub_le _ _)
  have hm : a z^i*a (F*w)≤a w^i*a (q*z) := by
    unfold w at hb ⊢
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
    exact h.orbit_mixed_middle hi hp hq hw hb (Nat.mul_le_mul_right _ (by decide : 5≤6))
  have ha := h.before.origin_wide_pack hw' S f (fun r=>a (q*(z/r)))
    (fun r hr=>⟨(hf r hr).1,(hf r hr).2,h₀ r hr⟩) hv
  apply Nat.le_of_mul_le_mul_right _ (positive (show 0<w by omega))
  apply le_trans (le_of_eq (by ac_rfl))
    (le_trans (Nat.mul_le_mul_left (a z^i) ha) ?_)
  have ht := Nat.mul_le_mul_right (a w^S.card) hm
  rw [Nat.mul_assoc (a z^i)] at ht
  apply le_trans ht
  rw [Nat.pow_add]
  have h₁ := Nat.pow_le_pow_right (positive (by omega : 0<w))
    (show S.card≤S.card-1+1 by omega)
  rw [Nat.pow_succ] at h₁
  exact le_trans (Nat.mul_le_mul_left _ h₁) (le_of_eq (by unfold w;ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_trim_run
