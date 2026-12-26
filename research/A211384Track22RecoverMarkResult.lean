import A211384Track22RecoverMarkFew

/-!
# A positive proportion of each eligible progression forces paired recoveries
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

theorem mark_positive {m C : ℕ} (hm : 0 < m) (hr : 9 ∣ m)
    (hc : c%9=7) (hg : c.Coprime m) (hC : 0 < C) :
    ∀ᶠ z : ℕ in atTop, ∀ n q, SlowLoss n z q → Q 2 z ≤ C*z →
      ∃ T ⊆ apBand m c z, z < 120*m.totient*#T*(Nat.log 2 z+1) ∧
        ∀ p ∈ T, MarkPair n z (markS p) (markT p) := by
  let k := 120*m.totient
  have hk : 0 < k := Nat.mul_pos (by decide) (Nat.totient_pos.mpr hm)
  filter_upwards [mark_poly_cost (120*k*C) 3,ap_count hm hg,eventually_ge_atTop C]
    with z hz hu hz'
  intro n q h hl
  have h₁ := h.high
  have ht : Q 2 z ≤ z^2 := hl.trans (by rw [sq];exact Nat.mul_le_mul_right _ hz')
  let d := 120*k*C*(Nat.log 2 z+1)^3
  have hd : 0 < d := by unfold d;positivity
  obtain ⟨T,hh,he,hv⟩ := h.mark_exception (hz n _ _ h.first) hd
    (fun _ hp => ap_hit (by omega) hr hc hp)
  have h₂ := mark_exp_price h ht hd hl (le_refl (120*k*C*(Nat.log 2 z+1)^3))
  have h₃ := Nat.mul_le_mul_right (Nat.log 2 z+1) (Nat.mul_le_mul_left k he)
  rw [Nat.mul_add k #T,Nat.add_mul] at h₃
  have h₄ : k=2*(60*m.totient) := by unfold k;ring
  have h₅ : 2*z < k*#(apBand m c z)*(Nat.log 2 z+1) := by
    rw [h₄,Nat.mul_assoc 2,Nat.mul_assoc 2]
    exact Nat.mul_lt_mul_of_pos_left hu (by decide)
  refine ⟨T,hh,?_,hv⟩
  change z < k*#T*(Nat.log 2 z+1)
  unfold d at h₂
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.mark_positive
