import A211384ScaleSpike

/-!
# The alternatives for arbitrary indices, with no quotient restriction
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

def BigDrop (q b e Z : ℕ) : Prop :=
  ∃ i, b < i ∧ i≤e ∧ mult q i < mult q (i-1) ∧
    Z^2 < a (q*e)*(a i-a (i-1)) ∧ Z^2 < a (q*e)*M i

theorem windows (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ Q q b e W : ℕ, 0<Q → Q^1601≤p → 0<q →
      2≤b → b≤e → e<p^2 → p^2≤Q*(b+1) → p≤2*Q*W →
      a (q*e)≤a (q*b)+p^D*a p → a (q*e)≤a (q*b)+a b →
      (∀ t, b≤t → t≤e → mult q t=mult q e) ∨
      BigDrop q b e ((p^D*a p)^2) ∨
      (∀ j, b+W≤j → j≤e → ∃ i, j-W < i ∧ i≤j ∧ Charged q i (a (q*e)) (a b)) := by
  filter_upwards [window_decline (D+1),eventually_ge_atTop 3]
    with p h hp Q q b e W hQ hq hk hb hbe he hl hw hs ht
  by_cases hd : mult q b=mult q e
  · exact .inl (steady hk (by omega) hbe ht hd rfl)
  right
  have h₀ := (decline (by omega) hbe hk ht _ _ le_rfl hbe le_rfl).lt_of_ne (Ne.symm hd)
  by_cases hy : a e≤(p^(D+1)*a p)^2
  · have h₁ := h Q q b e W hQ hq hk hb he hl hw
      (hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega : 0<p) (Nat.le_succ D))) _)) hy
    right
    intro j hj hj'
    obtain ⟨i,hi,hi',hd'⟩ := dropping_step (h₁ _ hj hj') (Nat.sub_le ..)
    exact ⟨i,hi,hi',hd',step_cost hk hb (by omega) (by omega) le_rfl le_rfl hd'⟩
  left
  apply single_large hb hbe hk hs (Nat.le_self_pow (by decide : 2≠0) _) _ h₀
  rw [pow_succ' p D,mul_assoc,mul_pow p (p^D*a p)] at hy
  exact (Nat.mul_le_mul_right _ he).trans_lt (lt_of_not_ge hy)

theorem steady_test (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ Q q b e W : ℕ, 0<Q → Q^1601≤p → 0<q →
      2≤b → b≤e → e<p^2 → p^2≤Q*(b+1) → p≤2*Q*W →
      a (q*e)≤a (q*b)+p^D*a p → a (q*e)≤a (q*b)+a b →
      (∀ i, b < i → i≤e → a (q*e)*M i≤((p^D*a p)^2)^2) →
      (∃ j, b+W≤j ∧ j≤e ∧ ∀ i, j-W < i → i≤j → a (q*e)*M i≤a b^2) →
      ∀ t, b≤t → t≤e → mult q t=mult q e := by
  filter_upwards [windows D] with p h Q q b e W hQ hq hk hb hbe he hl hw hs ht hc hI
  rcases h Q q b e W hQ hq hk hb hbe he hl hw hs ht with h₀|⟨i,hi,hi',_,_,hh⟩|h₀
  · exact h₀
  · exact ((hc i hi hi').not_gt hh).elim
  obtain ⟨j,hj,hj',hj''⟩ := hI
  obtain ⟨i,hi,hi',hd,_,hh⟩ := h₀ j hj hj'
  exact ((hj'' i hi hi').not_gt ((Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hd)).trans_lt hh)).elim

end A211384Scale
#print axioms A211384Scale.windows
#print axioms A211384Scale.steady_test
