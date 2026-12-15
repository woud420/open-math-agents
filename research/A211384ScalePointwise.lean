import A211384ScaleBlocks

/-!
# A dichotomy for every individual drop in an arbitrary interval
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

def Charged (q i A Z : ℕ) : Prop :=
  mult q i < mult q (i-1) ∧
  (mult q (i-1)-mult q i)*Z^2 < A*(a i-a (i-1)) ∧
  (mult q (i-1)-mult q i)*Z^2 < A*M i

theorem pointwise (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ Q q b e W : ℕ, 0<Q → Q^1601≤p → 0<q →
      2≤b → b≤e → e<p^2 → p^2≤Q*(b+1) → p≤2*Q*W →
      a (q*e)≤a (q*b)+p^D*a p → a (q*e)≤a (q*b)+a b →
      (∀ j, b+W≤j → j≤e → ∃ i, j-W < i ∧ i≤j ∧ Charged q i (a (q*e)) (a b)) ∨
      (p*mult q e ≤ mult q b ∨
       (p^D*a p)^2<a b ∧
       ∀ i, b < i → i≤e → mult q i < mult q (i-1) →
         Charged q i (a (q*e)) ((p^D*a p)^2)) := by
  filter_upwards [window_decline (D+1),eventually_ge_atTop 3]
    with p h hp Q q b e W hQ hq hk hb hbe he hl hw hs ht
  by_cases hy : a e≤(p^(D+1)*a p)^2
  · have h₀ := h Q q b e W hQ hq hk hb he hl hw
      (hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega : 0<p) (Nat.le_succ D))) _)) hy
    left
    intro j hj hj'
    obtain ⟨i,hi,hi',hd⟩ := dropping_step (h₀ _ hj hj') (Nat.sub_le ..)
    exact ⟨i,hi,hi',hd,step_cost hk hb (by omega) (by omega) le_rfl le_rfl hd⟩
  right
  by_cases hd : p*mult q e ≤ mult q b
  · exact .inl hd
  right
  have hv := hk.trans_le (mult_lower (by omega : 0<e) q)
  have hz : (p^D*a p)^2<a b := by
    by_contra! hh
    apply hy
    rw [pow_succ' p D,mul_assoc,mul_pow p (p^D*a p)]
    apply Nat.le_of_mul_le_mul_left _ hv
    rw [←mult_eq q e]
    apply ht.trans
    rw [mult_eq q b,←Nat.succ_mul,←mul_assoc _ (p^2)]
    apply Nat.mul_le_mul _ hh
    rw [mul_comm (mult q e)]
    exact (show mult q b+1≤p*mult q e by omega).trans
      (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))
  exact ⟨hz,fun i hi hi' hd' => ⟨hd',step_cost hk hb hi hi' hz.le le_rfl hd'⟩⟩

end A211384Scale
#print axioms A211384Scale.pointwise
