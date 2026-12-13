import A211384SixthSchmidt
import A211384SixthSplit
import A211384SixthTwist

/-!
# Conditional growth of the exceptional residual product

Assume the eight-dimensional subspace theorem. In the critical window
the product R D in the residual factorization must then tend to infinity.
This conclusion does not require a uniformity assumption on D.
-/

namespace A211384Sixth
open Filter
set_option maxHeartbeats 2200000

private theorem adapt {A B H X Y D c f : ℕ} (hx : X=Y+1)
    (hh : 3456 ≤ H) (hl : X^32 < H^100) (hr : H^100 < X^35)
    (hc : 0<c) (hf : 0<f) (hd : 0<D) (hd' : D^100≤H)
    (hu : D*(Y*H+1)=(H-1)*A*c^6) (hv : D*(X*H+1)=(H+1)*B*f^6) :
    ∃ L, Critical A B H X D L c f := by
  have h₀ := (sizes hh hl hr).1
  have h₁ : 1<H := by omega
  have h₂ : H≤Y+1 := by nlinarith only [h₀,hx,h₁]
  subst X
  rw [mul_assoc (H-1)] at hu
  rw [mul_assoc (H+1)] at hv
  obtain ⟨L,_,_,_,he,hw,_⟩ := square_error h₁ h₂ hd hu hv
  have h₃ : D*(Y+1) ≤ A*c^6 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<H-1 by omega)
    rw [←hu]
    have ht := Nat.mul_le_mul_left D
      (show (H-1)*(Y+1) ≤ Y*H+1 by
        have hs := congrArg (·*(Y+1)) (Nat.sub_add_cancel (show 1 ≤ H by omega))
        nlinarith only [hs,h₂])
    nlinarith only [ht]
  have h₄ : D≤L := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<H^2 by positivity)
    nlinarith only [h₃,hw,Nat.mul_le_mul_left D h₀,
      Nat.zero_le (B*f^6),Nat.zero_le (H*D),Nat.zero_le (H^2*D)]
  have h₅ : B*f^6 ≤ A*c^6 := by
    nlinarith only [he,Nat.mul_le_mul h₁ h₄]
  have h₆ : A*c^6 ≤ 2*D*(Y+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<H-1 by omega)
    rw [←hu]
    have hu₁ := Nat.mul_le_mul_right (D*(Y+1)) (show H ≤ 2*(H-1) by omega)
    have hu₂ := Nat.mul_le_mul_left D (show Y*H+1 ≤ (Y+1)*H by nlinarith only [h₁])
    nlinarith only [hu₁,hu₂]
  exact ⟨L,hc,hf,hd,h₄,he,hw,h₅,hd',hl.le,h₆⟩

private theorem fixed (hS : SubspaceEight) (A B : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ X Y D c f : ℕ,
      X=Y+1 → X^32 < H^100 → H^100 < X^35 →
      0<A → 0<B → 0<c → 0<f → 0<D → D≤A*B →
      D*(Y*H+1)=(H-1)*A*c^6 → D*(X*H+1)=(H+1)*B*f^6 → False := by
  by_cases hs : (0<A ∧ 0<B) ∧ (∀ t : ℕ, A*B≠t^2) ∧ (∀ t : ℕ, A^2*B≠t^3)
  · obtain ⟨K,hK⟩ := bounded_of_subspace hS hs.1.1 hs.1.2 hs.2.1 hs.2.2
    filter_upwards [eventually_ge_atTop 3456,eventually_gt_atTop K,
      eventually_ge_atTop ((A*B)^100)] with H hh hk hs'
    intro X Y D c f hx hl hr _ _ hc hf hd hd₁ hu hv
    obtain ⟨L,hL⟩ := adapt hx hh hl hr hc hf hd ((Nat.pow_le_pow_left hd₁ 100).trans hs') hu hv
    exact hk.not_ge (hK H X D L c f hL)
  filter_upwards [eventually_ge_atTop 3456,eventually_gt_atTop ((A*B)^10)] with H hh hk
  intro X Y D c f hx hl hr ha hb _ _ hd hd₁ hu hv
  exact hs ⟨⟨ha,hb⟩,obstruction hx hh hl hr ha hb hd hd₁ hk hu hv⟩

theorem residual_growth (hS : SubspaceEight) (K : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ X Y G P R D : ℕ,
      X=Y+1 → X^32 < H^100 → H^100 < X^35 → G ∣ X*Y →
      (Y*H+1)*(X*H+1)=G*P^6*R → H^2-1=G*D → K<R*D := by
  have h := (eventually_all_finset (Finset.range (K+1))).mpr (fun A _ =>
    (eventually_all_finset (Finset.range (K+1))).mpr (fun B _ => fixed hS A B))
  filter_upwards [eventually_gt_atTop 1,h] with H hh hx'
  intro X Y G P R D hx hl hr hg h₁ h₂
  obtain ⟨A,B,c,f,ha,hb,hc,hf,hab,_,hu,hv⟩ := split hx hh hg h₁ h₂
  have h₃ : 0<R*D := hab ▸ Nat.mul_pos ha hb
  have hr₀ := Nat.pos_of_mul_pos_right h₃
  have hd₀ := Nat.pos_of_mul_pos_left h₃
  have hd₁ : D≤A*B := hab.symm ▸ Nat.le_mul_of_pos_left D hr₀
  by_contra! hn
  have ha' := (Nat.le_mul_of_pos_right A hb).trans (hab.le.trans hn)
  have hb' := (Nat.le_mul_of_pos_left B ha).trans (hab.le.trans hn)
  exact hx' A (Finset.mem_range.mpr (by omega)) B (Finset.mem_range.mpr (by omega))
    X Y D c f hx hl hr ha hb hc hf hd₀ hd₁ hu hv

end A211384Sixth
