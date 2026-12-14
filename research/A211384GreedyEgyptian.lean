import A211384GreedyAbsolute

/-!
# Two positive denominators with reciprocal sum H/(H+1)
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem denominator {D L H : ℕ} (hd : 0<D) (_hl : 0<L) (hh : 0<H)
    (he : D*L*H=(D+L)*(H+1)) : L≤6 := by
  have h₀ : H+1<D*H := by
    by_contra! hn
    nlinarith only [he,Nat.mul_le_mul_left L hn,Nat.mul_pos hd (Nat.succ_pos H)]
  have h₁ : D*(H+1)≤6*(D*H-(H+1)) := by
    by_cases h : H=1
    · subst H;omega
    have h₂ : 2≤D := by by_contra! hn;interval_cases D;omega
    have h₃ : 0≤((D:ℤ)-2)*(H-2) := mul_nonneg (by omega) (by omega)
    zify [h₀.le]
    nlinarith only [h₃,show (2:ℤ)≤D by omega,show (2:ℤ)≤H by omega]
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt h₀)
  zify [h₀.le] at h₁ ⊢
  zify at he
  nlinarith only [h₁,he]

theorem possibilities {D L H G : ℕ}
    (hd : 0<D) (hl : 0<L) (hh : 0<H) (hh' : H≤5)
    (he : D*L*H=(D+L)*(H+1)) (hg : G∣L) (ht : H∣D+L) :
    G∣12 ∧ (H=1 ∧ (D+L=8 ∨ D+L=9) ∨
      H=2 ∧ (D+L=6 ∨ D+L=8) ∨ H=3 ∧ D+L=6 ∨ H=5 ∧ D+L=5) := by
  have hd' := denominator hl hd hh (by rw [mul_comm L,add_comm L];exact he)
  have hl' := denominator hd hl hh he
  have hcheck : ∀ i j k : Fin 7, let x := i.val; let y := j.val; let h := k.val
      0<x → 0<y → 0<h → h≤5 → x*y*h=(x+y)*(h+1) → h∣x+y →
      y∣12 ∧ (h=1 ∧ (x+y=8 ∨ x+y=9) ∨
        h=2 ∧ (x+y=6 ∨ x+y=8) ∨ h=3 ∧ x+y=6 ∨ h=5 ∧ x+y=5) := by decide +kernel
  obtain ⟨h₀,h₁⟩ := hcheck ⟨D,by omega⟩ ⟨L,by omega⟩ ⟨H,by omega⟩ hd hl hh hh' he ht
  exact ⟨hg.trans h₀,h₁⟩

#print axioms possibilities
end A211384Greedy
