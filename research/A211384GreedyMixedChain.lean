import A211384GreedyMixedStep

/-!
# A product of positive offsets for an arbitrary ordered factorization
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


def surplus : Links → ℕ
  | [] => 1
  | w::l => (mult w.1 (index l)-a w.2)*surplus l

def Common (b : ℕ) (l : Links) := ∀ w∈l, b∣a w.2

theorem mixed_residue {n b : ℕ} (hu : Bad n) {l : Links} (hs : Linked n l)
    (hd : index l∣n) (hb : Common b l) :
    0<surplus l ∧ a (index l) ≡ surplus l [MOD b] := by
  induction l with
  | nil =>
    have h₀ : index []=1 := rfl
    rw [h₀,surplus,show a 1=1 by decide]
    exact ⟨by decide,Nat.ModEq.refl _⟩
  | cons w l ih =>
    rw [index_tail] at hd ⊢
    have ht := (dvd_mul_left (index l) w.1).trans hd
    obtain ⟨he,hl,hd'⟩ := hs w (by simp)
    obtain ⟨h₀,h₁⟩ := ih (fun v hv => hs v (by simp [hv])) ht (fun v hv => hb v (by simp [hv]))
    have h₂ := quotient_floor hu (Nat.pos_of_dvd_of_pos ht (by have := hu.1;omega)) he ht hd' hl
    have h₃ : a w.2<mult w.1 (index l) := by omega
    have h₄ : mult w.1 (index l) ≡ mult w.1 (index l)-a w.2 [MOD b] := by
      symm
      apply (Nat.modEq_iff_dvd' (Nat.sub_le ..)).mpr
      rw [Nat.sub_sub_self h₃.le]
      exact hb w (by simp)
    rw [surplus,mult_eq]
    exact ⟨Nat.mul_pos (Nat.sub_pos_of_lt h₃) h₀,h₄.mul h₁⟩

theorem excess {n b : ℕ} (hu : Bad n) (hb : b∣a (n-1)) {l : Links}
    (hs : Linked n l) (he : index l=n) (hc : Common b l) :
    surplus l ≡ 1 [MOD b] ∧ (surplus l=1 ∨ b+1≤surplus l) := by
  obtain ⟨h₀,h₁⟩ := mixed_residue hu hs (dvd_of_eq he) hc
  rw [he,hu.2.2.2.2] at h₁
  have h₂ : surplus l ≡ 1 [MOD b] := h₁.symm.trans (hb.modEq_zero_nat.add_right 1)
  refine ⟨h₂,?_⟩
  by_cases h : surplus l=1
  · exact .inl h
  have := Nat.le_of_dvd (show 0<surplus l-1 by omega) ((Nat.modEq_iff_dvd' h₀).mp h₂.symm)
  right;omega

theorem every_offset_one {n : ℕ} (hu : Bad n) {l : Links} (hs : Linked n l)
    (hd : index l∣n) (hz : surplus l=1) :
    base l=a (index l) ∧ ∀ w∈l, w.1=w.2+1 := by
  induction l with
  | nil => exact ⟨(by decide : 1=a 1),by simp⟩
  | cons w l ih =>
    rw [index_tail] at hd ⊢
    rw [surplus] at hz
    have h₁ : surplus l=1 := Nat.eq_one_of_dvd_one ((dvd_mul_left ..).trans (dvd_of_eq hz))
    rw [h₁,mul_one] at hz
    have h₀ := hz
    have ht := (dvd_mul_left (index l) w.1).trans hd
    obtain ⟨he,hl,hd'⟩ := hs w (by simp)
    obtain ⟨h₂,h₃⟩ := ih (fun v hv => hs v (by simp [hv])) ht h₁
    have h₄ := quotient_floor hu (Nat.pos_of_dvd_of_pos ht (by have := hu.1;omega)) he ht hd' hl
    rw [base_tail,mult_eq,h₂]
    exact ⟨by rw [show mult w.1 (index l)=a w.2+1 by omega],by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · omega
      exact h₃ v h⟩

#print axioms mixed_residue
#print axioms excess
#print axioms every_offset_one
end A211384Greedy
