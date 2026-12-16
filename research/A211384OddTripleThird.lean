import A211384OddTripleEither

/-!
# Density of decreases at three unless the doubling quotient falls at five or seven
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

variable {j i : ℕ}

variable {P : ℕ}

open Finset

theorem slices (hl : l=5 ∨ l=7) (hr : 20≤r) :
    ∃ D : Finset ℕ, 3*r/40≤D.card ∧ ∀ d∈D, Slice l r d ∧ ¬2∣d ∧ 0<d := by
  let f (i : ℕ) := l*r-2*i-((l*r+1)%2)
  refine ⟨(range (3*r/40)).image f,?_,?_⟩
  · rw [card_image_of_injOn]
    · rw [card_range]
    intro x hx y hy
    have := mem_range.mp hx
    have := mem_range.mp hy
    unfold f
    rcases hl with rfl|rfl <;> omega
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  have := mem_range.mp hi
  unfold Slice f
  rcases hl with rfl|rfl <;> omega

theorem density_two (h : Base 2 q r B) (hq : usable q) (hr : 40≤r)
    (hg : (4*pair 2 q)^2*B^(2*(1+Nat.log 3 q))*a (10*r) < a (411*r/20)) :
    B*mult 2 (5*r)< mult 2 r ∨ B*mult 2 (7*r)< mult 2 r ∨
    ∃ (t : ℕ) (Z : Finset ℕ), t.Prime ∧ ¬2∣t ∧ t≠3 ∧ t≤q ∧
      3*r/40≤Nat.log 3 q*Z.card ∧
      (∀ z∈Z, ¬2∣z ∧ 97*r≤20*z ∧ 3*(t*z)<2*(2*q*r) ∧
        B*mult 3 (t*z) < mult 3 z ∧ B*mult t (3*z) < mult t z ∧
        B*extra 3 t z < shared 3 t z ∧
        B*(a (3*(t*z))/M (3*(t*z))) < shared 3 t z) ∧
      (∀ z∈Z, ∀ z'∈Z, 97*z≤100*z') := by
  by_cases h₁ : B*mult 2 (5*r)< mult 2 r
  · exact .inl h₁
  by_cases h₂ : B*mult 2 (7*r)< mult 2 r
  · exact .inr (.inl h₂)
  right;right
  obtain ⟨l,S,hl,hs,hS⟩ := h.binary hq hg (le_of_not_gt h₁) (le_of_not_gt h₂)
  obtain ⟨D,hd,hD⟩ := slices hl (show 20≤r by omega)
  obtain ⟨u,_,E,hE,he,h₀⟩ := frequent
    (fun (u : Entry) d => u.sound (3*q) ∧ u.s=3 ∧ u.s*u.t*u.w*d<2*(2*q*r) ∧ u.dip B d)
    (show D.Nonempty by rw [←card_pos];omega)
    (fun d hd => hS d (hD d hd).1 (hD d hd).2.2)
  obtain ⟨j,hj⟩ := hE
  obtain ⟨hs₀,ht₀,_,hot,hne,how,hu⟩ := (h₀ j hj).2.1
  have hs₁ := (h₀ j hj).2.2.1
  have hw₀ : 0<u.w := by omega
  have h₃ := (Nat.le_mul_of_pos_right _ hw₀).trans hu
  rw [hs₁] at h₃ hne
  refine ⟨u.t,E.image (u.w*·),ht₀,hot,hne,by omega,?_,?_,?_⟩
  · have hi : Function.Injective (u.w*·) := fun _ _ hh => Nat.eq_of_mul_eq_mul_left hw₀ hh
    rw [card_image_of_injective _ hi]
    exact hd.trans (he.trans (Nat.mul_le_mul_right _ hs))
  · intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    obtain ⟨hd',_,_,hh,ht⟩ := h₀ d hd
    obtain ⟨h₄,h₅,h₆⟩ := hD d hd'
    have hd₁ := Nat.le_mul_of_pos_left d hw₀
    obtain ⟨ha,hb,hc⟩ := big_common hs₀ ht₀ (Nat.mul_pos hw₀ h₆) ht
    unfold Entry.dip at ht
    rw [hs₁] at ha hb hc hh ht
    refine ⟨no_two how h₅,?_,?_,ht,hc,hb,ha⟩
    · unfold Slice at h₄
      rcases hl with rfl|rfl <;> omega
    rw [←mul_assoc 3,←mul_assoc (3*u.t)]
    exact hh
  intro z hz z' hz'
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
  obtain ⟨d',hd',rfl⟩ := mem_image.mp hz'
  have h₄ := (hD d (h₀ d hd).1).1.2
  have h₅ := (hD d' (h₀ d' hd').1).1.1
  rw [mul_left_comm,mul_left_comm 100]
  exact Nat.mul_le_mul_left _ (by rcases hl with rfl|rfl <;> omega)

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.density_two
