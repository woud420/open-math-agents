import A211384OddTripleBlocked

/-!
# Positive density of simultaneous decreases for triples with a factor two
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


theorem span_length (r : ℕ) :
    ∃ D : Finset ℕ, r/992≤D.card ∧ ∀ d∈D, span r d := by
  let f (i : ℕ) := (r+31)/32+i
  have h : Function.Injective f := fun _ _ h => Nat.add_left_cancel h
  refine ⟨(range (r/992)).image f,by rw [card_image_of_injective _ h,card_range],?_⟩
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  have := mem_range.mp hi
  unfold span f
  omega

theorem binary_density (h : Base 2 q r B) (hq : wide q) (hr : 992≤r)
    (hg : (4*pair 2 q)^5*B^(5*Nat.log 3 (2*q)+7)*a (2*r) < a (65*r/16)) :
    ∃ (s t : ℕ) (Z : Finset ℕ), s.Prime ∧ t.Prime ∧ ¬2∣t ∧ t≤2*q ∧
      (s=2 ∧ (t=5 ∨ t=7) ∨ s=3) ∧
      r/992≤(5*Nat.log 3 (2*q)+6)*Z.card ∧
      (∀ z∈Z, 11*r≤16*z ∧ s*(t*z)<2*(2*q*r) ∧
        B*mult s (t*z) < mult s z ∧ B*mult t (s*z) < mult t z ∧
        B*extra s t z < shared s t z ∧
        B*(a (s*(t*z))/M (s*(t*z))) < shared s t z) ∧
      (∀ z∈Z, ∀ z'∈Z, 31*z≤32*z') := by
  obtain ⟨S,hs,hS⟩ := h.at_each hq hg
  obtain ⟨D,hd,hD⟩ := span_length r
  obtain ⟨u,_,E,hE,he,h₀⟩ := frequent
    (fun (u : Entry) d => u.valid q ∧ u.dip B d)
    (show D.Nonempty by rw [←card_pos];omega)
    (fun d hd => hS d (hD d hd))
  obtain ⟨j,hj⟩ := hE
  obtain ⟨hx,ht,ho,ht₀,hw,hu⟩ := (h₀ j hj).2.1
  have hs₀ : u.s.Prime := by
    rcases hx with ⟨hs',_⟩|hs' <;> rw [hs'] <;> decide
  have hw₀ : 0<u.w := by omega
  refine ⟨u.s,u.t,E.image (u.w*·),hs₀,ht,ho,ht₀,hx,?_,?_,?_⟩
  · have hi : Function.Injective (u.w*·) := fun _ _ hh => Nat.eq_of_mul_eq_mul_left hw₀ hh
    rw [card_image_of_injective _ hi]
    exact hd.trans (he.trans (Nat.mul_le_mul_right _ hs))
  · intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    obtain ⟨hd',_,hh⟩ := h₀ d hd
    obtain ⟨h₁,h₂⟩ := hD d hd'
    have hd₀ : 0<d := by omega
    obtain ⟨ha,hb,hc⟩ := big_common hs₀ ht (Nat.mul_pos hw₀ hd₀) hh
    refine ⟨?_,?_,hh,hc,hb,ha⟩
    · have := Nat.mul_le_mul_right d hw
      omega
    rw [←mul_assoc u.t,←mul_assoc u.s,←mul_assoc u.s]
    exact (Nat.mul_lt_mul_of_pos_right hu hd₀).trans_le
      (by nlinarith only [Nat.mul_le_mul_left q h₁])
  intro z hz z' hz'
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
  obtain ⟨d',hd',rfl⟩ := mem_image.mp hz'
  have h₄ := (hD d (h₀ d hd).1).1
  have h₅ := (hD d' (h₀ d' hd').1).2
  rw [mul_left_comm,mul_left_comm 32]
  exact Nat.mul_le_mul_left _ (h₄.trans h₅)

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.binary_density
