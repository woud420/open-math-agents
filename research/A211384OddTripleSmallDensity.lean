import A211384OddTripleChartGrowth

/-!
# Positive density of decreases for all binary pairs except (2,3)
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


theorem density_small (h : Base 2 q r B) (hq : 5≤q) (hq' : q<43) (hr : 992≤r)
    (hg : Certificate.growth q r B) :
    ∃ (s t : ℕ) (Z : Finset ℕ), s.Prime ∧ t.Prime ∧ ¬2∣t ∧ t≤2*q+1 ∧
      (s=2 ∨ s=3) ∧
      r/992≤15*Z.card ∧
      (∀ z∈Z, 13*r≤32*z ∧ s*(t*z)<2*(2*q*r) ∧
        B*mult s (t*z) < mult s z ∧ B*mult t (s*z) < mult t z ∧
        B*extra s t z < shared s t z ∧
        B*(a (s*(t*z))/M (s*(t*z))) < shared s t z) ∧
      (∀ z∈Z, ∀ z'∈Z, 31*z≤32*z') := by
  have hc := Certificate.checked h.hq hq hq'
  obtain ⟨D,hd,hD⟩ := span_length r
  obtain ⟨u,hu,E,hE,he,h₀⟩ := frequent
    (S:=(Certificate.chart q).rows.toFinset) (fun (u : Entry) d => u.dip B d)
    (show D.Nonempty by rw [←card_pos];omega)
    (fun d hd => by
      obtain ⟨u,hu,hh⟩ := Certificate.bad_row h hc (hD d hd) hg
      exact ⟨u,List.mem_toFinset.mpr hu,hh⟩)
  have hs := (Certificate.chart q).rows.toFinset_card_le.trans hc.2.1
  obtain ⟨hx,ht,ho,ht₀,hw,hu⟩ := hc.2.2.2.2.1 u (List.mem_toFinset.mp hu)
  have hs₀ : u.s.Prime := by
    rcases hx with hs'|hs' <;> rw [hs'] <;> decide
  have hw₀ : 0<u.w := by omega
  refine ⟨u.s,u.t,E.image (u.w*·),hs₀,ht,ho,ht₀,hx,?_,?_,?_⟩
  · have hi : Function.Injective (u.w*·) := fun _ _ hh => Nat.eq_of_mul_eq_mul_left hw₀ hh
    rw [card_image_of_injective _ hi]
    exact hd.trans (he.trans (Nat.mul_le_mul_right _ hs))
  · intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    obtain ⟨hd',hh⟩ := h₀ d hd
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
#print axioms A211384OddTriple.Weighted.density_small
