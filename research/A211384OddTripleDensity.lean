import A211384OddTripleCount

/-!
# Positive proportion at one pair of distinct odd prime scales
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

theorem density (h : Base p q r B) (hp : 2000≤p) (hq : p<q) (hr : 405≤r)
    (hg : ∀ u v, r≤u → 1009*u≤500*v →
      (4*pair p q)^2*B^(4*Nat.log 3 (2*q))*a u < a v) :
    ∃ (s t : ℕ) (Z : Finset ℕ), s.Prime ∧ t.Prime ∧ ¬2∣s ∧ ¬2∣t ∧ t≠s ∧
      s*t≤2*(p*q) ∧ r/404 ≤ 4*Nat.log 3 (2*q)*Z.card ∧
      (∀ z∈Z, ¬2∣z ∧ 100*r≤101*z ∧ s*(t*z)<2*(p*q*r) ∧
        B*mult s (t*z) < mult s z ∧ B*mult t (s*z) < mult t z ∧
        B*extra s t z < shared s t z ∧
        B*(a (s*(t*z))/M (s*(t*z))) < shared s t z) ∧
      (∀ z∈Z, ∀ z'∈Z, 200*z≤201*z') := by
  obtain ⟨P,hf⟩ := first hp
  obtain ⟨D,hd,hD⟩ := many_bases hp hf hr
  obtain ⟨S,hs,hS⟩ := h.fixed hp hq hf hg
  obtain ⟨u,_,E,hE,he,h₀⟩ := frequent
    (fun (u : Entry) d => u.sound (2*(p*q)) ∧ u.s*u.t*u.w*d<2*(p*q*r) ∧ u.dip B d)
    (show D.Nonempty by rw [←card_pos];omega)
    (fun d hd => hS d (hD d hd).1 (hD d hd).2.2)
  obtain ⟨j,hj⟩ := hE
  obtain ⟨hs₀,ht₀,hos,hot,hne,how,hu⟩ := (h₀ j hj).2.1
  have hw₀ : 0<u.w := by omega
  have hf₀ := hf.1
  have hf₁ := hf.2.1
  have hP₀ : 0<P := by omega
  refine ⟨u.s,u.t,E.image (u.w*·),hs₀,ht₀,hos,hot,hne,
    (Nat.le_mul_of_pos_right _ hw₀).trans hu,?_,?_,?_⟩
  · have hi : Function.Injective (u.w*·) := fun _ _ hh => Nat.eq_of_mul_eq_mul_left hw₀ hh
    rw [card_image_of_injective _ hi]
    exact hd.trans (he.trans (Nat.mul_le_mul_right _ hs))
  · intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    obtain ⟨hd',_,hl,hh⟩ := h₀ d hd
    obtain ⟨h₁,h₂,h₃⟩ := hD d hd'
    have hd₀ : 0<d := by omega
    have hd₁ := Nat.le_mul_of_pos_left d hw₀
    obtain ⟨ha,hb,hc⟩ := big_common hs₀ ht₀ (Nat.mul_pos hw₀ hd₀) hh
    refine ⟨no_two how h₂,?_,?_,hh,hc,hb,ha⟩
    · apply Nat.le_of_mul_le_mul_left _ h.hp.pos
      nlinarith only [h₁.1,Nat.mul_le_mul_right d hf₁,Nat.mul_le_mul_left p hd₁]
    rw [←mul_assoc u.s,←mul_assoc (u.s*u.t)]
    exact hl
  intro z hz z' hz'
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
  obtain ⟨d',hd',rfl⟩ := mem_image.mp hz'
  have h₁ := (hD d (h₀ d hd).1).1.2
  have h₂ := (hD d' (h₀ d' hd').1).1.1
  have h₃ : 200*d≤201*d' := by
    apply Nat.le_of_mul_le_mul_left _ hP₀
    nlinarith only [h₁,h₂]
  rw [mul_left_comm,mul_left_comm 201]
  exact Nat.mul_le_mul_left _ h₃

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.density
