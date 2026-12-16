import A211384OddTripleBands

/-!
# A family of at least one hundred thousand earlier decreases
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

theorem band_many (hj : 2^127≤9*j) (hi : i=9 ∨ i=13) (p : ℕ) :
    ∃ f : Fin 100000 ↪o ℕ, ∀ a, Band j i (f a) ∧ f a ≠ p := by
  obtain ⟨g,hg⟩ := A211384Tenth.many (show 2^127≤ i*j by
    rcases hi with rfl|rfl <;> omega)
  let U := (Finset.univ : Finset (Fin 100001)).map g.toEmbedding
  have hu : U.card=100001 := by simp [U]
  have ht : 100000≤(U.erase p).card := by
    rw [Finset.card_erase_eq_ite]
    split <;> omega
  refine ⟨(U.erase p).orderEmbOfCardLe ht,fun a => ?_⟩
  obtain ⟨he,h₀⟩ := Finset.mem_erase.mp ((U.erase p).orderEmbOfCardLe_mem ht a)
  refine ⟨?_,he⟩
  obtain ⟨v,_,hv⟩ := Finset.mem_map.mp h₀
  rw [←hv]
  exact hg v

theorem top_band_many (hq : 15*j*2^127≤q) (hi : i=9 ∨ i=13) (hl : Band j i l) :
    ∃ f : Fin 100001 ↪o ℕ, ∀ a, Top q l (f a) := by
  have hl' := hl.2.2
  have hm : l≤15*j := by rcases hi with rfl|rfl <;> omega
  have ht : 2^127≤q/l :=
    (Nat.le_div_iff_mul_le hl.1.pos).mpr (by
      rw [mul_comm]
      exact (Nat.mul_le_mul_right _ hm).trans hq)
  obtain ⟨f,hf⟩ := A211384Tenth.many ht
  refine ⟨f,fun a => ?_⟩
  obtain ⟨hp,h₀,h₁⟩ := hf a
  have h₂ := (Nat.div_lt_iff_lt_mul hl.1.pos).mp h₀
  have h₃ := Nat.mul_lt_mul_of_pos_right h₁ hl.1.pos
  have h₄ := Nat.mul_le_mul_left 10 (Nat.div_mul_le_self q l)
  exact ⟨hp,by rwa [mul_comm],by nlinarith only [h₃,h₄]⟩

theorem family (h : Base p q r B) (hp : 2^127≤p) (hj : 2^127≤9*j)
    (hq : 15*j*2^127≤q)
    (hg : (4*part p q r)^2*B^4*a ((p*(10*j))*r) <
      shared p q r ^ 2 * a ((p*j)*r*208/10)) :
    ∃ (i : ℕ) (f : Fin 100000 ↪o ℕ) (g : Fin 100001 ↪o ℕ), (i=9 ∨ i=13) ∧
      (∀ a, Near p (g a)) ∧
      ∀ a, Band j i (f a) ∧ f a ≠ p ∧
      ((p*(f a*r)<2*(p*q*r) ∧ B*mult p (f a*r)< mult p r) ∨
        ∃ v : Fin 100001 ↪o ℕ, (∀ b, Top q (f a) (v b)) ∧ ∀ b c,
          g b*(v c*(f a*r)) < 2*(p*q*r) ∧
          B*mult (g b) (v c*(f a*r)) < mult (g b) (f a*r) ∧
          B*mult (v c) (g b*(f a*r)) < mult (v c) (f a*r) ∧
          B*extra (g b) (v c) (f a*r) < shared (g b) (v c) (f a*r)) := by
  obtain ⟨i,hi,hi'⟩ : ∃ i : ℕ, (i=9 ∨ i=13) ∧ ∀ l, Band j i l → Loaded p q r B l := by
    rcases h.two_bands hg with hh|hh
    · exact ⟨9,.inl rfl,hh⟩
    exact ⟨13,.inr rfl,hh⟩
  obtain ⟨f,hf⟩ := band_many hj hi p
  obtain ⟨g,hg⟩ := near_many hp
  refine ⟨i,f,g,hi,hg,fun a => ⟨(hf a).1,(hf a).2,?_⟩⟩
  have hl := (hf a).1
  obtain ⟨v,hv⟩ := top_band_many hq hi hl
  rcases hi' _ hl with ha|ha
  · left
    refine ⟨?_,ha⟩
    have ht := hl.2.2
    have hr : f a<2*q := by rcases hi with rfl|rfl <;> omega
    rw [←mul_assoc,←mul_assoc 2,mul_left_comm 2]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hr h.hp.pos) h.hr.pos
  right
  refine ⟨v,hv,fun b c => ?_⟩
  have hh := ha _ _ (hg b) (hv c)
  obtain ⟨_,h₁,h₂⟩ := big_common (hg b).1 (hv c).1 (Nat.mul_pos hl.1.pos h.hr.pos) hh
  refine ⟨?_,hh,h₂,h₁⟩
  have hs := Nat.mul_lt_mul_of_pos_right (hg b).2.2 (Nat.mul_pos hl.1.pos (hv c).1.pos)
  have ht := Nat.mul_lt_mul_of_pos_left (hv c).2.2 h.hp.pos
  rw [←mul_assoc (g b),←mul_assoc (g b*v c),←mul_assoc 2]
  exact Nat.mul_lt_mul_of_pos_right (by nlinarith only [hs,ht]) h.hr.pos

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.family
