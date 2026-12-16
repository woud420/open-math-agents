import A211384OddTripleFixed

/-!
# Counting shifted bases and one prime pair that witnesses many decreases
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

theorem many_bases (hp : 2000≤p) (hf : First p P) (hr : 405≤r) :
    ∃ D : Finset ℕ, r/404 ≤ D.card ∧ ∀ d∈D, Shift p P r d ∧ ¬2∣d ∧ 1<d := by
  let k := p*r/P
  let v := k+1+k%2
  have h₀ := hf.1
  have h₁ := hf.2.1
  have hp₀ : 0<p := by omega
  have hP₀ : 0<P := by omega
  have hk : P*k≤p*r := Nat.mul_div_le _ _
  have hk' : p*r<P*(k+1) := Nat.lt_mul_div_succ _ hP₀
  have hv : k+1≤v ∧ v≤k+2 ∧ ¬2∣v := by unfold v;omega
  have hk₁ : 1<k := by
    by_contra! he
    have := Nat.mul_le_mul_left P (show k+1≤2 by omega)
    have := Nat.mul_le_mul_left p hr
    omega
  let f (i : ℕ) := v+2*i
  have hfi : Function.Injective f := by intro x y;unfold f;omega
  refine ⟨(range (r/404)).image f,by rw [card_image_of_injective _ hfi,card_range],?_⟩
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  have hi₀ := mem_range.mp hi
  have hi₁ : 404*(i+1) ≤ r := by omega
  have hi₂ : f i≤k+2*(i+1) := by unfold f;omega
  have hi₃ : k+1≤f i := by unfold f;omega
  refine ⟨⟨hk'.le.trans (Nat.mul_le_mul_left _ hi₃),?_⟩,by unfold f;omega,by omega⟩
  have ha := Nat.mul_le_mul_left P hi₂
  have hb := Nat.mul_le_mul_right (i+1) h₁
  have hc := Nat.mul_le_mul_left p hi₁
  nlinarith only [ha,hb,hc,hk]

theorem frequent {α : Type*} {D : Finset ℕ} {S : Finset α}
    (R : α → ℕ → Prop) (hd : D.Nonempty)
    (h : ∀ d∈D, ∃ u∈S, R u d) :
    ∃ u∈S, ∃ E : Finset ℕ, E.Nonempty ∧ D.card ≤ S.card*E.card ∧ ∀ d∈E, d∈D ∧ R u d := by
  classical
  let T (u : α) := D.filter (R u)
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb,hb'⟩ := h a ha
  obtain ⟨u,hu,hu'⟩ := exists_max_image S (fun u => (T u).card) ⟨b,hb⟩
  have hc : D ⊆ S.biUnion T := fun x hx => by
    obtain ⟨v,hv,hv'⟩ := h x hx
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hx,hv'⟩⟩
  have h₀ := card_pos.mpr (show (T b).Nonempty from ⟨a,mem_filter.mpr ⟨ha,hb'⟩⟩)
  refine ⟨u,hu,T u,card_pos.mp (h₀.trans_le (hu' b hb)),?_,fun d hd => mem_filter.mp hd⟩
  apply ((card_le_card hc).trans card_biUnion_le).trans
  exact (sum_le_sum (fun v hv => hu' v hv)).trans_eq (by simp)

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.many_bases
#print axioms A211384OddTriple.Weighted.frequent
