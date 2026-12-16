import A211384OddTripleFiveSlots

/-!
# A five-term comparison that straddles the doubling threshold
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


theorem crossing (hr : 0<r) (hb : 0<B) (hd : span r d)
    (h₀ : ∀ u∈starts, ¬u.dip B d)
    (h₁ : ∀ k, slot k → W (3*k*d) + W r ≤ W (2*r) + W (k*d) + upper q r B) :
    W (65*r/16) ≤ W (2*r) + 5*upper q r B + 7*tax B := by
  obtain ⟨hd₀,hd₁⟩ := hd
  have hd' : 0<d := by omega
  have h₂ := starts_bound hd' hb h₀ (by decide : Entry.mk 2 5 26 ∈ starts)
  have h₃ := starts_bound hd' hb h₀ (by decide : Entry.mk 2 5 52 ∈ starts)
  have h₄ := starts_bound hd' hb h₀ (by decide : Entry.mk 2 5 104 ∈ starts)
  have h₅ := starts_bound hd' hb h₀ (by decide : Entry.mk 2 7 29 ∈ starts)
  have h₆ := starts_bound hd' hb h₀ (by decide : Entry.mk 2 7 58 ∈ starts)
  have h₇ := starts_bound hd' hb h₀ (by decide : Entry.mk 3 3 22 ∈ starts)
  have g₁ := h₁ 31 (by unfold slot;decide)
  have g₂ := h₁ 92 (by unfold slot;decide)
  have g₃ := h₁ 116 (by unfold slot;decide)
  have g₄ := h₁ 276 (by unfold slot;decide)
  have g₅ := h₁ 348 (by unfold slot;decide)
  norm_num only [Nat.reduceMul] at h₂ h₃ h₄ h₅ h₆ h₇ g₁ g₂ g₃ g₄ g₅
  have m₀ := W_mono (by omega : 0<65*r/16) (by omega : 65*r/16≤130*d)
  have m₁ := W_mono (by omega : 0<2*r) (by omega : 2*r≤66*d)
  have m₂ := W_mono (by omega : 0<31*d) hd₀
  have m₃ := W_mono (by omega : 0<22*d) (by omega : 22*d≤r)
  have m₄ := W_mono (by omega : 0<26*d) (by omega : 26*d≤r)
  have m₅ := W_mono (by omega : 0<29*d) (by omega : 29*d≤r)
  have m₆ := W_mono (by omega : 0<198*d) (by omega : 198*d≤203*d)
  have m₇ := W_mono (by omega : 0<198*d) (by omega : 198*d≤208*d)
  have m₈ := W_mono (by omega : 0<1040*d) (by omega : 1040*d≤1044*d)
  have m₉ := W_mono (by omega : 0<812*d) (by omega : 812*d≤828*d)
  have m₁₀ := W_mono (by omega : 0<92*d) (by omega : 92*d≤93*d)
  linarith only [h₂,h₃,h₄,h₅,h₆,h₇,g₁,g₂,g₃,g₄,g₅,m₀,m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉,m₁₀]

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.crossing
