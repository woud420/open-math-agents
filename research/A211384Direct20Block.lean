import A211384AdjacentProduct

/-!
# Growth on short blocks below a first bad step

Every four-step block starting at a multiple of four costs at least
twelve. If an interior odd index is a multiple of three, one pair
costs at least six. Otherwise the midpoint and both endpoints have
term values divisible by six. This also doubles the lower bound on
six-step blocks aligned to multiples of six.
-/

namespace A211384Direct20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Adjacent

theorem four (hm : ¬Earlier n) (hi : 26≤ i) (hl : i+4<n) (he : 4∣ i) :
    a i+12≤a (i+4) := by
  have h₀ := (show 6∣a 4 by decide).trans (term_dvd he)
  have h₁ := (show 6∣a 4 by decide).trans (term_dvd (by omega : 4∣ i+4))
  obtain ⟨h₂,h₃⟩ := pair hm hi (by omega) (by omega)
  obtain ⟨h₄,h₅⟩ := pair hm (by omega : 26≤ i+2) (by omega) (by omega)
  rw [show i+2+2=i+4 by omega] at h₄ h₅
  have h₆ : 3∣ i+1 ∨ 3∣ i+2 ∨ 3∣ i+2+1 := by
    rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with h|h|h <;> omega
  rcases h₆ with h|h|h
  · have := h₃ h
    omega
  · have := (show 6∣a 6 by decide).trans (term_dvd (by omega : 6∣ i+2))
    omega
  have := h₅ h
  omega

theorem six (hm : ¬Earlier n) (hi : 26≤ i) (hl : i+6<n) (he : 6∣ i) :
    a i+24≤a (i+6) := by
  have h₀ := (show 12∣a 6 by decide).trans (term_dvd he)
  have h₁ := (show 12∣a 6 by decide).trans (term_dvd (by omega : 6∣ i+6))
  rcases (show 4∣ i ∨ 4∣ i+2 by omega) with h|h
  · have := four hm hi (by omega) h
    have := increasing (show i+4< i+6 by omega)
    omega
  have h₂ := four hm (by omega : 26≤ i+2) (by omega) h
  rw [show i+2+4=i+6 by omega] at h₂
  have := increasing (show i< i+2 by omega)
  omega

end A211384Direct20
#print axioms A211384Direct20.four
#print axioms A211384Direct20.six
