import A211384Bit19Data

/-!
# Concatenation of kernel checks for consecutive 384-word blocks
-/
namespace A211384Bit19
open A211384Short
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000

def window (i m c : ℕ) := ∀ j : Fin m, ok data shift (384*(i+j.val)) 384 c = true

instance (i m c : ℕ) : Decidable (window i m c) := by unfold window;infer_instance

theorem window.add {i n m c : ℕ} (h : window i n c) (h' : window (i+n) m c) :
    window i (n+m) c := by
  intro j
  by_cases hj : j.val<n
  · exact h ⟨j.val,hj⟩
  have h₀ := h' ⟨j.val-n,by omega⟩
  simpa only [show i+n+(j.val-n)=i+j.val by omega] using h₀

end A211384Bit19
#print axioms A211384Bit19.window.add
