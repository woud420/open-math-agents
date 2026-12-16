import A211384Six18Data

/-!
# The ten congruence classes at which the certificate can change
-/
namespace A211384Six18

def step (i : ℕ) : Bool :=
  let j := 90*i
  test j && test (j+15) && test (j+18) && test (j+30) && test (j+36) &&
    test (j+45) && test (j+54) && test (j+60) && test (j+72) && test (j+75)

def window (i n : ℕ) := ∀ j : Fin n, step (i+j.val) = true

instance (i n : ℕ) : Decidable (window i n) := by unfold window;infer_instance

theorem window.add {i n m : ℕ} (h : window i n) (h' : window (i+n) m) :
    window i (n+m) := by
  intro j
  by_cases hj : j.val<n
  · exact h ⟨j.val,hj⟩
  have h₀ := h' ⟨j.val-n,by omega⟩
  simpa only [show i+n+(j.val-n)=i+j.val by omega] using h₀

end A211384Six18
#print axioms A211384Six18.window.add
