import A211384AP19Rate

/-!
# The ten congruence classes at which the certificate can change
-/
namespace A211384AP19

def step (i : ℕ) : Bool :=
  let j := 30*i
  test j && test (j+5) && test (j+6) && test (j+10) && test (j+12) &&
    test (j+15) && test (j+18) && test (j+20) && test (j+24) && test (j+25)

def window (i n : ℕ) := ∀ j : Fin n, step (i+j.val) = true

instance (i n : ℕ) : Decidable (window i n) := by unfold window;infer_instance

theorem window.add {i n m : ℕ} (h : window i n) (h' : window (i+n) m) :
    window i (n+m) := by
  intro j
  by_cases hj : j.val<n
  · exact h ⟨j.val,hj⟩
  have h₀ := h' ⟨j.val-n,by omega⟩
  simpa only [show i+n+(j.val-n)=i+j.val by omega] using h₀

end A211384AP19
#print axioms A211384AP19.window.add
