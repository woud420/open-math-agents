import A211384Band18Data

/-!
# The six congruence classes at which the certificate can change
-/
namespace A211384Band18

def step (i : ℕ) : Bool :=
  let j := 12*i
  test j && test (j+3) && test (j+4) && test (j+6) && test (j+8) && test (j+9)

def window (i n : ℕ) := ∀ j : Fin n, step (i+j.val) = true

instance (i n : ℕ) : Decidable (window i n) := by unfold window;infer_instance

theorem window.add {i n m : ℕ} (h : window i n) (h' : window (i+n) m) :
    window i (n+m) := by
  intro j
  by_cases hj : j.val<n
  · exact h ⟨j.val,hj⟩
  have h₀ := h' ⟨j.val-n,by omega⟩
  simpa only [show i+n+(j.val-n)=i+j.val by omega] using h₀

end A211384Band18
#print axioms A211384Band18.window.add
