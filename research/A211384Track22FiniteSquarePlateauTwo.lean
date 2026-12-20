import A211384Track22FiniteSquarePlateauShuffle

/-!
# Doubling at every long tripling record has to be a power of two
-/
namespace A211384Rounding

variable {D i j t m M k B b z r w n : ℕ} {s : ℝ}

def gridDepth (k : ℕ) := 2*(16*k^2)+4*k

def gridCost (k : ℕ) := 576*(gridSize k (gridDepth k))^5

theorem TripleCap.grid_two (h : TripleCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 3 z=r) (hk : 1≤k) (hs : 0≤s) (ht : s≤k)
    (he : (3:ℝ)^s=r) (hw : gridCost k*z≤w) (hl : w<n) :
    ∃ j : ℕ, Q 2 z=2^j := by
  let x := 16*k^2
  let M := gridDepth k
  let f := fun y : ℝ => (Q ⌊y⌋₊ z:ℝ)
  have eq (i : ℕ) : f i=Q i z := by unfold f;rw [Nat.floor_natCast]
  have hx : 16*k^2≤x := le_rfl
  have hh : 2≤x := by
    have := Nat.pow_pos (by omega : 0<k) (n:=2)
    omega
  have hM : M=2*x+4*k := rfl
  have h₁ (i : ℕ) (hi : i≤2*k) :
      f (2*((x:ℝ)+i))=(Q 2 z:ℝ)*f (x+i) := by
    have h₀ := h.grid_product hn hz hr hk hs ht he (by decide : 2≤2)
      (by omega : 2≤x+i) (by omega : 2*(x+i)≤M) hw hl
    rw [←Nat.cast_add,show (2:ℝ)*(x+i:ℕ)=↑(2*(x+i)) by push_cast;rfl,eq,eq,h₀,Nat.cast_mul]
  have h₂ (m : ℕ) (hm : x≤m) (hu : m≤2*x+4*k) :
      (∃ v : ℤ, f m=v) ∧ |f m-(m:ℝ)^s|≤1/(4*2^(2*k)) := by
    rw [eq]
    refine ⟨⟨Q m z,by rw [Int.cast_natCast]⟩,?_⟩
    have h₀ := h.grid_near hn hz hr hk hs ht he (by omega : 2≤m) (by omega : m≤M)
      (Nat.le_refl _) (by rfl : 12*M*(gridWidth k M*M)≤gridSize k M) hw hl
    have hp : 1≤((M:ℝ)+1)^k := one_le_pow₀ (by linarith)
    exact le_trans h₀ (one_div_le_one_div_of_le (by positivity)
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (by positivity : 0≤4*(2:ℝ)^(2*k))))
  have hp : f x≠0 := by
    rw [eq]
    exact_mod_cast (q_pos (by omega : 0<x) (by omega : 0<z)).ne'
  obtain ⟨j,hj⟩ := scaleDiff.dilation f hk hx hs ht h₁ h₂ hp
  exact ⟨j,by exact_mod_cast hj⟩

end A211384Rounding
#print axioms A211384Rounding.TripleCap.grid_two
