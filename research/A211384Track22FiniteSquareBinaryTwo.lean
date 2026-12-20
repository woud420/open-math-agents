import A211384Track22FiniteSquareBinaryNear

/-!
# Long exact doubling grids have to grow by powers of two
-/
namespace A211384Rounding

variable {D i j t m M k B b z r w n : ℕ} {s : ℝ}

theorem BinaryGrid.grid_two (h : BinaryGrid r z w) (hn : Prior n)
    (hz : 1<z) (hk : 1≤k) (hs : 0≤s) (ht : s≤k)
    (he : (2:ℝ)^s=r) (hw : gridCost k≤w) (hl : w*z<n) :
    ∃ j : ℕ, r=2^j := by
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
      f (2*((x:ℝ)+i))=(r:ℝ)*f (x+i) := by
    have hₘ : x+i≤M := by omega
    have hₘ' : M≤gridCost k := by
      have h₀ := gridWidth_pos (M:=M) hk
      have h₂ := Nat.le_mul_of_pos_left M h₀
      have h₃ := Nat.le_mul_of_pos_left (gridWidth k M*M) (by omega : 0<12*M)
      have h₄ := Nat.le_pow (a:=gridSize k M) (by decide : 0<5)
      unfold gridSize at h₄
      change M≤576*(12*M*(gridWidth k M*M))^5
      omega
    have h₀ := h _ (by omega : 0<x+i) (by omega)
    rw [←Nat.cast_add,show (2:ℝ)*(x+i:ℕ)=↑(2*(x+i)) by push_cast;rfl,eq,eq,q_mul (by omega) (by omega), h₀,Nat.cast_mul]
  have h₂ (m : ℕ) (hm : x≤m) (hu : m≤2*x+4*k) :
      (∃ v : ℤ, f m=v) ∧ |f m-(m:ℝ)^s|≤1/(4*2^(2*k)) := by
    rw [eq]
    refine ⟨⟨Q m z,by rw [Int.cast_natCast]⟩,?_⟩
    have h₀ := h.grid_near hn hz hk hs ht he (by omega : 2≤m) (by omega : m≤M)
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
#print axioms A211384Rounding.BinaryGrid.grid_two
