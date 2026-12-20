import A211384Track22FiniteSquareBinaryCompare

/-!
# Quantitative comparison with the real power on a doubling grid
-/
namespace A211384Rounding

variable {D i j t m M k B b z r w n : ℕ} {s : ℝ}

open private binary_compare from A211384Track22FiniteSquareBinaryCompare
open private sandwich_range from A211384Track22FiniteSquarePlateauSandwich

theorem BinaryGrid.grid_near (h : BinaryGrid r z w) (hn : Prior n)
    (hz : 1<z) (hk : 1≤k) (hs : 0≤s) (ht : s≤k)
    (he : (2:ℝ)^s=r) (hm : 2≤m) (hM : m≤M)
    (hD : gridWidth k M*M≤D) (hb : 12*M*D≤b)
    (hw : 576*b^5≤w) (hl : w*z<n) :
    |(Q m z:ℝ) - (m:ℝ)^s|≤1/(4*2^(2*k)*((M:ℝ)+1)^k) := by
  have ha := gridWidth_pos (k:=k) (M:=M) hk
  have h₀ := Nat.le_mul_of_pos_left M ha
  have h₁ : D≤b := Nat.le_trans (Nat.le_mul_of_pos_left D (by omega : 0<12*M)) hb
  have h₂ : M≤b := by omega
  have h₃ : 6*D≤b := Nat.le_trans (Nat.mul_le_mul_right D (by omega : 6≤12*M)) hb
  have h₄ : (Finset.Icc D (6*D)).Nonempty := ⟨D,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨i,hi,hi'⟩ := Finset.exists_max_image _ (gridRatio z s) h₄
  obtain ⟨j,hj,hj'⟩ := Finset.exists_min_image _ (gridRatio z s) h₄
  obtain ⟨hil,hiu⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hjl,hju⟩ := Finset.mem_Icc.mp hj
  obtain ⟨t,l,u,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩ :=
    binary_grid_bracket (by omega) hm hM hil hiu
  obtain ⟨v,L,U,g₅,g₆,g₇,g₈,g₉,g₁₀,g₁₁,g₁₂,g₁₃⟩ :=
    binary_grid_bracket (by omega) hm hM hjl hju
  have h₁₄ := Nat.le_mul_of_pos_right (2^t) (by omega : 0<u)
  have g₁₄ := Nat.le_mul_of_pos_right (2^v) (by omega : 0<U)
  have h₁₅ := h.grid_order hn hz (by omega) (by omega) (Nat.pow_pos (by decide))
    (by omega) (by omega) (by omega) (by omega) (by omega) h₁₀ hw hl
  have g₁₅ := h.grid_order hn hz (Nat.pow_pos (by decide)) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) g₉ hw hl
  rw [h.grid_power (by omega : 2^t≤b) hw] at h₁₅
  rw [h.grid_power (by omega : 2^v≤b) hw] at g₁₅
  have h₁₆ := (binary_compare (m:=m) (t:=t) hz (by omega : 0< i) (by omega : 0<u) he).1
    ⟨h₁₅,hi' _ (Finset.mem_Icc.mpr ⟨h₇,h₈⟩)⟩
  have g₁₆ := (binary_compare (m:=m) (t:=v) hz (by omega : 0<j) (by omega : 0<L) he).2
    ⟨g₁₅,hj' _ (Finset.mem_Icc.mpr ⟨g₅,g₆⟩)⟩
  have ⟨_,h₁₇,_,h₁₈,h₁₉,_⟩ :=
    sandwich_range hm hM (by omega) h₉ h₁₀ hD h₁₂ h₁₃ hk
  have ⟨g₁₇,_,g₁₈,_,_,g₁₉⟩ :=
    sandwich_range hm hM (by omega) g₉ g₁₀ hD g₁₂ g₁₃ hk
  rw [←Real.div_rpow (by positivity) (by positivity)] at h₁₆ g₁₆
  exact nearPowerSandwich hk hs ht hm hM g₁₇ h₁₇ g₁₈ h₁₈ h₁₉ g₁₉ g₁₆ h₁₆

end A211384Rounding
#print axioms A211384Rounding.BinaryGrid.grid_near
