import A211384Track22FiniteSquarePlateauCompare

/-!
# Quantitative comparison with the real power at a record
-/
namespace A211384Rounding

variable {D i j t m M k B b z r w n : ℕ} {s : ℝ}

open private grid_compare from A211384Track22FiniteSquarePlateauCompare

private theorem sandwich_range (hm : 2≤m) (hM : m≤M)
    (hi : 0< i) (hl : j<m*i) (hu : m*i<B)
    (hs : gridWidth k M*M≤D)
    (h₀ : B*D≤m*i*D+m*i) (h₁ : m*i*D≤j*D+m*i)
    (hk : 1≤k) :
    1≤(j:ℝ)/i ∧ (B:ℝ)/i≤M+1 ∧ (j:ℝ)/i≤m ∧ (m:ℝ)≤(B:ℝ)/i ∧
      ((B:ℝ)/i-m)*gridWidth k M≤2 ∧ (m-(j:ℝ)/i)*gridWidth k M≤2 := by
  let W := gridWidth k M
  have hW : 0<W := gridWidth_pos hk
  have ha : W*m≤D := Nat.le_trans (Nat.mul_le_mul_left _ hM) hs
  have hb : (0:ℝ)< i := by exact_mod_cast hi
  have hc : (j:ℝ)<(m:ℝ)*i := by exact_mod_cast hl
  have hd : (m:ℝ)*i<B := by exact_mod_cast hu
  have he : (m:ℝ)≤M := by exact_mod_cast hM
  have hf : (2:ℝ)≤m := by exact_mod_cast hm
  have hg : (W:ℝ)*m≤D := by exact_mod_cast ha
  have hh : (1:ℝ)≤W := by exact_mod_cast hW
  have h₁' : (m:ℝ)*i*D≤(j:ℝ)*D+m*i := by exact_mod_cast h₁
  have h₀' : (B:ℝ)*D≤(m:ℝ)*i*D+m*i := by exact_mod_cast h₀
  have h₂ : ((B:ℝ)-m*i)*W≤ i := by
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ)<m)
    have := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hd.le)
    linarith
  have h₃ : ((m:ℝ)*i-j)*W≤ i := by
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ)<m)
    have := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hc.le)
    linarith
  have h₄ : ((B:ℝ)/i-m)*W≤1 := by
    field_simp
    linarith
  have h₅ : ((m:ℝ)-j/i)*W≤1 := by
    field_simp
    linarith
  have h₆ := (div_le_iff₀ hb).mpr hc.le
  have h₇ := (le_div_iff₀ hb).mpr hd.le
  have h₈ := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₆)
  have h₉ := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₇)
  exact ⟨by linarith,by linarith,h₆,h₇,le_trans h₄ (by norm_num),le_trans h₅ (by norm_num)⟩

theorem TripleCap.grid_near (h : TripleCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 3 z=r) (hk : 1≤k) (hs : 0≤s) (ht : s≤k)
    (he : (3:ℝ)^s=r) (hm : 2≤m) (hM : m≤M)
    (hD : gridWidth k M*M≤D) (hb : 12*M*D≤b)
    (hw : 576*b^5*z≤w) (hl : w<n) :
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
    grid_bracket (by omega) hm hM hil hiu
  obtain ⟨v,L,U,g₅,g₆,g₇,g₈,g₉,g₁₀,g₁₁,g₁₂,g₁₃⟩ :=
    grid_bracket (by omega) hm hM hjl hju
  have h₁₄ := Nat.le_mul_of_pos_right (3^t) (by omega : 0<u)
  have g₁₄ := Nat.le_mul_of_pos_right (3^v) (by omega : 0<U)
  have h₁₅ := h.grid_order hn hz hr (by omega) (by omega) (Nat.pow_pos (by decide))
    (by omega) (by omega) (by omega) (by omega) (by omega) h₁₀ hw hl
  have g₁₅ := h.grid_order hn hz hr (Nat.pow_pos (by decide)) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) g₉ hw hl
  rw [h.grid_power hn hz hr (by omega : 3^t≤b) hw hl] at h₁₅
  rw [h.grid_power hn hz hr (by omega : 3^v≤b) hw hl] at g₁₅
  have h₁₆ := (grid_compare (m:=m) (t:=t) hz (by omega : 0< i) (by omega : 0<u) he).1
    ⟨h₁₅,hi' _ (Finset.mem_Icc.mpr ⟨h₇,h₈⟩)⟩
  have g₁₆ := (grid_compare (m:=m) (t:=v) hz (by omega : 0<j) (by omega : 0<L) he).2
    ⟨g₁₅,hj' _ (Finset.mem_Icc.mpr ⟨g₅,g₆⟩)⟩
  have ⟨_,h₁₇,_,h₁₈,h₁₉,_⟩ :=
    sandwich_range hm hM (by omega) h₉ h₁₀ hD h₁₂ h₁₃ hk
  have ⟨g₁₇,_,g₁₈,_,_,g₁₉⟩ :=
    sandwich_range hm hM (by omega) g₉ g₁₀ hD g₁₂ g₁₃ hk
  rw [←Real.div_rpow (by positivity) (by positivity)] at h₁₆ g₁₆
  exact nearPowerSandwich hk hs ht hm hM g₁₇ h₁₇ g₁₈ h₁₈ h₁₉ g₁₉ g₁₆ h₁₆

end A211384Rounding
#print axioms A211384Rounding.TripleCap.grid_near
