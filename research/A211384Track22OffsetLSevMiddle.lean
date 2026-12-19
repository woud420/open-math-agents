import A211384Track22OffsetLSevAdjacent

/-!
# Using the middle interval at the natural separation threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.off_sev_five (h : Prior n) (hu : 1<u)
    (hz : 17*z≤3*(k*u)) (hl : 5*(k*u)≤2*(17*z)) (hk : 0<k)
    (ht : 34*z≤t) (hn : 2*t<n) (hc : Q 2 (17*z)≤b) (hf : Q 2 t≤b) :
    Q 5 u≤b^2*Q 2 ((t+1)/2) := by
  have ha := h.fo_compress hu (by decide : 0<5) hk (.inl (by decide))
    (Nat.le_refl _) hl hz (by omega) hc
  have := Nat.le_mul_of_pos_left u hk
  obtain ⟨j,hj,h₁,h₂⟩ := ceil_mul (by omega : 0<2*(k*u)) (by omega : 0<t)
  rw [Nat.mul_left_comm j 2] at h₁ h₂
  have hh' : 3*(j*(k*u))≤2*t := by
    by_cases hs : j≤3
    · have := Nat.mul_le_mul_right (k*u) hs;omega
    have := Nat.mul_le_mul_right (k*u) (by omega : 4≤j)
    omega
  have hb := h.fo_compress (by omega : 1<k*u) (by decide : 0<3) hj (.inl (by decide))
    (by omega : (t+1)/2≤j*(k*u)) hh' (by omega : t≤2*((t+1)/2)) hn hf
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

theorem Prior.off_sev_band (h : Prior n) (hy : 10000≤y) (hz : 6*y≤z)
    (hu : z≤2*u) (hl : u≤4*y) (ha' : 17*y≤3*v) (ha₁ : v≤6*y)
    (hd : d≤3*u) (hd' : 9*v≤5*d) (hk : 0<k)
    (hs : 17*z≤3*(k*d)) (hw : 5*(k*d)≤2*(17*z)) (ht : 34*z≤t) (hn : 2*t<n)
    (hf : Q 2 y≤b) (ha : Q 2 z≤b) (hb : Q 2 (17*y)≤b)
    (hh : Q 2 (17*z)≤b) (hj : Q 2 t≤b) :
    Q 17 y≤b^5*Q 2 ((t+1)/2) := by
  have h₁ : Q 17 y≤b*(Q 3 v*Q 3 (2*y)) := by
    have he := Nat.mul_le_mul_right (a y) hf
    rw [quot] at he
    have hh' := Nat.mul_le_mul_left (Q 3 (2*y)) he
    rw [quot,Nat.mul_left_comm _ b] at hh'
    have hh'' := Nat.le_trans (term_mono (by omega : v≤3*(2*y))) hh'
    have hv' := Nat.mul_le_mul_left (Q 3 v) hh''
    rw [quot,Nat.mul_left_comm _ b] at hv'
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
    rw [quot,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.le_trans (term_mono ha') hv'
  have h₂ := h.fo_compress (by omega : 1<2*y) (by decide : 0<3) (by decide : 0<2)
    (.inl (by decide)) (by omega : u≤2*(2*y)) (by omega) (by omega : z≤2*u) (by omega) ha
  have h₃ := h.row (by decide : 0<2) (by decide : 0<3) (by omega : 1<u) (.inr (by decide))
    (by omega)
  have h₄ := h.row (by decide : 0<3) (by decide : 0<3) (by omega : 1<v)
    (.inl (by decide)) (by omega)
  have h₅ := tri_overlap (by omega : 0<d) hd (by omega : 2*(3*u)≤2*(17*y))
    (by omega : 17*y≤3*v) (by omega : 3*(3*v)≤5*d) hb
  have h₆ := h.off_sev_five (by omega : 1<d)
    hs hw hk ht hn hh hj
  have h₇ := Nat.le_trans h₂ (Nat.mul_le_mul_left _ h₃)
  have h₈ := Nat.mul_le_mul h₄ h₇
  rw [Nat.mul_left_comm _ b] at h₈
  have h₉ := Nat.le_trans h₈ (Nat.mul_le_mul_left _ (Nat.le_trans h₅ (Nat.mul_le_mul_left _ h₆)))
  rw [show 5=1+(1+(1+2)) by decide,Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_one,
    Nat.mul_assoc b,Nat.mul_assoc b,Nat.mul_assoc b]
  exact Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₉)

theorem Prior.off_sev_eight (h : Prior n) (hy : 10000≤y) (hz : 8*y≤z)
    (hu : 2*z+100≤17*y) (ht : 34*z≤t) (hn : 2*t<n)
    (hf : Q 2 y≤b) (ha : Q 2 z≤b) (hb : Q 2 (17*y)≤b)
    (hh : Q 2 (17*z)≤b) (hj : Q 2 t≤b) :
    Q 17 y≤b^5*Q 2 ((t+1)/2) := by
  let v := (17*y+2)/3
  have hv : 17*y≤3*v ∧ 3*v≤17*y+2 := by unfold v;omega
  have h₁ : Q 17 y≤b*(Q 3 v*Q 3 (2*y)) := by
    have he := Nat.mul_le_mul_right (a y) hf
    rw [quot] at he
    have hh' := Nat.mul_le_mul_left (Q 3 (2*y)) he
    rw [quot,Nat.mul_left_comm _ b] at hh'
    have hh'' := Nat.le_trans (term_mono (by omega : v≤3*(2*y))) hh'
    have hv' := Nat.mul_le_mul_left (Q 3 v) hh''
    rw [quot,Nat.mul_left_comm _ b] at hv'
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
    rw [quot,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.le_trans (term_mono hv.1) hv'
  have h₂ := h.fo_compress (by omega : 1<2*y) (by decide : 0<3) (by decide : 0<2)
    (.inl (by decide)) (by omega : (z+2)/3≤2*(2*y)) (by omega)
    (by omega : z≤3*((z+2)/3)) (by omega) ha
  have h₃ := h.row (by decide : 0<3) (by decide : 0<4) (by omega : 1<(z+2)/3)
    (.inl (by decide)) (by omega)
  have h₄ := h.row (by decide : 0<3) (by decide : 0<3) (by omega : 1<v)
    (.inr (by decide)) (by omega)
  have h₅ := tri_overlap (by omega : 0<4*((z+2)/3)) (Nat.le_refl _)
    (by omega : 3*(4*((z+2)/3))≤2*(17*y)) (by omega : 17*y≤3*v)
    (by omega : 3*(3*v)≤5*(4*((z+2)/3))) hb
  have h₆ := h.off_sev_five (by omega : 1<4*((z+2)/3))
    (by omega : 17*z≤3*(5*(4*((z+2)/3)))) (by omega) (by decide) ht hn hh hj
  have h₇ := Nat.le_trans h₂ (Nat.mul_le_mul_left _ h₃)
  have h₈ := Nat.mul_le_mul h₄ h₇
  rw [Nat.mul_left_comm _ b] at h₈
  have h₉ := Nat.le_trans h₈ (Nat.mul_le_mul_left _ (Nat.le_trans h₅ (Nat.mul_le_mul_left _ h₆)))
  rw [show 5=1+(1+(1+2)) by decide,Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_one,
    Nat.mul_assoc b,Nat.mul_assoc b,Nat.mul_assoc b]
  exact Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₉)

theorem Prior.off_sev_middle (h : Prior n) (hy : 10000≤y) (hz : 6*y+100≤z)
    (hu : 2*z+100≤17*y) (ht : 34*z≤t) (hn : 2*t<n)
    (hf : Q 2 y≤b) (ha : Q 2 z≤b) (hb : Q 2 (17*y)≤b)
    (hh : Q 2 (17*z)≤b) (hj : Q 2 t≤b) :
    Q 17 y≤b^5*Q 2 ((t+1)/2) := by
  by_cases he : 8*y≤z
  · exact h.off_sev_eight hy he hu ht hn hf ha hb hh hj
  let v := (17*y+2)/3
  have hv : 17*y≤3*v ∧ 3*v≤17*y+2 := by unfold v;omega
  let d := max ((9*v+4)/5) ((17*z+11)/12)
  have hd : d≤3*(4*y) ∧ 9*v≤5*d ∧ 17*z≤3*(4*d) ∧ 5*(4*d)≤2*(17*z) := by unfold d;omega
  exact h.off_sev_band hy (by omega : 6*y≤z) (by omega : z≤2*(4*y)) (by omega) hv.1 (by omega)
    hd.1 hd.2.1 (by decide : 0<4) hd.2.2.1 hd.2.2.2 ht hn hf ha hb hh hj

end A211384Rounding
#print axioms A211384Rounding.Prior.off_sev_five
#print axioms A211384Rounding.Prior.off_sev_band
#print axioms A211384Rounding.Prior.off_sev_eight
#print axioms A211384Rounding.Prior.off_sev_middle
