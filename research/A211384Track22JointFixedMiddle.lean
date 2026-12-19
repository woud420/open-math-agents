import A211384Track22OffsetLSevTransfer

/-!
# A direct middle-interval estimate for odd multipliers through nineteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_five (h : Prior n) (hu : 1<u)
    (hz : z≤3*(k*u)) (hl : 5*(k*u)≤2*z) (hk : 0<k)
    (ht : 2*z≤t) (hn : 2*t<n) (hc : Q 2 z≤b) (hf : Q 2 t≤b) :
    Q 5 u≤b^2*Q 2 ((t+1)/2) := by
  have ha := h.fo_compress hu (by decide : 0<5) hk (.inl (by decide))
    (Nat.le_refl _) hl hz (by omega) hc
  have := Nat.le_mul_of_pos_left u hk
  have hb := h.off_sev_cube (by omega : 1<k*u) (by omega) hn hf
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

theorem Prior.fixed_middle_cost (h : Prior n) (_hy : 0<y) (hz : 0<z)
    (he : 1<i) (hd : 1<d) (ha : i≤2*y)
    (hu : m≤3*d) (hv : d≤4*i) (hw : z≤5*i) (ht : 20*i≤2*m)
    (hr : 9*d≤5*r) (hi : r≤2*z) (hn : 2*m<n) (hl : 5*r<n)
    (hc : Q 2 y≤b) (hf : Q 2 z≤b) (hg : Q 2 m≤b) :
    a m≤b^3*Q 5 r*a y := by
  have hh := Nat.mul_le_mul_right (a y) hc
  have hh' := Nat.mul_le_mul_right (a z) hf
  have hh'' := Nat.mul_le_mul_right (a m) hg
  rw [quot] at hh hh' hh''
  have h₁ := h.product (by decide : 0<4) (by decide : 0<5) he (.inr (by decide)) (by omega)
  have h₂ := h.product (by decide : 0<3) (by decide : 0<3) hd (.inl (by decide)) (by omega)
  have h₃ : a d*a z≤b*a m*(b*a y) := by
    apply Nat.le_trans (Nat.mul_le_mul (term_mono hv) (term_mono hw))
    exact Nat.le_trans h₁ (Nat.mul_le_mul
      (Nat.le_trans (term_mono (by omega : 4*(5*i)≤2*m)) hh'')
      (Nat.le_trans (term_mono ha) hh))
  have h₄ : a m*a m≤Q 5 r*(b*a z)*a d := by
    apply Nat.le_trans (Nat.mul_le_mul (term_mono hu) (term_mono hu))
    apply Nat.le_trans h₂ (Nat.mul_le_mul_right _ _)
    apply Nat.le_trans (term_mono (by omega : 3*(3*d)≤5*r))
    rw [←quot]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (term_mono hi) hh')
  have h₅ := Nat.mul_le_mul_right (a z) h₄
  rw [Nat.mul_assoc _ (a d)] at h₅
  have h₆ := Nat.le_trans h₅ (Nat.mul_le_mul_left _ h₃)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<m)) (positive hz))
  rw [Nat.pow_succ b 2,Nat.pow_two,←Nat.mul_assoc (a m)]
  exact Nat.le_trans h₆ (Nat.le_of_eq (by ac_rfl))

theorem Prior.fixed_middle (h : Prior n) (hy : 10000≤y) (hp : 13≤p) (hp' : p≤20)
    (hz : 6*y+100≤z) (hu : 2*z+100≤p*y) (ht : 2*(p*z)≤t) (hn : 2*t<n)
    (hc : Q 2 y≤b) (hf : Q 2 z≤b) (hg : Q 2 (p*y)≤b)
    (hi : Q 2 (p*z)≤b) (hj : Q 2 t≤b) :
    Q p y≤b^5*Q 2 ((t+1)/2) := by
  let d := (p*y+2)/3
  let i := max ((d+3)/4) ((z+4)/5)
  let r := max ((9*d+4)/5) ((p*z+11)/12)
  have h₁ := Nat.mul_le_mul_right y hp'
  have h₂ := Nat.mul_le_mul_right z hp'
  have h₃ := Nat.mul_le_mul_left p hz
  rw [Nat.mul_add,Nat.mul_left_comm p 6] at h₃
  have hd : p*y≤3*d ∧ 3*d≤p*y+2 := by unfold d;omega
  have he : d≤4*i ∧ z≤5*i ∧ 20*i≤2*(p*y) ∧ 1<i ∧ i≤2*y := by unfold i;omega
  have hr : 9*d≤5*r ∧ r≤2*z ∧ p*z≤3*(4*r) ∧ 5*(4*r)≤2*(p*z) := by unfold r;omega
  have hh := h.fixed_middle_cost (by omega : 0<y) (by omega : 0<z) he.2.2.2.1
    (by omega : 1<d) he.2.2.2.2 hd.1 he.1 he.2.1 he.2.2.1 hr.1 hr.2.1
    (by omega) (by omega) hc hf hg
  have hk := h.fixed_five (by omega : 1<r) hr.2.2.1 hr.2.2.2 (by decide) ht hn hi hj
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
  rw [quot,show 5=(3+2:Nat) by decide,Nat.pow_add,Nat.mul_assoc (b^3)]
  exact Nat.le_trans hh (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk))

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_five
#print axioms A211384Rounding.Prior.fixed_middle_cost
#print axioms A211384Rounding.Prior.fixed_middle
