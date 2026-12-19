import A211384Track22OffsetLWideReplace

/-!
# Freedom to vary the final doubling index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_wide_last (h : Prior n) (hp : 37≤p) (hp' : p≤43) (hz : 10000≤z)
    (ht : 2*(p*z)+100≤t) (hn : 2*t<n) (hg : Q 2 z≤b) (hi : Q 2 (p*z)≤b)
    (hj : Q 2 t≤b) (hv : t≤2*v) (hv' : 20*v≤11*t+19) :
    Q p z≤b^4*(Q 2 v*Q 3 ((t+2)/3)) := by
  have hs := Nat.mul_le_mul_right z hp
  have hr := Nat.mul_le_mul_right z hp'
  let d := (p*z+43)/24
  have hd : p*z+20≤24*d ∧ 24*d≤p*z+43 := by unfold d;omega
  obtain ⟨y,hy,hy',hz',ha⟩ := h.off_five_five (by omega) ht
    (by omega : 5*(p*z)+100≤24*(5*d)) hn hj
  obtain ⟨j,w,h₄,h₅,h₆,h₇,h₈,h₉⟩ := off_wide_replace (by omega) ht hv hv'
    (by omega : 100*(p*z)≤269*(9*d))
  have hb := h.fo_compress (by omega : 1<d) (by decide : 0<5) (by decide : 0<9)
    (.inl (by decide)) h₆ (by omega) h₇ (by omega) hi
  have hc := h.fo_compress h₅ (by decide : 0<3) h₄ (.inl (by decide)) h₈ h₉ hv hn hj
  have hlow := Nat.mul_le_mul_right (a z) hg
  rw [quot] at hlow
  have he := Nat.mul_le_mul (Nat.le_trans hb (Nat.mul_le_mul_left _ hc))
    (Nat.le_trans (term_mono (by omega : d≤2*z)) hlow)
  rw [quot] at he
  have hf := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans (term_mono hy') he))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [quot]
  apply Nat.le_trans hf
  rw [show 4=2+2 by decide,Nat.pow_add,Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_wide_last
