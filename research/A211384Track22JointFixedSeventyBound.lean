import A211384Track22JointFixedRangeStep

/-!
# Placing the initial ninefold quotient at the eighth multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_seventy_last (h : Prior n) (hp : 53≤p) (hq : p≤76) (hz : 10000≤z)
    (ht : 2*(p*z)+100≤t) (hn : 2*t<n) (hg : Q 2 z≤b) (hi : Q 2 (p*z)≤b)
    (hj : Q 2 t≤b) :
    Q p z≤b^4*Q 3 ((t+2)/3)^2 := by
  have hs := Nat.mul_le_mul_right z hp
  have hr := Nat.mul_le_mul_right z hq
  let d := (5*(p*z)+291)/192
  have hd : 5*(p*z)+100≤192*d ∧ 192*d≤5*(p*z)+291 := by unfold d;omega
  obtain ⟨y,hy,hy',hz',ha⟩ := h.off_five_five (by omega) ht
    (by omega : 5*(p*z)+100≤24*(9*d)) hn hj
  obtain ⟨j,w,h₄,h₅,h₆,h₇,h₈,h₉⟩ := off_wide_four_fit
    (by omega) (by omega : 2*(p*z)+20≤t) (by omega : 5*(p*z)+100≤24*(8*d))
  have hb := h.fo_compress (by omega : 1<d) (by decide : 0<9) (by decide : 0<8)
    (.inl (by decide)) h₆ (by omega) h₇ (by omega) hi
  have hc := h.fo_compress (by omega : 1<w) (by decide : 0<5) h₄ (.inl (by decide))
    (by omega : (t+2)/3≤j*w) h₉ (by omega : t≤3*((t+2)/3)) hn hj
  have hlow := Nat.mul_le_mul_right (a z) hg
  rw [quot] at hlow
  have he := Nat.mul_le_mul (Nat.le_trans hb (Nat.mul_le_mul_left _ hc))
    (Nat.le_trans (term_mono (by omega : d≤2*z)) hlow)
  rw [quot] at he
  have hf := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans (term_mono hy') he))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [quot]
  apply Nat.le_trans hf
  rw [show 4=2+2 by decide,Nat.pow_add,Nat.pow_two,Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

theorem Prior.fixed_seventy_bound (h : Prior n) (hp : 53≤p) (hq : p≤76) (hz : 10000≤z)
    (ht : 2*(p*z)+100≤t) (hn : 2*(p*t)<n)
    (hg : Q 2 z≤b) (hi : Q 2 (p*z)≤b) (hj : Q 2 t≤b) (hk : Q 2 (p*t)≤b) :
    Q p z^5≤b^26*Q p t^2 := by
  have hs := Nat.mul_le_mul_right z hp
  have hr := Nat.mul_le_mul_right t hp
  have ha := h.fixed_seventy_last hp hq hz ht (by omega) hg hi hj
  have hb := h.off_six_pack (by omega : 10000≤t) (by omega) hj
  have hc := Nat.mul_le_mul_right (a (p*t)) hk
  rw [quot] at hc
  have hd := Nat.le_trans hb (Nat.mul_le_mul_left _ (Nat.le_trans (term_mono (by omega)) hc))
  have he := Nat.pow_le_pow_left hd 2
  have hf := Nat.pow_le_pow_left ha 5
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm 2 5,Nat.pow_mul (Q 3 _)] at hf
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (positive (by omega : 0<t)) (n:=2))
  rw [Nat.mul_assoc (b^26),←Nat.mul_pow,quot]
  apply Nat.le_trans (Nat.mul_le_mul_right _ hf)
  rw [Nat.mul_assoc,←Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ he)
  rw [←Nat.mul_assoc (b^2),←Nat.pow_succ,Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc,←Nat.pow_add]

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_seventy_bound
