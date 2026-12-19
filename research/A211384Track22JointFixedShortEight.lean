import A211384Track22JointFixedShortFifth

/-!
# An eight-fifths estimate at the lower endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_short_eight (h : Prior n) (hp : 41≤p) (hp' : p≤47)
    (hy : 10000≤y) (hz : 6*y≤z) (hu : 6*z≤p*y) (hn : 2*(p*z)<n)
    (hc : Q 2 y≤b) (hf : Q 2 (p*y)≤b) (hh : Q 2 z≤b) (hg : Q 2 (p*z)≤b) :
    Q p y^8≤b^31*Q p z^5 := by
  let d := (p*y+4)/5
  let e := (p*y+1)/2
  have hd : p*y≤5*d ∧ 5*d≤p*y+4 := by unfold d;omega
  have he : p*y≤2*e ∧ 2*e≤p*y+1 := by unfold e;omega
  have h₁ := Nat.mul_le_mul_right y hp
  have h₂ := Nat.mul_le_mul_right y hp'
  have h₃ := Nat.mul_le_mul_left p hz
  rw [Nat.mul_left_comm] at h₃
  have ha := Nat.mul_le_mul_right (a y) hc
  have hb := Nat.mul_le_mul_right (a (p*y)) hf
  have hv := Nat.mul_le_mul_right (a (p*z)) hg
  rw [quot] at ha hb hv
  have h₄ := h.product (by decide : 0<5) (by decide : 0<5)
    (by omega : 1<d) (.inl (by decide)) (by omega)
  have h₅ := h.product (by decide : 0<2) (by decide : 0<11)
    (by omega : 1<e) (.inr (by decide)) (by omega)
  have h₆ := Nat.mul_le_mul_right (a z) hh
  rw [quot] at h₆
  have h₇ : a d^5≤b^11*(a (p*y)^2*a y^3) := by
    have hk := Nat.pow_le_pow_left (Nat.le_trans (term_mono (by omega : d≤2*z)) h₆) 5
    rw [Nat.mul_pow] at hk
    rw [show 11=5+6 by decide,Nat.pow_add,Nat.mul_assoc]
    exact Nat.le_trans hk (Nat.mul_le_mul_left _ (h.fixed_short_fifth hy h₁ h₂ hz hu (by omega) hc hf hh))
  have h₈ : a (p*y)*a (5*(5*d))≤b*a (p*z)*a e :=
    Nat.le_trans (Nat.mul_le_mul (term_mono he.1) (term_mono (by omega))) (Nat.le_trans h₅
      (Nat.mul_le_mul_right _ (Nat.le_trans (term_mono (by omega)) hv)))
  have h₉ : a (p*y)^3*a z≤b*a (p*z)*a d*(b^3*(a (p*y)*a y)) := by
    have h₉ := h.fixed_half_bound hp hp' hy hz (by omega) (by omega) hc hf hh
    rw [Nat.pow_succ' (m:=a (p*y)),Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.mul_le_mul (term_mono hd.1) (term_mono hd.1)) h₄)))
    rw [←Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₈))
    rw [Nat.mul_right_comm _ (a e),Nat.mul_assoc _ (a e)]
    exact Nat.mul_le_mul_left _ h₉
  have h₁₀ := Nat.pow_le_pow_left h₉ 5
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow (b^3),←Nat.pow_mul b] at h₁₀
  have h₁₁ := Nat.le_trans h₁₀ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₇))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (positive (by omega : 0<y)) (n:=8))
  rw [←Nat.mul_pow,quot]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (positive (by omega : 0<z)) (n:=5))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (positive (by omega : 0<p*y)) (n:=7))
  rw [←Nat.mul_assoc,←Nat.pow_add,show (7+8:Nat)=3*5 by decide,Nat.pow_mul,Nat.mul_right_comm (b^31),
    Nat.mul_assoc _ (Q p z^5),←Nat.mul_pow (Q p z),quot]
  apply Nat.le_trans h₁₁
  rw [Nat.mul_pow,Nat.mul_pow,show 31=5+11+3*5 by decide,Nat.pow_add,Nat.pow_add b 5,
    show 7=2+5 by decide,Nat.pow_add (a (p*y)),show 8=3+5 by decide,Nat.pow_add (a y)]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.le_refl]

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_short_eight
