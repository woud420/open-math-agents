import A211384Track22FiveRules

/-!
# Separation and residue constraints for products with a common factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem FiveRules.separate (h : FiveRules n b y t)
    (hd : u*p∣y) (he : u*q∣y) (hu : 20≤u) (hp : t≤p) (hl : p<q) :
    2*p<q := by
  have ht := h.large
  have h₁ := Nat.mul_le_mul_left u (by omega : p+1≤q)
  rw [Nat.mul_add,Nat.mul_one] at h₁
  have h₂ := Nat.le_mul_of_pos_left p (by omega : 0<u)
  have ha := h.part hd (by omega)
  have hb := h.part he (by omega)
  exact Nat.lt_of_mul_lt_mul_left (a:=u) (by
    rw [Nat.mul_left_comm]
    exact Nat.lt_of_not_ge fun hv => h.sparse _ _ (by omega) (by omega)
      hv hb.2.1 ha.2.2 hb.2.2)

theorem FiveRules.no_third (h : FiveRules n b y t)
    (hd : u*p∣y) (he : u*q∣y) (hn : u*q<y) (hu : 20≤u) (hp : t≤p)
    (hl : p<q) (hh : q≤6*p) (hi : q≠3*p) : ¬3∣u*q-1 := by
  intro hv
  have ht := h.large
  have hx := h.separate hd he hu hp hl
  have h₁ := Nat.mul_lt_mul_of_pos_left hx (by omega : 0<u)
  have h₂ := Nat.mul_le_mul_left u hh
  rw [Nat.mul_left_comm u 2] at h₁
  rw [Nat.mul_left_comm u 6] at h₂
  have h₃ := Nat.le_mul_of_pos_left p (by omega : 0<u)
  have h₄ := Nat.mul_le_mul_right p hu
  obtain ⟨_,hm,hc⟩ := h.part hd (by omega)
  have hy := h.low.2.1
  have hf := h.before.low_div hv (by decide) (by omega) (by omega)
    (h.back _ he (by omega) hn)
  by_cases hj : q<3*p
  · have := Nat.mul_le_mul_left u (by omega : q+1≤3*p)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm u 3] at this
    exact h.sparse _ _ (by omega) (by omega) (by omega) hm hf hc
  have := Nat.mul_le_mul_left u (by omega : 3*p+1≤q)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm u 3] at this
  exact h.sparse _ _ (by omega) (by omega) (by omega) (by omega) hc hf

variable {s : Nat}

theorem five_force_residues (hp : ¬3∣p) (hq : ¬3∣q) (hs : ¬3∣s)
    (h₁ : ¬3∣p*s-1) (h₂ : ¬3∣q*s-1) (h₃ : ¬3∣p*q*s-1) :
    p%3=1 ∧ q%3=1 ∧ s%3=2 := by
  have ha : (p*s)%3≠1 := by omega
  have hb : (q*s)%3≠1 := by omega
  have hc : (p*q*s)%3≠1 := by omega
  rw [Nat.mul_mod] at ha hb hc
  rw [Nat.mul_mod p q] at hc
  have hu : p%3=1 ∨ p%3=2 := by omega
  have hv : q%3=1 ∨ q%3=2 := by omega
  have hw : s%3=1 ∨ s%3=2 := by omega
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> rcases hw with hw|hw <;>
    rw [hu,hw] at ha <;> rw [hv,hw] at hb <;> rw [hu,hv,hw] at hc <;>
    first | exact False.elim (ha (by decide)) | exact False.elim (hb (by decide)) |
      exact False.elim (hc (by decide)) | omega

end A211384Rounding
#print axioms A211384Rounding.FiveRules.separate
#print axioms A211384Rounding.FiveRules.no_third
#print axioms A211384Rounding.five_force_residues
