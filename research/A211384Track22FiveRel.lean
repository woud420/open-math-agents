import A211384Track22FiveSeparation

/-!
# Close factors and their complementary factors modulo three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem FiveRules.no_three (h : FiveRules n b y t) (hd : x∣y) : ¬3∣x :=
  fun hv => by have := Nat.dvd_trans hv hd;have := h.one;omega

theorem FiveRules.pair_residues (h : FiveRules n b y t) (hp : t≤p) (hq : p<q)
    (hl : q≤6*p) (he : q≠3*p) (hu : t≤u) (hv : t≤v)
    (hy : y=u*v*(p*q)) :
    u%3=1 ∧ v%3=1 ∧ p%3=2 ∧ q%3=2 := by
  have hh := h.large
  have hi : u*v*q<y := by
    rw [hy,show u*v*(p*q)=p*(u*v*q) by ac_rfl]
    exact lt_index (by omega) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have h₁ : u*q≤u*v*q := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  have h₂ : v*q≤u*v*q := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
  have h₃ : u≤u*v := Nat.le_mul_of_pos_right _ (by omega)
  have h₄ := h.no_third (p:=p) (q:=q) (u:=u) ⟨v*q,by rw [hy];ac_rfl⟩ ⟨v*p,by rw [hy];ac_rfl⟩
    (by omega) (by omega) hp hq hl he
  have h₅ := h.no_third (p:=p) (q:=q) (u:=v) ⟨u*q,by rw [hy];ac_rfl⟩ ⟨u*p,by rw [hy];ac_rfl⟩
    (by omega) (by omega) hp hq hl he
  have h₆ := h.no_third (p:=p) (q:=q) (u:=u*v) ⟨q,by rw [hy];ac_rfl⟩ ⟨p,by rw [hy];ac_rfl⟩
    hi (by omega) hp hq hl he
  obtain ⟨ha,hb,hc⟩ := five_force_residues (h.no_three (x:=u) ⟨v*(p*q),by rw [hy];ac_rfl⟩)
    (h.no_three (x:=v) ⟨u*(p*q),by rw [hy];ac_rfl⟩) (h.no_three (x:=q) ⟨u*v*p,by rw [hy];ac_rfl⟩)
    h₄ h₅ h₆
  have hd : y%3=1 := by have := h.one;omega
  rw [hy,Nat.mul_mod,Nat.mul_mod u v,Nat.mul_mod p q,ha,hb,hc] at hd
  refine ⟨ha,hb,?_,hc⟩
  have hx := Nat.mod_lt p (by decide : 0<3)
  rcases (show p%3=0 ∨ p%3=1 ∨ p%3=2 by omega) with hr|hr|hr
  · rw [hr] at hd;exact False.elim ((by decide : ¬(1*1%3*(0*2%3)%3=1)) hd)
  · rw [hr] at hd;exact False.elim ((by decide : ¬(1*1%3*(1*2%3)%3=1)) hd)
  exact hr

theorem FiveRules.close (h : FiveRules n b y t) (hp : t≤p) (hq : p<q)
    (hl : q≤6*p) (he : q≠3*p) (hr : t≤r) (hs : t≤s) (hu : t≤u)
    (hy : y=p*(q*(r*(s*u)))) : p%3=2 ∧ q%3=2 ∧ r%3=1 ∧ s%3=1 ∧ u%3=1 := by
  have hh := h.large
  have hv := Nat.le_trans hs (Nat.le_mul_of_pos_right s (by omega : 0<u))
  have hw := Nat.le_trans hr (Nat.le_mul_of_pos_right r (by omega : 0<u))
  have hx := Nat.le_trans hr (Nat.le_mul_of_pos_right r (by omega : 0<s))
  obtain ⟨ha,_,hb,hc⟩ := h.pair_residues hp hq hl he hr hv (by rw [hy];ac_rfl)
  exact ⟨hb,hc,ha,(h.pair_residues hp hq hl he hs hw (by rw [hy];ac_rfl)).1,
    (h.pair_residues hp hq hl he hu hx (by rw [hy];ac_rfl)).1⟩

end A211384Rounding
#print axioms A211384Rounding.FiveRules.no_three
#print axioms A211384Rounding.FiveRules.pair_residues
#print axioms A211384Rounding.FiveRules.close
