import A211384Aligned23Scale

/-!
# A saturation obstruction from two intersecting chains of divisors
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth A211384Bit19

theorem mult_split (hp : 0<p) (hs : r=s*c) :
    mult r p=mult s (c*p)*mult c p := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ hp)
  rw [←mult_eq,mul_assoc,←mult_eq,←mult_eq,hs,mul_assoc]

theorem mult_factor (hp : 0<p) (hs : c∣r) : mult c p∣mult r p := by
  obtain ⟨s,hs⟩ := hs
  rw [mul_comm] at hs
  rw [mult_split hp hs]
  exact dvd_mul_left ..

theorem floor_at (h : Aligned n p q l V) (he : V=a l)
    (hd : r∣l) (hx : x*a p≤a (r*p)) (hy : y*a (r*p)≤a (l*p)) :
    a r∣mult r p ∧ mult r p∣a l ∧ x≤ mult r p ∧ y*mult r p≤a l := by
  have hh := h.saturated_divisor he hd
  have hp := pos p h.left.pos
  rw [mult_eq r p] at hx hy
  rw [mult_eq l p,←mul_assoc] at hy
  exact ⟨hh.1,hh.2,Nat.le_of_mul_le_mul_right hx hp,(Nat.le_of_mul_le_mul_right hy hp).trans
    (Nat.le_of_dvd (pos _ h.size) (h.saturated_divisor he (dvd_refl l)).2)⟩

private theorem unique_69 {u : ℕ} (ha : 5572∣u) (hb : u∣183876)
    (hc : 27000≤u) (hd : 2*u≤183876) : u=61292 := by
  obtain ⟨z,hz⟩ := ha
  have hh : z∣33 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5572)
    (show 5572*z∣5572*33 by rw [←hz];exact hb)
  have cert : ∀ i : Fin 17, i.val∣33 → 5≤ i.val → i.val=11 := by decide +kernel
  have hh' : z=11 := cert ⟨z,by omega⟩ hh (show 5≤z by omega)
  omega

private theorem impossible_6 {u : ℕ} (ha : 12∣u) (hb : u∣183876)
    (hc : 140≤u) (hd : 900*u≤183876) : False := by
  have cert : ∀ i : Fin 205, 12∣i.val → i.val∣183876 → 140≤ i.val → False :=
    by decide +kernel
  exact cert ⟨u,by omega⟩ ha hb hc

theorem no_138 (h : Aligned n p q l V) (he : V=a l) : l≠138 := by
  intro hi
  subst l
  have ha : a 69=5572 := by
    rw [←table_eq 69 (by decide) (by decide)]
    decide +kernel
  have hb : a 138=183876 := by
    rw [←table_eq 138 (by decide) (by decide)]
    decide +kernel
  have hp := h.limits.1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.floor_at he (by decide : 69∣138)
    ((four_cubed (by omega : 600≤p)).trans (increasing.monotone (by omega)))
    (y:=2) (by
      conv_rhs => rw [show 138*p=2*(69*p) by omega,mult_eq 2 (69*p)]
      exact Nat.mul_le_mul_right _ (mult_lower (by omega : 0<69*p) _))
  rw [ha] at h₁
  rw [hb] at h₂ h₄
  have hh₁ := mult_factor h.left.pos (by decide : 3∣69)
  rw [unique_69 h₁ h₂ h₃ h₄] at hh₁
  have hh₂ := (h.saturated_divisor he (by decide : 3∣138)).1
  rw [show a 3=4 by decide] at hh₂
  have hh₃ := A211384AP19.six (by omega : 155≤p) (by omega : 12*p≤5*(3*p))
  rw [mult_eq] at hh₃
  have hh₄ := Nat.lt_of_mul_lt_mul_right hh₃
  have hh₅ : 28≤ mult 3 p := by
    by_contra! hlow
    have cert : ∀ i : Fin 28, 4∣i.val → i.val∣61292 → 6< i.val → False := by decide +kernel
    exact cert ⟨mult 3 p,hlow⟩ hh₂ hh₁ hh₄
  have h₅ := h.split_binary he (by decide : 0<3) hh₅
    ((eightfold (by omega : 600≤4*(3*p))).trans (increasing.monotone (by omega)))
    (by omega)
  have h₆ := (Nat.mul_le_mul h₅ hh₅).trans_eq (mult_split h.left.pos
    (by decide : 6=2*3)).symm
  obtain ⟨u,v,_,w⟩ := h.floor_at he (by decide : 6∣138) (x:=0) (by simp)
    ((four_squared (by omega : 600≤6*p)).trans (increasing.monotone (by omega)))
  rw [show a 6=12 by decide] at u
  rw [hb] at v w
  exact impossible_6 u v h₆ w

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.mult_split
#print axioms A211384Reflect19.Aligned.mult_factor
#print axioms A211384Reflect19.Aligned.floor_at
#print axioms A211384Reflect19.Aligned.no_138
