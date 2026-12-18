import A211384Aligned24Through461
import A211384Aligned24Further

/-!
# Residue exclusions from common factors of early terms
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth

theorem short_residue (hu : a i+a x=a (i+x)) (hx : x<y)
    (hd : a x<Nat.gcd (a i) (a y)) : i%y+x<y := by
  have hz := Nat.mod_lt i (show 0<y by omega)
  by_contra! hh
  have he : y∣i+(y-i%y) := by
    refine ⟨i/y+1,?_⟩
    have := Nat.mod_add_div i y
    rw [mul_add,mul_one];omega
  have h₁ := increasing (show i< i+(y-i%y) by omega)
  have h₂ := increasing.monotone (show i+(y-i%y)≤ i+x by omega)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁) (Nat.dvd_sub
    ((Nat.gcd_dvd_right (a i) _).trans (term_dvd he)) (Nat.gcd_dvd_left ..))
  omega

theorem table_residue (hu : a i+a x=a (i+x)) (hd : B∣i)
    (hx : x<y) (hy : y≤2500000) (hb : 0<B) (hb' : B≤2500000)
    (ht : table5 x<Nat.gcd (table5 B) (table5 y)) (hx₀ : 0<x) :
    i%y+x<y := by
  rw [table_eq x hx₀ (by omega),table_eq B hb hb',table_eq y (by omega) hy] at ht
  exact short_residue hu hx (ht.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_right _ (pos y (by omega)))
    (Nat.gcd_dvd_gcd_of_dvd_left _ (term_dvd hd))))

def Gain (D x y s : ℕ) : Prop :=
  0<x ∧ x<y ∧ y≤2500000 ∧ y≤x+Nat.gcd D y ∧
  0< s ∧ s≤2500000 ∧ s∣D ∧ table5 x<Nat.gcd (table5 s) (table5 y)

instance gain_decidable (D x y s : ℕ) : Decidable (Gain D x y s) := by
  unfold Gain
  infer_instance

theorem Gain.sound (h : Gain B x y s) (hd : B∣i) (hu : a i+a x=a (i+x)) :
    Nat.lcm B y∣i := by
  obtain ⟨hx₀,hx,hy,hg,hs,hs',hs'',ha⟩ := h
  have h₀ := table_residue hu (hs''.trans hd) hx hy hs hs' ha hx₀
  apply Nat.lcm_dvd hd
  apply Nat.dvd_of_mod_eq_zero
  have h₁ := (Nat.dvd_mod_iff (Nat.gcd_dvd_right B y)).mpr ((Nat.gcd_dvd_left B y).trans hd)
  by_contra! hh
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hh) h₁
  omega

def Restrict (D x y : ℕ) : Prop :=
  0<y ∧ y<x ∧ x≤2500000 ∧ y∣D ∧ table5 x≤2*table5 y

instance restrict_decidable (D x y : ℕ) : Decidable (Restrict D x y) := by
  unfold Restrict
  infer_instance

theorem Restrict.sound (h : Restrict B x y) (hd : B∣i) (hu : a i+a x=a (i+x)) :
    a i+a y=a (i+y) := by
  obtain ⟨hy,hy',hx,hd',hw⟩ := h
  rw [table_eq x (by omega) hx,table_eq y hy (by omega)] at hw
  exact narrow hu hy' (hd'.trans hd) hw

theorem six_interval (h : Aligned n p q l V) (hl : l%3=1) :
    (l+1)*l*6∣(l+1)*(p-1) := by
  have hp := h.left.eq_two_or_odd.resolve_left (by have := h.odd;omega)
  have hq := h.right.eq_two_or_odd.resolve_left (by have := h.odd;have := h.order;omega)
  obtain ⟨h₀,h₁⟩ := h.mod_three (by have := h.limits.1;omega)
  have hs : 6∣q-p := by omega
  rw [h.cofactor.1,←mul_assoc]
  exact Nat.mul_dvd_mul_left _ hs

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.short_residue
#print axioms A211384Reflect19.Aligned.table_residue
#print axioms A211384Reflect19.Aligned.Gain.sound
#print axioms A211384Reflect19.Aligned.Restrict.sound
#print axioms A211384Reflect19.Aligned.six_interval
