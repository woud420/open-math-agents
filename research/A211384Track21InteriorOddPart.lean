import A211384Track21InteriorPlateau
import A211384Aligned20Factors

/-!
# The odd part of l cannot exceed the dyadic part

When l=cb with b odd, first multiply l+2 by b². Then multiply
twice by c, rounding up to an odd base before each of these steps.
The total rounding cost c²+c has to exceed l.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

variable {b c : ℕ}

private theorem product_bound (he : ¬Decrease n) (hd : 2≤d)
    (hx : 0< x) (hy : 0< y) (ho : ¬2∣x ∨ ¬2∣y)
    (ht : x*y*d< n) :
    mult x d*mult y d ≤ mult (x*y) d := by
  apply Nat.le_of_mul_le_mul_right _ (pos _ (show 0< d by omega))
  rw [mul_assoc,←mult_eq,←mult_eq,mul_assoc,mult_eq x (y*d)]
  exact Nat.mul_le_mul_right _ (mono_product he hx hd hy ho ht)

private theorem round_product (he : ¬Decrease n) (hd : 2≤d)
    (hc : 0< c) (hx : 2∣x) (ht : c*(x+1)*d< n) :
    mult c d*mult x d ≤ mult (c*(x+1)) d := by
  have h₀ : mult x d ≤ mult (x+1) d := (mult_increasing (by omega : 0< d)).monotone (Nat.le_succ x)
  exact (Nat.mul_le_mul_left _ h₀).trans (product_bound he hd hc (by omega) (.inr (by omega)) ht)

theorem rounded_double (he : ¬Decrease n) (hd : 2≤d)
    (hc : 0< c) (hc' : 2∣c) (hb : ¬2∣b) (hx : 2∣x) (hx₀ : 0< x)
    (ht : c*(c*(b*(b*x)+1)+1)*d< n) :
    (mult b d*mult c d)^2 * mult x d ≤ mult (c*(c*(b*(b*x)+1)+1)) d := by
  have hb₀ : 0< b := by omega
  have h₀ := (Nat.mul_le_mul_right d ((Nat.le_succ _).trans
    (Nat.le_mul_of_pos_left _ hc))).trans_lt ht
  have h₁ := (Nat.mul_le_mul_right d ((Nat.le_succ _).trans
    (Nat.le_mul_of_pos_left _ hc))).trans_lt h₀
  have h₂ := (Nat.mul_le_mul_right d (Nat.le_mul_of_pos_left _ hb₀)).trans_lt h₁
  have h₃ := product_bound he hd hb₀ hx₀ (.inl hb) h₂
  have h₄ := (Nat.mul_le_mul_left _ h₃).trans
    (product_bound he hd hb₀ (Nat.mul_pos hb₀ hx₀) (.inl hb) h₁)
  have h₅ := (Nat.mul_le_mul_left _ h₄).trans
    (round_product he hd hc (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hx _) _) h₀)
  have h₆ := (Nat.mul_le_mul_left _ h₅).trans (round_product he hd hc (dvd_mul_of_dvd_left hc' _) ht)
  exact le_trans (le_of_eq (by ring)) h₆

theorem odd_part_bound (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*d) (ho : ¬2∣l+1) (hc : c*b=l) (hb : ¬2∣b) :
    b≤c := by
  obtain ⟨hd,hm,g,hg,_⟩ := reduced_width h he ht ho (fun _ _ hu => hu)
  have f := width_start h he
  rw [ht] at f
  have hl := g.height
  have hc₀ := Nat.pos_of_mul_pos_right (show 0< c*b by omega)
  have hc' : 2∣c := (Nat.prime_two.dvd_mul.mp (show 2∣c*b by omega)).resolve_right hb
  have hv := hl.trans ((mult_lower (show 0< d by omega) l).trans_eq g.low)
  have hf : mult b d*mult c d=V := by
    rw [hg b (.inl (by rw [←hc];exact dvd_mul_left ..)),
      hg c (.inl (by rw [←hc];exact dvd_mul_right ..))]
    obtain ⟨h₀,h₁,_,h₂⟩ := h.flat_factors he hc hb
    rw [←h₀,←h₁,h₂]
  by_contra! hbc
  let z := c*(c*(b*(b*(l+2))+1)+1)
  have hz : z≤l*((l+1)*(l+1)) := by
    have h₀ : z+l=l*((l+1)*(l+1))+c*(c+1) := by unfold z;rw [←hc];ring
    have h₁ := Nat.mul_le_mul_left c (show c+1≤b from hbc)
    rw [hc] at h₁
    omega
  have hn := f.top
  rw [mul_assoc,←mul_assoc (l+1)] at hn
  have h₀ := rounded_double he g.width hc₀ hc' hb (show 2∣l+2 by omega)
    (by omega) ((Nat.mul_le_mul_right d hz).trans_lt (by rw [mul_assoc l];exact hn))
  have h₁ : mult z d ≤ mult (l*((l+1)*(l+1))) d := (mult_increasing (show 0< d by omega)).monotone hz
  have h₂ := Nat.mul_le_mul_right (a d) (h₀.trans h₁)
  rw [hf,←mult_eq,mul_assoc l,mul_assoc (l+1),mult_eq l,f.across,
    mult_eq (l+1),f.high,mult_eq (l+1),g.high] at h₂
  have h₃ := Nat.mul_le_mul_left (V^2) (even_spacing g ho (by omega))
  have h₄ : V*((V+1)*((V+1)*a d)) < V^2*mult (l+2) d*a d := by
    rw [←mul_assoc (V+1),←mul_assoc V]
    exact Nat.mul_lt_mul_of_pos_right ((show V*((V+1)*(V+1))<V^2*(V+3) by nlinarith).trans_le h₃)
      (pos _ (by omega))
  exact h₄.not_ge h₂

end A211384Track20
#print axioms A211384Track20.rounded_double
#print axioms A211384Track20.odd_part_bound
