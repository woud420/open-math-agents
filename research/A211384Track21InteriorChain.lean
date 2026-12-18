import A211384Track21InteriorSplit

/-!
# The doubling quotient stays constant at all divisors before the last doubling

The plateau contains l(l+1)+2, twice an odd number when four divides l.
For any 2c dividing l, the two plateau rows give an upper bound on the
doubling quotient at 2cd. Splitting l supplies the reverse inequality
after iterating.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

variable {c : ℕ}

theorem interior_subrow (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*d) (ho : ¬2∣l+1) (hc : 2*c∣l)
    (hi : l*(l+1)+1≤ i) (hj : i≤(l+1)^2) :
    mult 2 (i*(c*d))=mult 2 (c*d) := by
  have hc₀ := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hc h.size)
  have hd := Nat.pos_of_mul_pos_left (show 0<(l+1)*d by rw [←ht];exact Nat.sub_pos_of_lt h.order)
  have hc₁ : c∣l := (dvd_mul_left ..).trans hc
  have h₀ := (interior_plateau h he ht ho hc hi hj).1
  have h₁ := (interior_plateau h he ht ho hc₁ hi hj).1
  have aux (j : ℕ) (hj : 0< j) : mult 2 (c*j)*mult c j=mult (2*c) j := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hj)
    rw [mul_assoc,←mult_eq,←mult_eq,←mult_eq,mul_assoc]
  have h₂ := aux (i*d) (Nat.mul_pos (by omega) hd)
  rw [h₀,h₁,←aux d hd,mul_left_comm c i] at h₂
  exact Nat.eq_of_mul_eq_mul_right (hc₀.trans_le (mult_lower hd c)) h₂

theorem interior_nonincrease (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*d) (ho : ¬2∣l+1) (hl : 2< l) (hc : 2*c∣l) :
    mult 2 (2*(c*d)) ≤ mult 2 (c*d) := by
  have hc₀ := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hc h.size)
  have hcu := Nat.le_of_dvd h.size hc
  have hd := (reduced_width h he ht ho (fun _ _ hu => hu)).1
  have h₀ := interior_four h he ht ho hl
  have h₁ := dvd_mul_of_dvd_left h₀ (l+1)
  let i := l*(l+1)/2+1
  have hi : i*2=l*(l+1)+2 := by unfold i;omega
  have ho' : ¬2∣i := by unfold i;omega
  have hu : i*2≤(l+1)^2 := by rw [hi];nlinarith
  have h₂ := interior_subrow h he ht ho hc (show l*(l+1)+1≤ i*2 by omega) hu
  have f := width_start h he
  rw [ht] at f
  have h₃ : 2*i*(2*(c*d))< n := by
    have hb := Nat.mul_le_mul hcu (Nat.mul_le_mul_right d hu)
    rw [sq,mul_assoc (l+1),←mul_assoc l] at hb
    exact lt_of_eq_of_lt (show 2*i*(2*(c*d))=2*c*(i*2*d) by ring) (hb.trans_lt f.top)
  have h₄ := Nat.le_mul_of_pos_left d hc₀
  rw [mul_assoc i] at h₂
  exact (mono_product he (by decide) (by omega : 1<2*(c*d)) (by omega : 0< i) (.inr ho') h₃).trans_eq h₂

theorem interior_odd_equal (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*d) (ho : ¬2∣l+1) (hc : 2*c∣l) (hr : ¬2∣r)
    (hr₁ : r∣l/2) :
    mult 2 (r*(c*d)) = mult 2 (c*d) := by
  have hc₀ := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hc h.size)
  have hcu := Nat.le_of_dvd h.size hc
  have hd := (reduced_width h he ht ho (fun _ _ hu => hu)).1
  have hl := h.limits.2.1
  have hr₀ : 0< r := by omega
  have hrl := (Nat.le_of_dvd (by omega : 0<l/2) hr₁)
  have hr₂ : r∣l := hr₁.trans ⟨2,by omega⟩
  obtain ⟨u,hu⟩ := hr₂
  let i := u*(l+1)+1
  have hi : i*r=l*(l+1)+r := by unfold i;rw [hu];ring
  have hi₀ : 0< i := Nat.succ_pos _
  have hu₀ : 2∣u := (Nat.prime_two.dvd_mul.mp (show 2∣r*u by omega)).resolve_left hr
  have hoi : ¬2∣i := by have := dvd_mul_of_dvd_left hu₀ (l+1);unfold i;omega
  have hrl₀ : r≤l := by omega
  have hi₁ : i*r≤(l+1)^2 := by rw [hi];nlinarith
  have h₂ := interior_subrow h he ht ho hc (show l*(l+1)+1≤ i*r by omega) hi₁
  have f := width_start h he
  rw [ht] at f
  have h₃ : 2*i*(r*(c*d))< n := by
    have hb := Nat.mul_le_mul hcu (Nat.mul_le_mul_right d hi₁)
    rw [sq,mul_assoc (l+1),←mul_assoc l] at hb
    exact lt_of_eq_of_lt (show 2*i*(r*(c*d))=2*c*(i*r*d) by ring) (hb.trans_lt f.top)
  have h₄ := Nat.le_mul_of_pos_left d hc₀
  have h₅ := Nat.le_mul_of_pos_left (c*d) hr₀
  rw [mul_assoc i] at h₂
  exact le_antisymm ((mono_product he (by decide) (by omega : 1<r*(c*d)) hi₀ (.inr hoi) h₃).trans_eq h₂)
    (mono_product he (by decide) (by omega) hr₀ (.inr hr) (by
      rw [mul_comm 2 i,mul_assoc i] at h₃
      rw [mul_assoc]
      exact (Nat.le_mul_of_pos_left _ hi₀).trans_lt h₃))

theorem interior_binary_mono (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*d) (ho : ¬2∣l+1) (hl : 2< l)
    (hc : 2*(c*x)∣l) :
    mult 2 (x*(c*d)) ≤ mult 2 (c*d) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have hx₀ := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hc h.size))
    have hc₁ : 2*c∣l := (show 2*c∣2*(c*x) by rw [←mul_assoc];exact dvd_mul_right ..).trans hc
    by_cases hx : 2∣x
    · obtain ⟨y,hy⟩ := hx
      have hc₂ : 2*(c*y)∣l := (show 2*(c*y)∣2*(c*x) by rw [hy];exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ (dvd_mul_left ..))).trans hc
      rw [hy,mul_assoc, mul_left_comm y,←mul_assoc c]
      have h₀ := interior_nonincrease h he ht ho hl hc₂
      have h₁ := ih y (by omega) hc₂
      rw [mul_left_comm y,←mul_assoc c] at h₁
      exact h₀.trans h₁
    have hx₁ : x∣l/2 := by
      obtain ⟨y,hy⟩ := hc
      exact ⟨c*y,by rw [hy,mul_assoc 2,Nat.mul_div_cancel_left _ (by decide : 0<2)];ring⟩
    exact (interior_odd_equal h he ht ho hc₁ hx hx₁).le

theorem interior_binary_constant (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*d) (ho : ¬2∣l+1) (hl : 2< l)
    (hc : 2*c∣l) :
    mult 2 (c*d)=mult 2 d := by
  obtain ⟨x,hx⟩ := hc
  have h₀ := interior_binary_mono h he ht ho hl (show 2*(1*c)∣l by rw [one_mul];exact ⟨x,hx⟩)
  rw [one_mul] at h₀
  refine le_antisymm h₀ ?_
  have h₁ := interior_binary_mono h he ht ho hl (show 2*(c*x)∣l by rw [←mul_assoc];exact dvd_of_eq hx.symm)
  rw [mul_left_comm x,←mul_assoc c] at h₁
  have hd := (reduced_width h he ht ho (fun _ _ hu => hu)).1
  have h₂ := interior_split h he ht ho (show 2*(c*x)=l by rw [←mul_assoc];exact hx.symm)
  have h₃ := (interior_last_price h he ht ho hl (show 2*(c*x)=l by rw [←mul_assoc];exact hx.symm)).2
  rw [←h₂] at h₃
  have hp := Nat.pos_of_mul_pos_left (by rw [←mul_assoc,←hx];exact h.size : 0<2*(c*x))
  exact (Nat.eq_of_mul_eq_mul_right (hp.trans_le (mult_lower (show 0< d by omega) _)) h₃).symm.trans_le h₁

end A211384Track20
#print axioms A211384Track20.interior_subrow
#print axioms A211384Track20.interior_nonincrease
#print axioms A211384Track20.interior_odd_equal
#print axioms A211384Track20.interior_binary_mono
#print axioms A211384Track20.interior_binary_constant
