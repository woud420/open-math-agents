import A211384Track21InteriorWide

/-!
# A bound for the lower cofactor at large widths

Put t=q−p. A multiple of i just beyond (l+1)t can be
multiplied by l−4 while remaining below the top of the grid.
An odd multiple of five million starts at lt or just beyond.
Comparing their images bounds the distance of t from 2500000.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

set_option exponentiation.threshold 3000

theorem wide_upper (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : 5≤l) (ho : ¬2∣l) (hi : 1< i) (hc : i≤4*(q-p)) :
    mult (l-4) i ≤ V := by
  let j := (l+1)*(q-p)/i + 1
  have hj : 0< j := Nat.succ_pos _
  have ha : (l+1)*(q-p)<j*i := by
    by_contra! hh
    have h₁ := (Nat.le_div_iff_mul_le (show 0< i by omega)).mpr hh
    unfold j at h₁
    omega
  have hb : j*i≤(l+5)*(q-p) := by
    unfold j
    rw [Nat.succ_mul,show l+5=l+1+4 by omega,add_mul (l+1) 4]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) hc
  have ht : (l-4)*(j*i)≤l*((l+1)*(q-p)) := by
    refine (Nat.mul_le_mul_left _ hb).trans ?_
    rw [←mul_assoc,←mul_assoc]
    apply Nat.mul_le_mul_right
    rw [Nat.sub_mul,mul_add,mul_add,mul_add]
    omega
  have hm := mono_product he (by omega : 0< l-4) hi hj (.inl (by omega))
    (by rw [mul_assoc];exact ht.trans_lt (by rw [←mul_assoc];exact (width_start h he).top))
  have hn := increasing.monotone ht
  rw [mult_eq (l-4),mult_eq l,(width_start h he).across] at hn
  apply hm.trans
  apply Nat.le_of_mul_le_mul_right _
    (pos _ (Nat.mul_pos (Nat.succ_pos l) (Nat.sub_pos_of_lt h.order)))
  exact (Nat.mul_le_mul_left _ (increasing.monotone ha.le)).trans hn

theorem wide_anchor_clash (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : 5≤l) (ho : ¬2∣l) (hi : 1< i) (hc : i≤4*(q-p))
    (hcap : a i≤2^840*a (q-p))
    (hj : 0< j) (hj' : ¬2∣j)
    (ha : l*(q-p)≤j*5000000) (hb : 2*(j*5000000)≤(l-4)*i) : False := by
  have hu := wide_upper h he hl ho hi hc
  have ht : (l-4)*i<n := by
    have h₀ := Nat.mul_le_mul_left (l-4) hc
    rw [←mul_assoc] at h₀
    exact h₀.trans_lt ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : l-4≤l)
      (by omega : 4≤l+1))).trans_lt (width_start h he).top)
  have h₁ := five_anchor.trans_le (mono_product he (by decide : 0<2)
    (by decide : 1<5000000) hj (.inr hj') (by rw [mul_assoc];exact hb.trans_lt ht))
  have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (pos _ (Nat.mul_pos hj (by decide : 0<5000000)))
  rw [←mult_eq] at h₂
  have h₃ := ((Nat.mul_le_mul_left _ (increasing.monotone ha)).trans_lt h₂).trans_le
    (increasing.monotone hb)
  rw [mult_eq l,(width_start h he).low,mult_eq (l-4),mul_left_comm] at h₃
  exact h₃.not_ge (Nat.mul_le_mul hu hcap)

theorem wide_odd_bound (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) : (5000000-2*(q-p))*l<40000000 ∨ l≤44 := by
  by_cases hl : l≤44
  · exact .inr hl
  left
  have hs := odd_width_far h he
  have ho : ¬2∣l := fun hh => ht.not_gt (even_far h he hh)
  obtain ⟨i,hi,hc,hu,hb,hcap⟩ := five_choices hs.le
  obtain ⟨j,hj,hj',ha,hd⟩ := odd_round (by decide : 0<5000000) (l*(q-p))
  by_contra! hw
  have h₀ : 2*(q-p)*l+40000000≤ i*l := by
    rcases hb with hb|rfl
    · have h₁ := Nat.mul_le_mul_right l hb
      rw [add_mul] at h₁
      omega
    rw [Nat.sub_mul] at hw
    omega
  apply wide_anchor_clash h he (by omega) ho (by omega) hc hcap hj hj' ha
  rw [Nat.sub_mul,mul_comm l i]
  rw [mul_assoc,mul_comm (q-p) l] at h₀
  omega

end A211384Track20
#print axioms A211384Track20.wide_upper
#print axioms A211384Track20.wide_anchor_clash
#print axioms A211384Track20.wide_odd_bound
