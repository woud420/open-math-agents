import A211384Track20WidthKeep

/-!
# A square of the odd upper cofactor forces a prior decrease

With k = l+1, the odd factor j = k(k+1)+1 gives lj = k³−1.
At base d the quotient for k+1 strictly exceeds that for l and
both are multiples of the large doubling quotient. After multiplying
by k and then l, this excess cannot fit below the term at k³d.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


theorem even_spacing (g : ExactWidth n l V d) (ho : ¬2∣l+1)
    (hb : 3≤ mult 2 d) :
    V+3≤ mult (l+2) d := by
  have hd := g.width
  have hd' : 0< d := by omega
  have h₀ : mult l d< mult (l+2) d := mult_increasing hd' (by omega)
  have h₁ (y : ℕ) (hy : 2∣y) : mult 2 d∣mult y d := by
    apply Nat.dvd_of_mul_dvd_mul_right (pos _ hd')
    rw [←mult_eq,←mult_eq]
    exact term_dvd (Nat.mul_dvd_mul_right hy d)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₀) (Nat.dvd_sub
    (h₁ (l+2) (by omega)) (h₁ l (by omega)))
  rw [g.low] at h₀ this
  omega

theorem square_spacing (he : ¬Decrease n) (g : ExactWidth n l V d)
    (ho : ¬2∣l+1) (hb : 3≤ mult 2 d)
    (ht : (l+1)^3*d< n) : (V+1)^3*a d < a ((l+1)^3*d) := by
  let j := (l+1)*(l+2)+1
  have hl := g.height
  have hd := g.width
  have hv := hl.trans ((mult_lower (show 0< d by omega) l).trans_eq g.low)
  have h₀ : l*j+1=(l+1)^3 := by unfold j;ring
  have h₁ : ¬2∣j := by
    have h₂ := dvd_mul_of_dvd_right (show 2∣l+2 by omega) (l+1)
    unfold j
    omega
  have hj : 0< j := by unfold j;omega
  have h₃ := Nat.mul_lt_mul_of_pos_right (show l*j<(l+1)^3 by omega) (show 0< d by omega)
  have h₄ := mono_product he (by omega : 0< l) hd hj (.inr h₁) (h₃.trans ht)
  rw [g.low] at h₄
  have h₅ := increasing h₃
  rw [mul_assoc l,mult_eq l] at h₅
  have h₆ := (Nat.mul_le_mul_right _ h₄).trans_lt h₅
  have h₇ : (l+1)*(l+2)*d< j*d := Nat.mul_lt_mul_of_pos_right
    (Nat.lt_succ_self _) (by omega)
  have h₈ := mono_product he (by omega : 0< l+1) hd (by omega : 0< l+2) (.inl ho)
    (h₇.trans_le ((Nat.le_mul_of_pos_left (j*d) (by omega : 0< l)).trans
      (by rw [←mul_assoc];exact (h₃.trans ht).le)))
  rw [g.high] at h₈
  have h₉ := increasing h₇
  rw [mul_assoc (l+1),mult_eq (l+1)] at h₉
  have h₁₀ := (Nat.mul_le_mul_right _ h₈).trans h₉.le
  rw [mult_eq (l+2)] at h₁₀
  have h₁₁ := Nat.mul_le_mul_left (V+1) (Nat.mul_le_mul_right (a d) (even_spacing g ho hb))
  have h₁₂ := Nat.mul_le_mul_left V (h₁₁.trans h₁₀)
  rw [←mul_assoc (V+1),←mul_assoc V] at h₁₂
  have hh : (V+1)^3≤V*((V+1)*(V+3)) := by
    have := Nat.mul_le_mul_left (V+1) (show (V+1)^2≤V*(V+3) by nlinarith)
    nlinarith only [this]
  exact ((Nat.mul_le_mul_right _ hh).trans h₁₂).trans_lt h₆

theorem square_excluded (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l+1) : ¬(l+1)^2∣q-p := by
  rintro ⟨d,hd⟩
  have hs : ¬2∣(l+1)^2 := fun h => ho (Nat.prime_two.dvd_of_dvd_pow h)
  obtain ⟨_,hb,g,_⟩ := reduced_width h he hd hs (fun _ hr hu => hr.dvd_of_dvd_pow hu)
  rw [sq,mul_assoc] at hd
  obtain ⟨_,_,g',_⟩ := reduced_width h he hd ho (fun _ _ hu => hu)
  have f := width_start h he
  rw [hd] at f
  have ht : (l+1)^3*d< n := by
    have hl := f.height
    rw [pow_succ',sq,mul_assoc,mul_assoc]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0< l)).trans_lt (by rw [←mul_assoc];exact f.top)
  have hh := square_spacing he g ho (by omega) ht
  rw [pow_succ' (l+1),sq (l+1),mul_assoc,mul_assoc,mult_eq (l+1),f.high,
    mult_eq (l+1),g'.high,mult_eq (l+1),g.high] at hh
  exact hh.ne (by ring)

end A211384Track20
#print axioms A211384Track20.even_spacing
#print axioms A211384Track20.square_spacing
#print axioms A211384Track20.square_excluded
