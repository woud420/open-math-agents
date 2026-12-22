import A211384Track22FinitePowerProductOne

/-!
# Across both drops the complementary quotients rise

Given ux=V and vy=V−1 with 1<v<u, one has
x<v(y−x)+2. At the next point wz=V with 1<w<v
we have y+1 ≤ w(z−y). In particular x<y<z.
-/

namespace A211384Rounding.PowerLoss

variable {p j c S L R u v w x y z : ℕ}

theorem cube_other_prices (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+1)
    (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hd : a (cyclo p)=a (p*(p+1))+1)
    (hc : c*j=p-1) (hm : 1<c) (hj : 1<j)
    (hx : Q j (p^2)=x) (hy : Q j (p*(p+1))=y) (hz : Q j (cyclo p)=z) :
    x < y ∧ y < z ∧ x ∣ a p-1 ∧ y ∣ a p-2 ∧ z ∣ a p-1 ∧
    y*(x-1) ≤ (a p-2)*(y-x) ∧ z*(y+1) ≤ (a p-1)*(z-y) := by
  let u := Q c (j*p^2)
  let v := Q c (j*(p*(p+1)))
  let w := Q c (j*cyclo p)
  have h₁ := Nat.pow_pos hp.pos (n:=2)
  have h₂ := Nat.mul_pos hp.pos (show 0<p+1 by omega)
  have h₃ : 0<cyclo p := by unfold cyclo;omega
  obtain ⟨hv,hu',_,_,_,_,_⟩ := cube_two_falls hp hl ht hu hn hd hc hm hj rfl rfl rfl
  change w<v at hv
  change v<u at hu'
  have hx' := scaled_gt_one hj h₁
  have hz' := scaled_gt_one hm (Nat.mul_pos (by omega : 0<j) h₃)
  have hh := above hp.one_lt
  have h₄ := near_prev hp hl ht (by omega) hu
  have h₅ := prime_step (prime_iff.mpr hp) (by omega)
  have hx₀ : u*x=a p-1 := by
    unfold u
    rw [←hx,row_factor hc h₁]
    apply Nat.eq_of_mul_eq_mul_right (positive h₁)
    rw [quot,h₄,h₅,Nat.add_sub_cancel]
  obtain ⟨B,hB⟩ := divides (dvd_pow_self p (by decide : 2 ≠ 0))
  obtain ⟨Z,hZ⟩ := divides (Nat.dvd_mul_right p (p+1))
  obtain ⟨J,hJ⟩ := Nat.exists_eq_add_of_le (term_mono (Nat.sub_le (p^2) 1))
  obtain ⟨_,_,_,_,hb,hv',_⟩ := cube_prime_price hp hl ht (by omega) hu hn hd hB hZ hJ
  have hy₀ : v*y=a p-2 := by unfold v;rw [←hy,row_factor hc h₂];omega
  have hz₀ : w*z=a p-1 := by unfold w;rw [←hz,row_factor hc h₃];omega
  have h₆ := Nat.mul_le_mul_right x hu'
  rw [Nat.succ_mul] at h₆
  have h₇ : x < y := Nat.lt_of_mul_lt_mul_left (by omega : v*x<v*y)
  have h₈ : x-1 ≤ v*(y-x) := by rw [Nat.mul_sub];omega
  obtain ⟨_,h₉,h₁₀,_⟩ := opposite_bill (by decide : 0<1) hz' hv.le
    (by omega : v*y+1=w*z) hz₀
  refine ⟨h₇,h₉,by rw [←hx₀];exact Nat.dvd_mul_left ..,by rw [←hy₀];exact Nat.dvd_mul_left ..,
    by rw [←hz₀];exact Nat.dvd_mul_left ..,?_,?_⟩
  · rw [←hy₀,Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ h₈
  · rw [←hz₀,Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ h₁₀

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_other_prices
