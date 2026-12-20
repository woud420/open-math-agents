import A211384Track22FiniteSquareExplicit

/-!
# Growth approaching the cube at prime-square unit steps

For p+1=2q let X=a(p), K=Q₂(q−1), G=a(q)−a(q−1). At a unit step
A=a(p²) we have X³ < (KG)³ A. Repeated doublings absorb any fixed
power of K for sufficiently large p, leaving the earlier increase G.
No restriction on the prime factors of the sequence terms is needed.
-/
namespace A211384Rounding

variable {p q m r k n i j x y z u v b e : Nat}

private theorem cube_form (hp : 3≤p) (ht : Nat.Prime p)
    (hh : a (p*p)=a (p*p-1)+1) :
    ∃ b, a (p*p)=a p*(a (p-1)*b+1) ∧ a (p*p-1)=a (p-1)*(a p*b+1) := by
  have hs := prime_step (prime_iff.mpr ht) hp
  have h₀ := lt_index (by omega : 1<p) (by omega : 0<p)
  have h₁ := gap h₀.le
  have h₂ : p-1∣p*p-1 := ⟨p+1,by rw [Nat.mul_add,Nat.mul_one,
    Nat.mul_sub_right_distrib,Nat.one_mul]; omega⟩
  have h₃ : (a p).Coprime (a (p-1)) := by rw [hs];simp
  have h₄ := h₃.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub (divides (Nat.dvd_mul_left p p)) (Nat.dvd_refl _))
    (show a (p-1)∣a (p*p)-a p by
      rw [hh,hs,Nat.add_sub_add_right];exact Nat.dvd_sub (divides h₂) (Nat.dvd_refl _))
  obtain ⟨b,hb⟩ := h₄
  exact ⟨b,by rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←hb];omega,
    by rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,←Nat.mul_assoc,←hb];omega⟩

private theorem cube_small_remainder (hk : x+z=k*e) (hx : y+1=x)
    (he : e∣y*(x*b+1)) (hz : 1<z) (hb : 0<b) :
    e≤(z+1)*(z*b-1) := by
  have h₀ : x+z ≡ 0 [MOD e] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [hk];exact Nat.dvd_mul_left ..)
  have h₁ : y+(z+1) ≡ 0 [MOD e] := by
    rw [show y+(z+1)=x+z by omega];exact h₀
  have h₂ := Nat.le_mul_of_pos_right z hb
  have h₃ : (x*b+1)+(z*b-1) ≡ 0 [MOD e] := by
    rw [show x*b+1+(z*b-1)=(x+z)*b by rw [Nat.add_mul];omega]
    simpa using h₀.mul_right b
  have h₄ := h₃.mul_left y
  rw [Nat.mul_add,Nat.mul_zero] at h₄
  have h₅ := Nat.ModEq.add_left_cancel (Nat.modEq_zero_iff_dvd.mpr he)
    (show y*(x*b+1)+y*(z*b-1) ≡ 0+0 [MOD e] from h₄)
  have h₆ := h₁.mul_right (z*b-1)
  rw [Nat.add_mul,Nat.zero_mul] at h₆
  have h₇ := Nat.ModEq.add_left_cancel h₅
    (show y*(z*b-1)+(z+1)*(z*b-1) ≡ 0+0 [MOD e] from h₆)
  exact Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.modEq_zero_iff_dvd.mp h₇)

private theorem cube_price (hk : x+z=k*e) (hx : y+1=x)
    (he : e∣y*(x*b+1)) (hz : 1<z) (hb : 0<b) (hy : 0<y)
    (hh : k≤z+1) : x^2 < (z+1)^3*(y*b+1) := by
  have h₁ := Nat.mul_le_mul hh (cube_small_remainder hk hx he hz hb)
  have h₂ : x < (z+1)^2*(z*b) := by
    have h := Nat.mul_le_mul_left (z+1) (Nat.mul_le_mul_left (z+1) (Nat.sub_le (z*b) 1))
    rw [←hk] at h₁
    rw [Nat.pow_two,Nat.mul_assoc]
    omega
  by_cases hs : z≤y
  · have h₇ : x*x < (z+1)^2*(z*b)*x := Nat.mul_lt_mul_of_pos_right h₂ (by omega)
    rw [←Nat.pow_two] at h₇
    apply Nat.lt_of_lt_of_le h₇
    have hi : z*x≤(z+1)*y := by
      rw [←hx,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul];omega
    have hp := Nat.mul_le_mul_left ((z+1)^2*b) hi
    rw [show (z+1)^2*(z*b)*x=(z+1)^2*b*(z*x) by ac_rfl,Nat.pow_succ (z+1) 2]
    exact Nat.le_trans hp (by
      rw [show (z+1)^2*b*((z+1)*y)=(z+1)^2*(z+1)*(y*b) by ac_rfl]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hv := Nat.pow_lt_pow_left (by omega : x<z+1) (by decide : 2≠0)
  have ht := Nat.pow_le_pow_right (by omega : 0<z+1) (by decide : 2≤3)
  exact Nat.lt_of_lt_of_le hv (Nat.le_trans ht
    (Nat.le_mul_of_pos_right _ (by omega : 0<y*b+1)))

theorem square_cube (hp : 3≤p) (ht : Nat.Prime p) (he : p+1=2*q)
    (hk : 2<Q 2 (q-1)) (hh : a (p*p)=a (p*p-1)+1) :
    a p^3 < (Q 2 (q-1)*(a q-a (q-1)))^3*a (p*p) := by
  obtain ⟨b,h₁,h₂⟩ := cube_form hp ht hh
  have h₀ := lt_index (by omega : 1<p) (by omega : 0<p)
  have hb : 0<b := by
    by_contra! h
    rw [show b=0 by omega,Nat.mul_zero,Nat.zero_add,Nat.mul_one] at h₁
    have := gap h₀.le
    omega
  have h₃ : p*p-1=(p-1)*(p+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_sub_right_distrib,Nat.one_mul];omega
  have h₄ : q∣p*p-1 := by
    rw [h₃,he]
    exact Nat.dvd_trans (Nat.dvd_mul_left q 2) (Nat.dvd_mul_left ..)
  have h₅ := divides h₄
  rw [h₂] at h₅
  have h₆ := prime_step (prime_iff.mpr ht) hp
  have h₇ := Nat.le_mul_of_pos_right (Q 2 (q-1))
    (by have := gap (by omega : q-1≤q);omega : 0<a q-a (q-1))
  let z := Q 2 (q-1)*(a q-a (q-1))-1
  have h₈ : z+1=Q 2 (q-1)*(a q-a (q-1)) := by unfold z;omega
  have h₉ : a p+z=Q 2 (q-1)*a q := by
    rw [Nat.mul_sub_left_distrib,quot,show 2*(q-1)=p-1 by omega] at h₈
    rw [Nat.mul_sub_left_distrib,quot,show 2*(q-1)=p-1 by omega] at h₇
    omega
  have h₁₀ := cube_price h₉ h₆.symm h₅ (by omega) hb
    (positive (by omega)) (by omega)
  have h₁₁ := Nat.mul_lt_mul_of_pos_left h₁₀ (positive (by omega : 0<p))
  rw [Nat.mul_left_comm (a p) ((z+1)^3),h₈,←h₁] at h₁₁
  rw [Nat.pow_succ' (m:=a p) (n:=2)]
  exact h₁₁

private theorem cube_gain (hp : 193≤p) (he : p+1=2*q)
    (h : Prior (p*p)) (hr : 2^(r+1)≤p) :
    Q 2 (q-1)^r*a p < a (p*p) := by
  let j := q-1
  have hj : 2*j=p-1 := by unfold j;omega
  have h₀ := lt_index (by omega : 1<p) (by omega : 0<p)
  have h₁ : (2^r*(3+1)-1)*j < p*p := by
    rw [Nat.pow_succ] at hr
    have hv := Nat.mul_le_mul_right j (show 2^r*(3+1)-1≤2*p by omega)
    rw [Nat.mul_comm 2 p,Nat.mul_assoc,hj,Nat.mul_sub_left_distrib p p,Nat.mul_one] at hv
    omega
  have h₂ := h.odd_doublings (by omega : 1<j) (by decide : 0<3) (by decide) h₁
  have h₃ := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : p≤3*j))) h₂
  have := gap h₁.le
  change Q 2 j^r*a p < a (p*p)
  omega

theorem prior_square_cube (hp : 193≤p) (ht : Nat.Prime p) (he : p+1=2*q)
    (h : Prior (p*p)) (hh : a (p*p)=a (p*p-1)+1) (hr : 2^(3*r+1)≤p) :
    a p^(3*r+1) < (a q-a (q-1))^(3*r)*a (p*p)^(r+1) := by
  have h₀ := lt_index (by omega : 1<p) (by omega : 0<p)
  have h₁ := h.pack_thirtySeven (by omega : 96≤q-1) (by omega)
  have h₂ := Nat.pow_le_pow_left (Nat.le_of_lt (square_cube (by omega)
    ht he (by omega) hh)) r
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at h₂
  have h₃ := cube_gain hp he h hr
  have hh' := Nat.pow_pos (positive (Nat.mul_pos (by omega : 0<p) (by omega : 0<p))) (n:=r)
  have hg := Nat.pow_pos (by have := gap (by omega : q-1≤q);omega : 0<a q-a (q-1)) (n:=3*r)
  rw [Nat.pow_succ (a p)]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h₂)
  rw [Nat.pow_succ (a (p*p))]
  rw [show Q 2 (q-1)^(3*r)*(a q-a (q-1))^(3*r)*a (p*p)^r*a p =
    ((a q-a (q-1))^(3*r)*a (p*p)^r)*(Q 2 (q-1)^(3*r)*a p) by ac_rfl,
    ←Nat.mul_assoc _ _ (a (p*p))]
  exact Nat.mul_lt_mul_of_pos_left h₃ (Nat.mul_pos hg hh')

theorem prior_pair_cube (hp : 193≤p) (ht : Nat.Prime p) (hq : Nat.Prime q) (he : p+1=2*q)
    (h : Prior (p*p)) (hh : a (p*p)=a (p*p-1)+1) (hr : 2^(3*r+1)≤p) :
    a p^(3*r+1) < a (p*p)^(r+1) := by
  have h₁ := prime_step (prime_iff.mpr hq) (by omega)
  have h₂ := prior_square_cube hp ht he h hh hr
  rwa [h₁,Nat.add_sub_cancel_left,Nat.one_pow,Nat.one_mul] at h₂

end A211384Rounding
#print axioms A211384Rounding.square_cube
#print axioms A211384Rounding.prior_square_cube
#print axioms A211384Rounding.prior_pair_cube
