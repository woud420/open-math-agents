import A211384Track22FiniteSquareFlatLimit

/-!
# Excluding equal endpoint quotients at any exact power in the short case

For b=pj, e=b+j and p=2j+1, suppose the increase from 2b to p²
is X=a(p). If u=Q₂(b)=Q₂(e), then u≤Q₂(j) since both lower
endpoints are multiples of a(j), and Prior gives the reverse inequality.
Also u a(p−1) divides a(p²−1), hence u divides m when a(p²)=X^m.
The upper bound through the interval now contradicts m<u.
-/
namespace A211384Rounding

variable {p j k n m x y z b e u : Nat}

private theorem flat_binomial (y m : Nat) :
    (y+1)^m ≡ 1+m*y [MOD y*y] := by
  induction m with
  | zero => simp; exact Nat.ModEq.refl _
  | succ m ih =>
    rw [Nat.pow_succ,Nat.succ_mul]
    have h := ih.mul_right (y+1)
    have ht : (1+m*y)*(y+1)=1+(m*y+y)+m*(y*y) := by ring
    rw [ht] at h
    have h₁ := (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left (y*y) m)).add_left (1+(m*y+y))
    rw [Nat.add_zero] at h₁
    exact h.trans h₁

theorem flat_dvd_exponent (hy : 0<y) (hu : u∣y) (hb : u*y∣b)
    (hh : (y+1)^m=b+1) : u∣m := by
  have h₁ := (flat_binomial y m).of_dvd (Nat.mul_dvd_mul_right hu y)
  rw [hh,Nat.add_comm b] at h₁
  have h₂ := (Nat.modEq_zero_iff_dvd.mpr hb).add_left 1
  have h₃ := Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) (h₁.symm.trans h₂)
  exact Nat.dvd_of_mul_dvd_mul_right hy (Nat.modEq_zero_iff_dvd.mp h₃)

theorem prior_square_flat (hp : 193≤p) (ht : Nat.Prime p) (he : p=2*j+1)
    (h : Prior (p*p)) (hh : a (p*p)=a (p*p-1)+1)
    (hs : a (p*(p-1))+a p=a (p*p)) (hu : Q 2 (p*j)=Q 2 (p*j+j)) :
    SquareFlat p j (Q 2 (p*j)) ∧ Q 2 (p*j)=Q 2 j ∧
      Q 2 (p*j)*a (p-1)∣a (p*p-1) := by
  let u := Q 2 (p*j)
  let b := p*j
  let e := p*j+j
  have hb : 2*b=p*(p-1) := by unfold b;rw [Nat.mul_left_comm,show p-1=2*j by omega]
  have h₀ : p*p=2*e+1 := by
    conv => lhs;arg 2;rw [he]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm p 2]
    unfold e
    omega
  have h₁ : p*p-1=2*e := by omega
  have h₂ := Nat.le_mul_of_pos_right p (by omega : 0<j)
  have h₃ : p-1∣e := ⟨j+1,by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_sub_right_distrib,Nat.one_mul]
    unfold e
    omega⟩
  have h₄ : a j∣a e-a b := Nat.dvd_sub (divides (Nat.dvd_add (Nat.dvd_mul_left j p)
    (Nat.dvd_refl _))) (divides (Nat.dvd_mul_left j p))
  have h₅ : a j ≤ a e-a b := by
    have := gap (by unfold b e;omega : b≤e)
    apply Nat.le_of_dvd _ h₄
    unfold b e at *
    omega
  have h₆ := prime_step (prime_iff.mpr ht) (by omega)
  have h₇ : u*a b=a (p*(p-1)) := by unfold u;rw [quot,hb]
  have h₈ : u*a e=a (p*p-1) := by unfold u; rw [hu,quot,h₁]
  have h₉ : u*(a e-a b)=a (p-1) := by rw [Nat.mul_sub,h₇,h₈];omega
  have h₁₀ := Nat.mul_le_mul_left u h₅
  rw [h₉] at h₁₀
  have h₁₁ : u≤Q 2 j := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<j))
    rw [quot,show 2*j=p-1 by omega]
    exact h₁₀
  have h₁₂ : Q 2 j≤u := h.row (by decide : 0<2) (by omega : 0<p)
    (by omega) (.inr (by omega)) (by unfold e at h₀;omega)
  have h₁₃ := h.pack_thirtySeven (by omega : 96≤j) (by unfold e at h₀;omega)
  refine ⟨⟨by omega,by change 3≤u;omega,?_,?_⟩,Nat.le_antisymm h₁₁ h₁₂,?_⟩
  · rw [h₀] at h
    exact h
  · intro i hi hj
    have h₁₄ : p-1<b := by unfold b;omega
    have h₁₅ := gap (show p-1≤b by omega)
    have h₁₆ := Nat.mul_le_mul_left u (term_mono (show b≤ i from hi))
    have h₁₇ := term_mono (Nat.mul_le_mul_left 2 (show i ≤ e from hj))
    have h₁₈ := term_mono (show b ≤ i from hi)
    rw [←quot 2 i,←h₁,←h₈] at h₁₇
    change Q 2 i≤u
    apply Nat.le_of_not_lt
    intro hd
    have h₁₉ := Nat.mul_le_mul_right (a i) (show u+1≤Q 2 i by omega)
    rw [Nat.succ_mul] at h₁₉
    omega
  · rw [←h₈]
    exact Nat.mul_dvd_mul_left _ (divides h₃)

theorem prior_square_flat_excluded (hp : 324≤p) (ht : Nat.Prime p) (he : p=2*j+1)
    (h : Prior (p*p)) (hh : a (p*p)=a (p*p-1)+1)
    (hs : a (p*(p-1))+a p=a (p*p)) (hr : a (p*p)=a p^m) :
    Q 2 (p*j)≠Q 2 (p*j+j) := by
  intro hu
  obtain ⟨hf,hk,hd⟩ := prior_square_flat (by omega) ht he h hh hs hu
  have h₁ := lt_index (by omega : 1<p) (by omega : 0<p)
  have h₂ := h.pack_thirtySeven (by omega : 96≤j) (by omega)
  have h₃ := hf.exponent hp (by omega) he hh hr
  have h₄ : Q 2 (p*j)∣a (p-1) := by
    rw [hk,show p-1=2*j by omega,←quot 2 j]
    exact Nat.dvd_mul_right ..
  have h₅ := flat_dvd_exponent (positive (by omega : 0<p-1)) h₄ hd
    (by rw [←prime_step (prime_iff.mpr ht) (by omega),←hr,hh] : (a (p-1)+1)^m=a (p*p-1)+1)
  have hm : 0<m := by
    by_contra! hv
    rw [show m=0 by omega,Nat.pow_zero] at hr
    have := above (by omega : 1<p*p)
    omega
  exact Nat.not_le_of_lt h₃ (Nat.le_of_dvd hm h₅)

end A211384Rounding
#print axioms A211384Rounding.flat_dvd_exponent
#print axioms A211384Rounding.prior_square_flat
#print axioms A211384Rounding.prior_square_flat_excluded
