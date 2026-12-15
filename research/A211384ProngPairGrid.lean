import A211384ProngPairArith

/-!
# The endpoint equations at any short exact square

For x=gX and Y=ug, if y−x≤Y then y=(g+1)Y and
u=(u−v)(g+1)+2. This does not require the half index to be prime.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem grid_arith {u v g X Y y : ℕ} (hu : 2≤u)
    (hg : 0<g) (h₀ : X=Y+1) (h₁ : Y=u*g)
    (h₂ : Y∣y) (h₃ : g*X<y) (h₄ : y≤g*X+Y)
    (h₅ : v*y=Y*(X+1)) (hne : u≠v) :
    v<u ∧ u=(u-v)*(g+1)+2 ∧ y=(g+1)*Y := by
  have h₆ : 0<Y := by rw [h₁];positivity
  have h₇ := Nat.mul_le_mul_right g hu
  obtain ⟨r,hr⟩ := h₂
  have h₈ : r=g+1 := by
    rw [h₀,mul_add,mul_one,mul_comm g] at h₃ h₄
    have h₉ : g<r := Nat.lt_of_mul_lt_mul_left (show Y*g<Y*r by omega)
    have h₁₀ : r<g+2 := Nat.lt_of_mul_lt_mul_left (show Y*r<Y*(g+2) by
      rw [mul_add];omega)
    omega
  have h₉ : v*(g+1)=u*g+2 := by
    rw [hr,h₈,mul_left_comm] at h₅
    have := Nat.eq_of_mul_eq_mul_left h₆ h₅
    omega
  rw [mul_add,mul_one] at h₉
  have h₁₀ : v<u := by
    by_contra! h
    have := Nat.mul_le_mul_right g (show u+1≤v by omega)
    rw [add_mul,one_mul] at this
    omega
  have h₁₁ := Nat.mul_le_mul_right g h₁₀.le
  exact ⟨h₁₀,by rw [mul_add,mul_one,Nat.sub_mul];omega,by rw [hr,h₈,mul_comm]⟩

theorem exact_grid {p j : ℕ} (hp : p.Prime) (hj₀ : 3≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (ha : a (p^2)=a p^2)
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs' : a (p*j+j)-a (p*j)≤a (p-1)) :
    let F := a j
    let K := mult 2 j
    let b := p*j
    let e := b+j
    let u := mult 2 b
    let v := mult 2 e
    ∃ m, 0< m ∧ v<u ∧ u=(u-v)*(m*F+1)+2 ∧ K=u*m ∧
      a b=m*F*a p ∧ a e=(m*F+1)*a (p-1) := by
  intro F K b e u v
  have hp₀ : 3≤p := by omega
  have h₀ := OMA.A211384.prime_increment p hp₀ hp
  obtain ⟨hb,he,he'⟩ := half_indices hp₀ hj
  have h₁ := hu.2.2.2.2
  have h₂ : a (p^2-1)=a (p-1)*(a p+1) := by
    rw [ha,h₀] at h₁
    rw [h₀];nlinarith only [h₁]
  change 2*b=p*(p-1) at hb
  change 2*e=p^2-1 at he
  have h₃ : F∣a (p-1) := term_dvd (show j∣p-1 by rw [hj];exact dvd_mul_left ..)
  have h₄ : F.Coprime (a p) := by
    apply Nat.Coprime.of_dvd_left h₃
    rw [h₀];simp
  obtain ⟨m,hx⟩ := h₄.mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_left j p)) (term_dvd (dvd_mul_right p j))
  change a b=F*a p*m at hx
  rw [mul_comm (F*a p),←mul_assoc] at hx
  have h₅ := pos _ (Nat.mul_pos hp.pos (show 0<j by omega))
  change 0<a b at h₅
  have h₆ := Nat.pos_of_mul_pos_right (hx ▸ h₅ : 0< m*F*a p)
  have hm := Nat.pos_of_mul_pos_right h₆
  have h₇ : a (p-1)=u*(m*F) := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hp.pos)
    rw [mul_assoc,←hx]
    unfold u
    rw [←mult_eq,hb,exact_start hp hp₀ ha]
  have h₈ : K=u*m := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<j))
    rw [mul_assoc,←show a (p-1)=K*a j by rw [hj];exact mult_eq ..]
    exact h₇
  have h₉ : v*a e=a (p-1)*(a p+1) := by unfold v;rw [←mult_eq,he,h₂]
  have h₁₀ : a (p-1)∣a e := term_dvd (by unfold e b;rw [←he'];exact dvd_mul_left ..)
  have h₁₁ : m*F*a p<a e := by rw [←hx];exact increasing (by unfold e;omega)
  have h₁₂ : a e≤ m*F*a p+a (p-1) := by rw [←hx];unfold e b;omega
  obtain ⟨hv,hU,hy⟩ := grid_arith (mult_lower (by unfold b;positivity : 0<b) 2)
    h₆ h₀ h₇ h₁₀ h₁₁ h₁₂ h₉ hne
  exact ⟨m,hm,hv,hU,h₈,hx,hy⟩

#print axioms grid_arith
#print axioms exact_grid
end A211384Prong
