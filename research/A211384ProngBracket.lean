import A211384ProngShort

/-!
# A small half-interval rise forces the first endpoint multiple

Write x=mFX, y=a(e), u=a(2b)/x, v=a(2e)/y for b=pj, e=b+j.
If a(2e)−a(2b)=Y and u≠v, then H(y−x)>(u−v)m²F².
In particular a rise at most 2F²/H forces m=1 and u=v+1.
If the rise is also at most Y, the upper endpoint is Y(F+1).
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

private theorem arithmetic {K F X Y H x y u v : ℕ}
    (hk : 2≤K) (hf : 0<F) (hx : X=Y+1) (hy : Y=K*F) (hh : 0<H)
    (hl : F*X∣x) (hr : Y∣y) (he : x<y)
    (hc : u*x=Y*(X*H)) (hb : v*y=Y*(X*H+1)) (hne : u≠v)
    (hs : H*(y-x)≤2*F^2) (hs' : y-x≤Y) :
    x=F*X ∧ y=Y*(F+1) ∧ u=K*H ∧ v+1=K*H ∧ K*H=F+H+2 := by
  have hy₀ : 0<Y := hy.symm ▸ Nat.mul_pos (by omega) hf
  have hx₀ : 0<X := by omega
  have hx' : 0<x := Nat.pos_of_mul_pos_left (by rw [hc];positivity : 0<u*x)
  have h₀ := Nat.le_of_dvd hx' hl
  have h₁ := Nat.le_mul_of_pos_left X hf
  have h₂ : v*y=u*x+Y := by rw [hb,hc,mul_add,mul_one]
  have h₃ : v<u := by
    by_contra! h
    have h' := Nat.mul_le_mul_right y (show u+1≤v by omega)
    rw [add_mul,one_mul] at h'
    have := Nat.mul_le_mul_left u he.le
    omega
  have h₄ : u≤K*H := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hf hx₀)
    calc
      _ ≤ u*x := Nat.mul_le_mul_left _ h₀
      _ = _ := by rw [hc,hy];ring
  have h₅ : v*(y-x)<2*(F*X) := by
    have h₆ := Nat.mul_le_mul_right (y-x) (h₃.le.trans h₄)
    have h₇ := Nat.mul_le_mul_left K hs
    rw [mul_assoc] at h₆
    have h₈ : 2*(F*X)=K*(2*F^2)+2*F := by rw [hx,hy];ring
    omega
  have h₆ : (u-v)*x+Y=v*(y-x) := by
    rw [Nat.sub_mul,Nat.mul_sub]
    have := Nat.mul_le_mul_right x h₃.le
    omega
  have h₇ : u=v+1 := by
    by_contra! h
    have := Nat.mul_le_mul (show 2≤u-v by omega) h₀
    omega
  have h₈ : x=F*X := by
    by_contra! h
    have h' := Nat.le_of_dvd (show 0<x-F*X by omega) (Nat.dvd_sub hl dvd_rfl)
    rw [h₇,Nat.add_sub_cancel_left,one_mul] at h₆
    omega
  have h₉ : u=K*H := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hf hx₀)
    rw [←h₈,hc,h₈,hy]
    ring
  have h₁₀ : y=Y*(F+1) := by
    rw [h₈,hx,mul_add,mul_one,mul_comm F Y] at he hs'
    have h' := Nat.le_of_dvd (show 0<y-Y*F by omega)
      (Nat.dvd_sub hr (dvd_mul_right ..))
    have h'' := Nat.mul_le_mul_right F hk
    rw [mul_add,mul_one]
    by_contra! h
    have := Nat.le_of_dvd (show 0<y-Y*(F+1) by rw [mul_add,mul_one];omega)
      (Nat.dvd_sub hr (dvd_mul_right ..))
    rw [mul_add,mul_one] at this
    omega
  have h₁₁ : v*(F+1)=X*H+1 := by
    rw [h₁₀,mul_left_comm] at hb
    exact Nat.eq_of_mul_eq_mul_left hy₀ hb
  have h₁₂ : v*(F+1)+F=(K*H)*F+v := by rw [←h₉,h₇];ring
  rw [h₁₁,hx,hy,add_mul,one_mul,mul_right_comm K] at h₁₂
  exact ⟨h₈,h₁₀,h₉,by omega,by omega⟩

theorem bracket {p j : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1)) :
    let K := mult 2 j
    let F := a j
    let H := scale p
    a (p*j)=F*a p ∧ a (p*j+j)=a (p-1)*(F+1) ∧
      mult 2 (p*j)=K*H ∧ mult 2 (p*j+j)+1=K*H ∧ K*H=F+H+2 := by
  intro K F H
  obtain ⟨hb,he,he'⟩ := half_indices hp₀ hj
  have h₀ := OMA.A211384.prime_increment p hp₀ hp
  have h₁ := hu.2.2.2.2
  obtain ⟨h₂,h₃⟩ := scale_eq hp hp₀ hu
  have h₄ : a (p*(p-1))=a (p-1)*(a p*scale p) := by
    rw [mul_add,mul_one] at h₃
    omega
  have h₅ : a (p-1)=K*F := by rw [hj];exact mult_eq ..
  have h₆ : (a j).Coprime (a p) := by
    apply Nat.Coprime.of_dvd_left (term_dvd (show j∣p-1 by rw [hj];exact dvd_mul_left ..))
    rw [h₀];simp
  have h₇ : a j*a p∣a (p*j) :=
    h₆.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_left ..)) (term_dvd (dvd_mul_right ..))
  have h₈ := term_dvd (show p-1∣p*j+j by rw [←he'];exact dvd_mul_left ..)
  exact arithmetic (mult_lower (by omega : 0<j) 2) (pos _ (by omega : 0<j)) h₀ h₅ h₂
    h₇ h₈ (increasing (by omega)) (by rw [←mult_eq,hb,h₄]) (by rw [←mult_eq,he,h₃])
    hne hs hs'

theorem descent {p j : ℕ} (hp : p.Prime) (hj₀ : 25≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hc : (mult 2 j).Coprime (scale p+1))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hq : ¬(j+1).Prime) (he : (a (j+1)).Coprime (a (p-1))) :
    Bad (j+1) ∧ Earlier (p^2) := by
  have hp₀ : 3≤p := by omega
  have hne : mult 2 (p*j)≠mult 2 (p*j+j) := by
    intro h
    have h₀ := OMA.A211384.prime_increment p hp₀ hp
    have h₁ := hu.2.2.2.2
    have h₂ := (scale_eq hp hp₀ hu).2
    have h₃ : a (p*(p-1))=a (p-1)*(a p*scale p) := by
      rw [mul_add,mul_one] at h₂
      omega
    have h₄ := (limits hp hp₀ hu hj h₃).2.2.2 h
    rw [hc.gcd_eq_one,one_mul] at h₄
    have h₅ := top_dvd hp hp₀ hu hj
    have h₆ := Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right h₄ (a p))).mp h₅)
    have := mult_lower (by omega : 0<p*j+j) 2
    omega
  have h := (bracket hp hp₀ hu hj hw hne hs hs').2.1
  have h₀ := term_dvd (show j+1∣p*j+j by rw [←(half_indices hp₀ hj).2.2];exact dvd_mul_right ..)
  rw [h] at h₀
  have h₁ := Nat.le_of_dvd (show 0<a j+1 by omega) (he.dvd_of_dvd_mul_left h₀)
  have h₂ := increasing (show j<j+1 by omega)
  have h₃ : Bad (j+1) := ⟨by omega,hq,by omega,by omega,by rw [Nat.add_sub_cancel];omega⟩
  exact ⟨h₃,j+1,lt_of_lt_of_le (by omega : j+1<p) (Nat.le_self_pow (by decide) _),h₃⟩

#print axioms bracket
#print axioms descent
end A211384Prong
