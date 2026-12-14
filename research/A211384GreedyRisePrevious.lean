import A211384GreedyRiseWidth

/-!
# The preceding square in the remaining case
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem special_previous {p : ℕ} (hp : p.Prime) (hp₀ : 41≤p) (h : special p) :
    let X := a p
    let Y := a (p-1)
    let Z := mult 2 (p-1)
    ∃ e s, 18∣e ∧ Y=e^2 ∧ 0<s ∧
      a (p*(p-1))=Y*X ∧ a ((p-1)^2)+s*Y=Y*X ∧
      Z∣X-s ∧ Z∣2*X-e ∧ (Z≤e ∨ e≤2*s) ∧ a ((p-1)^2)≤Y^2 := by
  intro X Y Z
  obtain ⟨e,he,hy,_,_,hb⟩ := h
  have hx : X=Y+1 := OMA.A211384.prime_increment p (by omega) hp
  have h₀ : 0<Y := pos _ (by omega)
  have h₁ : 0<e := by by_contra! h;rw [show e=0 by omega] at hy;unfold Y at h₀;norm_num at hy;omega
  have h₂ : Y.Coprime X := by rw [hx];simp
  obtain ⟨c,hc⟩ := h₂.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_left (p-1) p))
    (term_dvd (dvd_mul_right p (p-1)))
  have h₃ := Nat.pos_of_mul_pos_left (show 0<Y*X*c by
    rw [←hc];exact pos _ (Nat.mul_pos hp.pos (by omega)))
  have h₄ := increasing (show p*(p-1)<p^2-1 by
    rw [Nat.mul_sub,mul_one,sq]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega)
  change a (p^2-1)+Y*e=Y*(2*X) at hb
  have h₅ : c=1 := by
    by_contra! hn
    have h₅ := Nat.mul_le_mul_left (Y*X) (show 2≤c by omega)
    rw [show Y*X*2=Y*(2*X) by ring] at h₅
    omega
  rw [h₅,mul_one] at hc
  obtain ⟨_,ha,hb',_⟩ := overlap_indices hp (by omega)
  have h₆ := term_dvd ha
  have h₇ := term_dvd hb'
  rw [mult_eq 2 (p-1),mul_comm] at h₆ h₇
  obtain ⟨u,hu⟩ := h₆
  change a ((p-1)^2)=Y*Z*u at hu
  have h₈ := increasing (show (p-1)^2<p*(p-1) by
    rw [sq];exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  rw [hu,hc,mul_assoc] at h₈
  have h₉ := Nat.lt_of_mul_lt_mul_left h₈
  let s := X-Z*u
  have hs : 0<s := Nat.sub_pos_of_lt h₉
  have hs' : X=Z*u+s := (Nat.add_sub_of_le h₉.le).symm
  have h₁₀ : Z∣2*X-e := by
    apply Nat.dvd_of_mul_dvd_mul_left h₀
    rw [Nat.mul_sub,←hb,Nat.add_sub_cancel]
    exact h₇
  have h₁₁ : Z∣X-s := by rw [show X-s=Z*u by omega];exact dvd_mul_right ..
  refine ⟨e,s,he,hy,hs,hc,?_,h₁₁,h₁₀,?_,?_⟩
  · rw [hu,mul_assoc,mul_comm s Y,←mul_add,←hs']
  swap
  · rw [hu,mul_assoc,sq]
    exact Nat.mul_le_mul_left _ (by omega)
  by_cases h : e≤2*s
  · exact .inr h
  have h₁₂ : e≤Y := by rw [show Y=e^2 from hy];exact Nat.le_self_pow (by decide) _
  have h₁₃ := Nat.dvd_sub (dvd_mul_of_dvd_right h₁₁ 2) h₁₀
  rw [show 2*(X-s)-(2*X-e)=e-2*s by omega] at h₁₃
  have := Nat.le_of_dvd (show 0<e-2*s by omega) h₁₃
  exact Or.inl (by omega)

theorem special_equal {p : ℕ} (hp : p.Prime) (hp₀ : 41≤p) (h : special p)
    (he : a (p-1)^2≤a ((p-1)^2)) :
    a ((p-1)^2)=a (p-1)^2 ∧ mult 2 (p-1)∣4 := by
  obtain ⟨e,s,he₀,hy,hs,_,ha,hb,hc,_,hd⟩ := special_previous hp hp₀ h
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have h₀ := pos (p-1) (by omega)
  have h₁ : 0<e := by by_contra! h;rw [show e=0 by omega] at hy;norm_num at hy;omega
  have h₂ := Nat.le_of_dvd h₁ he₀
  have h₃ : e≤a (p-1) := by rw [hy];exact Nat.le_self_pow (by decide) _
  have h₄ : s=1 := by
    apply Nat.eq_of_mul_eq_mul_right h₀
    rw [one_mul]
    rw [hx,mul_add,mul_one,←sq] at ha
    omega
  rw [show a p-s=a (p-1) by omega] at hb
  have h₅ := Nat.dvd_sub (dvd_mul_of_dvd_right hb 2) hc
  rw [show 2*a (p-1)-(2*a p-e)=e-2 by omega] at h₅
  have h₆ := Nat.dvd_sub hb (dvd_mul_of_dvd_left h₅ (e+2))
  have h₇ : a (p-1)=(e-2)*(e+2)+4 := by
    rw [hy]
    nlinarith [Nat.sub_add_cancel (show 2≤e by omega)]
  rw [h₇,Nat.add_sub_cancel_left] at h₆
  exact ⟨by omega,h₆⟩

theorem previous_test {p k z : ℕ} (hp : p.Prime) (hp₀ : 41≤p) (hk : 2≤k)
    (hu : Bad (k*p^2)) (hd : p^2-1∣k*p^2-1) (hz : z^2+1<37*a p)
    (hs : cost ((k-1)*p^2) (p^2-1)+1 < (a (p-1)+a p+z+1)*a (p^2))
    (he : a (p-1)^2≤a ((p-1)^2))
    (hh : a (p-1)^2<a ((p-1)^2) ∨ ¬mult 2 (p-1)∣4) :
    Bad (p^2) ∧ Earlier (k*p^2) := by
  apply cost_square_descent hp hp₀ hk hu hd hz hs
  intro h
  obtain ⟨h₀,h₁⟩ := special_equal hp hp₀ h he
  exact hh.elim (by omega) (fun h' => h' h₁)

#print axioms special_equal
#print axioms previous_test
#print axioms special_previous
end A211384Greedy
