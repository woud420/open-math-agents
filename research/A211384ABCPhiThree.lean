import A211384ABCPhiUpper

/-!
# Three possibilities for a(p³−p)

At a full square jump in the small-increment case, the term at
p³−p is a multiple of both 4XY and XZ. Its quotient by 4XY is
one of 2Y+1, 4Y+2 or 4Y−1, the last forcing D=3.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000


variable {Y v X D Z b : ℕ}

theorem ordinary (hy : 3≤Y) (hx : 0<X)
    (hb : D*b=Y) (ha : X*(4*Y+1)^2=b*(X*Z)+X)
    (hdiv : Z∣4*Y*v) (hv : 0<v) (hu : v≤4*Y+2) :
    Z=8*D*(2*Y+1) ∧ (v=2*Y+1 ∨ v=4*Y+2) := by
  have hb₀ := Nat.pos_of_mul_pos_left (show 0<D*b by omega)
  have he : Z=8*D*(2*Y+1) := by
    apply Nat.eq_of_mul_eq_mul_left hb₀
    apply Nat.eq_of_mul_eq_mul_left hx
    rw [show X*(b*(8*D*(2*Y+1)))=8*X*(D*b)*(2*Y+1) by ring,hb]
    nlinarith only [ha]
  have h₀ : 4*(2*Y+1)∣4*(Y*v) := by
    rw [←mul_assoc]
    exact (show 4*(2*Y+1)∣Z from ⟨2*D,by rw [he];ring⟩).trans hdiv
  have h₁ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) h₀
  have h₂ : 2*Y+1∣v := by
    have h₃ := dvd_mul_of_dvd_left (dvd_refl (2*Y+1)) v
    rw [add_mul,one_mul,mul_assoc] at h₃
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h₁ 2)).mp h₃
  obtain ⟨c,hc⟩ := h₂
  have hc₀ := Nat.pos_of_mul_pos_left (show 0<(2*Y+1)*c by omega)
  refine ⟨he,?_⟩
  rcases lt_or_ge c 3 with h|h
  · interval_cases c <;> omega
  have := Nat.mul_le_mul_left (2*Y+1) h
  omega

theorem compare_last (hy : 3≤Y)
    (ha : 4*X*Y*v<X*(4*Y+1)^2) : v≤4*Y+2 := by
  by_contra! hn
  have h₀ : 4*Y*v<(4*Y+1)^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=X)
    rw [show X*(4*Y*v)=4*X*Y*v by ring];exact ha
  nlinarith only [h₀,Nat.mul_le_mul_left (4*Y) (show 4*Y+3≤v by omega),hy]

theorem last_three :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^3)=a (p^3-1)+1 →
      mass (a (p^3)*a (p^3-1)) (a p*a (p-1)) 3 ^ 1000 ≤ a (p^3) →
      a (p^2)=a (p^2-1)+a p →
      let D := a (p^2+p+1)-a (p^2+p)
      let X := a p
      let Y := a (p-1)
      D^1000≤X →
      ∃ v, a (p^3-p)=4*X*Y*v ∧
        ((D∣Y ∧ a (p^2+p)=X*(8*D*(2*Y+1)) ∧ (v=2*Y+1 ∨ v=4*Y+2)) ∨
         (D=3 ∧ v=4*Y-1 ∧ a (p^2+p)=X*((4*Y-1)*3) ∧ a (p+1)∣3*X)) := by
  filter_upwards [full_jump,small_phi,eventually_ge_atTop 5] with p h f hp₅ hp hu hm hw D X Y hd
  obtain ⟨_,hS,ha,_⟩ := h hp hu hm hw
  have hX : 0<X := pos _ hp.pos
  have hY : 3≤Y := (show 3≤p-1 by omega).trans (increasing.id_le _)
  have h₀ : p^3-p=p*(p^2-1) := by rw [Nat.mul_sub,mul_one,←pow_succ']
  obtain ⟨v,hv⟩ := term_dvd (show p^2-1∣p^3-p by rw [h₀];exact dvd_mul_left ..)
  rw [hS] at hv
  have h₁ : 0<p^3-p := by
    rw [h₀]
    exact Nat.mul_pos hp.pos (by have := one_lt_pow₀ hp.one_lt (by decide : 2≠0);omega)
  have h₂ := increasing (show p^3-p<p^3 by omega)
  rw [hv,ha] at h₂
  have hv₀ := Nat.pos_of_mul_pos_left (show 0<4*X*Y*v by rw [←hv];exact pos _ h₁)
  have hv₁ := compare_last hY h₂
  obtain ⟨b,Z,_,hz,h₃⟩ := f hp hu hm hd
  have h₄ := term_dvd (show p^2+p∣p^3-p from
    ⟨p-1,by rw [Nat.mul_sub,mul_one,show (p^2+p)*p=p^3+p^2 by ring];omega⟩)
  rw [hv,hz,show 4*a p*a (p-1)*v=a p*(4*a (p-1)*v) by ring] at h₄
  have h₅ := Nat.dvd_of_mul_dvd_mul_left hX h₄
  refine ⟨v,hv,?_⟩
  rcases h₃ with ⟨hb,_,hf⟩|⟨ht,hb,hz',_⟩
  · rw [hz,ha] at hf
    obtain ⟨he,hv'⟩ := ordinary hY hX hb hf h₅ hv₀ hv₁
    exact .inl ⟨⟨b,hb.symm⟩,by rw [hz,he],hv'⟩
  obtain ⟨hD,hv'⟩ := exceptional hY ht hb hz' h₅ hv₀ hv₁
  rw [hD] at hz'
  have he : Z=(4*a (p-1)-1)*3 := by omega
  refine .inr ⟨hD,hv',by rw [hz,he],?_⟩
  have h₆ := term_dvd (show p+1∣p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  have h₇ := term_dvd (show p+1∣p^2+p by rw [sq,←Nat.mul_succ];exact dvd_mul_left ..)
  rw [hS] at h₆
  rw [hz] at h₇
  have h₈ : a p*Z+3*X=4*a p*a (p-1)*3 := by unfold X; nlinarith only [congrArg (a p*·) hz']
  exact (Nat.dvd_add_right h₇).mp (h₈ ▸ dvd_mul_of_dvd_left h₆ 3)

#print axioms last_three
end A211384Bridge.Phi
