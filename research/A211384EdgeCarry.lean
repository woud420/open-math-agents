import A211384EdgeHalf

/-!
# Exact cancellation of the scaled proper divisors

Write R=a(m)/M(m) and C=carry 2 m. A reset at 2m forces Q₂(m)=C/gcd(C,R).
When a(2m) is odd and a(4m)=2a(2m), the next carry has the form 2JC
where J divides R/gcd(C,R). In particular J is coprime to Q₂(m).
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop
set_option maxHeartbeats 2000000

theorem step_exact {m : ℕ} (hm : 3≤ m) (hM : a (2*m)=M (2*m)) :
    mult 2 m=missing (carry 2 m) (a m/M m) := by
  have hc : 0<carry 2 m := Nat.pos_of_dvd_of_pos
    (dvd_mul_left (carry 2 m) (M m) |>.trans (at_dilation (by decide)))
    (modulus_pos (by omega))
  apply Nat.dvd_antisymm _ ((lift_iff hc).mp
    (by rw [mul_comm];exact at_step (by decide) hm))
  let t := missing (carry 2 m) (a m/M m)
  have h₀ : M m * carry 2 m ∣ a m*t := by
    have h₁ := (lift_iff hc (y:=a m/M m)).mpr (dvd_refl t)
    have h₂ := Nat.mul_dvd_mul_left (M m) h₁
    rwa [←mul_assoc,Nat.mul_div_cancel' (modulus_dvd hm)] at h₂
  have h₁ := (scaled_dvd (n:=m) (k:=2) (by decide)).mp (dvd_refl _)
  have h₂ := twice_cofactors (by omega : 0< m) (dvd_mul_right (a m) t)
    (fun s hs => (h₁ s hs).trans h₀)
  rw [←hM,mult_eq 2 m,mul_comm (a m)] at h₂
  exact Nat.dvd_of_mul_dvd_mul_right (pos _ (by omega)) h₂

theorem twice_carry {m : ℕ} (_hm : 3≤ m) :
    carry 2 m∣carry 4 m := by
  apply (scaled_dvd (by decide : 0<2)).mpr
  intro s hs
  have h₀ := (scaled_dvd (n:=m) (k:=4) (by decide)).mp (dvd_refl _) s hs
  exact (term_dvd (show 2*s∣4*s from Nat.mul_dvd_mul_right (by decide) _)).trans h₀

theorem edge_carry {m : ℕ} (hm : 13≤ m)
    (ha : a (2*m)=2*a (2*m-1)+1) (hM : a (2*m)=M (2*m))
    (hv : mult 2 (2*m)=2) :
    let R := a m/M m
    let C := carry 2 m
    let T := mult 2 m
    let D := carry 4 m
    let g := C.gcd R
    ∃ J, 0<J ∧ g*T=C ∧ 2*J*C=D ∧ J∣R/g ∧ J.Coprime T := by
  intro R C T D g
  have hc : 0<C := Nat.pos_of_dvd_of_pos ((dvd_mul_left C (M m)).trans
    (at_dilation (by decide))) (modulus_pos (by omega))
  have hd : 0<D := Nat.pos_of_dvd_of_pos ((dvd_mul_left D (M m)).trans
    (at_dilation (by decide))) (modulus_pos (by omega))
  have h₀ : T=missing C R := step_exact (by omega) hM
  have h₁ : g*T=C := by rw [h₀];exact Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have h₂ : C∣D := twice_carry (by omega)
  have h₃ : ¬2∣M m := fun h => (show ¬2∣a (2*m) by omega)
    (h.trans ((modulus_dvd (by omega)).trans (term_dvd (dvd_mul_left ..))))
  have h₄ : ¬2∣C := fun h => (show ¬2∣a (2*m) by omega)
    (h.trans ((dvd_mul_left C (M m)).trans ((at_dilation (by decide)).trans (dvd_of_eq hM.symm))))
  have h₅ : 2∣D := by
    have h₆ := (scaled_dvd (n:=m) (k:=4) (by decide)).mp (dvd_refl _) 1
      (Nat.mem_properDivisors.mpr ⟨one_dvd _,by omega⟩)
    exact (Nat.prime_two.dvd_mul.mp ((show 2∣a (4*1) by decide).trans h₆)).resolve_left h₃
  obtain ⟨t,ht⟩ := h₂
  have h₆ : 2∣t := (Nat.prime_two.dvd_mul.mp (by rw [←ht];exact h₅ :
    2∣C*t)).resolve_left h₄
  obtain ⟨J,hJ⟩ := h₆
  have h₇ : 2*J*C=D := by rw [ht,hJ,mul_comm]
  have h₈ : D∣2*T*R := by
    have h₉ : mult 4 m=2*T := Nat.eq_of_mul_eq_mul_right (pos m (by omega)) (by
      rw [←mult_eq,show 4*m=2*(2*m) by omega,mult_eq 2 (2*m),hv,mult_eq 2 m,mul_assoc])
    rw [←h₉];exact at_step (by decide) (by omega)
  have h₉ : J∣R/g := by
    have h₁₀ : J*g∣R := by
      rw [←h₇,←h₁,show 2*J*(g*T)=2*T*(J*g) by ring] at h₈
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (by decide)
        (show 0<T from lt_of_lt_of_le (by decide : 0<2) (mult_lower (by omega) _))) h₈
    obtain ⟨t',ht'⟩ := h₁₀
    rw [ht',mul_right_comm,Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_left R hc)]
    exact dvd_mul_right ..
  refine ⟨J,?_,h₁,h₇,h₉,?_⟩
  · have := Nat.pos_of_mul_pos_left (show 0<C*(2*J) by rwa [mul_comm,h₇])
    omega
  rw [h₀]
  exact (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left R hc)).symm.of_dvd_left h₉

#print axioms step_exact
#print axioms edge_carry
end A211384Edge
