import A211384GreedyScaled

/-!
# A threshold for arbitrary composite half indices
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

def width (q : ℕ) := M (2*q) / a q

def budget (q H r : ℕ) :=
  let D := r*width q
  let C := (a q).gcd (a (q-1))
  C*(D*(D*M q*H+r*(H+1)+C*D^2*H))

theorem transfer {p q H r : ℕ} (hp : p.Prime) (hq : 3≤q) (he : p+1=2*q)
    (hv : a (p^2-1)=a (p-1)*(a p*H+1)) (hh : 0<H) (hr : 0<r) (hr' : r<a q)
    (hE : a q∣r*a (p-1)) (hs : budget q H r≤a (q-1)) :
    let c := (a q).gcd (a (q-1))
    let G := a q-a (q-1)
    ∃ d t : ℕ, 0<d ∧ d≤r*width q ∧ 0<t ∧
      r*a (p-1)=a q*(a (q-1)/c*t) ∧
      r*a (p+1)=r*a (p-1)+a q*d ∧
      d*(t*(G*H))=t*(r*(H+1))+c*d^2*H ∧ H∣t*r ∧ d*G*H≤(d+1)*(r*(H+1)) := by
  dsimp only
  let E := a q
  let F := a (q-1)
  let c := E.gcd F
  let G := E-F
  let f := F/c
  have hF : 0<F := pos _ (by omega)
  have h₀ : F<E := increasing (by omega)
  have h₁ : 0<E := by omega
  have h₂ : 0<c := Nat.gcd_pos_of_pos_left _ h₁
  have h₃ : F=c*f := (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  have h₄ : c∣G := Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have h₅ : E*f=E.lcm F := by
    apply Nat.eq_of_mul_eq_mul_left h₂
    rw [show c*E.lcm F=E*F from Nat.gcd_mul_lcm ..,mul_left_comm,←h₃]
  have h₆ : E*f∣r*a (p-1) := by
    rw [h₅]
    exact Nat.lcm_dvd hE (dvd_mul_of_dvd_right (term_dvd (show q-1∣p-1 from ⟨2,by omega⟩)) _)
  obtain ⟨t,ht⟩ := h₆
  rw [mul_assoc] at ht
  have ht₀ := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (show 0<E*(f*t) by
    rw [←ht];exact Nat.mul_pos hr (pos _ (by omega))))
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have h₇ : a p<a (p+1) := increasing (by omega)
  have h₈ : E∣a (p+1) := term_dvd (show q∣p+1 by rw [he];exact dvd_mul_left ..)
  obtain ⟨d,hd⟩ := Nat.dvd_sub (dvd_mul_of_dvd_right h₈ r) hE
  have h₇' := Nat.mul_lt_mul_of_pos_left (show a (p-1)<a (p+1) by omega) hr
  have hd₀ : 0<d := Nat.pos_of_mul_pos_left (show 0<E*d by omega)
  have h₉ : r*a (p+1)=E*(f*t+d) := by rw [mul_add,←ht];omega
  have h₁₀ := term_dvd (show p+1∣p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  rw [hv,hx] at h₁₀
  have hdv := Nat.mul_dvd_mul (dvd_refl r) h₁₀
  rw [h₉,←mul_assoc,ht,mul_assoc E (f*t)] at hdv
  have h₁₁ := Nat.dvd_of_mul_dvd_mul_left h₁ hdv
  have h₁₂ := dvd_mul_right (f*t+d) ((a (p-1)+1)*H+1)
  rw [add_mul] at h₁₂
  have h₁₃ := dvd_mul_of_dvd_right ((Nat.dvd_add_right h₁₁).mp h₁₂) r
  rw [mul_left_comm r d,mul_add r,mul_one,←mul_assoc r,mul_add r,mul_one,ht] at h₁₃
  have h₁₄ : E*width q=M (p+1) := by
    rw [he]
    exact Nat.mul_div_cancel' (Finset.dvd_lcm (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_left q 2, by omega⟩))
  have hd' : d≤r*width q := by
    by_contra! hn
    have h₁₅ := Nat.mul_le_mul_left E (show r*width q+1≤d by omega)
    rw [mul_add,mul_one,mul_left_comm E r,h₁₄] at h₁₅
    have h₁₆ := greedy (p+1) (by omega)
    rw [Nat.add_sub_cancel] at h₁₆
    have h₁₇ := Nat.mul_le_mul_left r (show a (p+1)≤a (p-1)+1+M (p+1) by omega)
    rw [mul_add,mul_add,mul_one] at h₁₇
    change r<E at hr'
    omega
  have hG : G≤M q := greedy _ hq
  have h₁₅ : d*(d*G*H+r*(H+1)+c*d^2*H)≤f := by
    apply Nat.le_of_mul_le_mul_left _ h₂
    rw [←h₃]
    refine le_trans ?_ hs
    unfold budget
    dsimp only
    gcongr
  have h₁₆ : E=c*f+G := by rw [←h₃];omega
  exact ⟨d,t,hd₀,hd',ht₀,ht,by rw [h₉,mul_add,ht],scaled hr h₂ ht₀ hh hd₀ h₁₆ h₄ h₁₃ h₁₅⟩

#print axioms transfer
end A211384Greedy
