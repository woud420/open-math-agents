import A211384GreedyForward

/-!
# Crossing to the right of an aligned prime divisor
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem crossing_divisibility {n d : ℕ} (hn : Bad n) (hd : d∣n) (hp : d+1∣n-1) :
    (a d).Coprime (a (d+1)) ∧ a d*a (d+1) ∣ a (n+d) := by
  have h : (a n).Coprime (a (n-1)) := by rw [hn.2.2.2.2];simp
  have h' := (h.of_dvd_left (term_dvd hd)).of_dvd_right (term_dvd hp)
  obtain ⟨h₀,h₁⟩ := next_indices hn.1.le hd hp
  exact ⟨h',h'.mul_dvd_of_dvd_of_dvd (term_dvd h₀) (term_dvd h₁)⟩

theorem right_equations {n p H : ℕ} (hn : Bad n) (hp : p.Prime) (hp₀ : 25≤p)
    (hl : p+1<n) (hd : p∣n) (hb : p+1∣n-1) (hmin : ¬Earlier n)
    (he : a (n-1)=a (p-1)*(a p*H+1)) :
    let X := a p
    let P := a (p+1)
    let E := P-X
    ∃ z s r, 0<z ∧ 0<r ∧ a (n+p)=X*P*z ∧ a (n+p)=a n+X*s ∧
      (a (p-1)*H+1)+s=P*z ∧ E*s=P*r+1 ∧
      (E+1)*(E*H-1)+P*(E*z)=P*r+P*(E*H) ∧
      2≤E ∧ X*s≤cost n p := by
  intro X P E
  have h₀ : 2 ∣ p+1 := by obtain ⟨v,hv⟩ := hp.odd_of_ne_two (by omega);omega
  have h₁ : ¬(p+1).Prime := fun h => ((Nat.dvd_prime h).mp h₀).elim (by omega) (by omega)
  obtain ⟨z,hz⟩ := (crossing_divisibility hn hd hb).2
  obtain ⟨r,s,hr,hrs,hns,_⟩ :=
    (forward_descent hn hp₀ hl h₁ hd hb).resolve_left (fun h => hmin h.1)
  have h₂ : 0<z := Nat.pos_of_mul_pos_left (by rw [←hz];exact pos _ (by omega))
  have h₃ : X=a (p-1)+1 := OMA.A211384.prime_increment _ (by omega) hp
  have h₄ : X<P := increasing (by omega)
  have h₅ : X+E=P := Nat.add_sub_of_le h₄.le
  have h₆ : 2≤E := by
    by_contra! h
    apply hmin
    refine ⟨p+1,hl,by omega,h₁,by omega,by omega,?_⟩
    rw [Nat.add_sub_cancel]
    change P=X+1
    omega
  have h₇ : a n=X*(a (p-1)*H+1) := by
    rw [hn.2.2.2.2,he,show a p=X from rfl,h₃]
    ring
  have h₈ : a (p-1)*H+1+s=P*z := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<X by omega)
    rw [mul_add,←h₇,←mul_assoc]
    exact hns.symm.trans hz
  have h₉ : 0<H := by
    by_contra! h
    rw [show H=0 by omega,mul_zero,zero_add,mul_one] at h₇
    exact (increasing (show p<n by omega)).ne h₇.symm
  have h₁₀ := Nat.le_mul_of_pos_right E h₉
  have h₁₁ := cost_bound (by omega : 2≤n) p
  change E*s=P*r+1 at hrs
  change a (n+p)=a n+X*s at hns
  refine ⟨z,s,r,h₂,hr,hz,hns,h₈,hrs,?_,h₆,by omega⟩
  have h₁₂ : E*H-1+1=E*H := by omega
  have h₁₃ : P=a (p-1)+1+E := by omega
  have h₁₄ := congrArg (fun v => (E+1)*v) h₁₂
  have h₁₅ := congrArg (fun v => E*v) h₈
  have h₁₆ := congrArg (fun v => v*(E*H)) h₁₃
  nlinarith only [h₁₄,h₁₅,h₁₆,hrs]

#print axioms right_equations
end A211384Greedy
