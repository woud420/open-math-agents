import A211384WideWidthAlternative

/-!
# All subcubic widths at high even powers

For j=(p−1)/2 and W<X³, the non-flat exceptional case forces
W=X² and the exact curve together with descent at every divisor
of j. In the flat alternative the multiplier divides 2e(W−1)/Y,
where Y=X−1 and A=X^(2e).
-/

namespace A211384Wide
open A211384ABC Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2400000

private theorem flat_divisor {X Y m u D B : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (h₀ : Y*u∣B)
    (h₁ : u∣Y*D) (h₂ : X^m=B+1) : u∣m*D := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (Y+1)^m=Y*(Y*k+m)+1 := by
    clear h₂
    induction m with
    | zero => exact ⟨0,by simp⟩
    | succ m ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨(Y+1)*k+m,by rw [pow_succ,hk];ring⟩
  rw [hx,hk] at h₂
  have h₃ : u∣Y*k+m := Nat.dvd_of_mul_dvd_mul_left hy ((Nat.add_right_cancel h₂).symm ▸ h₀)
  have h₄ := dvd_mul_of_dvd_left h₃ D
  rw [add_mul,mul_right_comm Y] at h₄
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h₁ k)).mp h₄

def ArcData (p j e : ℕ) : Prop :=
  window p=(a p)^2 ∧
  ∃ Q : ℕ, 0<Q ∧ Q∣2*e ∧ Q*a (p*j)+2*a p=2*(a p)^e ∧ Q*a (p*j+j)+2=2*(a p)^e ∧
    Arc p j e Q ∧ ∀ c t : ℕ, c∣j → 2≤c → 0<t → t≤c →
    Flat (2*a p^e) (2*a p) (a (p*c)) (a (p*c+t)) ∨
      Forced (2*a p^e) (2*a p) (a (p*c)) (a (p*c+t))

theorem high_even :
    ∀ᶠ p : ℕ in atTop, ∀ j e : ℕ, p.Prime → p-1=2*j → 14≤e →
      a (p^2)=a (p^2-1)+1 → a (p^2)=a p^(2*e) → window p<a p^3 →
      let A := a (p^2)
      let W := window p
      let x := a (p*j)
      let y := a (p*j+j)
      x<W ∨
        (∃ u : ℕ, 2≤u ∧ u∣2*e*((W-1)/(a p-1)) ∧ x*u+W=A ∧ y*u+1=A) ∨
        Forced A W x y ∨ ArcData p j e := by
  filter_upwards [all_endpoints,arc_descent,eventually_ge_atTop 15]
    with p h h' hp j e hpr hj he hs ha hw A W x y
  have hx := OMA.A211384.prime_increment p (by omega) hpr
  have hy := pos (p-1) (by omega)
  have hX := pos p hpr.pos
  have h₀ : a p^2∣a (p^2) := by rw [ha];exact pow_dvd_pow _ (by omega)
  have h₁ := narrow_high (show 2≤a p by omega) (show 27≤2*e by omega) ha hw
  rcases lt_or_ge x W with h₂|h₂
  · exact .inl h₂
  right
  let u := a (p*(p-1))/x
  let v := a (p^2-1)/y
  rcases h hpr hs h₀ hw h₁ j ⟨2,by omega⟩ h₂ with ⟨huv,_⟩|hf|⟨hc,hv,hn⟩
  · have h₃ : p^2-1=2*(p*j+j) := by
      rw [show p=2*j+1 by omega,add_sq,one_pow,Nat.add_sub_cancel];ring
    have h₄ : p*(p-1)=2*(p*j) := by rw [hj];ring
    have h₅ : y*v=a (p^2-1) := Nat.mul_div_cancel' (term_dvd (h₃ ▸ dvd_mul_left ..))
    have h₆ : x*u=a (p*(p-1)) := Nat.mul_div_cancel' (term_dvd (h₄ ▸ dvd_mul_left ..))
    have h₇ : y*u=a (p^2-1) := by rw [show u=v from huv]; exact h₅
    have h₈ : 2≤u := by
      have h₈' : x<a (p*(p-1)) := increasing (by
        have : 0<p*j := Nat.mul_pos hpr.pos (by omega)
        omega)
      by_contra! h
      have := Nat.mul_le_mul_left x (show u≤1 by omega)
      rw [mul_one] at this
      omega
    have h₉ : x*u+W=A := by
      dsimp [A,W,window]
      have := increasing (show p*(p-1)<p^2 by
        rw [sq];exact Nat.mul_lt_mul_of_pos_left (by omega) hpr.pos)
      omega
    have h₁₀ := (width_congruences hpr (by omega) hs).2.2
    have h₁₁ : a (p-1)∣y := by
      apply term_dvd
      refine ⟨j+1,?_⟩
      rw [show p=2*j+1 by omega,Nat.add_sub_cancel];ring
    have h₁₂ : a (p-1)*u∣a (p^2-1) := h₇ ▸ mul_dvd_mul h₁₁ dvd_rfl
    refine .inl ⟨u,h₈,?_,h₉,h₇ ▸ hs.symm⟩
    apply flat_divisor hx hy h₁₂ _ (ha.symm.trans hs)
    rw [show a (p-1)=a p-1 by omega,Nat.mul_div_cancel' h₁₀]
    have h₁₃ := Nat.dvd_sub (dvd_mul_left u y) (dvd_mul_left u x)
    rwa [show y*u-x*u=W-1 by dsimp [A] at *;omega] at h₁₃
  · exact .inr (.inl hf)
  obtain ⟨Q,hQ,hQ',hl,hr⟩ := arc_top hpr hp hj (by omega) hs hc ha hn hv
  have hcurve := arc_forced hp hj (by omega) hc ha hl hr
  exact .inr (.inr ⟨hc,Q,hQ,hQ',hl,hr,hcurve,h' j e Q hpr hj (by omega) hs hQ hl hcurve⟩)

#print axioms high_even
end A211384Wide
