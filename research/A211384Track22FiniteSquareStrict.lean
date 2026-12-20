import A211384Track22FiniteSquareWindow

/-!
# A short final interval forces a strict drop at every earlier step

For 96≤e, Prior n and 2e<n, put A=a(2e)+1. Suppose
A−a(2b)≤W and W^(7⌊log₂e⌋+4)≤A. A doubling quotient at most W
at any point in [b,e−47] would bound all last 48 quotients by W.
Consequently every doubling quotient through e−47 exceeds W and
strictly decreases from one step to the next.
-/
namespace A211384Rounding

variable {x y n k i m p j b e w t : Nat}

private theorem last_power (hw : 3≤w) :
    w^(6*Nat.log 2 e+2)*e+1<w^(7*Nat.log 2 e+4) := by
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1<2) e
  have h₂ := Nat.lt_of_lt_of_le h₁ (Nat.pow_le_pow_left (by omega : 2≤w) _)
  have h₃ := Nat.mul_lt_mul_of_pos_left h₂
    (Nat.pow_pos (by omega : 0<w) (n:=6*Nat.log 2 e+2))
  rw [←Nat.pow_add] at h₃
  have := Nat.pow_lt_pow_right (by omega : 1<w)
    (by omega : 6*Nat.log 2 e+2+(Nat.log 2 e).succ < 7*Nat.log 2 e+4)
  omega

theorem Prior.last_strict (h : Prior n) (he : 96≤e) (hn : 2*e<n) (hw : 3≤w)
    (hb : a (2*e)+1≤a (2*b)+w) (ha : w^(7*Nat.log 2 e+4)≤a (2*e)+1)
    (hi : b ≤ i) (hj : i+47≤e) : w<Q 2 i ∧
      (b < i → Q 2 i<Q 2 (i-1) ∧ a i≤Q 2 i*modulus i) := by
  have h₁ : w<Q 2 i := by
    apply Nat.lt_of_not_ge
    intro hh
    have h₂ := Nat.mul_le_mul_right (a i) hh
    rw [quot] at h₂
    have h₃ := term_mono (Nat.mul_le_mul_left 2 hi)
    have h₄ : ∀ d, e-47≤d → d≤e → Q 2 d≤w := by
      intro d hd hh'
      by_cases hd' : d=i
      · rwa [hd']
      have hh₁ := term_mono (Nat.mul_le_mul_left 2 hh')
      have hh₂ := gap (by omega : i≤d)
      have hh₃ := Nat.mul_le_mul_left w (by omega : a i+1≤a d)
      rw [Nat.mul_add,Nat.mul_one] at hh₃
      apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
      rw [quot]
      omega
    have h₅ := (h.last_doublings he hn hw h₄).1
    have h₆ := last_power (e:=e) hw
    omega
  refine ⟨h₁,?_⟩
  intro ht
  have h₂ := term_mono (Nat.mul_le_mul_left 2 (by omega : b≤ i-1))
  have h₃ := term_mono (Nat.mul_le_mul_left 2 (by omega : i≤e))
  have h₄ : Q 2 i<Q 2 (i-1) := by
    apply Nat.lt_of_not_ge
    intro hh
    have h₅ := Nat.mul_le_mul_right (a (i-1)) hh
    have h₆ := gap (by omega : i-1 ≤ i)
    have h₇ := Nat.mul_le_mul_left (Q 2 i) (by omega : a (i-1)+1≤a i)
    rw [Nat.mul_add,Nat.mul_one] at h₇
    rw [quot] at h₅ h₇
    omega
  refine ⟨h₄,?_⟩
  by_cases hi' : 3 ≤ i
  · exact step_small hi' (Nat.le_refl _) h₄
  have h₅ := term_mono (by omega : i≤2)
  rw [show a 2=3 by decide] at h₅
  have := Nat.le_mul_of_pos_right (Q 2 i) (modulus_pos i)
  omega

theorem prior_square_strict (hp : 193≤p) (he : p=2*j+1)
    (h : Prior (p*p)) (hh : a (p*p)=a (p*p-1)+1)
    (hb : a (p*p)≤a (p*(p-1))+w) (hw : 3≤w)
    (ha : w^(16*(Nat.log 2 p+1))≤a (p*p))
    (hi : p*j ≤ i) (hj : i+47≤p*j+j) : w<Q 2 i ∧
      (p*j < i → Q 2 i<Q 2 (i-1) ∧ a i≤Q 2 i*modulus i) := by
  let e := p*j+j
  have h₀ : p*p=2*e+1 := by
    conv => lhs;arg 2;rw [he]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm p 2]
    unfold e
    omega
  have h₁ : p*p-1=2*e := by omega
  have h₂ : 2*(p*j)=p*(p-1) := by rw [Nat.mul_left_comm,show p-1=2*j by omega]
  have h₃ := Nat.lt_pow_succ_log_self (by decide : 1<2) p
  have h₄ := Nat.mul_lt_mul_of_pos_right h₃ (by omega : 0<p)
  have h₅ := Nat.mul_lt_mul_of_pos_left h₃ (Nat.two_pow_pos (Nat.log 2 p).succ)
  have h₆ := Nat.lt_trans h₄ h₅
  rw [←Nat.pow_add] at h₆
  have h₇ := Nat.log_lt_of_lt_pow (by unfold e;omega : e≠0)
    (Nat.lt_trans (by omega : e<p*p) h₆)
  have h₈ := Nat.pow_le_pow_right (by omega : 0<w)
    (by omega : 7*Nat.log 2 e+4≤16*(Nat.log 2 p+1))
  rw [h₁] at hh
  exact h.last_strict (by unfold e;omega : 96≤e) (by omega) hw
    (by rw [←hh,h₂];exact hb) (by omega) hi hj

theorem prior_square_strict_power (hp : 193≤p) (he : p=2*j+1)
    (h : Prior (p*p)) (hh : a (p*p)=a (p*p-1)+1)
    (hb : a (p*p)≤a (p*(p-1))+a p^t) (ht : 0<t)
    (ha : a (p*p)=a p^m) (hm : t*(16*(Nat.log 2 p+1))≤m)
    (hi : p*j ≤ i) (hj : i+47≤p*j+j) : a p^t<Q 2 i ∧
      (p*j < i → Q 2 i<Q 2 (i-1) ∧ a i≤Q 2 i*modulus i) := by
  have hv := above (by omega : 1<p)
  have hw := Nat.le_pow (a:=a p) ht
  apply prior_square_strict hp he h hh hb (by omega) _ hi hj
  rw [←Nat.pow_mul,ha]
  exact Nat.pow_le_pow_right (by omega) hm

end A211384Rounding
#print axioms A211384Rounding.Prior.last_strict
#print axioms A211384Rounding.prior_square_strict
#print axioms A211384Rounding.prior_square_strict_power
