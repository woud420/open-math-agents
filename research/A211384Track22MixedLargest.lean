import A211384Track22MixedRatio

/-!
# A bounded residual and two bounded middle primes bound the largest prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem AboveTwo.mixed_largest (hg : AboveTwo) (hp : IsPrime p) (hi : 17≤p) (b l : Nat) :
    ∃ w, ∀ n q r s x, FbScaled n b p q r s x → r*x≤l → s<w := by
  obtain ⟨k,m,hk⟩ := off_five_plan hp hi
  let D := (2*(k+1)+2)*2+1
  let A := a (p*(l*l))
  let B := b+A
  obtain ⟨v,hv⟩ := hg.fo_separate B (D+2)
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  refine ⟨u+v+p+10000,?_⟩
  intro n q r s x f hl
  apply Nat.lt_of_not_ge
  intro hw
  have h₁ := f.hi
  have h₂ := f.hj
  have h₃ := f.hk
  have hx := f.hx
  have h₄ := Nat.le_mul_of_pos_right r hx
  have h₅ := Nat.le_mul_of_pos_right s hx
  have h₆ := Nat.le_mul_of_pos_left (s*x) (by omega : 0<q)
  have h₇ := Nat.le_mul_of_pos_left (s*x) (by omega : 0<r)
  have h₈ := Nat.le_mul_of_pos_left (r*(s*x)) (by omega : 0<p)
  have h₉ := Nat.le_mul_of_pos_left (r*(s*x)) (by omega : 0<q)
  have h₁₀ := Nat.mul_le_mul_right (s*x) (by omega : q+1≤r)
  have h₁₁ := Nat.mul_le_mul_right (r*(s*x)) (by omega : p+1≤q)
  rw [Nat.add_mul,Nat.one_mul] at h₁₀ h₁₁
  have hn := f.below
  have hn' := Nat.le_mul_of_pos_left (q*(r*(s*x))) (by omega : 0<p)
  have h₁₂ : 2*(q*(s*x))<r*(s*x) := Nat.lt_of_not_ge fun he =>
    hu n _ _ f.before (by omega) (by omega) he (by omega) f.mid f.last
  have h₁₃ : 2*(p*(r*(s*x)))<q*(r*(s*x)) := Nat.lt_of_not_ge fun he =>
    hu n _ _ f.before (by omega) (by omega) he (by omega) f.plast f.top
  rw [←Nat.mul_assoc] at h₁₂ h₁₃
  have h₁₄ := Nat.mul_le_mul_right (s*x) (Nat.lt_of_mul_lt_mul_right h₁₂ : 2*q+1≤r)
  have h₁₅ := Nat.mul_le_mul_right (r*(s*x)) (Nat.lt_of_mul_lt_mul_right h₁₃ : 2*p+1≤q)
  rw [Nat.succ_mul,Nat.mul_assoc] at h₁₄ h₁₅
  have hs := f.before.off_five_square hi hk (by omega : 10000≤r*(s*x)) (by omega) hn
    f.last f.plast f.top f.endpoint
  have ht := mixed_price (q_pos (by omega) (by omega)) hs f.price
  have hu' : Q p (q*(r*x))≤A :=
    bounded_transfer (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hx))
      (Nat.mul_le_mul (by omega) hl)
  have hb : b≤B := Nat.le_add_right ..
  have hw' := hv n p _ _ f.before hp (by omega) (by omega) (by omega)
    (by omega : 2*(q*(s*x))+3≤r*(s*x)) (by omega) (Nat.le_trans f.mid hb)
    (Nat.le_trans f.last hb) (Nat.le_trans f.plast hb)
  apply Nat.not_le_of_lt hw'
  apply Nat.le_trans ht
  change b^(D+1)*(Q p (q*(s*x))*Q p (q*(r*x)))≤_
  rw [Nat.mul_comm (Q p (q*(s*x))),←Nat.mul_assoc,Nat.pow_succ B (D+1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hb _)
    (Nat.le_trans hu' (Nat.le_add_left ..)))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.mixed_largest
