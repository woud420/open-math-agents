import A211384Track22FiniteGreedyOriginWideTallSixth

/-!
# Tracing the surviving prime outside both the predecessor and a lower set
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

def originHeightCost (w y x : Nat) := w*a (Nat.gcd y x)

theorem OriginBundles.tall_trace (o : OriginBundles p z k K) (hp : 0<p)
    (hz : 0<z) (hr : r∈K) (hw : 0<w) (hc : 0<c) (ht : Nat.Prime t)
    (he : ∀ d,0<d → d∣p*p*z/r → d<z → a d∣w)
    (ha : (originHeightCost w (p*p*z/r) x*c^((p*p).log2+1)).factorization t<
      (a (p*p*z/r)).factorization t) :
    ∃ d,OriginHeightMinimum x z (t^(c.factorization t+1)) d ∧ d∣p*p*z/r := by
  obtain ⟨h₁,h₂,_⟩ := o.tall_row hp hz hr
  have h₃ : 0<originHeightCost w (p*p*z/r) x :=
    Nat.mul_pos hw (positive (Nat.gcd_pos_of_pos_left _ h₁))
  rw [origin_value_mul h₃ (Nat.pow_pos (hc)),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ha
  have h₄ : ∀ d,0<d → d∣p*p*z/r →
      (a d).factorization t>(originHeightCost w (p*p*z/r) x).factorization t → z≤d := by
    intro d hd hd' h
    by_contra! h'
    exact Nat.not_le_of_gt h (joint_value_dvd (positive hd) h₃
      (Nat.dvd_mul_right_of_dvd (he _ hd hd' h') _) _)
  obtain ⟨d,hd,hv,hf,hl⟩ := origin_tall_parent h₁ ht
    (lt_trans h₂ (origin_tall_depth hp hz)) h₄ ha
  have hh : ¬d∣x := fun hd'=>Nat.not_le_of_gt hf (joint_value_dvd (positive (le_trans hz hv)) h₃
    (Nat.dvd_mul_left_of_dvd (divides (Nat.dvd_gcd hd hd')) _) t)
  exact origin_height_minimum hd hv hh hl

theorem origin_height_cube (hb : b^3≤x^2*y) (hw : w≤y^s)
    (hc : c^k≤y^(i-(s+1))) (hi : s+1≤ i) (hy : 0<y) :
    (w*b*c^k)^3≤y^(3*i)*x^2 := by
  have h₁ := Nat.mul_le_mul hw hc
  rw [←Nat.pow_add] at h₁
  rw [Nat.mul_right_comm,Nat.mul_pow]
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) hb)
  rw [←Nat.pow_mul,Nat.mul_comm (x^2),←Nat.mul_assoc,←Nat.pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hy (by omega))

end A211384Rounding
#print axioms A211384Rounding.OriginBundles.tall_trace
#print axioms A211384Rounding.origin_height_cube
