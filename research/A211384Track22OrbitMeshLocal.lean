import A211384Track22OrbitMeshFlank

/-!
# Product comparison assuming monotonicity only at divisors of a single product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitPriorAt (n : Nat) : Prop :=
  ∀ p q z, Pair p q → 1<z → p*q*z ∣ n → Q p z ≤ Q p (q*z)

theorem OrbitPriorAt.scale (h : OrbitPriorAt n) (hp : IsPrime p)
    (hx : 1 < x) (hu : 0 < u) (ho : p ≠ 2 ∨ ¬2 ∣ u) (hl : p*(u*x) ∣ n) :
    Q p x ≤ Q p (u*x) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases he : u=1
    · rw [he,Nat.one_mul]
      exact Nat.le_refl _
    obtain ⟨r,hr,v,hd⟩ := prime_factor (by omega : 1 < u)
    subst u
    have hv := Nat.pos_of_mul_pos_left hu
    have hy := lt_index hr.large hv
    have ho' : p ≠ 2 ∨ ¬2 ∣ v := ho.imp_right fun hn ht =>
      hn (Nat.dvd_trans ht (Nat.dvd_mul_left ..))
    have ho'' : p ≠ 2 ∨ r ≠ 2 := ho.imp_right fun hn he =>
      hn (by rw [he];exact Nat.dvd_mul_right ..)
    rw [Nat.mul_assoc r v] at hl ⊢
    have hd' : p*(v*x) ∣ n := Nat.dvd_trans
      (Nat.mul_dvd_mul_left p (Nat.dvd_mul_left ..)) hl
    have := Nat.le_mul_of_pos_left x hv
    exact Nat.le_trans (ih v hy hv ho' hd')
      (h p r (v*x) ⟨hp,hr,ho''⟩ (by omega) (by rw [Nat.mul_assoc];exact hl))

theorem OrbitPriorAt.row (h : OrbitPriorAt n) (hu : 0 < u) (hv : 0 < v) (hx : 1 < x)
    (ho : ¬2 ∣ u ∨ ¬2 ∣ v) (hl : u*(v*x) ∣ n) : Q u x ≤ Q u (v*x) := by
  induction u using Nat.strongRecOn generalizing x with
  | ind u ih =>
    by_cases he : u=1
    · have h₁ := positive (by omega : 0<x)
      have h₂ := positive (Nat.mul_pos hv (by omega : 0<x))
      rw [he,Q,Q,Nat.one_mul,Nat.one_mul,Nat.div_self h₁,Nat.div_self h₂]
      exact Nat.le_refl _
    obtain ⟨p,hp,c,hd⟩ := prime_factor (by omega : 1<u)
    rw [Nat.mul_comm p c] at hd
    subst u
    have h₁ := hp.large
    have hc := Nat.pos_of_mul_pos_right hu
    have hh := lt_index h₁ hc
    rw [Nat.mul_comm p c] at hh
    have he := ho.imp_left fun hn ht => hn (Nat.dvd_trans ht (Nat.dvd_mul_right ..))
    have ho' : p ≠ 2 ∨ ¬2 ∣ v := ho.imp_left fun hn he =>
      hn (by rw [he];exact Nat.dvd_mul_left ..)
    rw [Nat.mul_assoc c p] at hl
    have hf := h.scale hp hx hv ho' (Nat.dvd_trans (Nat.dvd_mul_left ..) hl)
    rw [q_mul (by omega : 0<p) (by omega : 0<x),
      q_mul (by omega : 0<p) (Nat.mul_pos hv (by omega : 0<x)),Nat.mul_left_comm p v]
    exact Nat.mul_le_mul (ih c hh hc (Nat.lt_trans hx (lt_index h₁ (by omega)))
      he (by rwa [Nat.mul_left_comm v p])) hf

end A211384Rounding
#print axioms A211384Rounding.OrbitPriorAt.scale
#print axioms A211384Rounding.OrbitPriorAt.row
