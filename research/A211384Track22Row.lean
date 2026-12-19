import A211384Track22NearFactor

/-!
# Product comparisons with weak prior inequalities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Prior.scale (h : Prior n) (hp : IsPrime p) (hx : 1<x) (hu : 0<u)
    (ho : p≠2 ∨ ¬2∣u) (hl : p*(u*x)<n) : Q p x≤Q p (u*x) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases he : u=1
    · rw [he,Nat.one_mul];exact Nat.le_refl _
    obtain ⟨r,hr,v,hd⟩ := prime_factor (by omega : 1<u)
    subst u
    have hv := Nat.pos_of_mul_pos_left hu
    have hy := lt_index hr.large hv
    have hm := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hy
      (by omega : 0<x)) (by have := hp.large;omega : 0<p)
    have ho' : p≠2 ∨ ¬2∣v := ho.imp_right fun hn ht =>
      hn (Nat.dvd_trans ht (Nat.dvd_mul_left ..))
    have ho'' : p≠2 ∨ r≠2 := ho.imp_right fun hn he =>
      hn (by rw [he];exact Nat.dvd_mul_right ..)
    rw [Nat.mul_assoc r v] at hl ⊢
    have hh := Nat.le_mul_of_pos_left x hv
    exact Nat.le_trans (ih v hy hv ho' (by rw [Nat.mul_assoc r v] at hm;omega))
      (h p r (v*x) ⟨hp,hr,ho''⟩ (by omega) (by rw [Nat.mul_assoc];exact hl))

theorem q_mul (_hp : 0<p) (hx : 0<x) : Q (u*p) x=Q u (p*x)*Q p x := by
  apply Nat.eq_of_mul_eq_mul_right (positive hx)
  rw [Nat.mul_assoc,quot,quot,quot,Nat.mul_assoc]

theorem Prior.row (h : Prior n) (hu : 0<u) (hv : 0<v) (hx : 1<x)
    (ho : ¬2∣u ∨ ¬2∣v) (hl : u*(v*x)<n) : Q u x≤Q u (v*x) := by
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
    have hm := Nat.le_mul_of_pos_left (p*(v*x)) hc
    have he := ho.imp_left fun hn ht => hn (Nat.dvd_trans ht (Nat.dvd_mul_right ..))
    have ho' : p≠2 ∨ ¬2∣v := ho.imp_left fun hn he =>
      hn (by rw [he];exact Nat.dvd_mul_left ..)
    rw [Nat.mul_assoc c p] at hl
    have hf := h.scale hp hx hv ho' (by omega)
    rw [q_mul (by omega : 0<p) (by omega : 0<x),
      q_mul (by omega : 0<p) (Nat.mul_pos hv (by omega : 0<x)),Nat.mul_left_comm p v]
    exact Nat.mul_le_mul (ih c hh hc (Nat.lt_trans hx (lt_index h₁ (by omega)))
      he (by rwa [Nat.mul_left_comm v p])) hf

theorem Prior.product (h : Prior n) (hu : 0<u) (hv : 0<v) (hx : 1<x)
    (ho : ¬2∣u ∨ ¬2∣v) (hl : u*(v*x)<n) :
    a (u*x)*a (v*x)≤a (u*(v*x))*a x := by
  have h₁ := Nat.mul_le_mul_right (a (v*x)) (h.row hu hv hx ho hl)
  rw [quot] at h₁
  have h₂ := Nat.mul_le_mul_right (a x) h₁
  rw [Nat.mul_assoc,Nat.mul_comm (a (v*x)),←Nat.mul_assoc,quot] at h₂
  exact h₂

end A211384Rounding
#print axioms A211384Rounding.Prior.scale
#print axioms A211384Rounding.q_mul
#print axioms A211384Rounding.Prior.row
#print axioms A211384Rounding.Prior.product
