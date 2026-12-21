import A211384Track22FiniteGreedyOriginWidePayLayers

/-!
# The residual of each edge is supported by one fixed quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K S T : Finset Nat}

theorem origin_pay_support (hn : 0<n) (_hy : 0<y) (hx : 0<x) (hd : x∣y) (he : y∣n) (hl : r*y∣n) :
    residual (a (r*y)) (b*a y)∣residual (Q (n/x) x) b := by
  have hu := (residual_spec (q_pos (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_trans hd he)) hx) hx)).mp
    (Nat.dvd_refl (residual (Q (n/x) x) b))
  have hv := Nat.mul_dvd_mul_right hu (a x)
  rw [quot,Nat.div_mul_cancel (Nat.dvd_trans hd he),Nat.mul_assoc _ b] at hv
  apply (residual_spec (positive (Nat.pos_of_dvd_of_pos hl hn))).mpr
  exact Nat.dvd_trans (divides hl) (Nat.dvd_trans hv
    (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ (divides hd))))

theorem OriginFace.edge_prime (o : OriginFace n x c K) (h : Prior n) (hn : 0<n)
    (hs : S⊂K) (hr : r∈S) (hb : 0<b) (hv : 0<v)
    (hc : v^(residual (Q (n/x) x) b).primeFactors.card*b≤c) :
    ∃ t∈(residual (Q (n/x) x) b).primeFactors,
      v<t^((a (originFaceIndex x S)).factorization t-
        (a (originFaceIndex x (S.erase r))).factorization t) := by
  let y := originFaceIndex x (S.erase r)
  have h₁ := o.layer h hn hs hr
  have h₂ : S.erase r⊆K := (Finset.erase_subset ..).trans hs.1
  have hy : 0<y := o.pos h₂
  have hx := Nat.zero_lt_of_lt o.large
  have he : y∣n := o.dvd h₂
  have hd : x∣y := Nat.dvd_mul_left ..
  have hl : r*y∣n := Nat.dvd_trans (dvd_of_eq (origin_face_index_join _ hr)) (o.dvd hs.1)
  have h₃ := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hc h₁) (positive hy)
  rw [Nat.mul_assoc _ b,quot] at h₃
  obtain ⟨t,ht,h₄⟩ := origin_tall_large (Nat.mul_pos hb (positive hy))
    (Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (q_pos (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_trans hd he)) hx) hx))
    (positive (Nat.pos_of_dvd_of_pos hl hn)) h₃ (origin_pay_support hn hy hx hd he hl) hv le_rfl
  rw [origin_value_mul hb (positive hy)] at h₄
  change v<t^((a (r*y)).factorization t-_) at h₄
  rw [show r*y=originFaceIndex x S from origin_face_index_join _ hr] at h₄
  refine ⟨t,ht,lt_of_lt_of_le h₄ (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp ht).1.pos ?_)⟩
  unfold y
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_pay_support
#print axioms A211384Rounding.OriginFace.edge_prime
