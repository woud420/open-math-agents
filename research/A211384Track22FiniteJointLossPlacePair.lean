import A211384Track22FiniteJointLossPlace

/-!
# The predecessor covers a binary pair times a term at a twenty-ninth of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_place_one (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hp : 2<r) :
    Q 2 (z/r)*a (z/5)≤a (z-1) := by
  obtain ⟨hx,he⟩ := joint_place_composite hc hr
  let j := 2*((r-3)/4)+1
  have hh := odd_prime_not_even (prime_iff.mpr (Nat.mem_primeFactors.mp hr).1) hp
  have ht : 0<j ∧ ¬2∣j ∧ 2*j<r ∧ r≤5*j := by unfold j;omega
  have h₁ := Nat.mul_le_mul_right (z/r) ht.2.2.2
  have h₂ := Nat.mul_lt_mul_of_pos_right ht.2.2.1 (by omega : 0<z/r)
  rw [he,Nat.mul_assoc] at h₁ h₂
  exact h.origin_join (by decide) hx ht.1 (.inr ht.2.1) (by omega) (by omega) (by omega)

theorem Prior.joint_place_shift (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors) (hl : JointBinaryPlaces r s) :
    Q 2 (z/r)*Q 2 (z/s)*a (z/29)≤a (z-1) := by
  obtain ⟨i,j,hi,hj,ho,ho',h₁,h₂,h₃⟩ := hl
  obtain ⟨hx,he⟩ := joint_place_composite hc hr
  obtain ⟨hy,hf⟩ := joint_place_composite hc hs
  have hz := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hr).2.2
  have hv := Nat.mul_le_mul_right ((z/r)*(z/s)) h₂
  rw [show 2*j*r*((z/r)*(z/s))=2*(j*(z/s))*(r*(z/r)) by ac_rfl,
    show i*s*((z/r)*(z/s))=i*(z/r)*(s*(z/s)) by ac_rfl,he,hf] at hv
  have hw := Nat.mul_lt_mul_of_pos_right h₁ (by omega : 0<z/r)
  rw [he,Nat.mul_assoc] at hw
  have hp := Nat.mul_le_mul_right (z/s) h₃
  rw [hf,Nat.mul_assoc] at hp
  have h₄ := Nat.le_of_mul_le_mul_right hv hz
  have h₅ := Nat.le_mul_of_pos_left (i*(z/r)) (by decide : 0<2)
  rw [Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_left _
    (h.origin_join (by decide) hy hj (.inr ho') (by omega) h₄ (by omega)))
    (h.origin_join (by decide) hx hi (.inr ho) (le_refl _) (by omega) (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_place_one
#print axioms A211384Rounding.Prior.joint_place_shift
