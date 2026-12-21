import A211384Track22OrbitBowHalf

/-!
# The exact quotient loss across the two factorizations of consecutive indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_unit (hd : 0 < d) (he : d < q)
    (hn : s*d=t*q+1) (hs : a (s*d)=a (s*d-1)+1) :
    Q t q < Q s d ∧
    (Q s d-Q t q)*a d=Q t q*(a q-a d)+1 ∧
    (Q s d-Q t q)*a q=Q s d*(a q-a d)+1 := by
  have hg := gap (Nat.le_of_lt he)
  have h₀ : Q t q < Q s d := by
    have hv := orbit_bow_gain he (by omega : t*q<s*d) (c:=0) (by omega)
    omega
  have h₁ : Q s d*a d=Q t q*a q+1 := by rw [quot,quot,hs,hn,Nat.add_sub_cancel]
  have h₂ := Nat.mul_le_mul_left (Q t q) (term_mono (Nat.le_of_lt he))
  have h₃ := Nat.mul_le_mul_left (Q s d) (term_mono (Nat.le_of_lt he))
  have h₄ := positive hd
  refine ⟨h₀,?_,?_⟩ <;> rw [Nat.sub_mul,Nat.mul_sub] <;> omega

theorem orbit_bow_successor (hp : 1 < p) (hs : a (p*p)=a (p*p-1)+1) :
    Q (p-1) (p+1)<Q p p ∧
    (Q p p-Q (p-1) (p+1))*a p = Q (p-1) (p+1)*(a (p+1)-a p)+1 ∧
    (Q p p-Q (p-1) (p+1))*a (p+1) = Q p p*(a (p+1)-a p)+1 :=
  orbit_bow_unit (by omega) (by omega) (by have := orbit_bow_id (by omega : 1 ≤ p);omega) hs

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_unit
#print axioms A211384Rounding.orbit_bow_successor
