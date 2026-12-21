import A211384Track22FiniteOrbitInsetLimit
import A211384Track22OrbitInsetProduct

/-!
# An arbitrarily large product margin at any fixed fraction of the index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_inset_products (b k : Nat) (hk : 0 < k) :
    ∃ w, ∀ n x y, Prior n → w ≤ x → 16*k ≤ y → x*y ≤ k*n →
      b*(a x*a y) < a (x*y/k) := by
  obtain ⟨u,hu⟩ := doubling_bound (b*a (4*k))
  refine ⟨u+16*k,?_⟩
  intro n x y h hx hy hn
  apply h.orbit_inset_threshold hk (by omega) hy hn
  intro t ht hl
  exact Nat.lt_of_not_ge fun hh => (by have := hu n t h hl hh;omega)

theorem orbit_inset_earlier (b k : Nat) (hk : 0 < k) :
    ∃ w, ∀ x y : ℕ, w ≤ x → 16*k ≤ y →
      OMA.S_oeis_a211384.a (x*y/k) ≤
        b*(OMA.S_oeis_a211384.a x*OMA.S_oeis_a211384.a y) →
      ∃ p q z : ℕ, p.Prime ∧ q.Prime ∧ (p≠2 ∨ q≠2) ∧
        1<z ∧ k*(p*q*z) < x*y ∧
        OMA.S_oeis_a211384.a (p*(q*z))/OMA.S_oeis_a211384.a (q*z) <
          OMA.S_oeis_a211384.a (p*z)/OMA.S_oeis_a211384.a z := by
  obtain ⟨w,hw⟩ := orbit_inset_products b k hk
  refine ⟨w,?_⟩
  intro x y hx hy hs
  rw [← a_eq,← a_eq,← a_eq] at hs
  let n := (x*y+k-1)/k
  have ht : k*n ≤ x*y+k-1 := Nat.mul_div_le ..
  have hu : x*y ≤ k*n := by
    have := Nat.lt_mul_div_succ (x*y+k-1) hk
    change x*y+k-1 < k*(n+1) at this
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  have hn : ¬Prior n := fun h => Nat.not_lt_of_le hs (hw n x y h hx hy hu)
  obtain ⟨p,q,z,hp,hq,ho,hz,hl,hd⟩ := prior_iff.mp hn
  have := Nat.mul_le_mul_left k (show p*q*z+1 ≤ n from hl)
  rw [Nat.mul_add,Nat.mul_one] at this
  exact ⟨p,q,z,hp,hq,ho,hz,by omega,hd⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_inset_products
#print axioms A211384Rounding.orbit_inset_earlier
