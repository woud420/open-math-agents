import A211384Track22FiniteOrbitPair
import A211384Track22FiniteGreedyOriginAssign

/-!
# Averaging pairwise bounds on assigned parts of an lcm
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {e : Finset Nat} {f : Nat → Nat}

set_option exponentiation.threshold 1024 in
theorem orbit_pair_average (hn : e.card=7)
    (hh : ∀ r∈e,∀ s∈e,r≠s → (f r*f s)^21≤b^22) :
    (∏ r∈e,f r)^3≤b^11 := by
  let u := ∏ r∈e,f r
  have h₀ : ∀ r∈e,(f r^5*u)^21≤(b^22)^6 := by
    intro r hr
    have h₁ := Finset.prod_le_prod' (s:=e.erase r)
      (f:=fun s=>(f r*f s)^21) (g:=fun _=>b^22)
      (fun s hs=>hh r hr s (Finset.mem_erase.mp hs).2 (Finset.mem_erase.mp hs).1.symm)
    rw [Finset.prod_pow,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,
      Finset.card_erase_of_mem hr,hn] at h₁
    change (f r^6*(∏ i∈e.erase r,f i))^21≤(b^22)^6 at h₁
    dsimp [u]
    rw [←Finset.mul_prod_erase e f hr,←Nat.mul_assoc,←Nat.pow_succ]
    exact h₁
  have h₂ := Finset.prod_le_prod' h₀
  rw [Finset.prod_pow,Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_const,
    Finset.prod_const,hn] at h₂
  change (u^5*u^7)^21≤((b^22)^6)^7 at h₂
  rw [←Nat.pow_add,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at h₂
  by_contra! hl
  have h₃ := Nat.pow_lt_pow_left hl (by decide : (84:Nat)≠0)
  rw [←Nat.pow_mul,←Nat.pow_mul] at h₃
  exact not_lt_of_ge h₂ h₃

end A211384Rounding
#print axioms A211384Rounding.orbit_pair_average
