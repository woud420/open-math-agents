import A211384Track22FiniteOrbitPrefixUnique
import A211384Track22OrbitReverseAt
import A211384Track22OriginTall

/-!
# Computing the contribution of one exceptional factor from the prefix
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitPrefixOther (f : Nat → Nat) (p z i : Nat) :=
  ((primeRows z).erase i).lcm (fun j=>residual (f (p*j)) (f z))

def orbitPrefixUnique (f : Nat → Nat) (p z i : Nat) :=
  residual (residual (f (p*i)) (f z)) (orbitPrefixOther f p z i)

theorem orbit_prefix_cost {f : Nat → Nat} (hp : IsPrime p) (hz : 1<z)
    (hf : ∀ d,1≤d → d≤p*z/2 → f d=a d) (hi : i∈primeRows z) :
    f z=a z ∧ orbitPrefixOther f p z i=orbitOther p z i ∧
      orbitPrefixUnique f p z i=orbitUnique p z i := by
  have hp' := hp.large
  have hm := Nat.mul_le_mul_right z (show 2≤p by omega)
  have hz' := hf z (by omega) (by omega)
  have hj (j : Nat) (hh : j∈primeRows z) : f (p*j)=a (p*j) := by
    obtain ⟨⟨hj,hl,hd⟩,_⟩ := (prime_rows_iff (by omega : 0<z)).mp hh
    have ht : 2*j≤z := by
      obtain ⟨r,hr⟩ := hd
      have hr' : 2≤r := by
        by_contra! hw
        rcases (by omega : r=0 ∨ r=1) with rfl|rfl <;> simp at hr <;> omega
      have := Nat.mul_le_mul_left j hr'
      omega
    have h₁ := Nat.mul_le_mul_left p ht
    rw [Nat.mul_left_comm] at h₁
    exact hf _ (Nat.mul_pos (by omega) hj) (by omega)
  have ho : orbitPrefixOther f p z i=orbitOther p z i := by
    apply Finset.lcm_congr rfl
    intro j h
    rw [hj j (Finset.mem_erase.mp h).2,hz']
    rfl
  exact ⟨hz',ho,by rw [orbitPrefixUnique,ho,hj i hi,hz'];rfl⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_prefix_cost
