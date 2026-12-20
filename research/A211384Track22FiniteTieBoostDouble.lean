import A211384Track22FiniteTieBoostLocal
import A211384Track22InterpTiePrice

/-!
# A second charge to the right of every doubled projection
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_charge_right (h : Prior n) (hq : 1<q)
    (hn : 2*(q*(i+1))<n) (ho : 2∣i) :
    Q 2 q*a (2*(q*i)) ≤ Q 2 (q*i)*a (q*(2*i+2)) := by
  have hp := h.scale twoPrime hq (by omega : 0< i+1) (.inr (by omega)) (by
    rw [Nat.mul_comm (i+1)];exact hn)
  rw [Nat.mul_comm (i+1)] at hp
  have hh := Nat.mul_le_mul hp (term_mono (Nat.mul_le_mul_left q (Nat.le_succ i)))
  rw [quot] at hh
  rw [←quot 2 (q*i),Nat.mul_left_comm, show q*(2*i+2)=2*(q*(i+1)) by
    rw [show 2*i+2=2*(i+1) by omega];ac_rfl]
  exact Nat.mul_le_mul_left _ hh

def tieBlocks (z : Nat) := (tieCharged z).erase z

theorem tie_blocks (hi : i∈tieBlocks z) (hz : 4∣z) :
    1< i ∧ 4∣i ∧ 3*i≤z ∧ ∃ r, z=r*i ∧ 1<r ∧ ¬2∣r := by
  obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hi
  obtain ⟨hu,hl,ho⟩ := Finset.mem_filter.mp hi
  have he := (Nat.div_mul_cancel (Nat.mem_divisors.mp hu).1).symm
  have hp : 3≤z/i := by
    have hne : z/i≠1 := fun hh => hn (by rw [hh,Nat.one_mul] at he;exact he.symm)
    have := Nat.zero_le (z/i)
    omega
  have hd : 4∣i := by
    have hc : Nat.Coprime (z/i) 4 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr ho).symm.pow_right 2
    exact hc.symm.dvd_of_dvd_mul_left (by rwa [←he])
  exact ⟨hl,hd,Nat.le_trans (Nat.mul_le_mul_right _ hp) (Nat.le_of_eq he.symm),
    _,he,by omega,ho⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_charge_right
#print axioms A211384Rounding.tie_blocks
