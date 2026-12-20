import A211384Track22OriginCornerLink
import A211384Track22FiniteCornerAll

/-!
# Shared powers survive in both earlier quotients with full side multiplicities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem CornerIndex.exact (h : CornerIndex z i) (hp : IsPrime p)
    (hh : ¬a (p*i)∣a z) : ¬p∣z/i ∧ ∀ k, p^k∣z → p^k∣i := by
  have hv : ¬p∣z/i := by
    intro hd
    apply hh
    apply divides
    exact Nat.dvd_trans (Nat.mul_dvd_mul_right hd _) (by rw [h.complement.2.2])
  exact ⟨hv,fun _ hk=>tie_row_power hp h.2.2 hv hk⟩

def CornerSupply (p z b t i : Nat) :=
  CornerIndex z i ∧ ¬a (p*i)∣a z ∧ ¬p∣z/i ∧ (∀ k, p^k∣z → p^k∣i) ∧
    t∣multiplier (p*i) ∧ t∣Q p i ∧ b*a (p*i)≤(b+1)*a (p*i-1)

theorem corner_supply (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hb : 3≤b) (ht : b<t)
    (hd : t∣cornerRaw p q z i j) (hm : t∣multiplier (p*i)) :
    CornerSupply p z b t i := by
  have hu := corner_link_left hp.large hq.large hi.1 hj.1 hz hj.2.2 (by omega) hd
  obtain ⟨he,hv⟩ := hi.exact hp hu
  have hx := Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi.1
  have hh := Nat.lt_of_lt_of_le ht (Nat.le_of_dvd (mul_pos_of_step hx) hm)
  have hl : 3≤p*i := by
    by_contra! hw
    have h₁ := lt_index hp.large hi.1
    have h₂ := hi.1
    rw [show p*i=2 by omega] at hh
    have : multiplier 2≤3 := by decide
    omega
  have h₁ : multiplier (p*i)∣Q p i := by
    apply Nat.dvd_of_mul_dvd_mul_right (positive hi.1)
    rw [quot,←multiplier_eq hx]
    exact Nat.mul_dvd_mul_left _ (in_modulus hp.large hi.1)
  exact ⟨hi,hu,he,hv,hm,Nat.dvd_trans hm h₁,shift_mult_le hl hh⟩

end A211384Rounding
#print axioms A211384Rounding.CornerIndex.exact
#print axioms A211384Rounding.corner_supply
