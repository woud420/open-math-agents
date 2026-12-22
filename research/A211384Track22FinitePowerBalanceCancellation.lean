import A211384Track22FinitePowerBalanceGap

/-!
# A factored integer for every earlier section

For g dividing k and D the product (HD−k)(k+D) is
a multiple of g(kX+D). If the product is nonzero this
supplies the lower bound without the term at p².
-/

namespace A211384Rounding.PowerLoss

variable {X Y H c u v k D g s m p j : ℕ}

theorem Balance.divisor (b : Balance X Y H c u v k D)
    (hg : g ∣ k) (hd : g ∣ D) :
    g*(k*X+D) ∣ (H*D-k)*(k+D) := by
  obtain ⟨w,hw⟩ := b.cancel hg hd
  refine ⟨w, Nat.eq_of_mul_eq_mul_left b.pos ?_⟩
  calc
    _ = (Y*(H*D-k))*(k+D) := by ring
    _ = ((Y*H-v*k)*(k+D))*(k*X+D) := by rw [b.surplus];ring
    _ = _ := by rw [hw];ring

theorem Balance.difference (b : Balance X Y 1 c u v k D)
    (hg : g ∣ k) (hd : g ∣ D) :
    ∃ w, D^2 = k^2 + g*(k*X+D)*w := by
  obtain ⟨w,hw⟩ := b.divisor hg hd
  have he := b.identity
  rw [Nat.one_mul D] at he hw
  have ht := Nat.le_of_mul_le_mul_left (show u*k ≤ u*D by omega) b.positives.1
  refine ⟨w,?_⟩
  rw [← hw,Nat.mul_comm (D-k),Nat.add_comm k D,← Nat.pow_two_sub_pow_two,
    Nat.add_sub_of_le (Nat.pow_le_pow_left ht 2)]

theorem SquarePair.divisor (b : SquarePair p c H) (he : m*j = p-1)
    (hg : g ∣ Q j p) (hd : g ∣ sectionRise p j) :
    g*a (j*(p+1)) ∣ (H*sectionRise p j-Q j p)*(Q j p+sectionRise p j) := by
  have h := (b.balance he).divisor hg hd
  have h₁ := term_mono (Nat.mul_le_mul_left j (by omega : p ≤ p+1))
  rwa [quot,show a (j*p)+sectionRise p j = a (j*(p+1)) by
    unfold sectionRise;omega] at h

theorem SquarePair.all (b : SquarePair p c H) (he : m*j = p-1) :
    a j*a (j*(p+1)) ∣ (H*sectionRise p j-Q j p)*(Q j p+sectionRise p j) :=
  b.divisor he (orbit_mesh_left (prime_iff.mpr b.prime) b.large
    ⟨m,by rw [Nat.mul_comm,he]⟩) (section_dvd j p)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.SquarePair.all
