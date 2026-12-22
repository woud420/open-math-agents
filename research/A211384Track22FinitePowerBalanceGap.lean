import A211384Track22FinitePowerBalanceUnit
import A211384Track22OrbitMeshBase

/-!
# A simultaneous square-root bound

Both k=Q_j(p) and D=a(j(p+1))−a(jp) are multiples of a(j).
Hence at any factored predecessor mj=p−1, equality HD=k or
a(p−1)a(j)k < (HD−k)(k+D). For the exact square, every
nonconstant interval has D² > k² + a(p−1)a(j)k.
-/

namespace A211384Rounding.PowerLoss

variable {p m j c H : ℕ}

theorem section_dvd (j p : ℕ) : a j ∣ sectionRise p j :=
  Nat.dvd_sub (divides (Nat.dvd_mul_right ..)) (divides (Nat.dvd_mul_right ..))

theorem SquarePair.test (b : SquarePair p c H) (he : m*j = p-1) :
    (Q j p = H*sectionRise p j ∧ Q m (j*(p+1))*sectionRise p j = a (p-1)) ∨
    a (p-1)*a j*Q j p < (H*sectionRise p j-Q j p)*(Q j p+sectionRise p j) := by
  have h := b.balance he
  have hd := orbit_mesh_left (prime_iff.mpr b.prime) b.large
    (show j ∣ p-1 from ⟨m,by rw [Nat.mul_comm,he]⟩)
  rcases h.direct.eq_or_lt with hh|hh
  · exact .inl (h.zero hh).symm
  exact .inr (h.cancel_bound hd (section_dvd j p) hh)

theorem FinalBand.pair (b : FinalBand p 1) : SquarePair p 1 1 :=
  ⟨b.prime,b.large,by decide,le_rfl,b.left,b.right⟩

theorem FinalBand.square_cost (b : FinalBand p 1) (he : m*j = p-1)
    (hn : ¬ FlatBand p 1 m j) :
    Q j p^2 + a (p-1)*a j*Q j p < sectionRise p j^2 := by
  have h := b.pair.balance he
  have hd := orbit_mesh_left (prime_iff.mpr b.prime) b.large
    (show j ∣ p-1 from ⟨m,by rw [Nat.mul_comm,he]⟩)
  apply h.square hd (section_dvd j p)
  exact lt_of_le_of_ne h.direct fun hh =>
    hn ⟨b,he,Nat.eq_of_mul_eq_mul_right h.positives.2.1 (hh.trans h.left.symm)⟩

theorem FinalBand.dilation (b : FinalBand p 1) (he : m*j = p-1)
    (hn : ¬ FlatBand p 1 m j) :
    a p * a j^2 < sectionRise p j^2 := by
  have hd := orbit_mesh_left (prime_iff.mpr b.prime) b.large
    (show j ∣ p-1 from ⟨m,by rw [Nat.mul_comm,he]⟩)
  have h := Nat.le_of_dvd (b.pair.balance he).positives.2.1 hd
  refine lt_of_le_of_lt ?_ (b.square_cost he hn)
  rw [prime_step (prime_iff.mpr b.prime) b.large,Nat.add_mul,Nat.one_mul,
    Nat.add_comm,Nat.mul_assoc (a (p-1)),sq (a j)]
  exact Nat.add_le_add (by rw [sq];exact Nat.mul_le_mul h h)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.SquarePair.test
#print axioms A211384Rounding.PowerLoss.FinalBand.dilation
