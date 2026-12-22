import A211384Track22FinitePowerBandStrict

/-!
# The multiplier of a narrow unit step divides earlier quotients

Let a(p²)=X(Yh+1) and a(p(p-1))=XYh. At a constant scale m,
with mj=p-1, Q_j(p) = kh and Q_j(p+1) a(p+1)=k(Xh+1).
In particular h divides Q_j(p), and k is a multiple of a(j).
-/

namespace A211384Rounding.PowerLoss

variable {p m j h t d : ℕ}

theorem FlatBand.extract (b : FlatBand p h m j) :
    ∃ k, 0 < k ∧ a j ∣ k ∧ a (p-1) = Q m (j*p)*k ∧
      Q j p = k*h ∧ Q j (p+1)*a (p+1) = k*(a p*h+1) := by
  obtain ⟨k,hk,hy,hu,hv⟩ := b.formula
  have h₁ := divides (Nat.dvd_mul_right j p)
  have h₂ := divides (Nat.dvd_mul_right j (p+1))
  rw [hu] at h₁
  rw [hv,Nat.mul_add,Nat.mul_one] at h₂
  refine ⟨k,hk,(Nat.dvd_add_right h₁).mp h₂,hy,?_,by rwa [quot]⟩
  apply Nat.eq_of_mul_eq_mul_right (positive b.prime.pos)
  rw [quot,hu,Nat.mul_comm (a p),Nat.mul_assoc]

theorem FlatBand.common (b : FlatBand p h m j) :
    a j*h ∣ Q j p ∧ Q m (j*p) ∣ Q (p-1) (p+1) ∧
    Q m (j*p) ∣ a (p-1) := by
  obtain ⟨k,hk,hk',hy,hu,hv⟩ := b.extract
  refine ⟨by rw [hu];exact Nat.mul_dvd_mul hk' dvd_rfl,?_,⟨k,hy⟩⟩
  refine ⟨Q j (p+1),?_⟩
  have h₁ := band_chain (m:=m) (l:=j) (show 0 < p+1 by omega)
  rw [b.split,b.equal] at h₁
  exact h₁

theorem FinalBand.divided (b : FinalBand p h) (he : m*j = p-1) :
    FlatBand p h m j ∨ ∃ t, BandWitness m (j*p) (j*(p+1)) t := by
  have hp := b.large
  have hm := Nat.pos_of_mul_pos_right (by omega : 0 < m*j)
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have hl := Nat.le_mul_of_pos_left p hj
  have hw : a (m*(j*(p+1))) ≤ a (m*(j*p))+a (j*p) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc m,he]
    have := term_mono (by omega : p-1 ≤ j*p)
    have := b.width
    omega
  have hu := Nat.mul_lt_mul_of_pos_left (by omega : p < p+1) hj
  rcases (band_antitone hw le_rfl hu le_rfl).eq_or_lt with h|h
  · exact .inl ⟨b,he,h⟩
  exact .inr (band_witness hm (by omega) hu hw h)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.FlatBand.common
#print axioms A211384Rounding.PowerLoss.FinalBand.divided
