import A211384Track22SpreadTrial

/-!
# Deleting a factor from a pair of neighboring complementary divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {P R S F H : Nat}

structure NearPair (y w P R S F H : Nat) : Prop where
  prod : y=H*(R*(S*F))
  either : H=1 ∨ H=P
  positive : 0<R ∧ 0<S ∧ 0<F
  scale : 2*w≤R*F ∧ 2*w≤S*F
  close : R≠S ∧ S≤6*R ∧ R≤6*S
  enough : 17≤F
  spare : ∀ r, Factor F r → ∃ s, Factor F s ∧ r≠s

theorem NearPair.flip (g : NearPair y w P R S F H) : NearPair y w P S R F H :=
  ⟨by rw [g.prod,Nat.mul_left_comm R],g.either,
    ⟨g.positive.2.1,g.positive.1,g.positive.2.2⟩,g.scale.symm,
    ⟨g.close.1.symm,g.close.2.symm⟩,g.enough,g.spare⟩

theorem NearPair.part (g : NearPair y w P R S F H) (hd : k∣F) : k*R∣y :=
  Nat.dvd_trans (Nat.mul_dvd_mul_right hd R)
    ⟨H*S,by rw [g.prod];ac_rfl⟩

theorem NearPair.lt (g : NearPair y w P R S F H) (hd : k∣F)
    (hh : 0<H) (hs : 1<S) : k*R<y := by
  have hl := Nat.mul_le_mul_right R (Nat.le_of_dvd g.positive.2.2 hd)
  have ht := lt_index hs (Nat.mul_pos g.positive.2.2 g.positive.1)
  apply Nat.lt_of_le_of_lt hl
  apply Nat.lt_of_lt_of_le ht
  rw [g.prod,show R*(S*F)=S*(F*R) by ac_rfl]
  exact Nat.le_mul_of_pos_left _ hh

theorem NearPair.large_div (g : NearPair y w P R S F H)
    (h : SpreadTrial n b y w P) (hp : 0<P)
    (hr : IsPrime r) (he : F=r*k) : 2*w≤k*R := by
  have hi := h.cofactor r (H*(R*(S*k))) hr (by rw [g.prod,he];ac_rfl)
  apply Nat.le_of_not_gt
  intro hu
  have hl : R≤k*R := Nat.le_mul_of_pos_left _
    (Nat.pos_of_mul_pos_left (by rw [←he];exact g.positive.2.2 : 0<r*k))
  have hv := Nat.mul_le_mul_left k g.close.2.1
  rw [Nat.mul_left_comm k 6,Nat.mul_comm k S] at hv
  have h₁ := Nat.mul_lt_mul_of_lt_of_lt (by omega : R<2*w) (by omega : S*k<12*w)
  have h₂ : H≤P := by rcases g.either with e|e <;> omega
  have h₃ := Nat.mul_le_mul_right (R*(S*k)) h₂
  have h₄ := Nat.mul_lt_mul_of_pos_left h₁ hp
  rw [show P*(2*w*(12*w))=24*w*w*P by
    rw [show 24=2*12 by decide];ac_rfl] at h₄
  omega

end A211384Rounding
#print axioms A211384Rounding.NearPair.flip
#print axioms A211384Rounding.NearPair.part
#print axioms A211384Rounding.NearPair.lt
#print axioms A211384Rounding.NearPair.large_div
