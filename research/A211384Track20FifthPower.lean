import A211384Track20FifthRight

/-!
# A fifth power bound from the two binary congruences
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {G h W Y F A b c f U S V X : ℕ}

theorem fifth_size {w v s : ℕ} (hc : 4*c<A) (hc₀ : 0<c) (hm : 7≤ m)
    (ha : 4≤A) (hw : 2≤W) (hu : 4*m*W<U) (hs : S=A^2*W) (hg : G=A^2*U)
    (ha' : A=2^w) (hu' : U=2^v) (hs' : S=2^s)
    (ht : ∀ x, x∣S → x∣U → x∣1+c^2*m)
    (hd : A*U∣(m*S)^2+(1+c^2*m)+c^2*U+2*m*S*(A*U-1)) :
    2^19*W^5<G^2 := by
  have hau : 0<A*U := Nat.mul_pos (by omega) (by omega)
  rcases le_total s v with h|h
  · have h₀ : S∣1+c^2*m := ht _ dvd_rfl (by rw [hs',hu'];exact pow_dvd_pow _ h)
    have h₁ := Nat.le_of_dvd (by omega) h₀
    obtain ⟨h₂,h₃⟩ := (fifth_bounds (q:=1) hc hc₀ hm hw hu hs hg).2.1 h₁
    apply fifth_bound_left ha hs hg h₂ h₃
    have h₄ {x : ℕ} := fifth_left (X:=x) hd h₀
    have h₅ : 0<c^4*m+c^2+2*S := by positivity
    rcases le_total v (s*2) with hv|hv
    · exact .inl (Nat.le_of_dvd h₅
        (h₄ (x:=U) (by rw [hu',hs',←pow_mul];exact pow_dvd_pow _ hv) dvd_rfl hau))
    exact .inr (Nat.le_of_dvd h₅
      (h₄ dvd_rfl (by rw [hu',hs',←pow_mul];exact pow_dvd_pow _ hv) hau))
  obtain ⟨q,hq⟩ := ht U (by rw [hs',hu'];exact pow_dvd_pow _ h) dvd_rfl
  obtain ⟨h₀,h₁⟩ := (fifth_bounds hc hc₀ hm hw hu hs hg).2.2 hq
  have h₂ : 28*W<U := by
    have := Nat.mul_le_mul_right W hm
    linarith only [hu,this]
  have h₃ : S=U*2^(s-v) := by rw [hu',hs',←pow_add,Nat.add_sub_of_le h]
  have h₄ : 0<q := Nat.pos_of_mul_pos_left (show 0<U*q by omega)
  have h₅ : 1< m*q := by have := Nat.le_mul_of_pos_right m h₄;omega
  apply fifth_bound_right hw h₀ h₂ hs hg h₃ h₁
  have h₆ (x : ℕ) (hx : x∣A) (hy : x∣2^(s-v)) (hz : x∣U) :=
    (fifth_right hd hq h₃ hx hy hz (by omega) h₅).le
  rw [hu',ha'] at h₆ ⊢
  rcases le_total w v with h₇|h₇
  · rcases le_total w (s-v) with h₈|h₈
    · exact .inl (h₆ _ dvd_rfl (pow_dvd_pow _ h₈) (pow_dvd_pow _ h₇))
    exact .inr (.inr (h₆ _ (pow_dvd_pow _ h₈) dvd_rfl (pow_dvd_pow _ (h₈.trans h₇))))
  rcases le_total v (s-v) with h₈|h₈
  · exact .inr (.inl (h₆ _ (pow_dvd_pow _ h₇) (pow_dvd_pow _ h₈) dvd_rfl))
  exact .inr (.inr (h₆ _ (pow_dvd_pow _ (h₈.trans h₇)) dvd_rfl (pow_dvd_pow _ h₈)))

end A211384Track20
#print axioms A211384Track20.fifth_size
