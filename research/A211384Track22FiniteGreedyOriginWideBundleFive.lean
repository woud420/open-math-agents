import A211384Track22FiniteGreedyOriginWideBundleSmall

/-!
# Every product of five deletions exceeds the square
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {S K : Finset Nat}

theorem OriginBundles.five (o : OriginBundles p z k K) (hp : 3375≤p)
    (hs : S⊆K) (hc : S.card=5) : p*p<∏ r∈S,r := by
  have h₁ : (p/3)^5≤(∏ r∈S,r)^2 := by
    rw [←Finset.prod_pow,←hc,←Finset.prod_const]
    exact Finset.prod_le_prod' fun _ h=>(o.admissible _ (hs h)).2.2.2.le
  apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
  apply lt_of_lt_of_le _ h₁
  have h₂ := Nat.pow_le_pow_left (show p≤4*(p/3) by omega) 4
  rw [Nat.mul_pow] at h₂
  rw [show (p*p)^2=p^4 by ring,Nat.pow_succ _ 4,Nat.mul_comm _ (p/3)]
  exact lt_of_le_of_lt h₂ (Nat.mul_lt_mul_of_pos_right (show 4^4<p/3 by omega)
    (Nat.pow_pos (by omega)))

theorem OriginBundles.fraction (o : OriginBundles p z k K) (hp : 3375≤p)
    (hz : 0<z) (hk : 5≤k) : p<z := by
  obtain ⟨S,hs,hc⟩ := Finset.exists_subset_card_eq (show 5≤K.card by rw [o.size];exact hk)
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (show 0<p by omega))
    (lt_of_lt_of_le (o.five hp hs hc) (Nat.le_of_dvd hz (o.dvd hs)))

theorem OriginBundles.small (o : OriginBundles p z k K) (hp : 3375≤p)
    (hz : 0<z) (hs : S⊆K) (hc : S.card=5) :
    0<p*p*z/(∏ r∈S,r) ∧ p*p*z/(∏ r∈S,r)<z := by
  have h₁ := o.five hp hs hc
  have h₂ : 0<p*p*z := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hz
  have h₃ := Nat.dvd_mul_left_of_dvd (o.dvd hs) (p*p)
  have h₄ := Nat.pos_of_dvd_of_pos h₃ h₂
  refine ⟨Nat.div_pos (Nat.le_of_dvd h₂ h₃) h₄,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=∏ r∈S,r)
  rw [Nat.mul_div_cancel' h₃]
  exact Nat.mul_lt_mul_of_pos_right h₁ hz

end A211384Rounding
#print axioms A211384Rounding.OriginBundles.five
#print axioms A211384Rounding.OriginBundles.fraction
#print axioms A211384Rounding.OriginBundles.small
