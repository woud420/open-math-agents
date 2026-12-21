import A211384Track22OrbitBowReduce

/-!
# A test for an earlier unit step using a small representative of a modular equation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_test {F E S V : Nat} (hf : F < E) (hs : 0 < S) (hv : V ≤ S)
    (hd : b ∣ S*(E-F)-V) (hb : S*(E-F) < b+V) :
    E=F+1 ∧ V=S := by
  have h₁ := Nat.le_mul_of_pos_right S (by omega : 0 < E-F)
  have h₂ : S*(E-F)=V := by
    by_cases ht : V < S*(E-F)
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) hd
      omega
    omega
  by_cases ht : 2 ≤ E-F
  · have := Nat.mul_le_mul_left S ht
    rw [Nat.mul_comm S 2] at this
    omega
  omega

theorem orbit_bow_mod {X Y K T F E : Nat} (hx : X=Y+1) (hy : Y=K*F)
    (hd : b ∣ E) (hb : b ∣ X*T+1) :
    b ∣ K*T*(E-F)-(T+1) := by
  rw [hx,hy,Nat.succ_mul,Nat.mul_right_comm K F] at hb
  rw [Nat.mul_sub,Nat.sub_sub]
  have he' : K*T*E-(K*T*F+(T+1))=K*T*E-(K*T*F+T+1) := by omega
  rw [he']
  exact Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hd _) hb

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_test
#print axioms A211384Rounding.orbit_bow_mod
