import A211384Track22StepCount

/-!
# The actual greedy multiplier pays for the rounded product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem ridgeBound.reserve {T L g : Nat} (h : ridgeBound x y k d (side x k g b) T L)
    (hu : 2*k≤side x k g b) :
    T*(side x k g b*side y d g b*b)<L := by
  rw [Nat.mul_assoc (side ..)]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (scaled_upper b y d g))) (h.height hu)

theorem Crossing.step_reserve (h : Crossing p q z) (hb : 0<b)
    (hs : ridgeBound (a (p*z-1)) (a (q*z-1)) (K p z) (K q z)
      ((test p q z).first b) (T p q z) ((test p q z).left))
    (hf : (test p q z).fits b)
    (hu : 2*K p z≤(test p q z).first b)
    (hv : (test p q z).second b=K q z*v) :
    slots p q z*(2*v*b)<multiplier (p*q*z)*a z := by
  obtain ⟨hl,hr,_⟩ := h.ridge_reset hb (.inl hs) hf
  have hi := h.reserve
  rw [reset_quotient hl,reset_quotient hr,←top_multiplier h.hp h.hq h.hz] at hi
  have hh : T p q z*((test p q z).first b*(test p q z).second b*b) < _ :=
    Nat.lt_of_lt_of_le (ridgeBound.reserve hs hu) hi
  rw [hv] at hh
  have hh' := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right b (Nat.mul_le_mul_right _ hu))) hh
  change slots p q z*C p q z*_<_ at hh'
  apply Nat.lt_of_mul_lt_mul_left (a:=C p q z*(K p z*K q z))
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le hh' (Nat.le_of_eq (by ac_rfl)))

theorem step_both_big {g : Nat} (hg : g∣d) (hb : 0<b) (hd : 0<d)
    (hk : 0<k) (hs : x*d≤k*y) (hu : 2*k≤side x k g b) :
    2*d≤side y d g b := by
  have he := scaled_upper b x k g
  have hh := Nat.mul_le_mul_right b hu
  rw [Nat.mul_assoc] at hh
  have hi := Nat.le_trans (Nat.mul_le_mul_right d (show k*b≤x by omega)) hs
  rw [Nat.mul_right_comm,Nat.mul_assoc] at hi
  exact ridge_large_side hd hb hg (Nat.le_of_mul_le_mul_left hi hk)

end A211384Rounding
#print axioms A211384Rounding.ridgeBound.reserve
#print axioms A211384Rounding.Crossing.step_reserve
#print axioms A211384Rounding.step_both_big
