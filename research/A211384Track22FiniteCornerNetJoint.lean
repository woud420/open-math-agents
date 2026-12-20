import A211384Track22FiniteCornerSquareBudget

/-!
# Subtract the base from each side before crossing the earlier quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def netJoint (p q z i j : Nat) :=
  Nat.gcd (residual (tieAt p z i) (Q p (q*j))) (residual (tieAt q z j) (Q q (p*i)))

def netBudget (p q z : Nat) :=
  (cornerPairs z).lcm (fun v=>netJoint p q z v.1 v.2)

theorem corner_net_direct (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : CornerIndex z j) :
    cornerRaw p q z i j ∣ residual (tieAt p z i) (Q p (q*j)) := by
  have he := positive (Nat.mul_pos hq hj.1)
  have hv := positive (Nat.mul_pos hp hi)
  rw [tieAt,←residual_cancel hv,←residual_scale hv he,Nat.mul_assoc (a z),quot,←Nat.mul_assoc p q]
  have ht := Nat.mul_pos hp hq
  have hd : a (p*q*j)∣modulus (p*q*z) :=
    (part_spec _ _ _).mp (Nat.dvd_refl _) _ (Nat.mul_pos ht hj.1)
      (Nat.mul_lt_mul_of_pos_left hj.2.1 ht) (Nat.mul_dvd_mul_left _ hj.2.2)
  exact corner_restrict (Nat.mul_pos hv he) (Nat.mul_pos hv he) (Nat.dvd_refl _)
    (Nat.mul_dvd_mul_left _ hd)

theorem corner_net (hp : 0<p) (hq : 0<q)
    (hi : CornerIndex z i) (hj : CornerIndex z j) :
    cornerRaw p q z i j∣netJoint p q z i j := by
  apply Nat.dvd_gcd (corner_net_direct hp hq hi.1 hj)
  rw [corner_link_swap]
  exact corner_net_direct hq hp hj.1 hi

theorem net_budget (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    requirement p q z∣netBudget p q z := by
  rw [corner_exact hp hq hz ha hb]
  apply Finset.lcm_mono_fun
  rintro ⟨i,j⟩ hh
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hh
  exact corner_net (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large) hi hj

end A211384Rounding
#print axioms A211384Rounding.corner_net_direct
#print axioms A211384Rounding.corner_net
#print axioms A211384Rounding.net_budget
