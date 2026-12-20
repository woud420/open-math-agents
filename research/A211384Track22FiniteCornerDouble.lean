import A211384Track22FiniteCornerSupply

/-!
# Two simultaneous earlier multipliers for every surviving high jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerDouble (p q z b : Nat) :=
  ∃ i j t k, IsPrime t ∧ 0<k ∧ b<t^k ∧ t^k∣cornerNew p q z i j ∧
    t^k∣requirement p q z ∧ CornerSupply p z b (t^k) i ∧ CornerSupply q z b (t^k) j ∧
    (p≠q → ¬p*i∣q*j ∧ ¬q*j∣p*i) ∧
    (Nat.lcm i j=z ∨ (Nat.lcm i j<z ∧ t^k∣lossDiv p q (Nat.lcm i j)))

theorem corner_double (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hb : 3≤b) (hl : ¬CornerAll p q z (Nat.lcmUpto b)) :
    CornerDouble p q z b := by
  unfold CornerAll at hl
  push Not at hl
  obtain ⟨i,j,hi,hj,hn⟩ := hl
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hu := corner_new_raw (z:=z) hp' hq' hi.1 hj.1
  have hv := Nat.dvd_trans hu (corner_raw_need hp' hq' hz hi hj)
  obtain ⟨t,k,ht,hk,hd,he⟩ :=
    corner_factor (Nat.pos_of_dvd_of_pos hv (requirement_pos hp' hq' hz)) (Nat.lcmUpto_pos b) hn
  have hg := Nat.dvd_trans hd (corner_charge hp' hq' hi.1 hj.1)
  have hh := Nat.dvd_trans hd hu
  have hw : b<t^k := Nat.lt_of_not_ge (fun hv=>he
    (tie_lcm_dvd (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) hv))
  refine ⟨i,j,t,k,ht,hk,hw,hd,Nat.dvd_trans hd hv,
    corner_supply hp hq hz hi hj hb hw hh (Nat.dvd_trans hg (Nat.gcd_dvd_left ..)),
    corner_supply hq hp hz hj hi hb hw (by rwa [corner_link_swap]) (Nat.dvd_trans hg
      (Nat.gcd_dvd_right ..)),fun hn=>corner_link_sep hp hq hz hn hi.1 hj.1
      hi.2.2 hj.2.2 (by omega : 1<t^k) hh,?_⟩
  have hm := Nat.lcm_dvd hi.2.2 hj.2.2
  rcases (Nat.le_of_dvd hz hm).eq_or_lt with h|h
  · exact .inl h
  exact .inr ⟨h,Nat.dvd_trans hh (corner_earlier hp' hq' hi.1 hj.1
    (Nat.lcm_pos hi.1 hj.1) h hm (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..))⟩

end A211384Rounding
#print axioms A211384Rounding.corner_double
