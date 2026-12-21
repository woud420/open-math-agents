import A211384Track22FiniteGreedyOriginOrbitMixed

/-!
# A large component on an exit gives a persistent loss or a mixed-face obstruction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginOrbitCross (p z i j t w : Nat) :=
  ∃ u v y,OriginOrbitClash p i j t w u v ∧ OriginOrbitMixed p (z/i) (p*i) u v t w y

theorem OriginOrbitLift.route (h : OriginOrbitLift p z i j t w) (hp : IsPrime p)
    (hz : 0<z) (ht : IsPrime t) (hw : 0<w) (hi : i∈originCaps p z)
    (hj : j∈originCaps p z) (hn : j≠i) :
    (∃ u,OriginOrbitRung p i j u t w) ∨ OriginOrbitCross p z i j t w := by
  have hp' := Nat.zero_lt_of_lt hp.large
  obtain ⟨⟨hi',hr⟩,hn'⟩ := (origin_caps_iff hz).mp hi
  have hj' := ((origin_caps_iff hz).mp hj).1.1
  obtain ⟨hq,hl|hc⟩ := h
  · exact Or.inl (origin_orbit_rung hp hi'.1 hj' ht hw hq hl)
  right
  have hx := Nat.mul_pos hp' hi'.1
  let X := (a (p*i)).factorization t
  have hs := origin_orbit_strip (t^(w-1))
  rw [originOrbitQuot,joint_value_residual (positive (Nat.mul_pos hp' hj'.1)) (positive hx)] at hq
  obtain ⟨u,hu⟩ := (hs.depth_one hp).hot ht hp' hj' hw (by decide)
    (show X+originOrbitSlack z w<(a (p*j)).factorization t by unfold X;omega)
  have hg := origin_value_mul (q_pos hp' hx) (positive hx) t
  rw [quot,←Nat.mul_assoc] at hg
  obtain ⟨v,hv⟩ := (hs.depth_two hp).hot ht (Nat.mul_pos hp' hp') hi' hw (by decide)
    (show X+originOrbitSlack z w<(a (p*p*i)).factorization t by unfold X;omega)
  have hx' : ∀ d,0<d → X+w≤(a d).factorization t → d∉(p*i).divisors := by
    intro d hd hh hm
    exact Nat.not_lt_of_ge (joint_value_dvd (positive hd) (positive hx)
      (divides (Nat.mem_divisors.mp hm).1) t) (lt_of_lt_of_le (Nat.lt_add_of_pos_right hw) hh)
  have hu' : u∈originOrbitBase p i j := Finset.mem_sdiff.mpr
    ⟨Nat.mem_divisors.mpr ⟨hu.2.1,(Nat.mul_pos hp' hj'.1).ne'⟩,hx' _ hu.1 hu.2.2.1⟩
  have hv' : v∈originOutsideTop p i := Finset.mem_sdiff.mpr
    ⟨Nat.mem_divisors.mpr ⟨hv.2.1,(Nat.mul_pos (Nat.mul_pos hp' hp') hi'.1).ne'⟩,hx' _ hv.1 hv.2.2.1⟩
  have ha := origin_outside_pair hp hz hi (origin_orbit_base hn hj hu') hv'
  have hu'' : OriginOrbitHot (z/i*(p*i)) t w X u := by
    rw [Nat.mul_left_comm,hi'.complement.2.2]
    exact ⟨hu.1,Nat.dvd_trans hu.2.1 (Nat.mul_dvd_mul_left _ hj'.2.2),hu.2.2⟩
  rw [Nat.mul_assoc] at hv
  obtain ⟨y,hy⟩ := origin_orbit_mixed hp hr hn' hx (Nat.dvd_mul_right ..) ht hw hu'' hv
  exact ⟨u,v,y,⟨hu',hv',ha.1,ha.2,hu.2.2.2,hv.2.2.2⟩,hy⟩

end A211384Rounding
#print axioms A211384Rounding.OriginOrbitLift.route
