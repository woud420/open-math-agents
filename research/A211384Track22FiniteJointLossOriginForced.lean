import A211384Track22FiniteJointLossMaximum

/-!
# Every prime in an equal-sided survivor has already occurred in a strict quotient increase
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_origin_forced (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (ht : IsPrime t) (hd : t∣requirement p q z) :
    OriginRise p q z t ∨
    (p≠q ∧ ∃ i j, CornerIndex z i ∧ CornerIndex z j ∧ Nat.lcm i j=z ∧
      JointMaximum t (p*z) (p*i) ∧ JointMaximum t (q*z) (q*j) ∧
      (a (p*i)).factorization t=(a (p*z)).factorization t ∧
      (a (q*j)).factorization t=(a (q*z)).factorization t ∧
      (cornerRaw p q z i j).factorization t=(requirement p q z).factorization t) := by
  by_cases he : OriginRise p q z t
  · exact Or.inl he
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt h.base
  have hu := requirement_pos hp' hq' hz'
  have hn := ((prime_iff.mp ht).dvd_iff_one_le_factorization hu.ne').mp hd
  let n := (requirement p q z).factorization t
  have hn' : 0<n := hn
  obtain ⟨f,g,ha⟩ := h.joint_grid_walk hz hs hf ht hn'
  obtain ⟨hl,_,_,h₁,h₂,hne⟩ := h.joint_grid_max (h.joint_mixed hz hs hf) ha he
  have hi := ha.2.2.2.1.1 n hn' (Nat.le_refl n)
  have hj := ha.2.2.2.2.1 n hn' (Nat.le_refl n)
  refine Or.inr ⟨hne,f n,g n,hi.1,hj.1,hl,h₁,h₂,(hi.sat hp hq ht rfl hn').symm,
    (hj.sat hq hp ht (need_symm p q z ▸ rfl) hn').symm,?_⟩
  have hd' := (ha.cell hp hq (Nat.le_refl n) (Nat.le_refl n) (by omega)).1
  have hw := corner_raw_need hp' hq' hz' hi.1 hj.1
  have hv := Nat.pos_of_dvd_of_pos hw hu
  have hx := ((prime_iff.mp ht).pow_dvd_iff_le_factorization hv.ne').mp hd'
  apply le_antisymm (joint_value_dvd hv hu hw t)
  exact le_trans (by omega : n≤n+n-n) hx

theorem Peak.joint_origin_diagonal (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (ht : IsPrime t) (hd : t∣requirement p p z) :
    OriginRise p p z t :=
  (h.joint_origin_forced hz hs hf ht hd).resolve_right (fun h' => h'.1 rfl)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_origin_forced
#print axioms A211384Rounding.Peak.joint_origin_diagonal
