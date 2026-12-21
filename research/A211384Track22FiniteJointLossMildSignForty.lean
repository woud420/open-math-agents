import A211384Track22FiniteJointLossMildSignOpposite

/-!
# A prime at least 67 must divide the offset at 41
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_sign_lower (hp : IsPrime p) (hl : 23≤p)
    (hs : jacobiSym p (13*19*41) = -1) : 67≤p := by
  by_contra! hu
  have hp' := prime_iff.mp hp
  interval_cases p <;> first | exact False.elim ((by decide : ¬ Nat.Prime _) hp') | norm_num at hs

theorem joint_sign_bound (he : z.primeFactors={5,7,11,13,17,19})
    (ht : d<41*(z/5)) (hu : 41*(z/5)≤d+3) (hl : 5*((41*(z/5))/5)<d) :
    ∃ p∈jointMarginSet d,67≤p := by
  obtain ⟨p,hp,hs⟩ := joint_sign_forty he ht hu (Nat.zero_lt_of_lt hl)
  obtain ⟨ha,hb,hc⟩ := joint_margin_mem hp
  exact ⟨p,hp,joint_sign_lower ha (joint_margin_gap he rfl hl ht hu ha hc hb) hs⟩

end A211384Rounding
#print axioms A211384Rounding.joint_sign_bound
