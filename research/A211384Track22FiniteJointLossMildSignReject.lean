import A211384Track22FiniteJointLossMildSignForty

/-!
# One large prime must exceed 228 at the final opposite prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem joint_sign_reject (hp : IsPrime p) (hl : 23≤p)
    (h₁ : jacobiSym p (11*13) = -1) (h₂ : jacobiSym p (7*17) = -1)
    (h₃ : jacobiSym p (7*11*19) = -1) (h₄ : jacobiSym p 47 = -1) : 229≤p := by
  by_contra! hu
  have hp' := prime_iff.mp hp
  interval_cases p <;> first | exact False.elim ((by decide : ¬ Nat.Prime _) hp') | (solve | norm_num at h₁ | norm_num at h₂ | norm_num at h₃ | norm_num at h₄)

end A211384Rounding
#print axioms A211384Rounding.joint_sign_reject
