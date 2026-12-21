import A211384Track22FiniteGreedyOriginReverseOr

/-!
# A common binary cutoff for thirty-two individual charges
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originSmallCut (z : Nat) := jointLog z/(8000000*jointBits z)

theorem origin_reverse_log (hz : 129≤z) (hp : p≤z) (b : Nat) :
    originQuadD b (p*p*z)^66 ≤ Nat.lcmUpto b^(264*jointLog z) := by
  have h₀ {x : Nat} : x≤z*z*z → x.log2+1≤4*jointLog z := by
    intro hx
    have hv := Nat.lt_log2_self (n:=z)
    have hh := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hv hv) hv
    rw [←Nat.pow_add,←Nat.pow_add] at hh
    have h₁ : z.log2≤jointLog z+1 := by
      have ht := Nat.lt_log2_self (n:=z-1)
      have hs := Nat.log2_self_le (by omega : z≠0)
      exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
        (le_trans hs (by unfold jointLog;omega))
    have hl : 7≤jointLog z := by
      have ht := Nat.lt_log2_self (n:=z-1)
      by_contra! he
      unfold jointLog at he
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (z-1).log2+1≤7)
      omega
    by_cases he : x=0
    · subst x;rw [show Nat.log2 0=0 by decide];omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (lt_of_le_of_lt (Nat.log2_self_le he) (lt_of_le_of_lt hx hh))
    omega
  have hv := h₀ (x:=p*p*z) (Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hp))
  rw [originQuadD,←Nat.pow_mul]
  exact Nat.pow_le_pow_right (Nat.lcmUpto_pos _) (by omega)

theorem origin_reverse_budget {h l g r u : Nat} (hg : h*g≤30*l) (hr : r*100000≤l)
    (hu : u*(8000000*h)≤l) (hs : s≤264*l) :
    (r*g+10*u*s)*4*(352*h)≤l^2 := by
  have h₁ := Nat.mul_le_mul hr hg
  have h₂ := Nat.mul_le_mul hu hs
  have h₃ : r*100000*(h*g)=100000*(r*g*h) := by ring
  have h₄ : u*(8000000*h)*s=8000000*(u*s*h) := by ring
  rw [h₃,show l*(30*l)=30*l^2 by ring] at h₁
  rw [h₄,show l*(264*l)=264*l^2 by ring] at h₂
  rw [show (r*g+10*u*s)*4*(352*h)=1408*(r*g*h)+14080*(u*s*h) by ring]
  omega

theorem Prior.origin_reverse_price (h : Prior n) (hp : p≤z) (hz' : 129≤z) (hn : z≤n) (hz : 1<z) (hh : 72≤jointBits z) :
    (originRate z^(primeRows z).card*originQuadD (originSmallCut z) (p*p*z)^66)^4≤a (z-1) := by
  have hl : jointLog z=Nat.log 2 (z-1) := Nat.log2_eq_log_two
  have hu : jointBits z=Nat.log 2 (jointLog z)+1 := by rw [jointBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (by omega : z-1<n) hl hu (by omega)
  have hv := origin_reverse_budget (origin_row_count hz (by omega))
    (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    (Nat.le_refl (264*jointLog z))
  by_contra! hw
  have hm := Nat.pow_lt_pow_left hw (by omega : 352*jointBits z≠0)
  apply Nat.not_lt_of_ge ho (lt_of_lt_of_le hm ?_)
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (le_trans (origin_reverse_log hz' hp _) (Nat.pow_le_pow_left (tie_lcm_limit (originSmallCut z)) _))) _) _)
  rw [originRate,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _,←Nat.pow_add,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _]
  exact Nat.pow_le_pow_right (by decide) hv

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_reverse_price
