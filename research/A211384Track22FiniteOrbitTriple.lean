import A211384Track22FiniteOrbitScale

/-!
# A tripling bound along a sequence of low doubling quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The first center used is s*w. The point w itself serves only as a lower bound. -/
structure OrbitRun (n b w s t : Nat) : Prop where
  large : 2^960≤s
  last : 4*(s^t*w)<n
  low : ∀ i, 1≤ i → i≤t → Q 2 (s^i*w)≤b

theorem OrbitRun.step (h : OrbitRun n b w s (t+1)) :
    OrbitRun n b w s t ∧ 2^960*(s^t*w)≤s^(t+1)*w := by
  have h₁ := Nat.mul_le_mul_right (s^t*w) h.large
  rw [←Nat.mul_assoc s,←Nat.pow_succ'] at h₁
  refine ⟨⟨h.large,?_,fun i hi ht=>h.low i hi (by omega)⟩,h₁⟩
  change 2^960*(s^t*w)≤s^(t+1)*w at h₁
  have := h.last
  omega

theorem OrbitRun.initial (h : OrbitRun n b w s t) : w≤s^t*w :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) h.large))

set_option exponentiation.threshold 1024 in
theorem Prior.orbit_triple (h : Prior n) (hd : 1<d) (hw : d≤w)
    (hR : OrbitRun n b w s t) (ht : t≤512) :
    ∃ j x, 3≤j ∧ ¬2∣j ∧ 2^t*(j+6)≤3^t*9 ∧ 1<x ∧ x≤s^t*w ∧
      Q 3 d^(t+1)≤b^t*Q j x := by
  induction t with
  | zero =>
    refine ⟨3,d,by decide,by decide,by decide,hd,by simpa using hw,?_⟩
    simp
  | succ t ih =>
    obtain ⟨hR',hv⟩ := hR.step
    obtain ⟨j,x,hj,ho,hj',hx,hx',he⟩ := ih hR' (by omega)
    obtain ⟨u,hu,hu',hu'',hs⟩ := orbit_scale_step hj'
    have hl := orbit_scale_bound (by omega : t≤512) hj'
    obtain ⟨y,hy,hy',_,hh⟩ := h.orbit_stride hd (.inr rfl)
      (le_trans (Nat.mul_le_mul_left _ (le_trans hw hR'.initial)) hv)
      hR.last (hR.low _ (by omega) le_rfl) hx
      (le_trans (Nat.mul_le_mul_left _ hx') hv) hj
      (le_trans hl (Nat.pow_le_pow_right (by decide) (by decide : 303≤304))) ho hu''
    exact ⟨u,y,hu,hu',hs,hy,hy',orbit_mul_step he hh⟩

end A211384Rounding
#print axioms A211384Rounding.OrbitRun.step
#print axioms A211384Rounding.OrbitRun.initial
#print axioms A211384Rounding.Prior.orbit_triple
