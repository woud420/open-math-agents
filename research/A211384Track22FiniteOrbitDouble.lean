import A211384Track22FiniteOrbitTriple

/-!
# Controlling each doubling needed after the tripling estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option exponentiation.threshold 2048 in
theorem Prior.orbit_double (h : Prior n) (hd : 1<d) (hw : d≤2^303*w) (hl : 2^1300≤s)
    (hR : OrbitRun n b w s t) (ht : t≤8192) :
    ∃ x, 1<x ∧ x≤2^303*(s^t*w) ∧ (t≠0 → x≤s^t*w ∧ s^t*w≤(3+2*t)*x) ∧
      Q 2 d^(t+1)≤b^t*Q (3+2*t) x := by
  induction t with
  | zero =>
    refine ⟨d,hd,by simpa using hw,by simp,?_⟩
    have he : Q 2 d≤Q 3 d := by
      apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
      rw [quot,quot]
      exact term_mono (by omega)
    simpa using he
  | succ t ih =>
    obtain ⟨hR',_⟩ := hR.step
    obtain ⟨x,hx,hx',_,he⟩ := ih hR' (by omega)
    have h₁ : 2^960*(2^303*(s^t*w))≤s^(t+1)*w := by
      rw [Nat.pow_succ s t,Nat.mul_comm (s^t) s,Nat.mul_assoc s]
      have h₂ := Nat.mul_le_mul_right (s^t*w) hl
      omega
    obtain ⟨y,hy,hy',hy'',hh⟩ := h.orbit_stride hd (.inl rfl)
      (le_trans (Nat.mul_le_mul_left _ (le_trans hw (Nat.mul_le_mul_left _ hR'.initial))) h₁)
      hR.last (hR.low _ (by omega) le_rfl) hx
      (le_trans (Nat.mul_le_mul_left _ hx') h₁) (by omega : 3≤3+2*t)
      (by omega) (by omega) (by omega : 2*(3+2*t)<2*(3+2*(t+1)))
    exact ⟨y,hy,by omega,fun _=>⟨hy',le_trans hy'' (Nat.mul_le_mul_right _ (by omega))⟩,orbit_mul_step he hh⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_double
