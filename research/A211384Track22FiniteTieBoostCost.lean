import A211384Track22FiniteTieBoost

/-!
# Taking back the geometric gain from all earlier doubling intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieBoost.root (h : TieBoost n b d k x) (hn : Prior n) (hu : 1<u) (hb : 0<b)
    (hd : u≤d) (hx : 2*x≤z) :
    Q 2 u^(2^k) ≤ (b^2)^(2^k)*a z := by
  obtain ⟨y,hy,h'⟩ := h.restrict hd
  obtain ⟨ht,hh⟩ := h'.amplify hn hu
  refine Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb)) (Nat.le_trans hh ?_)
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0<y)))
    (by rw [quot];exact term_mono (by omega))

theorem TieBoost.climb (h : TieBoost n b d k x) (hn : Prior n) (hb : 2≤b)
    (hu : 0<u) (hy : u≤d) (hx : 2*x≤z) (hl : u≤2^s) :
    a u^(2^k) ≤ ((b^2)^(2^k)*a z)^s := by
  let F := (b^2)^(2^k)*a z
  have hle : d≤x := by
    clear hx
    induction h with
    | start => exact le_rfl
    | step _ _ _ _ _ _ ih => omega
  have ha : 0<a z := positive (by omega)
  have h₁ : 0<F := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by omega))) ha
  have h₂ : 3^(2^k)≤F := Nat.le_trans
    (Nat.pow_le_pow_left (Nat.le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_left hb _)) _)
    (Nat.le_mul_of_pos_right _ ha)
  induction s generalizing u with
  | zero =>
    rw [Nat.pow_zero] at hl
    rw [show u=1 by omega,show a 1=1 by decide,Nat.one_pow,Nat.pow_zero]
  | succ s ih =>
    by_cases hh : u=1
    · rw [hh,show a 1=1 by decide,Nat.one_pow]
      exact Nat.pow_pos h₁
    let v := (u+1)/2
    rw [Nat.pow_succ] at hl
    have hv : 0<v := by unfold v;omega
    have hv' : v≤d := by unfold v;omega
    have ht := ih hv hv' (by unfold v;omega)
    have hd : Q 2 v^(2^k)≤F := by
      by_cases hh : v=1
      · rw [hh,show Q 2 1=3 by decide];exact h₂
      exact h.root hn (by omega) (by omega) hv' hx
    rw [Nat.pow_succ']
    have he := Nat.mul_le_mul hd ht
    rw [←Nat.mul_pow,quot] at he
    exact Nat.le_trans (Nat.pow_le_pow_left (term_mono (by unfold v;omega : u≤2*v)) _) he

end A211384Rounding
#print axioms A211384Rounding.TieBoost.root
#print axioms A211384Rounding.TieBoost.climb
