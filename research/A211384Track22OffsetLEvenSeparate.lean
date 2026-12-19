import A211384Track22OffsetLEvenSpread

/-!
# Separating the prime deletions of even resets
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem OffsetEven.side_gap (h : OffsetEven n b x) (hd : Removed 2 x d)
    (hy : Removed 2 x y) (hl : d<y) (ht : 2≤t)
    (hf : ∀ r, IsPrime r → r≠2 → r∣x → t≤r)
    (ha : ¬∃ p q k, IsPrime p ∧ IsPrime q ∧ k≤5 ∧ x=p*(q*k)) :
    d+2≤y ∧ (3*d+6≤y ∨ y+6≤3*d) := by
  obtain ⟨r,s,u,hr,hs,ho,ho',hu,hd',hy',hx⟩ := hd.common hy h.pos hl
  have hv : 6≤u := by
    apply Nat.le_of_not_lt
    intro he
    exact ha ⟨s,r,u,hs,hr,by omega,by rw [hx,hd',Nat.mul_comm s]⟩
  have hi : r<s := Nat.lt_of_mul_lt_mul_right (by rwa [←hd',←hy'] : r*u<s*u)
  have hx' : r∣x := by rw [hx,hd',Nat.mul_assoc];exact Nat.dvd_mul_right ..
  have h₀ := hf r hr ho hx'
  have h₁ := Nat.mul_le_mul_right u (by omega : r+1≤s)
  rw [Nat.add_mul,Nat.one_mul] at h₁
  have h₂ : s≠3*r := by
    intro he
    have := (hs.factors r (by rw [he];exact Nat.dvd_mul_left ..)).resolve_left (by omega)
    omega
  rw [hd',hy',←Nat.mul_assoc]
  refine ⟨by omega,?_⟩
  by_cases hh : s<3*r
  · have := Nat.mul_le_mul_right u (by omega : s+1≤3*r)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
  have := Nat.mul_le_mul_right u (by omega : 3*r+1≤s)
  rw [Nat.add_mul,Nat.one_mul] at this
  omega

theorem AboveTwo.offset_even_far (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x y, OffsetEven n b x → OffsetEven n b y → 12*y<n →
      w≤x → x+2≤y → (3*x+6≤y ∨ y+6≤3*x) → OffsetRise b y →
      6*x≤y := by
  obtain ⟨u,hu⟩ := hg.triples.isolated (b+b^2)
  refine ⟨u+20,?_⟩
  intro n x y h h' hn hx hl hh hs
  have hc := h.low
  have hd := h'.low
  have ht : 2*x<y := Nat.lt_of_not_ge fun he =>
    hu n (2*x) (2*y) h.before (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let t := 2*y/3
  have hv : 2*y-2≤3*t ∧ 3*t≤2*y := by unfold t;omega
  have hi := h.before.even_low_third (by omega) hn hd hs hv.2 hv.1
  apply Nat.le_of_not_lt
  intro hf
  rcases hh with hh|hh
  · exact hu n (2*x) t h.before (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact hu n t (2*x) h.before (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem AboveTwo.offset_even_side (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x d y, OffsetEven n b x → Removed 2 x d → Removed 2 x y →
      w≤d → d<y → (∀ r, IsPrime r → r≠2 → r∣x → 2≤r) →
      (¬∃ p q k, IsPrime p ∧ IsPrime q ∧ k≤5 ∧ x=p*(q*k)) → OffsetRise b y →
      Q 2 d*Q 2 d≤b^5*Q 2 y := by
  obtain ⟨u,hu⟩ := hg.offset_even_far b
  refine ⟨u+20,?_⟩
  intro n x d y h hd hy ht hl hf ha hs
  obtain ⟨hd',_⟩ := h.removed hd
  obtain ⟨hy',hn⟩ := h.removed hy
  obtain ⟨h₁,h₂⟩ := h.side_gap hd hy hl (by decide : 2≤2) hf ha
  have hh := hu n d y hd' hy' hn (by omega) h₁ h₂ hs
  have hx := h.pos
  have hp := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega : 0<2*x)) h.low
  exact Nat.le_trans (hy'.wide (by omega) hh hn hs)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide)))

end A211384Rounding
#print axioms A211384Rounding.OffsetEven.side_gap
#print axioms A211384Rounding.AboveTwo.offset_even_far
#print axioms A211384Rounding.AboveTwo.offset_even_side
