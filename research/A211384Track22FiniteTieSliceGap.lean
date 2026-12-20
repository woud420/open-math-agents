import A211384Track22FiniteTieSliceNewPeak

/-!
# Room to pay polynomial weights between two separated deletion indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieGap (n d c : Nat) :=
    (∀ v, v<n → d≤v^6 → c≤a v) ∧
    (∀ v i, v<n → 0< i → d*i^3≤(2*v)^3 → c*a i≤a v)

theorem tie_gap_uniform (b k : Nat) :
    ∃ w, ∀ n d, Prior n → w≤d → TieGap n d (b*d^k) := by
  obtain ⟨u,hu⟩ := prior_power_uniform (b*4^k) (2*k)
  obtain ⟨v,hv⟩ := ratio_cube b k
  refine ⟨(u+1)^2+v,?_⟩
  intro n d h hd
  refine ⟨?_,fun j i hj hi he=>hv n d j i h hi (by omega) he hj⟩
  intro j hj he
  let r := Nat.sqrt d
  have hr := Nat.sqrt_le d
  have hr' := Nat.lt_succ_sqrt d
  change r*r≤d at hr
  change d<(r+1)*(r+1) at hr'
  have hl : u<r := by
    by_contra! hl
    have := Nat.mul_le_mul (Nat.succ_le_succ hl) (Nat.succ_le_succ hl)
    rw [Nat.pow_two] at hd
    change (r+1)*(r+1)≤(u+1)*(u+1) at this
    omega
  have hu' : r≤(2*j)^3 := by
    by_contra! hu'
    have h₁ := Nat.pow_le_pow_left (by omega : j≤2*j) 3
    have h₂ := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_le_of_lt h₁ hu') (Nat.lt_of_le_of_lt h₁ hu')
    rw [show j^6=j^3*j^3 by ring] at he
    omega
  have ht := hu n r j h (by omega) hu' hj
  have ha : d≤4*r^2 := by
    apply Nat.le_trans (Nat.le_of_lt hr')
    rw [show 4*r^2=2*r*(2*r) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha k))
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc]
  exact ht

theorem TieGap.pay (h : TieGap n d c) (hv : v<n) (hl : i<v) (hp : 0<p) (hi : p≤ i)
    (hh : d≤p*i*v) :
    c≤a i ∨ c*a (p*i)≤a v := by
  by_cases he : i<v ∧ d≤ i^6
  · exact .inl (h.1 i (by omega) he.2)
  have hu : ¬d≤ i^6 := by omega
  right
  have hh' := Nat.mul_pos hp (show 0< i by omega)
  refine h.2 _ _ hv hh' ?_
  have h₁ : (p*i)^3≤d := by
    have h₂ := Nat.pow_le_pow_left (Nat.mul_le_mul_right i hi) 3
    rw [show (i*i)^3=i^6 by ring] at h₂
    omega
  have h₃ := Nat.pow_le_pow_left hh 3
  rw [Nat.mul_pow] at h₃
  have h₄ := Nat.le_trans h₃ (Nat.mul_le_mul_right _ h₁)
  have hp' : 0<d := by omega
  have h₅ : d^2≤v^3 := by
    apply Nat.le_of_mul_le_mul_left _ hp'
    rwa [←Nat.pow_succ']
  exact Nat.le_trans (Nat.mul_le_mul_left _ h₁)
    (Nat.le_trans (Nat.le_of_eq (Nat.pow_two _).symm)
      (Nat.le_trans h₅ (Nat.pow_le_pow_left (by omega) _)))

end A211384Rounding
#print axioms A211384Rounding.tie_gap_uniform
#print axioms A211384Rounding.TieGap.pay
