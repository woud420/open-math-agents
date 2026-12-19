import A211384Track22FourBoundOnePureBound

/-!
# Fifth powers inside the two low intervals ending at a residue-one divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem Prior.twin_step (h : Prior n) (hd : 1<d) (hu : 5*d≤u+4) (hy : 20≤u)
    (hl : z≤4*u) (ht : 3*u≤z)
    (hn : 2*z<n) (hf : Q 2 u≤b) (hc : Q 2 z≤b) :
    Q 5 d≤b^2*halfQ z := by
  have hv : 0<u := by omega
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<d) hv
  have h₃ : 5*(i*d)≤2*z := by
    by_cases he : i≤5
    · have := Nat.mul_le_mul_right d he
      omega
    have := Nat.mul_le_mul_right d (by omega : 6≤i)
    omega
  have h₄ := Nat.mul_le_mul_right (a u) hf
  rw [quot] at h₄
  have h₅ := Nat.le_trans (term_mono (by omega : (z+1)/2≤2*u))
    (Nat.le_trans h₄ (Nat.mul_le_mul_left _ (term_mono h₁)))
  have h₆ := Nat.mul_le_mul (h.scale fivePrime hd hi (.inl (by decide)) (by omega)) h₅
  rw [Nat.mul_left_comm (Q 5 (i*d)),quot] at h₆
  have h₇ := Nat.mul_le_mul_right (a z) hc
  rw [quot] at h₇
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<(z+1)/2))
  apply Nat.le_trans h₆
  unfold halfQ
  rw [Nat.mul_assoc,quot,Nat.pow_two,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (term_mono h₃)
    (Nat.le_trans h₇ (Nat.mul_le_mul_left _ (term_mono (by omega)))))

theorem Prior.twin_five (h : Prior n) (hx : 1<x) (hy : 20≤u)
    (hl : z≤4*u) (ht : 3*u≤z)
    (hn : 2*z<n) (hf : Q 2 u≤b) (hc : Q 2 z≤b) (hs : u≤5^k*x) :
    a u ≤ (b^2*halfQ z)^k*a x := by
  let D := b^2*halfQ z
  have hb : 0<b := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hf
  have hd : 0<D := Nat.mul_pos (Nat.pow_pos hb) (q_pos (by decide) (by omega))
  have hm (i) (hi : 1<i) (he : 5*i≤u+4) : Q 5 i≤D := h.twin_step hi he hy hl ht hn hf hc
  suffices ∀ k e, e≤5^k*x → e≤u → a e≤D^k*a x from this k u hs (Nat.le_refl _)
  clear hs
  intro k
  induction k with
  | zero =>
    intro e he _
    rw [Nat.pow_zero,Nat.one_mul] at he ⊢
    exact term_mono he
  | succ k ih =>
    intro e he hu
    by_cases hh : e≤5^k*x
    · exact Nat.le_trans (ih _ hh hu) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hd (by omega)))
    let i := (e+4)/5
    have h₁ : e≤5*i ∧ 5*i≤e+4 := by unfold i;omega
    have h₂ := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0<5) (n:=k))
    rw [Nat.pow_succ',Nat.mul_assoc] at he
    by_cases hi : 1<i
    · have h₃ := Nat.mul_le_mul (hm i hi (by omega)) (ih i (by unfold i;omega) (by omega))
      rw [quot,←Nat.mul_assoc,←Nat.pow_succ'] at h₃
      exact Nat.le_trans (term_mono h₁.1) h₃
    have h₃ := Nat.mul_le_mul (hm 2 (by decide) (by omega)) (ih 2 (by omega) (by omega))
    rw [quot,←Nat.mul_assoc,←Nat.pow_succ'] at h₃
    exact Nat.le_trans (term_mono (by omega)) h₃

theorem Prior.twin_upper (h : Prior n) (hx : 10000≤x) (hp : 17≤p) (ht : p≤6*5^k)
    (hn : 2*(p*x)<n) (hf : Q 2 x≤b) (hc : Q 2 (p*x)≤b)
    (hh : Q 2 ((p*x-1)/3)≤b) :
    Q p x≤b^(2*k+2)*halfQ (p*x)^(k+1) := by
  let z := p*x
  let u := (z-1)/3
  have h₀ := Nat.mul_le_mul_right x hp
  have h₁ := Nat.mul_le_mul_right x ht
  rw [Nat.mul_assoc 6] at h₁
  have h₂ : 3*u+1≤p*x ∧ p*x≤3*u+3 := by unfold u z;omega
  have h₃ : u≤5^k*(2*x) := by rw [Nat.mul_left_comm];omega
  have h₄ := h.twin_five (by omega : 1<2*x) (by omega) (by omega) (by omega) hn hh hc h₃
  have h₅ := Nat.mul_le_mul_right (a x) hf
  rw [quot] at h₅
  have h₆ := Nat.mul_le_mul_right (a u) hh
  change Q 2 u * a u ≤ _ at h₆
  rw [quot] at h₆
  have h₇ := Nat.le_trans (term_mono (by omega : (p*x+1)/2≤2*u)) h₆
  have h₈ := Nat.mul_le_mul_left (halfQ (p*x)) (Nat.le_trans h₇
    (Nat.mul_le_mul_left _ (Nat.le_trans h₄ (Nat.mul_le_mul_left _ h₅))))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot]
  apply Nat.le_trans (term_mono (by omega : p*x≤2*((p*x+1)/2)))
  rw [←quot]
  apply Nat.le_trans h₈
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.pow_add b,Nat.pow_two b,Nat.pow_succ (halfQ _)]
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Prior.twin_step
#print axioms A211384Rounding.Prior.twin_five
#print axioms A211384Rounding.Prior.twin_upper
