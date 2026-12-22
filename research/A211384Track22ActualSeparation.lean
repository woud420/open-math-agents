import A211384Track22ActualBand

/-!
# Comparing doubling quotients on opposite sides of the maximum
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem mass_quot (p t : ℕ) : Q p t * mass t = mass (p*t) := by
  rw [mass,mass,Nat.mul_left_comm,quot]

theorem Summit.upper (h : Summit n r) (hn : 2*r ≤ n) :
    Q 2 r ^ rank r ≤ mass r ^ 4 := by
  have hr := h.low
  have hu := h.dominates (2*r) (by omega) hn
  rw [←mass_quot,Nat.mul_pow] at hu
  have hh := hu.trans (Nat.pow_le_pow_right (mass_pos (by omega)) (rank_double r))
  rw [Nat.add_comm,Nat.pow_add] at hh
  exact Nat.le_of_mul_le_mul_right hh (Nat.pow_pos (mass_pos (by omega)))

theorem Summit.lower (h : Summit n r) (hx : 257 ≤ x) (h₁ : r ≤ 2*x) (h₂ : 2*x ≤ r+1) :
    mass r ^ 4 < Q 2 x ^ rank r := by
  apply lt_of_not_ge
  intro he
  have hu := Nat.mul_lt_mul_of_pos_left (h.earlier x hx (by omega))
    (Nat.pow_pos (mass_pos (by omega : 0 < r)) (n:=4))
  rw [←Nat.pow_add] at hu
  have hv := hu.trans_le (Nat.pow_le_pow_right (mass_pos (by omega))
    (show 4+rank x ≤ rank r by rw [Nat.add_comm]; exact rank_half h.low h₂))
  have hh := Nat.mul_le_mul_right (mass x ^ rank r) he
  rw [←Nat.mul_pow,mass_quot] at hh
  exact hv.not_ge ((Nat.pow_le_pow_left (mass_mono h₁) _).trans hh)

structure Boundary (r t : ℕ) : Prop where
  half : r+1 < 2*t
  upto : t ≤ r
  high : mass r ^ 4 < Q 2 (t-1) ^ rank r
  low : ∀ s, t ≤ s → s ≤ r → Q 2 s ^ rank r ≤ mass r ^ 4

theorem Summit.boundary (h : Summit n r) (hn : 4096 ≤ n) (hu : 2*r ≤ n) :
    ∃ t, Boundary r t := by
  let f := fun x => mass r ^ 4 < Q 2 x ^ rank r
  let k := Nat.findGreatest f r
  have hr := (h.large hn).2
  let x := (r+1)/2
  have hx : f x := h.lower (by unfold x; omega) (by unfold x; omega) (by unfold x; omega)
  have hk : f k := Nat.findGreatest_spec (by unfold x; omega : x ≤ r) hx
  have hl : k ≤ r := Nat.findGreatest_le _
  have hh (s : ℕ) (hs : k < s) (hs' : s ≤ r) : Q 2 s ^ rank r ≤ mass r ^ 4 :=
    Nat.le_of_not_lt (Nat.findGreatest_is_greatest (P:=f) hs hs')
  have h₁ : x ≤ k := Nat.le_of_not_lt fun h' => hx.not_ge (hh x h' (by unfold x; omega))
  have h₂ : k ≠ r := fun h' => (h.upper hu).not_gt (show f r by rw [←h']; exact hk)
  exact ⟨k+1,by unfold x at h₁; omega,by omega,hk,hh⟩

theorem Boundary.drop (h : Boundary r t) : Q 2 t < Q 2 (t-1) :=
  lt_of_not_ge fun he => h.high.not_ge ((Nat.pow_le_pow_left he _).trans (h.low t le_rfl h.upto))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Summit.upper
#print axioms A211384Rounding.LastFall.Summit.lower
#print axioms A211384Rounding.LastFall.Summit.boundary
#print axioms A211384Rounding.LastFall.Boundary.drop
