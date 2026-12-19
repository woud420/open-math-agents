import A211384Track22TriPlace

/-!
# A doubling interval and a quintupling quotient from two low indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.tri_source (h : Prior n) (hd : 1<d) (hx : 1000*d≤x) (hm : 0<m)
    (hz : 67*x≤100*z) (hz' : 100*z≤99*x) (hn : 3*(m*z)<n)
    (hc : Q 2 x≤b) : Q 2 d^2≤b*Q 3 (m*z) := by
  have := Nat.le_mul_of_pos_left z hm
  rw [Nat.pow_two]
  exact Nat.le_trans (h.straddle_three hd (by omega : z+2*d≤x) (by omega) (by omega) hc)
    (Nat.mul_le_mul_left _ (h.scale threePrime (by omega) hm (.inl (by decide)) hn))

theorem tri_overlap (hz : 0<z) (hu : z≤u) (hv : i*u≤2*x) (hx : x≤v) (hy : j*v≤p*z)
    (hc : Q 2 x≤b) : Q j v*Q i u≤b*Q p z := by
  have he := overlap hv hx hc (Nat.le_of_eq (quot i u)) (Nat.le_of_eq (quot j v))
  apply Nat.le_of_mul_le_mul_right _ (positive hz)
  rw [Nat.mul_assoc b,quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hu))
    (Nat.le_trans he (Nat.mul_le_mul_left _ (term_mono hy)))

theorem tri_square_cost (h₁ : d^2≤b*u) (h₂ : d^2≤b*v) (he : v*u≤b*w) :
    d^4≤b^3*w := by
  have hh := Nat.mul_le_mul h₂ h₁
  rw [←Nat.pow_add, Nat.mul_mul_mul_comm,←Nat.pow_two] at hh
  have := Nat.le_trans hh (Nat.mul_le_mul_left _ he)
  rw [←Nat.mul_assoc,←Nat.pow_succ] at this
  exact this

theorem Prior.tri_band (h : Prior n) (hd : 1<d) (hx : 1000*d≤x)
    (hw : 10000≤x) (ht : 21*x≤10*t) (hn : 4*t<n)
    (hc : Q 2 x≤b) (hf : Q 2 t≤b) :
    (∀ u, 51*t≤100*u → 100*u≤65*t → Q 2 d^2≤b^2*Q 2 u) ∧
    (∃ z, 1<z ∧ z≤t ∧ Q 2 d^4≤b^3*Q 5 z) := by
  obtain ⟨m,i,hm,h₁,h₂,h₃,h₄⟩ := tri_left hw ht
  obtain ⟨k,j,hk,h₅,h₆,h₇,h₈⟩ := tri_right hw ht
  have ha := h.tri_source hd hx hm h₁ h₂ (by omega) hc
  have hb := h.tri_source hd hx hk h₅ h₆ (by omega) hc
  constructor
  · intro u hl hu
    have he := Nat.mul_le_mul_left (Q 3 (m*i)) (term_mono (by omega : u≤m*i))
    rw [quot] at he
    have hi := Nat.mul_le_mul_right (a t) hf
    rw [quot] at hi
    have hh : Q 3 (m*i)≤b*Q 2 u := by
      apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<u))
      rw [Nat.mul_assoc,quot]
      exact Nat.le_trans he (Nat.le_trans (term_mono h₄)
        (Nat.le_trans hi (Nat.mul_le_mul_left _ (term_mono (by omega)))))
    rw [Nat.pow_two b,Nat.mul_assoc]
    exact Nat.le_trans ha (Nat.mul_le_mul_left _ hh)
  let z := (64*t+99)/100
  have hz : 64*t≤100*z ∧ 100*z≤64*t+99 := by unfold z;omega
  exact ⟨z,by omega,by omega,tri_square_cost ha hb
    (tri_overlap (by omega) (by omega) h₄ h₇ (by omega) hf)⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.tri_source
#print axioms A211384Rounding.tri_overlap
#print axioms A211384Rounding.tri_square_cost
#print axioms A211384Rounding.Prior.tri_band
