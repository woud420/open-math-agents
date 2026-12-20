import A211384Track22FiniteSquareDilationSplit

/-!
# Every odd divisor in the lower half of the logarithmic range is separated
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


variable {q z : ℕ}

def DilationSparse (x : ℕ) : Prop :=
  ∀ p q, ¬2∣p → ¬2∣q → p∣x → q∣x → p<q → q*q≤x → 2*p<q

private theorem sparse_gap (hp : ¬2∣p) (hq : ¬2∣q) (hu : x=p*u) (hv : x=q*v)
    (hl : p<q) (hz : q*q≤x) :
    v+4≤u := by
  have hs := Nat.le_of_mul_le_mul_left (by rwa [←hv] : q*q≤q*v) (by omega)
  have ha := Nat.mul_le_mul_right v (by omega : p+2≤q)
  rw [Nat.add_mul,←hv,hu] at ha
  have hh : v+2<u := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rw [Nat.mul_add]
    omega
  have he := congrArg (· % 2) (hu.symm.trans hv)
  rw [Nat.mul_mod,Nat.mul_mod q,show p%2=1 by omega,show q%2=1 by omega,Nat.one_mul,
    Nat.one_mul] at he
  omega

theorem DilationSmall.sparse (hc : DilationSmall k H b) (h : Prior n)
    (hx : dilationStart k H^2≤x) (hn : 2*x<n) (hb : Q 2 x≤b) :
    DilationSparse x := by
  rintro p q hp hq ⟨u,hu⟩ ⟨v,hv⟩ hl hz
  apply Nat.lt_of_not_ge
  intro ht
  have hh := hc.size
  have hi := sparse_gap hp hq hu hv hl hz
  have hs := Nat.le_of_mul_le_mul_left (by rwa [←hv] : q*q≤q*v) (by omega)
  have hj : dilationStart k H≤v := by
    apply Nat.le_of_not_lt
    intro he
    rw [Nat.pow_two] at hx
    exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_le_of_lt (by omega : q≤dilationStart k H)
      he (by omega)) (by rwa [←hv])
  have h₀ := h.row (by decide : 0<2) (by omega : 0<p) (by omega : 1<u)
    (.inr hp) (by rwa [←hu])
  have h₁ := h.row (by decide : 0<2) (by omega : 0<q) (by omega : 1<v)
    (.inr hq) (by rwa [←hv])
  rw [←hu] at h₀
  rw [←hv] at h₁
  have h₂ : u≤2*v := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<p)
    rw [←hu,hv,Nat.mul_left_comm p 2,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ht
  have h₃ := Nat.le_mul_of_pos_left u (by omega : 0<p)
  have he := h.dilation_spacing hc.depth hc.bits hc.room hj hi h₂
    (by omega) (Nat.le_trans h₁ hb) (Nat.le_trans h₀ hb)
  rw [←Nat.pow_two,←Nat.pow_mul] at he
  exact Nat.not_le_of_lt he (Nat.le_trans
    (Nat.pow_le_pow_right (by have := hc.base;omega) (by omega)) hc.cap)

end A211384Rounding
#print axioms A211384Rounding.DilationSmall.sparse
