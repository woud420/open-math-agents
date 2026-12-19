import A211384Track22Spacing

/-!
# A large jump within four positions of a low doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem low_step (hx : 3≤x) (hc : Q 2 x≤b) (hb : b<Q 2 (x-1)) :
    a x < (b+1)*(a x-a (x-1)) := by
  have hl := Nat.mul_le_mul_right (a (x-1)) (show b+1≤Q 2 (x-1) by omega)
  have hu := Nat.mul_le_mul_right (a x) hc
  rw [quot] at hl hu
  have hv := gap (by omega : 2*(x-1)≤2*x)
  rw [Nat.mul_sub,Nat.add_mul b 1 (a x),Nat.one_mul]
  omega

theorem first_low (hw : b<Q 2 w) (hl : w≤x) (hx : Q 2 x≤b) :
    ∃ y, w<y ∧ y≤x ∧ b<Q 2 (y-1) ∧ Q 2 y≤b := by
  obtain ⟨y,⟨hy,hh⟩,hm⟩ := least_of_exists (P:=fun t => w≤t ∧ Q 2 t≤b)
    ⟨x,hl,hx⟩
  have hu : w<y := by
    by_cases he : w=y
    · subst y
      omega
    omega
  have ht : y≤x := Nat.le_of_not_lt fun h => hm x h ⟨hl,hx⟩
  have : b<Q 2 (y-1) := Nat.lt_of_not_ge fun h =>
    hm (y-1) (by omega) ⟨by omega,h⟩
  exact ⟨y,hu,ht,this,hh⟩

theorem Prior.near (h : Prior n) (hx : 44≤x) (hl : 2*x<n)
    (hc : Q 2 x≤b) (ht : (b*b)*(b*b)<Q 3 (x/5)) :
    ∃ y, x-4<y ∧ y≤x ∧ b<Q 2 (y-1) ∧ Q 2 y≤b ∧
      a y < (b+1)*(a y-a (y-1)) ∧ a y≤b*modulus y := by
  have hh : b<Q 2 (x-4) := by
    apply Nat.lt_of_not_ge
    intro hv
    obtain ⟨v,h₁,h₂,he⟩ := h.spacing (by omega : 40≤x-4) (by omega) (by omega) hl hv hc
    rw [show v=x/5 by omega] at he
    omega
  obtain ⟨y,hy,hu,hv,hw⟩ := first_low hh (by omega) hc
  have hp := priced_step (by omega) hw hv
  have hd := Nat.dvd_sub (Nat.dvd_mul_left (modulus y) (b+1)) (modulus_dvd (by omega : 3≤y))
  have hi := Nat.le_of_dvd (by omega : 0<(b+1)*modulus y-a y) hd
  rw [Nat.add_mul,Nat.one_mul] at hi hp
  exact ⟨y,hy,hu,hv,hw,low_step (by omega) hw hv,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.low_step
#print axioms A211384Rounding.first_low
#print axioms A211384Rounding.Prior.near
