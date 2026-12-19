import A211384Track22InterpShiftTriple

/-!
# Excluding single-prime powers and tightening the even semiprime estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def ShiftMixed (i b : Nat) : Prop :=
  ShiftTriple i ∧ multiplier i≤b ∧ (b+1)*a (i-1)<b*a i

theorem Prior.shift_single_large (h : Prior n) (hl : 115≤i) (hn : i<n)
    (hp : IsPrime p) (hx : 0<x) (hc : cover p p x) (he : i=p*x) :
    12≤multiplier i :=
  Nat.le_trans (h.shift_twelve (by omega : 29≤i/2) (by omega)) (shift_single hp hx hc he.symm)

theorem Prior.shift_even_strong (h : Prior n) (hl : 115≤i) (hn : i<n) (he : 2∣i)
    (hs : ¬ShiftMixed i 4) : 4*a i≤5*a (i-1) := by
  apply Nat.le_of_not_lt
  intro hh
  have hm := (shift_small (by omega : 4+2≤i) hh (by decide)).2
  rcases one_or_two (by omega : 1<i) with ⟨p,x,hp,hx,hc,hu⟩|⟨p,q,x,hp,hq,hg,hx,hc⟩
  · have := h.shift_single_large hl hn hp hx hu hc
    omega
  by_cases ht : 1<x
  · exact hs ⟨⟨p,q,x,hp,hq,hg,ht,hc⟩,hm,hh⟩
  rw [show x=1 by omega,Nat.mul_one] at hc
  have ht' := hp.large
  have hs' : p=2 := by
    apply Classical.byContradiction
    intro ha
    have := offset_not_even (odd_prime_not_even hp (by omega)) (odd_prime_not_even hq (by omega))
    omega
  subst p i
  have ha := Nat.mul_le_mul_right (modulus (2*q)) hm
  rw [multiplier_eq (by omega)] at ha
  have hv := semi_mod twoPrime hq
  rw [show a 2=3 by decide,prime_step hq (by omega)] at hv
  have hw := Nat.mul_le_mul_right (a (q-1)) (h.shift_twelve (by omega : 29≤q-1) (by omega))
  rw [quot] at hw
  have hi := term_mono (by omega : 2*(q-1)≤2*q-1)
  have := above (by omega : 1<q-1)
  omega

theorem Prior.shift_odd_strong (h : Prior n) (hl : 115≤i) (hn : i<n) (ho : ¬2∣i)
    (hs : ¬ShiftMixed i 7) : 7*a i≤8*a (i-1) := by
  apply Nat.le_of_not_lt
  intro hh
  have hm := (shift_small (by omega : 7+2≤i) hh (by decide)).2
  rcases one_or_two (by omega : 1<i) with ⟨p,x,hp,hx,hc,hu⟩|⟨p,q,x,hp,hq,hg,hx,hc⟩
  · have := h.shift_single_large hl hn hp hx hu hc
    omega
  by_cases ht : 1<x
  · exact hs ⟨⟨p,q,x,hp,hq,hg,ht,hc⟩,hm,hh⟩
  rw [show x=1 by omega,Nat.mul_one] at hc
  subst i
  have := h.shift_odd_semi hp hq (by omega) ho hn
  omega

theorem Prior.shift_quad_large (h : Prior n) (hl : 116≤i) (hn : i<n)
    (hp : IsPrime p) (hx : 0<x) (hc : cover p p x) (he : i=p*x) (hu : 4≤p) :
    144≤multiplier i := by
  have hi := Nat.mul_le_mul_right x hu
  have hm : modulus i=a x := by rw [he,←pitch hp.large hx,modulus_repeated hp hx hc,Nat.one_mul]
  have ht := multiplier_eq (by omega : 0<i)
  rw [hm] at ht
  have hl₁ := Nat.mul_le_mul_right (a (i/4)) (h.shift_twelve (by omega : 29≤i/4) (by omega))
  have hl₂ := Nat.mul_le_mul_right (a (2*(i/4))) (h.shift_twelve (by omega : 29≤2*(i/4)) (by omega))
  rw [quot] at hl₁ hl₂
  have hv := term_mono (by omega : x≤i/4)
  have hw := term_mono (by omega : 2*(2*(i/4))≤i)
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.shift_single_large
#print axioms A211384Rounding.Prior.shift_even_strong
#print axioms A211384Rounding.Prior.shift_odd_strong
#print axioms A211384Rounding.Prior.shift_quad_large
