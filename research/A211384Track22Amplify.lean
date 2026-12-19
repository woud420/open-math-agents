import A211384Track22Placement

/-!
# Placement in the two cases adjacent to three times a prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem windows_above (hx : 20≤x) (ho : ¬2∣x) :
    two_windows x (3*x-1) (3*x+2) := by
  let u := (3*x-1)/2
  let v := (6*u+4)/5
  have h₁ : 2*u=3*x-1 := by unfold u;omega
  have h₂ : 6*u≤5*v ∧ 5*v≤6*u+4 := by unfold v;omega
  exact ⟨u,v,3,5,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem windows_below (hx : 20≤x) (hp : IsPrime x) :
    two_windows x (3*x-3) (3*x-2) := by
  have ho := odd_prime_not_even hp (by omega)
  have he : ¬5∣x := by intro h;rcases hp.factors 5 h with h|h <;> omega
  let u := (3*x-3)/2
  let v := (6*u+4)/5
  have h₁ : 2*u=3*x-3 := by unfold u;omega
  have h₂ : 6*u≤5*v ∧ 5*v≤6*u+4 := by unfold v;omega
  have h₃ : 5*v≤6*u+3 := by omega
  exact ⟨u,v,3,5,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem Prior.amplify (h : Prior n) (hx : 1<x) (ht : 0<t)
    (hn : 2*(3*t)<n) (hc : Q 2 x≤b) (hg : Q 2 y≤b) (hs : 3*x≤2*y)
    (hb : Q 2 (3*t)≤b) (hw : two_windows x y t) :
    Q 3 x*Q 3 x≤b^5*Q 3 t := by
  obtain ⟨u,v,k,m,hu,hv,hk,hm,ho,ho',hl,hl',hy,hy',ha,ha',ha''⟩ := hw
  have he := Nat.mul_le_mul_right (a y) hg
  rw [quot] at he
  have hi := Nat.le_trans (term_mono hs) he
  exact multiply_windows (h.window_transfer hx hu ho hk (by omega) hn hl hy hc hi)
    (h.window_transfer hx hv ho' hm ha'' hn hl' hy' hc hi)
    (two_intervals ht ha ha' ha'' hb)

end A211384Rounding
#print axioms A211384Rounding.windows_above
#print axioms A211384Rounding.windows_below
#print axioms A211384Rounding.Prior.amplify
