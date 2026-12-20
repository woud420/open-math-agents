import A211384Track22InterpTieWindow
import A211384Track22FiniteTieScale

/-!
# Failure of descent forces separate composite jumps for all odd deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieSeries (q z : Nat) :=
  ∃ f : Nat → Nat, (∀ d x, 1<d → ¬2∣d → z=d*x →
    q*x-2*(z-1)<f x ∧ f x≤q*x ∧ ¬IsPrime (f x) ∧
    Q 2 (f x)<Q 2 z ∧ Q 2 z≤Q 2 (f x-1) ∧
    a (f x)<Q 2 z*(a (f x)-a (f x-1)) ∧ a (f x)≤(Q 2 z-1)*modulus (f x)) ∧
    ∀ x y, x<y → f x+q-2*(z-1)<f y

theorem Peak.tie_series (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z)
    (hq : 4*z≤q) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b) :
    TieSeries q z := by
  let P (x : Nat) := ∃ d, 1<d ∧ ¬2∣d ∧ z=d*x
  have hx (x : Nat) : ∃ y, y≤q*x ∧ q*x<y+2*(z-1) ∧
      (P x → q*x-2*(z-1)<y ∧ ¬IsPrime y ∧ Q 2 y<Q 2 z ∧ Q 2 z≤Q 2 (y-1) ∧
        a y<Q 2 z*(a y-a (y-1)) ∧ a y≤(Q 2 z-1)*modulus y) := by
    by_cases hp : P x
    · obtain ⟨d,hd,ho,hr⟩ := hp
      have he := ((h.crossing (by omega)).ridge_below hb hs hf).1 (by omega)
      obtain ⟨y,hl,hu,hy⟩ := h.tie_windows hw hz hq he hd ho hr
      exact ⟨y,hu,by omega,fun _=>⟨hl,hy⟩⟩
    exact ⟨q*x,by omega,by omega,fun hh=>False.elim (hp hh)⟩
  choose f hh using hx
  refine ⟨f,fun d x hd ho hr=>?_,fun x y hl=>?_⟩
  · obtain ⟨ha,hb⟩ := (hh x).2.2 ⟨d,hd,ho,hr⟩
    exact ⟨ha,(hh x).1,hb⟩
  have ha := (hh x).1
  have hb := (hh y).2.1
  have hc := Nat.mul_le_mul_left q hl
  rw [Nat.mul_succ] at hc
  omega

theorem Peak.earlier_tie_window (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hq : 4*z≤q) (hd : 1<d) (ho : ¬2∣d) (hr : z=d*x)
    (hh : ∀ y, q*x-2*(z-1)<y → y≤q*x → ¬IsPrime y → Q 2 y<Q 2 z →
      Q 2 z*modulus y≤a y) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  obtain ⟨f,hf',_⟩ := h.tie_series hw hz hq (by omega) hs hf
  obtain ⟨hi,hj,hk,hl,_,_,hu⟩ := hf' d x hd ho hr
  have ht := Nat.le_of_mul_le_mul_right (Nat.le_trans (hh (f x) hi hj hk hl) hu)
    (modulus_pos _)
  have := q_pos (by decide : 0<2) (by omega : 0<z)
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_series
#print axioms A211384Rounding.Peak.earlier_tie_window
