import A211384Track22GridRoom
import A211384Track22InterpPackThirtySeven

/-!
# Shift the odd-prime quotients into successive intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem Prior.grid_odd (h : Prior n) (hq : IsPrime q) (he : q≠2)
    (ho : l.Pairwise (· < ·)) (hx : 1<x) (hi : 0<i)
    (hd : ∀ d∈l, x≤d) (hn : y<n)
    (hfit : ∀ d∈l, q^l.length*(i*d)≤y) :
    fee q l*a (i*x)≤a y ∨ l=[] := by
  induction l generalizing i x with
  | nil => exact .inr rfl
  | cons d l ih =>
    left
    have hxd := hd d (.head _)
    have hsize := hfit d (.head _)
    have hp := hq.large
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc] at hsize
    have hu := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos
      (by omega : 0<q) (n:=l.length))) hsize
    have hh := Nat.mul_le_mul (h.scale hq (by omega : 1<d) hi (.inl he)
      (Nat.lt_of_le_of_lt hu hn)) (term_mono (Nat.mul_le_mul_left i hxd))
    rw [quot] at hh
    rw [fee_cons,Nat.mul_right_comm]
    by_cases hl : l=[]
    · subst l
      rw [fee_nil,Nat.mul_one]
      exact Nat.le_trans hh (term_mono hu)
    have hf : ∀ u∈l, d≤u := fun u hm => Nat.le_of_lt ((List.pairwise_cons.mp ho).1 u hm)
    have hs : ∀ u∈l, q^l.length*(q*i*u)≤y := by
      intro u hm
      have := hfit u (.tail _ hm)
      rwa [List.length_cons,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_assoc q] at this
    have hv := (ih (List.pairwise_cons.mp ho).2 (by omega : 1<d)
      (Nat.mul_pos (by omega) hi) hf hs).resolve_right hl
    rw [Nat.mul_comm _ (fee ..)]
    rw [Nat.mul_assoc q i d] at hv
    exact Nat.le_trans (Nat.mul_le_mul_left _ hh) hv

def OddRoom (q z k : Nat) :=
  (∃ l : List Nat, l.Pairwise (· < ·) ∧ (∀ d, d∈l ↔ Removed q z d) ∧ l.length≤k) ∧
  ∀ r, IsPrime r → r≠q → r∣z → q^k<r

theorem Prior.grid_odd_room (h : Prior n) (hq : IsPrime q) (he : q≠2)
    (hz : 1<z) (hn : z<n) (hm : a (q*z)=modulus (q*z)) (hg : OddRoom q z k)
    (hx : 1<x) (hxz : x<z) (hd : ∀ d, Removed q z d → x≤d) :
    Q q z*a x≤a (z-1) := by
  obtain ⟨⟨l,ho,hl,hk⟩,hg⟩ := hg
  have hj : Q q z≤fee q l := by
    have hh := deletion_bound hq (by omega : 0<z) hl
      (by rw [Nat.one_mul];exact Nat.le_of_eq hm : a (q*z)≤1*modulus (q*z))
    rwa [Nat.one_mul] at hh
  apply Nat.le_trans (Nat.mul_le_mul_right _ hj)
  have hf : ∀ d∈l, q^l.length*(1*d)≤z-1 := by
    intro d he'
    obtain ⟨r,hr,hr',ha⟩ := (hl d).mp he'
    have hp := hq.large
    have hu := Nat.pow_le_pow_right (by omega : 0<q) hk
    have hi := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt hu (hg r hr hr' ⟨d,ha⟩))
      (Nat.pos_of_mul_pos_left (by omega : 0<r*d))
    rw [Nat.one_mul]
    omega
  rcases h.grid_odd hq he ho hx Nat.zero_lt_one (fun d he=>hd d ((hl d).mp he))
    (by omega : z-1<n) hf with hh|hh
  · rwa [Nat.one_mul] at hh
  subst l
  rw [fee_nil,Nat.one_mul]
  exact term_mono (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.grid_odd
#print axioms A211384Rounding.Prior.grid_odd_room
