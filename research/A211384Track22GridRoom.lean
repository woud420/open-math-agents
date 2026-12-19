import A211384Track22GridCollect

/-!
# A bound for any number of odd prime factors above a threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def GridRoom (z k : Nat) :=
  (∃ l : List Nat, l.Pairwise (· < ·) ∧ (∀ d, d∈l ↔ Removed 2 z d) ∧ l.length≤k) ∧
  ∀ r, IsPrime r → r≠2 → r∣z → 2*(2^k-1)<r

theorem Prior.grid_room (h : Prior n) (hz : 1<z) (hn : z<n)
    (hm : a (2*z)=modulus (2*z)) (hg : GridRoom z k)
    (hx : 1<x) (hxz : x<z) (hd : ∀ d, Removed 2 z d → x≤d) :
    Q 2 z*a x≤a (z-1) := by
  obtain ⟨⟨l,ho,hl,hk⟩,hg⟩ := hg
  have hj : Q 2 z≤fee 2 l := by
    have hh := deletion_bound twoPrime (by omega : 0<z) hl
      (by rw [Nat.one_mul];exact Nat.le_of_eq hm : a (2*z)≤1*modulus (2*z))
    rwa [Nat.one_mul] at hh
  apply Nat.le_trans (Nat.mul_le_mul_right _ hj)
  have hf : ∀ d∈l, 2*(2^(0+l.length)-1)*d≤z-1 := by
    intro d he
    have hv := (hl d).mp he
    obtain ⟨r,hr,hr',ha⟩ := hv
    have ht := hg r hr hr' ⟨d,ha⟩
    have hu := Nat.pow_le_pow_right (by decide : 0<2) hk
    rw [Nat.zero_add]
    have hi := Nat.mul_lt_mul_of_pos_right (by omega : 2*(2^l.length-1)<r)
      (Nat.pos_of_mul_pos_left (by omega : 0<r*d))
    omega
  rcases h.grid_collect ho hx (fun d he=>hd d ((hl d).mp he)) (by omega : z-1<n) hf with he|he
  · rwa [show gridStep 0=1 by decide,Nat.one_mul] at he
  subst l
  rw [fee_nil,Nat.one_mul]
  exact term_mono (by omega)

theorem Peak.grid_room (h : Peak 2 q z) (hz : 26≤z) (hg : GridRoom z k)
    (hb : 0<b) (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b) :
    Q 2 z*a 2≤a (z-1) := by
  have hq := h.pair.right.large
  have hn := lt_index (by omega : 1<2*q) (by omega : 0<z)
  obtain ⟨_,he,_⟩ := h.step_resets (by omega) hb hs hf
  apply h.before.grid_room h.base hn he hg (by decide) (by omega)
  rintro d ⟨r,hr,_,rfl⟩
  have hv := Nat.pos_of_mul_pos_left (by omega : 0<r*d)
  apply Nat.le_of_not_lt
  intro hl
  have hh := h.step_strict (by omega) hb hs hf
  rw [show d=1 by omega,Nat.mul_one] at hh hz
  have := positive (by omega : 0<r-1)
  rw [prime_step hr (by omega)] at hh
  omega

theorem Peak.grid_alternative (h : Peak 2 q z) (hz : 26≤z) (hg : GridRoom z k)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2)) : JumpAlternative 2 q z := by
  have hh := h.grid_room hz hg (by omega) hs hf
  rw [show a 2=3 by decide,Nat.mul_comm _ 3] at hh
  have ht : G 2 q z≤Q 2 z := Nat.le_of_dvd (q_pos (by decide) (by omega))
    (Nat.gcd_dvd_left ..)
  exact h.binary_alternative hz hs hf (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.grid_room
#print axioms A211384Rounding.Peak.grid_room
#print axioms A211384Rounding.Peak.grid_alternative
