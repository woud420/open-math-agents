import A211384Band18Table

/-!
# Carry-free addition and the checked hypotheses on each row
-/
noncomputable section
namespace A211384Band18
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

variable {x y n j i b : ℕ} {r : Row} {L : List Row}

theorem pick_add (h : ∀ j, j < 9 → pick x j + pick y j < base) :
    ∀ j, j<9 → pick (x+y) j = pick x j + pick y j := by
  suffices ∀ k j : ℕ, j<k → (∀ u, u<k → pick x u + pick y u < base) →
      pick (x+y) j = pick x j + pick y j from fun j hj => this 9 j hj h
  clear h
  intro k j
  induction j generalizing k x y with
  | zero =>
    intro hj hh
    rw [pick,pick,pick,Nat.add_mod,Nat.mod_eq_of_lt (show x%base+y%base<base from hh 0 hj)]
  | succ j ih =>
    intro hj hh
    have h₀ : x%base+y%base<base := hh 0 (by omega)
    rw [pick,pick,pick,Nat.add_div (show 0<base by decide),if_neg (not_le.mpr h₀),add_zero]
    exact ih (x:=x/base) (y:=y/base) (k:=k-1)
      (by omega) (fun u hu => hh (u+1) (by omega))

def copies : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + base * copies k

theorem pick_rep (hx : x<base) (hj : j<9) : pick (x*rep) j = x := by
  rw [show rep=copies 9 by decide]
  suffices ∀ k, j<k → pick (x*copies k) j=x from this 9 hj
  clear hj
  intro k
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      intro _
      rw [copies,mul_add,mul_one,mul_left_comm,pick,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      intro hj'
      rw [copies,mul_add,mul_one,mul_left_comm,pick,Nat.add_mul_div_left _ _ (by decide : 0<base),
        Nat.div_eq_of_lt hx,zero_add]
      exact ih k (by omega)

def Good (r : Row) : Prop :=
  (3∣r.d ∨ 4∣r.d) ∧ r.plus ≤ offset ∧ r.minus ≤ offset ∧ r.cap ≤ offset ∧
  ∀ i : Fin 16, r.entry 0 i.val = offset ∧
    ∀ n : Fin 16, r.entry n.val i.val + r.plus ≤ offset + r.cap ∧
      r.entry (n.val+1) i.val + offset = r.entry n.val i.val +
        r.entry 1 ((n.val+1)*i.val)

instance (r : Row) : Decidable (Good r) := by unfold Good;infer_instance

def clean : List Row → Bool
  | [] => true
  | r::rs => decide (Good r) && clean rs

def totalCap : List Row → ℕ
  | [] => 0
  | r::rs => r.cap + totalCap rs

def bias : List Row → ℕ
  | [] => 0
  | r::rs => offset + r.minus + bias rs

theorem col_mod (i : ℕ) : col (i%16) = col i := by
  unfold col
  split_ifs <;> omega

theorem entry_mod (r : Row) (n i : ℕ) : r.entry (n%16) (i%16) = r.entry n i := by
  rw [Row.entry,Row.entry,col_mod]
  unfold Row.get
  rw [show (n%16+1)%16=(n+1)%16 by omega]

theorem Good.zero (h : Good r) (i : ℕ) : r.entry 0 i=offset := by
  rw [←entry_mod]
  exact (h.2.2.2.2 ⟨i%16,by omega⟩).1

theorem Good.bound (h : Good r) (n i : ℕ) :
    r.entry n i+r.plus ≤ offset+r.cap := by
  rw [←entry_mod]
  exact ((h.2.2.2.2 ⟨i%16,by omega⟩).2 ⟨n%16,by omega⟩).1

theorem Good.step (h : Good r) (n i : ℕ) :
    r.entry (n+1) i + offset = r.entry n i + r.entry 1 ((n+1)*i) := by
  have e := ((h.2.2.2.2 ⟨i%16,by omega⟩).2 ⟨n%16,by omega⟩).2
  change r.entry (n%16+1) (i%16) + offset = r.entry (n%16) (i%16) +
    r.entry 1 ((n%16+1)*(i%16)) at e
  rw [entry_mod,←entry_mod r (n%16+1),Nat.mod_mod,
    show (n%16+1)%16=(n+1)%16 by omega,entry_mod,←entry_mod r 1,Nat.mul_mod,
    show (n%16+1)%16=(n+1)%16 by omega,Nat.mod_mod,←Nat.mul_mod,entry_mod] at e
  exact e

end A211384Band18
#print axioms A211384Band18.pick_add
#print axioms A211384Band18.pick_rep
#print axioms A211384Band18.Good.step
