import A211384Aligned24First

/-!
# Iterating the index transfer through every known divisor of the initial point
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth

/-- Shift to a larger divisor by certifying its value in the least
common multiple of two known terms. -/
def Shift (D x y s t : ℕ) : Prop :=
  x<y ∧ y≤2500000 ∧ y≤x+Nat.gcd D y ∧
  0<s ∧ s≤2500000 ∧ s∣D ∧ 0<t ∧ t≤2500000 ∧ t∣D ∧
  table5 y∣Nat.lcm (table5 s) (table5 t)

instance shift_decidable (D x y s t : ℕ) : Decidable (Shift D x y s t) := by
  unfold Shift
  infer_instance

theorem Shift.sound (h : Shift B x y s t) (hd : B∣i) (hu : a i+a x=a (i+x)) :
    y∣i := by
  obtain ⟨hx,hy,hg,hs,hs',hs'',ht,ht',ht'',ha⟩ := h
  rw [table_eq y (by omega) hy,table_eq s hs hs',table_eq t ht ht'] at ha
  exact force_index hu hx
    (ha.trans (Nat.lcm_dvd (term_dvd (hs''.trans hd)) (term_dvd (ht''.trans hd))))
    ((Nat.gcd_dvd_left B y).trans hd) (Nat.gcd_dvd_right B y) hg

def Shifts (D x : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → Prop
  | [], z => D=z
  | (y,s,t)::ys, z => Shift D x y s t ∧ Shifts (Nat.lcm D y) x ys z

instance shifts_decidable (D x : ℕ) : (ys : List (ℕ × ℕ × ℕ)) → (z : ℕ) →
    Decidable (Shifts D x ys z)
  | [], _ => by rw [Shifts];infer_instance
  | (y,s,t)::ys, z => by
    haveI := shifts_decidable (Nat.lcm D y) x ys z
    rw [Shifts];infer_instance

theorem Shifts.sound {ys : List (ℕ × ℕ × ℕ)} (h : Shifts B x ys z)
    (hd : B∣i) (hu : a i+a x=a (i+x)) : z∣i := by
  induction ys generalizing B with
  | nil => rw [Shifts] at h;exact h ▸ hd
  | cons v ys ih =>
    obtain ⟨y,s,t⟩ := v
    rw [Shifts] at h
    exact ih h.2 (Nat.lcm_dvd hd (h.1.sound hd hu))

theorem certify {ys : List (ℕ × ℕ × ℕ)} {xs : List ℕ} (h : Aligned n p q l V)
    (he : V=a l) (hh : Shifts ((l+1)*l*2) l ys z) (hc : Checks z l xs) :
    Earlier n := by
  obtain ⟨hu,hn,hb,hi⟩ := h.saturated_interval he
  exact hc.earlier hi (hn.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt h.bad.1) (by decide)))
    (hh.sound hb hu) hu

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.Shift.sound
#print axioms A211384Reflect19.Aligned.Shifts.sound
#print axioms A211384Reflect19.Aligned.certify
