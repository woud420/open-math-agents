import A211384GreedyLocalDescent

/-!
# Each factor has an independent anchor dividing the predecessor
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem quotient_floor {n d x e : ℕ} (hu : Bad n) (hx : 0<x) (he : 0<e)
    (ha : x∣n) (hb : e∣n-1) (hl : e<d) :
    a e+(d-e)≤mult d x := by
  obtain ⟨_,_,_,_,_,_,_,_,h₀⟩ := cross_lift hx he (show e<e+1 by omega) ha hb hu
  rw [mult_eq,mul_comm (a x)] at h₀
  have h₁ := Nat.le_of_mul_le_mul_right h₀ (pos x hx)
  induction d, hl using Nat.le_induction with
  | base => simpa
  | succ d hd ih =>
    have h := increasing (Nat.mul_lt_mul_of_pos_right (show d<d+1 by omega) hx)
    rw [mult_eq d x,mult_eq (d+1) x] at h
    have := Nat.lt_of_mul_lt_mul_right h
    omega

abbrev Links := List (ℕ × ℕ)
def index (l : Links) := (l.map Prod.fst).prod
def base (l : Links) := (l.map (fun w => a w.2+1)).prod

def Linked (n : ℕ) (l : Links) : Prop :=
  ∀ w∈l, 0<w.2 ∧ w.2<w.1 ∧ w.2∣n-1

theorem index_tail (w : ℕ × ℕ) (l : Links) : index (w::l)=w.1*index l := by simp [index]
theorem base_tail (w : ℕ × ℕ) (l : Links) : base (w::l)=(a w.2+1)*base l := by simp [base]

theorem mixed_bound {n : ℕ} (hu : Bad n) {l : Links} (hs : Linked n l)
    (hd : index l∣n) : base l≤a (index l) := by
  induction l with
  | nil => exact (by decide : 1≤a 1)
  | cons w l ih =>
    rw [index_tail] at hd ⊢
    rw [base_tail,mult_eq]
    have ht := (dvd_mul_left (index l) w.1).trans hd
    obtain ⟨he,hl,hb⟩ := hs w (by simp)
    have h₀ := quotient_floor hu (Nat.pos_of_dvd_of_pos ht (by have := hu.1;omega)) he ht hb hl
    exact Nat.mul_le_mul (by omega) (ih (fun v hv => hs v (by simp [hv])) ht)

#print axioms quotient_floor
#print axioms mixed_bound
end A211384Greedy
