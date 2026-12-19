import A211384Track22DeleteGap

/-!
# A product bound using all prime deletions except the chosen prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


variable {l : List Nat}

def fee (p : Nat) (l : List Nat) := (l.map (Q p)).prod

theorem fee_nil (p : Nat) : fee p []=1 := rfl

theorem fee_cons (d : Nat) (l : List Nat) : fee p (d::l)=Q p d*fee p l := by
  rw [fee, List.map_cons,List.prod_cons];rfl

theorem fee_pos (hp : 0<p) (hx : 0<x) (hl : ∀ y∈l, Removed p x y) : 0<fee p l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons d l ih =>
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hl
    rw [fee_cons]
    exact Nat.mul_pos (q_pos hp (Nat.pos_of_dvd_of_pos hd.dvd hx)) (ih ht)

theorem fee_dvd (hd : d∈l) : Q p d∣fee p l := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    rw [fee_cons]
    rcases List.mem_cons.mp hd with rfl|h
    · exact Nat.dvd_mul_right ..
    exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left ..)

theorem removals (hx : 0<x) :
    ∃ l : List Nat, l.Pairwise (· < ·) ∧ ∀ d, d∈l ↔ Removed p x d := by
  classical
  refine ⟨(List.range x).filter (fun d => decide (Removed p x d)),
    List.pairwise_lt_range.filter _,?_⟩
  intro d
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨h.lt hx,h⟩⟩

theorem deletion_bound (hp : IsPrime p) (hx : 0<x) (hl : ∀ d, d∈l ↔ Removed p x d)
    (hm : a (p*x)≤b*modulus (p*x)) : Q p x≤b*fee p l := by
  have hd : K p x∣fee p l := by
    apply Classical.byContradiction
    intro he
    obtain ⟨r,y,hr,hn,hy,hh⟩ := factor_missing hp hx he
    exact hh (Nat.dvd_trans (residual_dvd ..) (fee_dvd ((hl y).mpr ⟨r,hr,hn,hy⟩)))
  have hf := fee_pos (by have := hp.large;omega) hx (fun y h => (hl y).mp h)
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  rw [quot,Nat.mul_assoc]
  rw [←pitch hp.large hx] at hm
  exact Nat.le_trans hm (Nat.mul_le_mul_left b
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd hf hd)))

end A211384Rounding
#print axioms A211384Rounding.fee_pos
#print axioms A211384Rounding.fee_dvd
#print axioms A211384Rounding.removals
#print axioms A211384Rounding.deletion_bound
