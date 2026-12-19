import A211384Track22JointTailScale

/-!
# Sorting by the largest prime and deleting duplicate copies only once
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def AtMostPrime (q w : Nat) := ∀r, IsPrime r → r∣w → r≤q

def TailBridge (p q w D : Nat) := ∀x, (Removed p w x ∨ x=w) → w<q*x →
  Q p w*Q p w≤D*Q p (q*x)

theorem AtMostPrime.weak (h : AtMostPrime q w) (hd : Removed p w d) : w≤q*d := by
  obtain ⟨r,hr,_,he⟩ := hd
  exact Nat.le_trans (Nat.le_of_eq he) (Nat.mul_le_mul_right _ (h r hr ⟨_,he⟩))

theorem Prior.tail_sorted (h : Prior n) (hn : p*(q*w)<n) (hp : IsPrime p)
    (hq : IsPrime q) (he : q≠p) (hi : p≠2) (hw : 0<w) (hD : 0<k)
    (hc : TailLinks p q w k) (hs : TailSteps p q w k) (hg : k^3≤Q p q)
    (ha : AtMostPrime q w) (ht : TailBridge p q w k)
    (hm : a (p*(q*w))≤b*modulus (p*(q*w))) : Q p q≤b*b*k^3 := by
  obtain ⟨l,ho,hl⟩ := removals (p:=p) hw
  have hv := hq.large
  have hp' := hp.large
  have hj := Nat.mul_pos (by omega : 0<q) hw
  let u := l.filter (fun x => decide (w<q*x))
  have hu : ∀x, x∈u ↔ Removed p w x ∧ w<q*x := by
    intro x
    simp only [u,List.mem_filter,hl,decide_eq_true_eq]
  have hh : ∀x, x∈w::u.map (q*·) ↔ Removed p (q*w) x := by
    intro x
    rw [←tail_removals hq he hl]
    constructor
    · intro hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact List.mem_cons.mpr (.inl rfl)
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,rfl⟩))
    intro hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact List.mem_cons.mpr (.inl rfl)
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    have hr' := (hl r).mp hr
    rcases Nat.eq_or_lt_of_le (ha.weak hr') with h'|h'
    · exact List.mem_cons.mpr (.inl h'.symm)
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,(hu _).mpr ⟨hr',h'⟩,rfl⟩))
  have hb := deletion_bound hp hj hh hm
  rw [fee_cons,←Nat.mul_assoc] at hb
  have ho' : u.Pairwise (· < ·) := ho.filter _
  clear hh
  generalize u=vs at hb hu ho'
  cases vs with
  | nil =>
    rw [List.map_nil,fee_nil,Nat.mul_one] at hb
    have hu : Q p q*(1*1)≤Q p (q*w) := by
      rw [Nat.mul_one]
      exact h.tail_min hn hp hq hi hw (Nat.dvd_refl _)
    exact tail_head (q_pos (by omega) hj) hu
      (Nat.le_trans hb (Nat.le_mul_of_pos_left _ (by omega : 0<1*k)))
      (ht _ (.inr rfl) (lt_index hv hw))
  | cons d l =>
    have hh := fun y hy => ((hu y).mp hy).1
    have hd := hh d (by simp)
    have hm' := h.tail_steps_squared hn hp hq hi hw hD hs hg (List.pairwise_cons.mp ho').2
      (supports_tail hw ho' hh) hd.dvd
    have hf : 0<fee p ((d::l).map (q*·)) := by
      apply fee_pos (by omega) hj
      intro v hv
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      exact (hh y hy).grow q
    have hv : Q p (q*d)≤k^l.length*k*(b*Q p w) := by
      apply Nat.le_of_mul_le_mul_right _ hf
      rw [Nat.mul_assoc (k^l.length*k),←Nat.pow_succ]
      exact Nat.le_trans (tail_chain hc hw ho' hh) (Nat.mul_le_mul_left _ hb)
    exact tail_head (q_pos (by omega) (Nat.mul_pos (by omega)
      (Nat.pos_of_dvd_of_pos hd.dvd hw))) hm' hv (ht d (.inl hd) ((hu d).mp (by simp)).2)

end A211384Rounding
#print axioms A211384Rounding.AtMostPrime.weak
#print axioms A211384Rounding.Prior.tail_sorted
