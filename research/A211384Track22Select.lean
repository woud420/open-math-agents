import A211384Track22Peak

/-!
# Selection of a maximal loss at the least decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem least_of_exists {P : Nat → Prop} (h : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, j<i → ¬P j := by
  obtain ⟨i,hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases he : ∃ j, j<i ∧ P j
    · obtain ⟨j,hj,hp⟩ := he
      exact ih j hj hp
    exact ⟨i,hi,fun j hj hp => he ⟨j,hj,hp⟩⟩

theorem largest_bounded {P : Nat → Prop} (h : ∃ i, P i) (hb : ∀ i, P i → i≤n) :
    ∃ i, P i ∧ ∀ j, P j → j≤i := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨d,⟨j,hj,he⟩,hm⟩ := least_of_exists (P:=fun d => ∃ j, P j ∧ n-j=d)
    ⟨n-i,i,hi,rfl⟩
  refine ⟨j,hj,?_⟩
  intro t ht
  have := hb t ht
  apply Nat.le_of_not_lt
  intro hg
  exact hm (n-t) (by omega) ⟨t,ht,rfl⟩

theorem value_le (h : Pair p q) (hz : 1<z) :
    value p q z≤a (p*q*z)*a (p*q*z) := by
  have hp := h.left.large
  have hq := h.right.large
  have h₁ := lt_index hp (by omega : 0<z)
  have h₂ := lt_index hq (by omega : 0<z)
  have h₃ := lt_index hp (by omega : 0<q*z)
  have h₄ := lt_index hq (by omega : 0<p*z)
  rw [Nat.mul_left_comm] at h₄
  have hx := gap (Nat.le_of_lt h₃)
  have hy := gap (Nat.le_of_lt h₄)
  have hh := Nat.le_mul_of_pos_right (Q p z) (positive (by omega : 0<z))
  rw [quot] at hh
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega : Q p z≤a (p*(q*z))) (by omega)

theorem peak_of_loss (hb : Prior (p*q*z)) (hp : Pair p q) (hz : 1<z)
    (hd : Q p (q*z)<Q p z) : ∃ u v t, Peak u v t ∧ u*v*t=p*q*z := by
  let P := fun i => ∃ u v t, Pair u v ∧ 1<t ∧ u*v*t=p*q*z ∧ value u v t=i
  have hm (i) (hi : P i) : i≤a (p*q*z)*a (p*q*z) := by
    obtain ⟨u,v,t,hh,ht,he,rfl⟩ := hi
    rw [←he]
    exact value_le hh ht
  obtain ⟨i,⟨u,v,t,hh,ht,he,hv⟩,hi⟩ := largest_bounded (P:=P)
    ⟨_,p,q,z,hp,hz,rfl,rfl⟩ hm
  have hq := hp.right.large
  have hk := hh.right.large
  refine ⟨u,v,t,⟨hh,ht,he.symm ▸ hb,?_,?_⟩,he⟩
  · apply (value_top (by omega) (by omega)).mpr
    rw [he,hv]
    exact Nat.lt_of_lt_of_le ((value_top (by omega) (by omega)).mp hd)
      (hi _ ⟨p,q,z,hp,hz,rfl,rfl⟩)
  intro a b c hab hc h
  rw [hv]
  exact hi _ ⟨a,b,c,hab,hc,h.trans he,rfl⟩

theorem peak_exists (h : ¬Prior n) : ∃ p q z, Peak p q z ∧ p*q*z<n := by
  let P := fun i => ∃ p q z, Pair p q ∧ 1<z ∧ p*q*z=i ∧ i<n ∧ Q p (q*z)<Q p z
  have hn : ∃ i, P i := by
    apply Classical.byContradiction
    intro he
    exact h fun p q z hp hz hl => Nat.le_of_not_lt fun hd =>
      he ⟨_,p,q,z,hp,hz,rfl,hl,hd⟩
  obtain ⟨i,⟨p,q,z,hp,hz,hi,hl,hd⟩,hb⟩ := least_of_exists hn
  have hu : Prior (p*q*z) := by
    intro u v t hh ht hm
    exact Nat.le_of_not_lt fun hw =>
      hb (u*v*t) (by omega) ⟨u,v,t,hh,ht,rfl,by omega,hw⟩
  obtain ⟨u,v,t,hh,he⟩ := peak_of_loss hu hp hz hd
  exact ⟨u,v,t,hh,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.value_le
#print axioms A211384Rounding.peak_of_loss
#print axioms A211384Rounding.peak_exists
