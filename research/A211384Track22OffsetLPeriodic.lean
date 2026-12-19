import A211384Track22OffsetLMersenneBound

/-!
# Constructing divisibility chains of shifted prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- A collision among the first m+1 powers supplies a bounded positive period. -/
theorem offset_pigeonhole (f : Nat → Nat) (m : Nat) (hh : ∀ i, f i<m) :
    ∃ i j, i<j ∧ j≤m ∧ f i=f j := by
  apply Classical.byContradiction
  intro he
  have hs : ((List.range (m+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj hi hh'
    exact he ⟨i,j,hi,Nat.le_of_lt_succ (List.mem_range.mp hj),hh'⟩
  have ht : ((List.range (m+1)).map f) ⊆ List.range m := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hh i)
  have hh' := hs.length_le_of_subset ht
  rw [List.length_map,List.length_range,List.length_range] at hh'
  omega

theorem offset_l_period (hp : IsPrime p) (hm : 1<m) (ho : ¬p∣m) :
    ∃ i, 0<i ∧ i≤m ∧ m∣p^i-1 := by
  obtain ⟨i,j,hi,hj,he⟩ := offset_pigeonhole (fun k => p^k % m) m
    (fun k => Nat.mod_lt _ (by omega))
  change p^i%m=p^j%m at he
  have hr := Nat.dvd_sub_mod (n:=m) (p^i)
  have hs := Nat.dvd_sub_mod (n:=m) (p^j)
  rw [←he] at hs
  have ht : m∣p^j-p^i := by
    have := Nat.mod_le (p^i) m
    rw [show p^j-p^i=p^j-p^i%m-(p^i-p^i%m) by omega]
    exact Nat.dvd_sub hs hr
  have hx := (hp.coprime_of_not_dvd ho).symm.pow_right i
  refine ⟨j-i,by omega,by omega,hx.dvd_of_dvd_mul_left ?_⟩
  rw [Nat.mul_sub_one,←Nat.pow_add,show i+(j-i)=j by omega]
  exact ht

theorem offset_period_next (hp : IsPrime p) (hd : 0<d) (hi : 2≤i) :
    ∃ j, i<j ∧ j≤i+d*p^i ∧ d*p^i-1∣d*p^j-1 := by
  have hy := hp.large
  have ha := Nat.le_mul_of_pos_left (p^i) hd
  have hb := Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=i)))
    (Nat.pow_le_pow_left (by omega : 2≤p) i)
  have hc := Nat.pow_le_pow_of_le hy (by omega : 2≤i)
  have hh := Nat.pow_le_pow_left (by omega : 2≤p) 2
  have ho : ¬p∣d*p^i-1 := by
    intro he
    have hm := Nat.pow_dvd_pow p (by omega : 1≤i)
    rw [Nat.pow_one] at hm
    have := Nat.dvd_one.mp ((Nat.dvd_sub_iff_right (by omega : 1≤d*p^i)
      (Nat.dvd_mul_left_of_dvd hm d)).mp he)
    omega
  obtain ⟨k,hk,hl,he⟩ := offset_l_period hp (by omega : 1<d*p^i-1) ho
  have hu := Nat.dvd_add (Nat.dvd_mul_left_of_dvd he (d*p^i)) (Nat.dvd_refl (d*p^i-1))
  have hv := Nat.pow_pos (by omega : 0<p) (n:=k)
  have := Nat.le_mul_of_pos_right (d*p^i) hv
  rw [Nat.mul_sub_one] at hu
  refine ⟨i+k,by omega,by omega,?_⟩
  rw [Nat.pow_add,←Nat.mul_assoc,show d*p^i*p^k-1=d*p^i*p^k-d*p^i+(d*p^i-1) by omega]
  exact hu

end A211384Rounding
#print axioms A211384Rounding.offset_pigeonhole
#print axioms A211384Rounding.offset_l_period
#print axioms A211384Rounding.offset_period_next
