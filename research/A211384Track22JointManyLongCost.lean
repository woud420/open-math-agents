import A211384Track22JointManyLong

/-!
# A geometric bound for all charges beyond the first thirty
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H : Nat} {l s u' : List Nat}

theorem many_count_head (h : l.Pairwise (fun a b=>b≤a)) (he : l=u'++x::s) (p : Nat) :
    u'.length+1≤manyCount p l (p*x) := by
  subst l
  have ht := (List.pairwise_append.mp h).2.2
  have hf : u'.filter (fun i=>decide (p*x≤p*i))=u' := List.filter_eq_self.mpr
    (fun i hi=>decide_eq_true (Nat.mul_le_mul_left _ (ht i hi x (List.mem_cons_self ..))))
  rw [manyCount,List.filter_append,hf,List.length_append,List.filter_cons]
  simp

theorem ManyLayout.long_head (h : ManyLayout b p A l m) (hn : Prior n) (hh : 2*A<n)
    (hd : HighAt A d) (hb : 0<b) (hp : 0<p) (hk : p≤2^k)
    (he : l=u'++x::s) (hi : 2*i+2≤u'.length) :
    Q p x^(2^i)≤(manyLarge b (Q 2 d) l.length)^k := by
  have hl : i≤l.length := by rw [he,List.length_append];omega
  obtain ⟨hx,ha⟩ := h.bound x (by rw [he];exact List.mem_append_right _ (List.mem_cons_self ..))
  have hv := Nat.le_mul_of_pos_left x hp
  have ht := h.centers _ 0 _ (by omega) ha (many_count_head h.order he p)
    (Nat.zero_le _) (by omega)
  have hs : ∃ w, ManyCenters b A (p*x/10) w ∧ 2*i+2≤w.length := by
    rcases ht with ⟨_,w,hw,hj⟩|⟨_,w,hw,hj⟩
    · have hu : manyLoss m≤2 := by unfold manyLoss;split <;> decide
      exact ⟨w,hw,by omega⟩
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,hj⟩ := hs
  exact hw.long hn hh hd hb (by omega) hp (by omega) ha hj hl hk

theorem many_pair (hx : x^(2^i)≤H^k) (hy : y^(2^i)≤H^k)
    (hz : z^(2^(i+1))≤H^(4*k)) : (x*(y*z))^(2^i)≤H^(4*k) := by
  have he : z^(2^i)≤H^(2*k) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_succ,show 2*k*2=4*k by omega]
    exact hz
  rw [Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul hx (Nat.mul_le_mul hy he))
  rw [←Nat.pow_add,←Nat.pow_add,show k+(k+2*k)=4*k by omega]
  exact Nat.le_refl _

theorem ManyLayout.long_cost {s u' : List Nat} {i : Nat} (h : ManyLayout b p A l m) (hn : Prior n) (hh : 2*A<n)
    (hd : HighAt A d) (hb : 0<b) (hp : 0<p) (hk : p≤2^k)
    (he : l=u'++s) (hi : 2*i+2≤u'.length) :
    fee p s^(2^i)≤(manyLarge b (Q 2 d) l.length)^(4*k) := by
  have hH : 0<manyLarge b (Q 2 d) l.length :=
    Nat.mul_pos (Nat.pow_pos hb) (q_pos (by decide) (by have := hd.large;omega))
  cases s with
  | nil => rw [fee_nil,Nat.one_pow];exact Nat.pow_pos hH
  | cons x s =>
    have hx := h.long_head hn hh hd hb hp hk he hi
    cases s with
    | nil =>
      rw [fee_cons,fee_nil,Nat.mul_one]
      exact Nat.le_trans hx (Nat.pow_le_pow_right hH (by omega))
    | cons y s =>
      rw [List.append_cons] at he
      have hy := h.long_head hn hh hd hb hp hk he (by simp;omega : 2*i+2≤_)
      rw [List.append_cons] at he
      have hz := ManyLayout.long_cost h hn hh hd hb hp hk he (by simp;omega : 2*(i+1)+2≤_)
      rw [fee_cons,fee_cons]
      exact many_pair hx hy hz
termination_by s.length

end A211384Rounding
#print axioms A211384Rounding.many_count_head
#print axioms A211384Rounding.ManyLayout.long_head
#print axioms A211384Rounding.many_pair
#print axioms A211384Rounding.ManyLayout.long_cost
