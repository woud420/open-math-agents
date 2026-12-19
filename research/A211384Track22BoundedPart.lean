import A211384Track22FactorList

/-!
# A uniform decomposition of all low odd indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


structure ShortPart (x t w : Nat) : Prop where
  split : ∃ m d l, FactorList x t m d l ∧ m≤w ∧ l.length≤39

theorem AboveTwo.short_part (hg : AboveTwo) (b : Nat) :
    ∃ t w, ∀ n x, OddBand n b x → ShortPart x t w := by
  obtain ⟨i,hi⟩ := hg.thirty_nine b
  obtain ⟨j,hj⟩ := hg.one_repeat b
  obtain ⟨k,hk⟩ := hg.triples.power_bound b
  let t := i+j+k+16
  let v := t^2+k+1
  refine ⟨t,v^t,?_⟩
  intro n x h
  obtain ⟨hx,hn,hc⟩ := h.low
  have hs (p e) (hp : IsPrime p) (he : 3≤e) (hd : p^e∣x) :=
    hk n x p e h.before hp he h.odd hd hn hc
  have hr : RestrictedFactors x t := by
    constructor
    · intro p hp ht hd
      have := hs p 3 hp (by decide) hd
      have hh := Nat.pow_le_pow_of_le hp.large (by decide : 1≤3)
      rw [Nat.pow_one] at hh
      unfold t at ht
      omega
    intro p q hp hq hl hu
    exact hj n x p q h hp hq (by unfold t at hl;omega) (by unfold t at hu;omega)
  obtain ⟨m,d,l,hh⟩ := extract_factors hr (by omega)
  have hd : m∣x := ⟨_,hh.equation⟩
  have hm := Nat.pos_of_dvd_of_pos hd (by omega : 0<x)
  have hf : LargeFactors x i l := ⟨hh.factors.1,fun p hp => ⟨(hh.factors.2 p hp).1,
    Nat.le_trans (by unfold t;omega) (hh.factors.2 p hp).2⟩⟩
  refine ⟨⟨m,d,l,hh,smooth_bound hm (by unfold v;omega) hh.smooth ?_,hi n x l h hf⟩⟩
  intro p e hp he
  unfold v
  by_cases hu : 3≤e
  · have := hs p e hp hu (Nat.dvd_trans he hd)
    omega
  by_cases hv : e=0
  · rw [hv,Nat.pow_zero]
    omega
  have hb := Nat.pow_dvd_pow p (by omega : 1≤e)
  rw [Nat.pow_one] at hb
  have hl := hh.smooth p hp (Nat.dvd_trans hb he)
  have ha := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt hl) e)
    (Nat.pow_le_pow_right (by omega : 0<t) (by omega : e≤2))
  omega

theorem short_factorization (hx : 0<x) :
    ∃ l : List Nat, (∀ p∈l, IsPrime p) ∧ l.prod=x ∧ l.length<x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases he : x=1
    · exact ⟨[],by simp,by simp [he],by simp [he]⟩
    obtain ⟨p,hp,y,hy⟩ := prime_factor (by omega : 1<x)
    subst x
    have ht := lt_index hp.large (Nat.pos_of_mul_pos_left hx)
    obtain ⟨l,hl,ha,hb⟩ := ih y ht (Nat.pos_of_mul_pos_left hx)
    exact ⟨p::l,List.forall_mem_cons.mpr ⟨hp,hl⟩,by rw [List.prod_cons,ha],
      by rw [List.length_cons];omega⟩

theorem ShortPart.bound (h : ShortPart x t w) (hx : 0<x) :
    ∃ l : List Nat, (∀ p∈l, IsPrime p) ∧ l.prod=x ∧ l.length≤w+39 := by
  obtain ⟨m,d,l,hh,hm,hl⟩ := h.split
  have hd : m∣x := ⟨_,hh.equation⟩
  obtain ⟨s,hs,hu,hv⟩ := short_factorization (Nat.pos_of_dvd_of_pos hd hx)
  have hf : ∀ p∈l, IsPrime p := fun p hp => (hh.factors.2 p hp).1.prime
  rcases hh.extra with he|he
  · exact ⟨s++l,List.forall_mem_append.mpr ⟨hs,hf⟩,
      by rw [List.prod_append,hu,hh.equation,he,Nat.one_mul],by rw [List.length_append];omega⟩
  exact ⟨s++(d::l),List.forall_mem_append.mpr ⟨hs,List.forall_mem_cons.mpr ⟨hf d he.1,hf⟩⟩,
    by rw [List.prod_append,hu,List.prod_cons,hh.equation],
    by rw [List.length_append,List.length_cons];omega⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.short_part
#print axioms A211384Rounding.short_factorization
#print axioms A211384Rounding.ShortPart.bound
