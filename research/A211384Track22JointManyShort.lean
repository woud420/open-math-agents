import A211384Track22JointManyPlanEnd

/-!
# A uniform estimate for the first thirty deletion quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H H' f g : Nat} {l s : List Nat}

theorem ManyCharge.cap (h : ManyCharge A H x y f g) (hh : 0<H) (he : H≤H')
    (hf : f≤i) (hg : g≤j) : ManyCharge A H' x y i j := by
  obtain ⟨l,hl,hh',hv⟩ := h
  exact ⟨l,Nat.le_trans hl hg,hh',Nat.le_trans hv (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_right hh hf)
      (Nat.pow_le_pow_left he _))))⟩

theorem ManyShort.charge (h : ManyShort b p A l s m) (hn : Prior n) (hh : 2*A<n)
    (hd : HighAt A d) (hb : 0<b) (hk : 1000000≤k) (hu : p<2^(10000*(k+1)+100)) :
    ManyCharge A (manyBase b (Q 2 d)) (fee p s) 1 (9971*manyScale*k) 1830 := by
  have hw : 0<manyBase b (Q 2 d) := Nat.mul_pos (Nat.pow_pos hb) (q_pos
    (by decide : 0<2) (by have := hd.large;omega))
  by_cases ha : 10^10≤A
  · obtain ⟨i,j,hij,hj⟩ := h.end_plan hn hh hd hb ha
    have hs := many_sum_final h.length h.prime hk (fun i hi=>
      ⟨by have := h.bound _ hi;omega,(h.bound _ hi).2.2⟩) hu hij.sum
    have ht := hij.charge.cap hw (Nat.le_refl _) hs hj
    have he := many_clip_fee (fun i hi=>(h.bound _ hi).2.2)
      (fun i hi=>Nat.le_trans (h.bound _ hi).2.1 (h.bound _ hi).2.2)
    rw [he] at ht
    apply ht.shift (many_clip_pos (by omega) (by decide) (fun i hi=>by have := h.bound _ hi;omega))
    rw [Nat.mul_one,Nat.mul_comm]
  have he : s=[] := by
    cases s with
    | nil => rfl
    | cons i s => have := h.bound i (by simp);omega
  rw [he,fee_nil]
  exact ⟨[],by simp,by simp,by rw [fee_nil,Nat.one_pow,Nat.one_mul,Nat.mul_one]
                               exact Nat.pow_pos hw⟩

theorem ManyLayout.short (h : ManyLayout b p A l m) (hn : Prior n) (hh : 2*A<n)
    (hd : HighAt A d) (hb : 0<b) (hp : 0<p) (hk : 1000000≤k) (hu : p<2^(10000*(k+1)+100)) :
    ManyCharge A (manyBase b (Q 2 d)) (fee p (l.take 30)) 1 (9971*manyScale*k) 1830 := by
  have hs : ManyShort b p A l (l.take 30) m :=
    ⟨h,hp,⟨_,(List.take_append_drop ..).symm⟩,by rw [List.length_take];omega⟩
  exact hs.charge hn hh hd hb hk hu

end A211384Rounding
#print axioms A211384Rounding.ManyCharge.cap
#print axioms A211384Rounding.ManyShort.charge
#print axioms A211384Rounding.ManyLayout.short
