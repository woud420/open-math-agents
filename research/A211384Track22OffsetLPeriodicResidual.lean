import A211384Track22OffsetLPeriodicFive

/-!
# Even indices divisible by four cannot support unbounded prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat}

theorem AboveTwo.offset_residual_five (hg : AboveTwo) (b : Nat) :
    ∃ t v, ∀ n x y l, OddBand n b x → PrimesOver l t → l.length=5 →
      x=l.prod*y → y≤v := by
  obtain ⟨t,ht⟩ := hg.five_large b
  obtain ⟨v,hv⟩ := hg.triples.large_factor b t
  refine ⟨t,v+1,?_⟩
  intro n x y l h hs hl he
  apply Nat.le_of_not_lt
  intro hh
  have hd : y∣x := by rw [he];exact Nat.dvd_mul_left ..
  obtain ⟨_,hn,hc⟩ := h.part hd (by omega)
  obtain ⟨p,hp,hp',ht'⟩ := hv n y h.before (by omega) hn
    (fun hd' => h.odd (Nat.dvd_trans hd' hd)) hc
  have h₄ := (ht n _ (p::l) h (List.forall_mem_cons.mpr ⟨⟨hp,ht'⟩,hs⟩)
    (by rw [List.prod_cons,he,Nat.mul_comm p];exact Nat.mul_dvd_mul_left _ hp')).1
  rw [List.length_cons] at h₄
  omega

theorem offset_power_residual (hx : 1<x) (hi : 2≤i) (he : x^i-1=(x-1)*y) :
    x≤y := by
  have hh := Nat.pow_le_pow_of_le hx hi
  rw [Nat.pow_two] at hh
  apply Nat.le_of_not_lt
  intro hv
  have hb := Nat.mul_le_mul_left x (by omega : y≤x-1)
  rw [Nat.mul_sub_one] at hb
  have := Nat.mul_le_mul_right y (by omega : x-1≤x)
  have := Nat.one_lt_pow (by omega : i≠0) hx
  omega

theorem AboveTwo.offset_four_rough (hg : AboveTwo) (b : Nat) :
    ∃ w, 1<w ∧ ∀ n p i k, Prior n → IsPrime p → w<p → 2≤i →
      2*(2^i*p^k)<n → Q 2 (2^i*p^k)≤b → k<i*w := by
  obtain ⟨t,v,hv⟩ := hg.offset_residual_five b
  obtain ⟨u,hu,hu'⟩ := hg.offset_five_shift b t
  refine ⟨u+v,by omega,?_⟩
  intro n p i k h hp hl hi hn hc
  apply Nat.lt_of_not_ge
  intro hk
  have ht := Nat.mul_le_mul_left i (by omega : u≤u+v)
  obtain ⟨j,hj,_,hb,l,hs,he,hf⟩ := hu' n p i k h hp (by omega) (by omega)
    (Nat.le_trans ht hk) hn hc
  have hh := Nat.pow_le_pow_of_le hp.large hj
  rw [Nat.pow_one] at hh
  obtain ⟨y,hy⟩ := offset_power_chain (by omega : 1<2*p^j) i
  have hr := offset_power_residual (by omega : 1<2*p^j) hi hy
  have := hv n _ y l hb hs hf (by rwa [he])
  omega

theorem AboveTwo.offset_four_powers (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n p i k, Prior n → IsPrime p → 2≤i →
      2*(2^i*p^k)<n → Q 2 (2^i*p^k)≤b → k<w := by
  obtain ⟨t,ht,ha⟩ := hg.offset_four_rough b
  obtain ⟨u,hu⟩ := hg.offset_primes_uniform b (t+1)
  obtain ⟨v,hv⟩ := hg.two_power_bound b
  refine ⟨u+v*t,?_⟩
  intro n p i k h hp hi hn hc
  have hh := hp.large
  have hx := Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=i))
    (Nat.pow_pos (by omega : 0<p) (n:=k))
  by_cases hl : p≤t
  · have := hu n _ p k h hx hn hc hp (by omega) (Nat.dvd_mul_left ..)
    omega
  have ha' := ha n _ _ _ h hp (by omega) hi hn hc
  have := Nat.mul_le_mul_right t (Nat.le_of_lt (hv n _ i h hx hn hc (Nat.dvd_mul_right ..)))
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.offset_residual_five
#print axioms A211384Rounding.offset_power_residual
#print axioms A211384Rounding.AboveTwo.offset_four_rough
#print axioms A211384Rounding.AboveTwo.offset_four_powers
