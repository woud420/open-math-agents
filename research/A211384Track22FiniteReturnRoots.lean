import A211384Track22FiniteFourthJoint

/-!
# Prime-deletion cost for every composite reset with a large quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_roots (h : Prior n) (hp : IsPrime p) (hz : 27≤z) (hn : z≤n)
    (hs : ¬Nat.Prime z) (ho : 2<p) (hk : 0<k)
    (he : ¬RungPack z p k (m+1)) :
    (∏ r∈rungRest p z k,Q p (z/r))^k*a (Nat.sqrt z)^m≤a (z-1)^(m+1) := by
  let l := rungRest p z k
  have hl : l⊆z.primeFactors := Finset.filter_subset _ _
  have ht : ∀ r∈l,p^k<r := fun r hr=>(Finset.mem_filter.mp hr).2
  let f := fun r=>1*(z/r)
  have h₁ : Set.InjOn f l := by
    intro i hi j hj hij
    have hh := Nat.mul_left_cancel (by decide : 0<1) hij
    apply Nat.mul_right_cancel (tie_mass_div (hl hi)).1
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hl hi)).2.1,hh,
      Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hl hj)).2.1]
  have hv : 1<p^k := Nat.one_lt_pow (by omega) (by omega)
  have hu := rung_sub_image hl hv (by decide : 0<1) (rung_sub_width hl ht he)
  have hf' (r) (hr : r∈l) :
      Q p (1*(z/r))^k≤Q (p^k) (1*(z/r)) ∧ p^k*(1*(z/r))≤z-1 := by
    rw [Nat.one_mul]
    obtain ⟨hr',hd,_⟩ := Nat.mem_primeFactors.mp (hl hr)
    have h₁ := (tie_mass_div (hl hr)).1
    have h₂ : 1<z/r := by
      by_contra! hi
      have hm := Nat.mul_div_cancel' hd
      rw [show z/r=1 by omega,Nat.mul_one] at hm
      exact hs (hm ▸ hr')
    have hv := Nat.mul_lt_mul_of_pos_right (ht r hr) h₁
    rw [Nat.mul_div_cancel' hd] at hv
    have h₃ := h.tie_lift_repeat (by omega : 0<p) (odd_prime_not_even hp ho) h₂
      (by decide : 0<1) (t:=k) (by rw [Nat.one_mul];omega)
    rw [Nat.one_mul,←quot (p^k)] at h₃
    exact ⟨Nat.le_of_mul_le_mul_right h₃ (positive h₁),by omega⟩
  have ha : ∀ i∈l.image f,Removed (p^k) z i ∧ 0< i ∧ p^k*i≤z-1 := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    have ht' := ht r hr
    refine ⟨⟨r,prime_iff.mpr (Nat.mem_primeFactors.mp (hl hr)).1,by omega,?_⟩,
      Nat.mul_pos (by decide : 0<1) (tie_mass_div (hl hr)).1,(hf' r hr).2⟩
    unfold f
    rw [Nat.one_mul,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hl hr)).2.1]
  have ht' := hu.roots (b:=Nat.sqrt z) hv (fun i hi=>(ha _ hi).2) (by omega)
    (by have := Nat.sqrt_lt_self (by omega : 1<z);omega) (by
      intro i hi j hj hij
      have he := tie_gap_pair (by omega : 0<z) (ha _ hj).1 (ha _ hi).1 hij
      rw [Nat.mul_assoc] at he
      have hu := Nat.le_of_mul_le_mul_left he (by omega : 0<p^k)
      apply Nat.le_of_not_lt
      intro hg
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.sqrt_le _) hu)
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_trans hij hg) hg))
  rw [Finset.prod_image h₁] at ht'
  rw [←Finset.prod_pow]
  apply Nat.le_trans _ ht'
  exact Nat.mul_le_mul_right _ (Finset.prod_le_prod' (fun r hr=>by
    simpa only [f,Nat.one_mul] using (hf' r hr).1))


theorem Prior.return_cost (h : Prior n) (hp : IsPrime p) (hz : 27≤z) (hn : z≤n)
    (hs : ¬Nat.Prime z) (ho : 2<p) (hk : 2≤k)
    (ht : z<(p^k+1)^(k+1)) (ha : a (p*z)=modulus (p*z))
    (hu : a (z-1)<c*Q p z) (hb : RungEarly p z k b) (hb' : 0<b) :
    a (Nat.sqrt z)<(c*b)^2 := by
  have he : ¬RungPack z p k (k-1+1) := by
    rw [Nat.sub_add_cancel (by omega : 1≤k)]
    intro hl
    have hv : RungPanel z (p^k) (p^k) k := hl
    exact Nat.not_le_of_gt ht (hv.size (by omega))
  have hr := h.return_roots hp hz hn hs ho (by omega) he
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at hr
  have hd := Nat.le_of_dvd (Nat.mul_pos hb' (Finset.prod_pos
    (fun _ hr=>q_pos (by omega : 0<p) (tie_mass_div (Finset.mem_filter.mp hr).1).1)))
    (rung_rest_quot hp (by omega) ha hb)
  have hv := Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ hd)
  rw [←Nat.mul_assoc] at hv
  have hw := Nat.pow_lt_pow_left hv (by omega : k≠0)
  rw [Nat.mul_pow,Nat.mul_comm] at hw
  have hl := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hr hw)
  by_contra! hu'
  have hc := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hu)
  exact Nat.not_le_of_gt hl (le_trans (by
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (Nat.mul_pos hc hb') (by omega)) (Nat.pow_le_pow_left hu' _))

end A211384Rounding
#print axioms A211384Rounding.Prior.return_roots
#print axioms A211384Rounding.Prior.return_cost
