import A211384Track22FiniteTieForcePair

/-!
# Two arbitrary deletions and polynomial charges fit below the reduced endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_two_offsets (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 0<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hv : 5*(p*x)≤6*v) (hn : v<n)
    {l : List Nat} (ho : l.Pairwise (· > ·)) (hl : ∀ i∈l, Removed p x i)
    (ht : l.length≤2) :
    ∃ y, 0<y ∧ y<n ∧ x≤(2*p+1)^8*y ∧ a x*(fee p l*a y)≤a u*a v := by
  have hp' := hp.1.large
  have hm := Nat.mul_le_mul_right x hp'
  cases l with
  | nil =>
    simp only [fee_nil,Nat.one_mul]
    exact ⟨x,hx,by omega,Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)),
      Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega))⟩
  | cons i l =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
    rw [fee_cons]
    cases l with
    | nil =>
      rw [fee_nil,Nat.mul_one]
      exact h.tie_single_offset hp hx hs hi hu hv hn
    | cons j l =>
      have he : l=[] := by
        simp at ht
        exact ht
      subst l
      simp only [fee_cons,fee_nil,Nat.mul_one,Nat.mul_assoc]
      exact h.tie_pair_offset hp hx hs hi (hl j (.head _))
        ((List.pairwise_cons.mp ho).1 j (.head _)) hu hv hn

theorem tie_force_scale_uniform (p b c k : Nat) :
    ∃ w, ∀ n x y, Prior n → w≤x → y<n → x≤(2*p+1)^8*y →
      (c*x^k*b^(x.log2+1))^2≤a y := by
  let j := b.log2+1
  let m := (2*p+1)^8
  let t := (k+j)*2
  obtain ⟨w,hw⟩ := prior_power_uniform ((c*b)^2*m^t) t
  have hm : 0<m := Nat.pow_pos (by omega)
  refine ⟨m*(w+1)+1,?_⟩
  intro n x y h hx hn hl
  rw [Nat.mul_succ] at hx
  have hy : w<y := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_le (by omega : m*w<x) (by exact hl))
  have hr := hw n y y h (by omega) (Nat.le_trans (by omega : y≤2*y)
    (Nat.le_self_pow (by decide) _)) hn
  have h₁ := tie_chain_power (by omega : 0<x) (Nat.le_of_lt (Nat.lt_log2_self (n:=b)))
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h₁) 2)
  rw [show c*x^k*(b*x^j)=c*b*x^(k+j) by rw [Nat.pow_add x k j];ac_rfl,
    Nat.mul_pow (c*b),←Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl t))
  rw [Nat.mul_pow _ y,←Nat.mul_assoc]
  exact hr

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_two_offsets
#print axioms A211384Rounding.tie_force_scale_uniform
