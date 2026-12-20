import A211384Track22FiniteTieSupplyBase

/-!
# Three stretched exponential coprime contributions to a single quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TiePrivateExp (p x s : Nat) := ∃ w,
  x≤(4*(w+1))^(2*s*(2*s+1)) ∧ TiePrivateTriple p x (2^w) (2*s)

theorem tie_private_uniform (p s : Nat) (hs : 0<s) :
    ∃ w, ∀ n x u v, Prior n → TieLeast p (p*x) → w≤x → p*x≤2*u →
      5*(p*x)≤6*v → v≤p*x → v<n → a u*a v<modulus (p*x) →
      x≤(a v).log2^s → TiePrivateExp p x s := by
  let T := p*(2*p+1)^8
  obtain ⟨u₀,hu₀⟩ := tie_supply_shift_base p s T hs
  obtain ⟨u₁,hu₁⟩ := ratio_four_uniform 1 0
  refine ⟨u₀+u₁+(2*p+1)^8+(tieOffset p (2*s+1) 8)^((2*s+2)*(2*s+1))+2,?_⟩
  intro n x u v h hp hx hu hv hl hn hc hf
  have hp' := hp.1.large
  have hm := Nat.mul_le_mul_right x hp'
  have ht := hu₁ n (p*x) u v h (by omega) hu hv hn (by simpa using hc)
  let S := 2*s
  have he : ∃ w, x≤(4*w)^(S*(S+1)) :=
    ⟨x,Nat.le_trans (by omega : x≤4*x) (Nat.le_self_pow (by unfold S;positivity) _)⟩
  obtain ⟨w,hw,hw'⟩ := least_of_exists he
  have hw₀ : 0<w := by
    by_contra! hh
    rw [show w=0 by omega,Nat.mul_zero,Nat.zero_pow (by unfold S;positivity)] at hw
    omega
  have ha : ∃ j, x≤j^(S+1) ∧ ∀ y, y<n → x≤(2*p+1)^8*y →
      (1*((2^(w-1))^j)^x.log2)^2≤a y := by
    let y₀ := x/(2*p+1)^8+1
    have hy₀ : y₀≤v := by
      have := Nat.div_mul_le_self x ((2*p+1)^8)
      have := Nat.le_mul_of_pos_right (x/(2*p+1)^8) (Nat.pow_pos (by omega : 0<2*p+1) (n:=8))
      unfold y₀
      omega
    have hy : ∃ y, y<n ∧ x≤(2*p+1)^8*y :=
      ⟨y₀,by omega,by unfold y₀;rw [Nat.mul_comm];exact (greedy_above (Nat.pow_pos (by omega))).le⟩
    obtain ⟨y,⟨hy,hz⟩,hmin⟩ := least_of_exists hy
    have h₁ : 1<y := by
      by_contra! hh
      have := Nat.mul_le_mul_left ((2*p+1)^8) hh
      omega
    have h₂ := hu₀ x v y (by omega) (by omega) h₁
      (Nat.le_trans hl (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=p)).le))
      (Nat.le_trans hl (Nat.le_trans (Nat.mul_le_mul_left _ hz)
        (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le))) hf
    obtain ⟨j,hj,hk⟩ := tie_supply_large_root (by omega : 1<x) (by omega : 0<S)
      (Nat.lt_of_not_ge (hw' (w-1) (by omega))) h₂
    refine ⟨j,hj,?_⟩
    intro y' hy' hz'
    rw [Nat.one_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,show (w-1)*(j*(x.log2*2))=j*(w-1)*2*x.log2 by ring]
    have hh : 1≤x.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    have hk := (Nat.le_div_iff_mul_le hh).mp hk
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hk)
      (Nat.le_trans (Nat.log2_self_le (positive (by omega : 0<y)).ne') (term_mono
        (Nat.le_of_not_lt (fun hh=>hmin _ hh ⟨hy',hz'⟩))))
  obtain ⟨j,hj,hk⟩ := ha
  exact ⟨w-1,by rwa [Nat.sub_add_cancel hw₀],h.tie_private_triple hp (by omega) ht hu hv hn
    hj (Nat.two_pow_pos _) (by omega) hk (by rwa [Nat.one_mul])⟩

end A211384Rounding
#print axioms A211384Rounding.tie_private_uniform
