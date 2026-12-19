import A211384Track22OffsetLNineFar

/-!
# Charging the remaining deletions at primes congruent to one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

variable {l : List Nat}

theorem NineTrial.posb (f : NineTrial n b p x w) : 0<b :=
  Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1)) f.low.2.2

theorem NineTrial.pair (f : NineTrial n b p x w) (hd : FixedEntry p x w d) :
    Q 2 d≤b ∧ Q 2 (p*d)≤b ∧ 2*(p*d)<n :=
  f.band_pair hd.1.dvd (by have := (hd.room f.large).1;omega)

theorem NineTrial.endpoint (f : NineTrial n b p x w) (hd : FixedEntry p x w d) :
    Q 2 x≤b ∧ Q 2 (p*x)≤b ∧ 2*(p*x)<n :=
  f.band_pair (Nat.dvd_refl _) (by have := (hd.room f.large).1;have := hd.1.lt f.pos;omega)

theorem NineTrial.transfer (f : NineTrial n b p x w) (g : NinePlan p k)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y) (hz : FixedEntry p x w z)
    (ht : FixedEntry p x w t ∨ t=x) (hi : d<y) (hj : y<z) (hk : z<t)
    (hu : 2*z+100≤p*y) : Q p y^2 * Q p z≤b^k*Q p t := by
  have hq := f.lo
  have hx := lt_index (by omega : 1<p) f.pos
  have he := (hy.room f.large).1
  have hn := (hz.room f.large).2
  have := Nat.le_mul_of_pos_left z (by omega : 0<p)
  have hl : t∣x := ht.elim (fun e => e.1.dvd) (fun e => by rw [e])
  have := Nat.le_of_dvd f.pos hl
  obtain ⟨h₁,h₂,_⟩ := f.pair hy
  obtain ⟨h₃,h₄,_⟩ := f.pair hz
  obtain ⟨h₅,h₆,h₇⟩ := f.band_pair hl (by omega)
  have h₈ := (f.split hy hz hj).1
  by_cases he' : z≤6*y ∨ p*y≤6*z
  case neg =>
    exact g.medium f.before he (by omega) (by omega)
      (f.far hd hy hz ht hi hj hk hu) h₇ h₁ h₂ h₃ h₄ h₅ h₆
  have hv := f.terminate hd hy hz ht hi hj hk hu he'
  have hw := f.after hd hy hz ht hi hj hk hu he'
  have h₁₀ := f.third (Nat.dvd_mul_left_of_dvd hl p) (by omega) (by omega) hw
  exact g.short f.before he h₈ hu (by omega) h₇ h₁ h₂ h₃ h₄ h₁₀ h₅ h₆

theorem NineTrial.chain (f : NineTrial n b p x w) (g : NinePlan p k)
    {d y : Nat} {l : List Nat} (hd : FixedEntry p x w d) (hdy : d<y)
    (ho : (y::l).Pairwise (· < ·)) (hl : ∀ j∈y::l, FixedEntry p x w j) :
    Q p y*fee p (y::l)≤(b^k)^(l.length+1)*Q p x := by
  obtain ⟨hy,hl'⟩ := List.forall_mem_cons.mp hl
  obtain ⟨h₁,h₂,_⟩ := f.pair hy
  obtain ⟨h₃,h₄,h₅⟩ := f.endpoint hy
  have hh := (hy.room f.large).1
  have hv : 0<b^k := Nat.pow_pos f.posb
  rw [fee_cons,←Nat.mul_assoc,←Nat.pow_two]
  match l with
  | [] =>
    rw [fee_nil,Nat.mul_one,List.length_nil,Nat.pow_one]
    exact g.square f.before hh (f.top hy) h₅ h₁ h₂ h₃ h₄
  | z::l =>
    obtain ⟨hi,hj⟩ := List.pairwise_cons.mp ho
    have hz := hl' z (.head _)
    obtain ⟨h₆,h₇,h₈⟩ := f.pair hz
    have hyz := hi _ (.head _)
    obtain ⟨_,hw|hf,_⟩ := f.split hy hz hyz
    · have hs := g.square f.before hh hw h₈ h₁ h₂ h₆ h₇
      have ht := f.chain g hy hyz hj hl'
      rw [List.length_cons,Nat.pow_succ' (m:=b^k),Nat.mul_assoc (b^k)]
      apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ht
    rw [fee_cons,←Nat.mul_assoc]
    match l with
    | [] =>
      rw [fee_nil,Nat.mul_one]
      exact Nat.le_trans (f.transfer g hd hy hz (.inr rfl) hdy hyz (hz.1.lt f.pos) hf)
        (Nat.mul_le_mul_right _ (Nat.le_self_pow (by simp) _))
    | t::l =>
      obtain ⟨hi',hj'⟩ := List.pairwise_cons.mp hj
      have ht := hl' t (.tail _ (.head _))
      have hzt := hi' _ (.head _)
      have hs := f.transfer g hd hy hz (.inl ht) hdy hyz hzt hf
      have ht' := f.chain g hz hzt hj' (List.forall_mem_cons.mp hl').2
      apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
      rw [Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ ht')
      rw [←Nat.mul_assoc,←Nat.pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hv (by simp))
termination_by l.length

end A211384Rounding
#print axioms A211384Rounding.NineTrial.posb
#print axioms A211384Rounding.NineTrial.pair
#print axioms A211384Rounding.NineTrial.endpoint
#print axioms A211384Rounding.NineTrial.transfer
#print axioms A211384Rounding.NineTrial.chain
