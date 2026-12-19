import A211384Track22JointFixedGap

/-!
# Two short gaps cannot follow an earlier deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem fixed_cmp (hx : 0<x) (he : x=r*d) (hf : x=s*y) (hl : d<y) : s<r := by
  have hs := Nat.pos_of_mul_pos_right (by rw [←hf];exact hx : 0<s*y)
  have := Nat.mul_lt_mul_of_pos_left hl hs
  exact Nat.lt_of_mul_lt_mul_right (by omega : s*d<r*d)

theorem FixedTrial.adjacent (f : FixedTrial n b p x w)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y)
    (hz : FixedEntry p x w z) (ht : FixedEntry p x w t)
    (he : d<y) (hf : y<z) (hg : z<t) :
    2*(p*y)+100≤z ∨ 2*(p*z)+100≤t := by
  obtain ⟨_,hw|⟨_,h₁⟩⟩ := f.class_two hy hz hf
  · exact .inl hw
  obtain ⟨hh,hw|⟨h₂,h₃⟩⟩ := f.class_two hz ht hg
  · exact .inr hw
  exfalso
  obtain ⟨r,hr,_,ha⟩ := hd.1
  obtain ⟨s,hs,_,hb⟩ := hy.1
  obtain ⟨u,hu,_,hc⟩ := hz.1
  obtain ⟨v,hv,_,hd'⟩ := ht.1
  have h₄ := fixed_cmp f.pos ha hb he
  have h₅ := fixed_cmp f.pos hb hc hf
  have h₆ := fixed_cmp f.pos hc hd' hg
  have hr' : Factor x r := ⟨hr,_,ha⟩
  have hs' : Factor x s := ⟨hs,_,hb⟩
  have h₇ := f.first r ⟨hr,Nat.dvd_mul_left_of_dvd hr'.dvd p⟩
  have h₈ := f.lo
  have h₉ := f.hi
  have h₀ : 0<s := by have := hs.large;omega
  have ha' : s%3=2 := by
    have := f.one
    rw [hb,Nat.mul_left_comm,Nat.mul_mod,h₁] at this
    omega
  obtain ⟨m,hm⟩ := factor_of_other hs' hc hu (by omega)
  obtain ⟨k,hk⟩ := factor_of_other hs' hd' hv (by omega)
  have hi : r∣m := (hr'.coprime hs' (by omega)).dvd_of_dvd_mul_left
    (by rw [←hm];exact factor_of_other hr' hc hu (by omega))
  have hj : r∣k := (hr'.coprime hs' (by omega)).dvd_of_dvd_mul_left
    (by rw [←hk];exact factor_of_other hr' hd' hv (by omega))
  have ht' := (ht.room f.large).1
  have hm' : 2*w≤k := by
    have ht'' := ht.2
    have := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0<s*k)) hj
    apply Nat.le_of_not_gt
    intro h₁₀
    have := Nat.mul_lt_mul_of_lt_of_lt (by omega : s<2*w) h₁₀
    have := Nat.mul_le_mul_right w (by omega : 2*w*2≤100*w)
    rw [Nat.mul_assoc (2*w)] at this
    omega
  have h₁₁ : k∣p*x := Nat.dvd_mul_left_of_dvd
    (Nat.dvd_trans (by rw [hk];exact Nat.dvd_mul_left .. : k∣t) ht.1.dvd) p
  have h₁₂ : p*m∣p*x := Nat.mul_dvd_mul_left p
    (Nat.dvd_trans (by rw [hm];exact Nat.dvd_mul_left .. : m∣z) hz.1.dvd)
  have h₁₃ : p*m<p*x := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt
    (by rw [hm];exact Nat.le_mul_of_pos_left _ h₀ : m≤z) (hz.1.lt f.pos)) (by omega)
  have h₁₄ : k<p*m := Nat.lt_of_mul_lt_mul_left (by
    rw [Nat.mul_left_comm s,←hm,←hk];omega : s*k<s*(p*m))
  have h₁₅ : p*m≤6*k := Nat.le_of_mul_le_mul_left (by
    rw [Nat.mul_left_comm s,Nat.mul_left_comm s,←hm,←hk]
    have := Nat.mul_le_mul_right z h₉
    omega : s*(p*m)≤s*(6*k)) h₀
  have h₁₆ := f.block_pair h₁₁ h₁₂ h₁₃ hm' (by omega)
    hj (Nat.dvd_mul_left_of_dvd hi _) h₁₄ h₁₅
  rw [hm,Nat.mul_left_comm,Nat.mul_mod,ha',h₁₆] at h₃
  omega

end A211384Rounding
#print axioms A211384Rounding.fixed_cmp
#print axioms A211384Rounding.FixedTrial.adjacent
