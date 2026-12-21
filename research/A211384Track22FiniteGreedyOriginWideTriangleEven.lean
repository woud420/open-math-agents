import A211384Track22FiniteGreedyOriginWideTriangleTwo

/-!
# Combining two even factors by an odd intermediate covering index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_triangle_even (h : Peak p p (r*s*x)) (hp : p≤x)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) (ho : ¬2∣u) (ht : 2∣w)
    (hl : (u*w+1)*v≤p) (h₁ : p<u*r) (h₂ : p<v*s) (h₃ : p*p<w*(r*s)) :
    a (p*(s*x))*a (p*(r*x))*a (p*p*x)≤a (p*(r*s*x))*a (r*s*x-1)^2 := by
  have h₄ := Nat.le_mul_of_pos_right u hw
  have h₅ := Nat.le_mul_of_pos_right (u*w+1) hv
  have h₆ := Nat.le_mul_of_pos_left v (by omega : 0<u*w+1)
  have h₇ := Nat.le_mul_of_pos_left w hu
  have h₈ := h.pair.left.large
  have h₉ := h.base
  have hx := Nat.pos_of_mul_pos_right (by omega : 0<r*s*x)
  have hr := Nat.pos_of_mul_pos_right hx
  have hs := Nat.pos_of_mul_pos_left hx
  have ha := Nat.le_mul_of_pos_left x hx
  have hw₀ : 1<r*s*x-1 := by
    have ht' : 1<r := Nat.lt_of_mul_lt_mul_left
      (by rw [Nat.mul_one];exact lt_of_lt_of_le h₁ (Nat.mul_le_mul_right r
        (show u≤p by omega)) : p*1<p*r)
    have h₁₀ := Nat.le_mul_of_pos_right r hs
    have h₁₁ := Nat.mul_le_mul (show 2≤r*s by omega) (show 2≤x by omega)
    omega
  have hv₁ : p*(s*x)≤u*(r*s*x-1) := by
    have ht' := Nat.mul_le_mul_right (s*x) (show p+1≤u*r by omega)
    rw [Nat.succ_mul,Nat.mul_assoc u,←Nat.mul_assoc r] at ht'
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_left x hs
    omega
  have hv₂ : p*(r*x)≤v*(r*s*x-1) := by
    have ht' := Nat.mul_le_mul_right (r*x) (show p+1≤v*s by omega)
    rw [Nat.succ_mul,Nat.mul_assoc v,←Nat.mul_assoc s,Nat.mul_comm s r] at ht'
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_left x hr
    omega
  have hv₃ := origin_triangle_corner (by omega : w≤x) (rfl : r*s*x=r*s*x) h₃
  have h₁₀ : (u*w+1)*v*(r*s*x-1)≤p*(r*s*x) :=
    Nat.mul_le_mul hl (Nat.sub_le _ _)
  have h₁₁ : p*(r*s*x)<p*p*(r*s*x) := by
    rw [Nat.mul_assoc p p]
    exact lt_mul_of_one_lt_left (by positivity) h₈
  have h₁₂ : u*(w*(r*s*x-1))<p*p*(r*s*x) := by
    rw [←Nat.mul_assoc]
    exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_right _ (le_trans (Nat.le_succ (u*w)) h₅)) h₁₀) h₁₁
  have h₁₃ := h.before.origin_short_product hu hw hw₀ (.inl ho) h₁₂ hv₁ hv₃
    (show u*(w*(r*s*x-1))≤(u*w+1)*(r*s*x-1) by
      rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (Nat.le_succ _)) le_rfl
  have h₁₅ : ¬2∣u*w+1 := by
    have := dvd_mul_of_dvd_right ht u
    omega
  have h₁₄ := h.before.origin_short_product (by omega : 0<u*w+1) hv hw₀ (.inl h₁₅)
    (by rw [←Nat.mul_assoc];exact lt_of_le_of_lt h₁₀ h₁₁) le_rfl hv₂
    (r:=p*(r*s*x)) (by rw [←Nat.mul_assoc];exact h₁₀) le_rfl
  rw [Nat.mul_right_comm _ (a (p*(r*x)))]
  exact le_trans (Nat.mul_le_mul_right _ h₁₃) (le_trans (le_of_eq (by ac_rfl))
    (le_trans (Nat.mul_le_mul_right (a (r*s*x-1)) h₁₄) (le_of_eq (by ring))))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_triangle_even
