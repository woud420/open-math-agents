import A211384Track22FiniteGreedyOriginWideTriangle

/-!
# Combining the three lower corners into two predecessor terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginTriangleFit (p r s : Nat) :=
  ∃ u v w,0<u ∧ 0<v ∧ 0<w ∧ (¬2∣u ∨ ¬2∣v) ∧ (¬2∣u*v ∨ ¬2∣w) ∧
    u*v*w≤p ∧ p<u*r ∧ p<v*s ∧ p*p<w*(r*s)

theorem origin_triangle_corner (hu : u≤x) (hx : z=r*s*x)
    (hw : p*p<u*(r*s)) :
    p*p*x≤u*(z-1) := by
  have h₁ := Nat.mul_le_mul_right x (show p*p+1≤u*(r*s) by omega)
  rw [Nat.succ_mul,Nat.mul_assoc u,←hx] at h₁
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem Peak.origin_triangle_fit (h : Peak p p (r*s*x)) (hp : p≤x)
    (hf : OriginTriangleFit p r s) :
    a (p*(s*x))*a (p*(r*x))*a (p*p*x)≤a (p*(r*s*x))*a (r*s*x-1)^2 := by
  obtain ⟨u,v,w,hu,hv,hw,ho,ht,hl,h₁,h₂,h₃⟩ := hf
  have h₄ := Nat.le_mul_of_pos_right u hv
  have h₅ := Nat.le_mul_of_pos_right (u*v) hw
  have h₆ := Nat.le_mul_of_pos_left v hu
  have h₇ := Nat.le_mul_of_pos_left w (Nat.mul_pos hu hv)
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
  have h₁₀ : u*v*w*(r*s*x-1)≤p*(r*s*x) :=
    Nat.mul_le_mul hl (Nat.sub_le _ _)
  have h₁₁ : p*(r*s*x)<p*p*(r*s*x) := by
    rw [Nat.mul_assoc p p]
    exact lt_mul_of_one_lt_left (by positivity) h₈
  have h₁₂ : u*(v*(r*s*x-1))<p*p*(r*s*x) := by
    rw [←Nat.mul_assoc]
    exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_right _ h₅) h₁₀) h₁₁
  have h₁₃ := h.before.origin_short_product hu hv hw₀ ho h₁₂ hv₁ hv₂ le_rfl le_rfl
  rw [←Nat.mul_assoc u] at h₁₃
  have h₁₄ := h.before.origin_short_product (Nat.mul_pos hu hv) hw hw₀ ht
    (by rw [←Nat.mul_assoc];exact lt_of_le_of_lt h₁₀ h₁₁) le_rfl hv₃
    (r:=p*(r*s*x)) (by rw [←Nat.mul_assoc];exact h₁₀) le_rfl
  exact le_trans (Nat.mul_le_mul_right _ h₁₃) (le_trans (le_of_eq (by ac_rfl))
    (le_trans (Nat.mul_le_mul_right (a (r*s*x-1)) h₁₄) (le_of_eq (by ring))))

end A211384Rounding
#print axioms A211384Rounding.origin_triangle_corner
#print axioms A211384Rounding.Peak.origin_triangle_fit
