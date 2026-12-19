import A211384Track22FourListUpper

/-!
# Scaling four low quotients and the auxiliary thirds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem four_list_centers (h₁ : 400000≤i) (h₂ : 2*i≤j) (h₃ : 2*j+10≤k) (h₄ : 2*k≤t)
    (hn : 2*t<n) (ha : Q 2 i≤b) (hb : Q 2 j≤b) (hc : Q 2 k≤b) (hd : Q 2 t≤b)
    (he : 6*i≤j ∨ 6*j≤k)
    (hf : j<3*i → Q 2 ((i-1)/3)≤b ∨ Q 2 ((k-1)/3)≤b) :
    FoCenters n b i j k t := by
  refine ⟨?_,hd,hn,h₁,by omega,by omega⟩
  by_cases hx : 6*i≤j
  · exact ⟨i,j,k,by omega,by omega,by omega,.inr ⟨hx,h₃⟩,h₄,ha,hb,hc⟩
  have hv := he.resolve_left hx
  by_cases hx' : 3*i≤j
  · exact ⟨i,j,k,by omega,by omega,by omega,.inl ⟨hx',by omega⟩,h₄,ha,hb,hc⟩
  rcases hf (by omega) with ht|ht
  · exact ⟨(i-1)/3,i,k,by omega,by omega,by omega,.inl ⟨by omega,by omega⟩,h₄,ht,ha,hc⟩
  exact ⟨i,(k-1)/3,k,by omega,by omega,by omega,.inl ⟨by omega,by omega⟩,h₄,ha,ht,hc⟩

theorem FoRules.scaled_centers (h : FoRules n b y w) (hp : Factor y p) (hq : Factor y q)
    (hr : Factor y r) (hs : Factor y s) (ht : w≤p) (hi : p<q) (hj : q<r) (hk : r<s)
    (hx : 0<x) (he : ¬3∣x)
    (ha : Q 2 (p*(q*(r*x)))≤b) (hb : Q 2 (p*(q*(s*x)))≤b)
    (hc : Q 2 (p*(r*(s*x)))≤b) (hd : Q 2 (q*(r*(s*x)))≤b)
    (hn : 2*(q*(r*(s*x)))<n)
    (hf : 3∣p*(q*(r*x))-1 → Q 2 ((p*(q*(r*x))-1)/3)≤b)
    (hg : 3∣p*(r*(s*x))-1 → Q 2 ((p*(r*(s*x))-1)/3)≤b) :
    FoCenters n b (p*(q*(r*x))) (p*(q*(s*x))) (p*(r*(s*x))) (q*(r*(s*x))) := by
  have hl := h.lim
  obtain ⟨h₁,h₂⟩ := h.gap hp hq hr hs ht hi hj hk
  have h₃ := h.first_gap hp hq hr hs ht hi hj hk
  have ht₁ := Nat.mul_le_mul_right x h₁
  have ht₃ := Nat.mul_le_mul_right x h₃
  simp only [Nat.mul_assoc] at ht₁ ht₃
  have hy : 2*q<r := by
    rw [Nat.mul_left_comm 2 p] at h₂
    have ht' := Nat.le_of_mul_le_mul_left h₂ (by omega : 0<p)
    rw [←Nat.mul_assoc] at ht'
    have ho := odd_prime_not_even hr.prime (by omega)
    have hh := Nat.le_of_mul_le_mul_right ht' (by omega : 0<s)
    omega
  have hz := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (s*x) (show 2*q+1≤r by omega))
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_assoc 2,Nat.mul_left_comm p 2] at hz
  have hv := Nat.le_mul_of_pos_right p (Nat.mul_pos (by omega : 0<s) hx)
  have hu := Nat.le_mul_of_pos_right p
    (Nat.mul_pos (by omega : 0<q) (Nat.mul_pos (by omega : 0<r) hx))
  refine four_list_centers (by omega) ht₁ (by omega) ht₃ hn ha hb hc hd ?_ ?_
  · by_cases hh : r≤6*q
    · have ha' := h.middle_ratio hp hq hr hs ht hi hj hk hh
      have hb' : 6*r<s := Nat.lt_of_not_ge fun hw => by
        have := h.last_ratio hp hq hr hs ht hi hj hk hw
        omega
      have hh' := Nat.mul_le_mul_right x (fo_ratio_bound (by omega : 0<p) (by omega : 0<q) hb')
      simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at hh'
      exact .inl (by omega)
    have hh' := fo_ratio_bound (by omega : 0<p) (Nat.mul_pos (by omega : 0<s) hx) (by omega : 6*q<r)
    rw [Nat.mul_comm (s*x) q,Nat.mul_comm (s*x) r] at hh'
    exact .inr (by omega)
  intro hs'
  have hh : s≤6*r := by
    apply Nat.le_of_not_lt
    intro hw
    have hh' := Nat.mul_le_mul_right x (fo_ratio_bound (by omega : 0<p) (by omega : 0<q) hw)
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at hh'
    omega
  obtain ⟨h₅,h₆,h₇⟩ := h.last_ratio hp hq hr hs ht hi hj hk hh
  have hw : ¬3∣r*x := fun ht' => he ((threePrime.coprime_of_not_dvd
    (by intro hd;rcases hr.prime.factors 3 hd with h|h <;> omega)).dvd_of_dvd_mul_left ht')
  by_cases hx' : (r*x)%3=1
  · have hu' : (p*(q*(r*x)))%3=1 := by rw [Nat.mul_mod,Nat.mul_mod q,h₅,h₆,hx']
    exact .inl (hf (by omega))
  have hx'' : (r*x)%3=2 := by omega
  have hu' : (p*(r*(s*x)))%3=1 := by
    rw [Nat.mul_left_comm r s,Nat.mul_mod,Nat.mul_mod s,h₅,h₇,hx'']
  exact .inr (hg (by omega))

end A211384Rounding
#print axioms A211384Rounding.four_list_centers
#print axioms A211384Rounding.FoRules.scaled_centers
