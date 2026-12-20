import A211384Track22FiniteTieSliceSpacing

/-!
# Deletion intervals when the selected prime is least
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieLeast (p d : Nat) := IsPrime p ∧ ∀ r, Factor d r → p≤r

theorem tie_least_exists (hd : 1<d) : ∃ p x, d=p*x ∧ TieLeast p d := by
  have he : ∃ p, Factor d p := by
    obtain ⟨p,hp,ht⟩ := prime_factor hd
    exact ⟨p,hp,ht⟩
  obtain ⟨p,hp,hv⟩ := least_of_exists he
  obtain ⟨x,hx⟩ := hp.dvd
  exact ⟨p,x,hx,hp.prime,fun r hr=>Nat.le_of_not_lt (fun hh=>hv _ hh hr)⟩

theorem TieLeast.large (h : TieLeast p (p*x)) (hs : SmallFour (p*x)) (hx : 0<x)
    (hd : Removed p x d) :
    p≤d := by
  obtain ⟨r,hr,_,he⟩ := hd
  obtain ⟨a,b,c,e,ha,hb,hc,he',hab,hbc,hce⟩ := hs
  have hv : ∃ s, Factor (p*x) s ∧ s≠p ∧ s≠r := by
    by_cases h₁ : a≠p ∧ a≠r
    · exact ⟨a,ha,h₁⟩
    by_cases h₂ : b≠p ∧ b≠r
    · exact ⟨b,hb,h₂⟩
    exact ⟨c,hc,by omega,by omega⟩
  obtain ⟨s,hs,hp,ht⟩ := hv
  have hi := h.2 _ hs
  have hj := hs.prime.large
  have hk := (hs.prime.coprime_of_not_dvd (fun hv=>hp
    ((h.1.factors _ hv).resolve_left (by omega)))).dvd_of_dvd_mul_left hs.dvd
  rw [he] at hk
  have hs' := (hs.prime.coprime_of_not_dvd (fun hv=>ht
    ((hr.factors _ hv).resolve_left (by omega)))).dvd_of_dvd_mul_left hk
  exact Nat.le_trans hi (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0<r*d)) hs')

theorem TieLeast.fit (h : TieLeast p (p*x)) (hs : SmallFour (p*x)) (hx : 0<x)
    (hd : Removed p x d) (hw : 5*(p*x)≤6*w) :
    p≤d ∧ p*d≤w ∧ p*x≤p*d*w := by
  have hp := h.1.large
  have hv := h.large hs hx hd
  obtain ⟨r,hr,hr',he⟩ := hd
  have hu := hr.large
  have hi := Nat.mul_le_mul_right d (show 2≤r from hu)
  have hj := Nat.mul_le_mul_left p (by omega : 2*d≤x)
  rw [Nat.mul_left_comm p 2] at hj
  have hh := Nat.mul_le_mul_right x hp
  have ht := Nat.mul_le_mul_right w (by omega : 1≤d)
  rw [Nat.one_mul] at ht
  refine ⟨hv,by omega,?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end A211384Rounding
#print axioms A211384Rounding.tie_least_exists
#print axioms A211384Rounding.TieLeast.large
#print axioms A211384Rounding.TieLeast.fit
