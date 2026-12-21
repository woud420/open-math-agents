import A211384Track22FiniteOrbitSpanSize

/-!
# A square-sized even modulus itself supplies the pair for a large second prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_span_full (h : Peak p q (2*x)) (hi : 2≤ i)
    (hp : 32*(4*i)^2≤p) (hq : 32*(4*i)^2≤q) (hz : w<2*x)
    (hw : 8*(4*i)*(2*x-w)≤w) (hb : 192*(2*x).sqrt*i≤q)
    (hh : a (2*x-1)^2<modulus (2*x)) :
    a (2*x)^i*a (q*x)≤a w^i*a (q*(2*x)) := by
  have h₀ := Nat.le_mul_of_pos_right (8*(4*i)) (by omega : 0<2*x-w)
  obtain ⟨r,s,hu,hv,hr,hs,hl,ht,hr'⟩ := orbit_span_size (by omega) hh
  have he := h.orbit_pair_boost hi hp hq hz hw hr hs hu hv hl ht.le
    (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.le_sqrt.mpr (by rw [←sq];exact hr'.le)))) hb)
  have ha := Nat.mul_le_mul_right (a (q*x)) he
  rwa [Nat.mul_assoc (a w^_),quot,Nat.mul_left_comm 2] at ha

theorem Peak.orbit_span_trim (h : Peak p q (2*x)) (hi : 2≤ i)
    (hp : 32*(4*i)^2≤p) (hq : 32*(4*i)^2≤q) (hz : w<2*x)
    (hw : 8*(4*i)*(2*x-w)≤w) (hb : 192*(2*x).sqrt*i≤q)
    (hh : a (2*x-1)^2<modulus (2*x))
    (ha : a (2*x)=modulus (2*x)) (he : a (q*(2*x))=modulus (q*(2*x))) :
    a w^(i-2)*Nat.gcd (a (q*x)) (a (2*x))≤trimFuel q (2*x) x := by
  have := Nat.le_mul_of_pos_right (8*(4*i)) (by omega : 0<2*x-w)
  have ht := le_trans (Nat.pow_le_pow_left (term_mono (by omega : w≤2*x-1)) _) hh.le
  rw [←ha] at ht
  exact orbit_trim_cost (Nat.dvd_mul_left x 2) (by omega) (by omega) h.pair.right ht hi
    (h.orbit_span_full hi hp hq hz hw hb hh) he

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_span_full
#print axioms A211384Rounding.Peak.orbit_span_trim
