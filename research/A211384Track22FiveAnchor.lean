import A211384Track22JointFiveLayout

/-!
# Common factors of the nine large divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

structure Anchor (y d : Nat) : Prop where
  primes : ThreeDistinct d
  rest : ∃ v, 1<v ∧ ¬ThreeDistinct v ∧ y=v*d

theorem Anchor.dvd (h : Anchor y d) : d∣y := by
  obtain ⟨v,_,_,he⟩ := h.rest
  exact ⟨v,by rw [he,Nat.mul_comm]⟩

theorem Anchor.size (h : Anchor y d) (hy : 1<y) : 1<d ∧ d<y := by
  obtain ⟨v,hv,_,he⟩ := h.rest
  have hd := Nat.pos_of_mul_pos_left (by omega : 0<v*d)
  obtain ⟨p,_,_,hp,_,_,_,_,_,hh,_,_⟩ := h.primes
  exact ⟨Nat.lt_of_lt_of_le hp.large (Nat.le_of_dvd hd hh),by rw [he];exact lt_index hv hd⟩

theorem Anchor.common (h : Anchor y d) (he : Anchor y x) :
    ∃ p, Factor y p ∧ p∣d ∧ p∣x := by
  obtain ⟨u,_,hu,hy⟩ := h.rest
  have hh (p) (hp : IsPrime p) (hd : p∣x) (hn : ¬p∣u) : p∣d :=
    (hp.coprime_of_not_dvd hn).dvd_of_dvd_mul_left
      (by rw [←hy];exact Nat.dvd_trans hd he.dvd)
  apply Classical.byContradiction
  intro hn
  have hv (p) (hp : IsPrime p) (hd : p∣x) : p∣u :=
    Classical.byContradiction fun hx => hn ⟨p,⟨hp,Nat.dvd_trans hd he.dvd⟩,hh p hp hd hx,hd⟩
  obtain ⟨p,q,r,hp,hq,hr,hi,hj,hk,ha,hb,hc⟩ := he.primes
  exact hu ⟨p,q,r,hp,hq,hr,hi,hj,hk,hv p hp ha,hv q hq hb,hv r hr hc⟩

theorem Anchor.large (h : Anchor y d) (hf : FiveRules n b y t) : 4*t≤d := by
  obtain ⟨p,q,_,hp,hq,_,hi,_,_,ha,hb,_⟩ := h.primes
  have ha' := hf.over p ⟨hp,Nat.dvd_trans ha h.dvd⟩
  have hb' := hf.over q ⟨hq,Nat.dvd_trans hb h.dvd⟩
  have hh := hf.large
  have hm := hp.coprime_of_not_dvd (fun he => hi
    ((hq.factors p he).resolve_left (by omega)))
  have h₀ := (h.size hf.low.1).1
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul ha' (by omega : 4≤q)) (Nat.le_of_dvd (by omega)
    (hm.mul_dvd_of_dvd_of_dvd ha hb))

end A211384Rounding
#print axioms A211384Rounding.Anchor.dvd
#print axioms A211384Rounding.Anchor.size
#print axioms A211384Rounding.Anchor.common
#print axioms A211384Rounding.Anchor.large
