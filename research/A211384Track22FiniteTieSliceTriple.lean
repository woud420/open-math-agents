import A211384Track22FiniteTieSliceCollect

/-!
# Distinct primes divide the three large earlier multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieMarkedTriple (d b : Nat) := ∃ (p x : Nat) (l : List Nat) (f t : Nat → Nat),
  d=p*x ∧ TieLeast p d ∧ TieThird p l ∧
  (∀ i∈l, Removed p x i ∧ f i∣i ∧ IsPrime (t i) ∧ t i∣multiplier (p*f i) ∧
    t i∣K p x) ∧
  (∀ i∈l, ∀ j∈l, i≠j →
    TieLargeMod p x b (f i) ∧ ¬f i∣j ∧ ¬f i∣f j ∧ t i≠t j ∧
    ∀ k, (x/j)^k∣x → (x/j)^k∣f i)

theorem TieLayers.trace {l : List Nat} (h : TieLayers p x (Nat.factorial b) l)
    (hp : TieLeast p (p*x)) (hx : 0<x) (hb : 3≤b) (ht : TieThird p l) :
    TieMarkedTriple (p*x) b := by
  classical
  have hh : ∀ i, ∃ y : Nat × Nat,
      i∈l → TieAssigned p x (Nat.factorial b) l i y.1 y.2 := by
    intro i
    by_cases hi : i∈l
    · obtain ⟨j,t,hj⟩ := h.assign hp.1 hx hi
      exact ⟨(j,t),fun _=>hj⟩
    exact ⟨(0,0),fun he=>False.elim (hi he)⟩
  choose g hg using hh
  let f := fun i=>(g i).1
  let t := fun i=>(g i).2
  have hf : ∀ i∈l, TieAssigned p x (Nat.factorial b) l i (f i) (t i) := hg
  have hp' := hp.1.large
  refine ⟨p,x,l,f,t,rfl,hp,ht,?_,?_⟩
  · intro i hi
    have hu := hf i hi
    have hv := h.deleted i hi
    have hh := Nat.pos_of_dvd_of_pos hv.dvd hx
    refine ⟨hv,hu.dvd,hu.prime,hu.hit,?_⟩
    apply Nat.dvd_trans hu.layer
    apply Nat.dvd_trans (residual_dvd ..)
    apply Nat.dvd_trans (tie_layer_dvd (by omega) hh)
    apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hh))).mpr
    rw [pitch hp' hx]
    exact ((part_spec ..).mp (Nat.dvd_refl _)) _ (Nat.mul_pos (by omega) hh)
      (Nat.mul_lt_mul_of_pos_left (hv.lt hx) (by omega)) (Nat.mul_dvd_mul_left _ hv.dvd)
  intro i hi j hj he
  have hv := hf i hi
  have ha := hf j hj
  have hw := h.deleted i hi
  have hy := h.deleted j hj
  have hn := hv.excludes j hj he.symm
  have hg : 1<f i := Nat.lt_of_le_of_ne hv.pos (fun he=>hn
    (by rw [←he];exact Nat.one_dvd _))
  have hs : TieModActive p x (Nat.factorial b) (f i) :=
    ⟨hv.pos,Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hw.dvd hx) hv.dvd)
      (hw.lt hx),Nat.dvd_trans hv.dvd hw.dvd,hv.missing,hv.active⟩
  refine ⟨?_,hn,fun h₁=>hn (Nat.dvd_trans h₁ ha.dvd),
    ha.distinct hv (by omega) hj hi (Nat.pos_of_dvd_of_pos hy.dvd hx)
      (Nat.pos_of_dvd_of_pos hw.dvd hx) he,?_⟩
  · obtain ⟨r,hr,hr',hr''⟩ := hw
    have := hp.2 _ ⟨hr,Nat.dvd_mul_left_of_dvd ⟨i,hr''⟩ _⟩
    exact hs.contributes hp' (by omega) hr'' hv.dvd hb hg
  obtain ⟨s,hs',_,he⟩ := hy
  rw [show x/j=s by rw [he,Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (by omega : 0<s*j))]]
  exact fun _ ht=>tie_full_power hs' he hs.2.2.1 hn ht

end A211384Rounding
#print axioms A211384Rounding.TieLayers.trace
