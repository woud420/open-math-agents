import A211384Track22FiniteTieForceBeyond

/-!
# Three independent greedy origins above every fixed sublinear power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieFree.deep {l : List Nat} (h : TieFree p x (Nat.factorial b) c l)
    (hp : TieLeast p (p*x)) (hx : 0<x) (hb : 3≤b) (ht : 3≤l.length)
    (hc : c=tieBudget p x (k+1) 8)
    (he' : (tieOffset p (k+1) 8)^((k+2)*(k+1))<x) (hx' : 1<x) :
    TieDeepTriple p x b k := by
  classical
  let P := fun i j r => TieAssigned p x (Nat.factorial b) l i j r ∧
    r∣residual (tieDiscount p x (Nat.factorial b) j) c ∧
    r∣residual (multiplier (p*j)) (Nat.factorial b)
  have hh : ∀ i, ∃ y : Nat × Nat,
      i∈l → P i y.1 y.2 := by
    intro i
    by_cases hi : i∈l
    · obtain ⟨j,t,hj⟩ := h.assign hp.1 hx hi
      exact ⟨(j,t),fun _=>hj⟩
    exact ⟨(0,0),fun he=>False.elim (hi he)⟩
  choose g hg using hh
  let f := fun i=>(g i).1
  let t := fun i=>(g i).2
  have hg' : ∀ i∈l, P i (f i) (t i) := hg
  have hf : ∀ i∈l, TieAssigned p x (Nat.factorial b) l i (f i) (t i) :=
    fun i hi=>(hg' i hi).1
  have hp' := hp.1.large
  refine ⟨l,f,t,ht,h.sorted,?_,?_⟩
  · intro i hi
    have hu := hf i hi
    have hv := h.deleted i hi
    have hh := Nat.pos_of_dvd_of_pos hv.dvd hx
    have ht := Nat.dvd_trans hu.dvd hv.dvd
    have hm := Nat.lt_of_le_of_lt (Nat.le_of_dvd hh hu.dvd) (hv.lt hx)
    have ha : 0<tieAt p x (f i) := tie_at_pos (by omega) hu.pos
    have he : 0<tieDiscount p x (Nat.factorial b) (f i) :=
      Nat.pos_of_dvd_of_pos (residual_dvd ..) ha
    have h₁ : t i∣residual (tieAt p x (f i)) c :=
      Nat.dvd_trans (hg' i hi).2.1 ((residual_spec he).mpr (Nat.dvd_trans (residual_dvd ..)
        ((residual_spec ha).mp (Nat.dvd_refl _))))
    have h₂ := tie_budget_fresh (by omega : 0<p) hx' ht he' hu.prime (hc ▸ h₁)
    exact ⟨hv,hu.dvd,hu.prime,hu.hit,Nat.dvd_trans h₁ (Nat.dvd_trans
      (residual_dvd ..) (tie_at_K hp' hx hu.pos hm ht)),h₂.1,h₂.2,(hg' i hi).2.2⟩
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

theorem tie_deep_triple_uniform (p b c k m : Nat) (hb : 3≤b) :
    ∃ w, ∀ n x u v, Prior n → TieLeast p (p*x) → w≤x → p*x≤2*u →
      5*(p*x)≤6*v → v<n → a u*a v<c*(p*x)^m*modulus (p*x) →
      TieDeepTriple p x b k := by
  obtain ⟨w,hw⟩ := tie_force_length_uniform p (Nat.factorial b) c m (Nat.factorial_pos _)
  refine ⟨w+(tieOffset p (k+1) 8)^((k+2)*(k+1))+2,?_⟩
  intro n x u v h hp hx hu hv hn hc
  obtain ⟨l,hl⟩ := tie_free_exists hp.1 (by omega : 0<x) (Nat.factorial b)
    (tieBudget p x (k+1) 8)
  exact hl.deep hp (by omega) hb (hw n x u v _ h hp (by omega) hu hv hn hc l hl)
    rfl (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.TieFree.deep
#print axioms A211384Rounding.tie_deep_triple_uniform
