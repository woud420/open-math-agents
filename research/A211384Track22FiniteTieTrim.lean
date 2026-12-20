import A211384Track22FiniteTieSliceTriplePeak

/-!
# Independent layers after allowing one shared divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def TieTrimCover (p x b c : Nat) (l : List Nat) :=
  ∀ i, 0< i → i<x → i∣x → tieDiscount p x b i∣c*tieJoin (tieLayer p x b) l

structure TieTrim (p x b c : Nat) (l : List Nat) : Prop where
  sorted : l.Pairwise (· > ·)
  deleted : ∀ d∈l, Removed p x d
  ready : TieTrimCover p x b c l
  least : ∀ m : List Nat, m.Pairwise (· > ·) →
    (∀ d∈m, Removed p x d) → TieTrimCover p x b c m → l.length≤m.length

theorem tie_trim_exists (hp : IsPrime p) (hx : 0<x) (b c : Nat) :
    ∃ l, TieTrim p x b c l := by
  let R := fun i => ∃ l : List Nat, l.length=i ∧ l.Pairwise (· > ·) ∧
    (∀ d∈l, Removed p x d) ∧ TieTrimCover p x b c l
  obtain ⟨l,hl⟩ := tie_layers_exists hp hx b
  have he : ∃ i, R i :=
    ⟨_,l,rfl,hl.sorted,hl.deleted,fun i hi he hd=>
      Nat.dvd_trans (hl.ready i hi he hd) (Nat.dvd_mul_left ..)⟩
  obtain ⟨_,⟨m,rfl,h₁,h₂,h₃⟩,h₄⟩ := least_of_exists he
  exact ⟨m,h₁,h₂,h₃,fun w hw hv hc=>Nat.le_of_not_lt (fun hh=>
    h₄ _ hh ⟨w,rfl,hw,hv,hc⟩)⟩

theorem tie_raw_loss_dvd (hp : 0<p) (hd : 0<d) :
    tieAt p x d∣b^(d.log2+1)*tieLayer p x b d := by
  rw [Nat.mul_comm]
  exact (residual_spec (tie_at_pos hp hd)).mp (tie_layer_term hd hd (Nat.dvd_refl _))

theorem tie_raw_cover (hp : 0<p) (hx : 0<x) (hi : i∈l) (hd : i∣x) (hd' : i≠d) :
    tieAt p x i∣b^(x.log2+1)*tieExcept (tieLayer p x b) l d := by
  have hu := Nat.pos_of_dvd_of_pos hd hx
  apply Nat.dvd_trans (tie_raw_loss_dvd hp hu)
  apply Nat.mul_dvd_mul (Nat.pow_dvd_pow b (Nat.succ_le_succ (five_log_mono hu
    (Nat.le_of_dvd hx hd))))
  exact (tie_join_dvd _).mp (Nat.dvd_refl _) _ (List.mem_filter.mpr ⟨hi,by simp [hd']⟩)

end A211384Rounding
#print axioms A211384Rounding.tie_trim_exists
#print axioms A211384Rounding.tie_raw_loss_dvd
#print axioms A211384Rounding.tie_raw_cover
