import A211384Track22RecoverStepCover

/-!
# From a smooth family to a lower bound on the doubling record
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {N J D M H m : ℕ} {α : Type} {S : Finset α} {K L : α → ℕ}

theorem step_price (hj : 12 ≤ J)
    (hx : ∀ i ∈ S, StepScale (K i) (L i) J d b w N)
    (hb : ∀ i ∈ S, K i + L i ≤ M) (hd : 0 < d)
    (hw : N+d ≤ w) (hn : ¬N.Prime) (hc : ScaleCap b r w) (hr : 0 < r) :
    #N.primesLE ≤ 3+#(unfitted S K L J N)+(d+#S*M*r)*(Nat.log 2 (a w)+1) := by
  have hh := card_le_card (prime_cover hx hw hn)
  have h₁ {U V W X : Finset ℕ} :
      #(U ∪ V ∪ W ∪ X) ≤ #U + #V + #W + #X :=
    (card_union_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _)) _)
  have h₂ := card_biUnion_le_card_mul S (fun i => fitted (K i) (L i) J N)
    (M*(r*Nat.log 2 (a w)+r)) (fun i hi => ((hx i hi).control hj hc hr).trans
      (Nat.mul_le_mul_right _ (hb i hi)))
  have h₃ := band_count (R:=1) (N:=N) (W:=w) hd
  have he := ((hh.trans h₁).trans (Nat.add_le_add
    (Nat.add_le_add_left h₃ _) h₂))
  rw [card_range] at he
  exact he.trans_eq (by ring)

theorem step_scale_cap (hc : BinaryCap r (2^m*w)) :
    ScaleCap (2^(m+1)) (r^(m+1)) w := by
  intro p i hp hl hi hw
  have hh := (Nat.le_mul_of_pos_left i hp.pos).trans hw
  exact dyadic_bound hc hi (Nat.mul_le_mul_left _ hh) hl

theorem StepFamily.force (h : StepFamily S K L (2*N) J D) (hj : 12 ≤ J)
    (hx : ∀ i ∈ S, StepScale (K i) (L i) J d (2^(m+1)) w (2*N))
    (hb : ∀ i ∈ S, K i + L i ≤ M) (hd : 0 < d)
    (hw : 2*N+d ≤ w) (hn : 4 ≤ N) (hk : 2*N ≤ 2^k) (hl : 12*k ≤ D)
    (hc : BinaryCap r (2^m*w)) (hr : 2 ≤ r) (ht : w ≤ 2^(H+1)) :
    N < 2*k*(3+(d+#S*M*r^(m+1))*((H+2)*(Nat.log 2 r+1)+1)) := by
  have he := h.misses
  have hv := Nat.mul_le_mul_right (#(unfitted S K L J (2*N))) hl
  have hn' : ¬(2*N).Prime := fun hh =>
    (hh.eq_one_or_self_of_dvd 2 (Nat.dvd_mul_right ..)).elim (by omega) (by omega)
  have hh := step_price hj hx hb hd hw hn' (step_scale_cap hc) (Nat.pow_pos (by omega))
  have hw' := Nat.le_mul_of_pos_left w (Nat.pow_pos (n:=m) (by decide : 0 < 2))
  have ha := dilation_ceiling (W:=w) (r:=r) (fun i hi hi' => hc i hi (hi'.trans hw'))
    hr (by omega) ht
  have H' := (dilation_primes hn hk).trans_le (Nat.mul_le_mul_left _ (hh.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right ha 1)) _)))
  rw [Nat.add_mul] at he
  rw [Nat.mul_assoc] at hv
  rw [Nat.add_assoc 3, Nat.mul_add, Nat.mul_add k] at H'
  rw [Nat.mul_assoc 2 k,Nat.mul_add k]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.step_price
#print axioms A211384Rounding.LastFall.step_scale_cap
#print axioms A211384Rounding.LastFall.StepFamily.force
