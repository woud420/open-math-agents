import A211384Track22FinitePowerTripleGrowth

/-!
# Two overlapping pairs at a common product

If the endpoint has the same excess as both two-prime deletions
then their forced locations conflict. At least one deletion works
without discarding the third prime.
-/

namespace A211384Rounding.PowerLoss

variable {n p q t r s x y z k u v b e f g : ℕ}

theorem pair_choice (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (hl : p < q) (hu : q < t) (hx : n = p*q*t*x)
    (hb : ExactFactors.weight r t < 2 * ExactFactors.weight r p) :
    excess r (t*x) < excess r n ∨ excess r (q*x) < excess r n := by
  have hx₀ := Nat.pos_of_mul_pos_left (hx ▸ hn : 0 < p*q*t*x)
  have hi : n = p*q*(t*x) := by rw [← Nat.mul_assoc,← hx]
  have hj : n = p*t*(q*x) := by rw [← Nat.mul_assoc,Nat.mul_right_comm p t,← hx]
  have hq' : q*x ∣ n := ⟨p*t,by rw [Nat.mul_comm,← hj]⟩
  have ht' : t*x ∣ n := ⟨p*q,by rw [Nat.mul_comm,← hi]⟩
  have hdp := Nat.dvd_trans (Nat.dvd_mul_right p q) (show p*q ∣ n from ⟨_,hi⟩)
  have hdq := Nat.dvd_trans (Nat.dvd_mul_right ..) hq'
  have hdt := Nat.dvd_trans (Nat.dvd_mul_right ..) ht'
  have he := ExactFactors.weight_eq hr hs hdp
  have hf := ExactFactors.weight_eq hr hs hdq
  have hg := ExactFactors.weight_eq hr hs hdt
  have ha := strict_index hl
  have hb' := strict_index hu
  rw [he,hf] at ha
  rw [hf,hg] at hb'
  have h₁ := (Nat.pow_lt_pow_iff_right hr.one_lt).mp ha
  have h₂ := (Nat.pow_lt_pow_iff_right hr.one_lt).mp hb'
  by_contra! hd
  have hv := le_antisymm hd.1 (excess_mono hn ho hr hs ht' (dvd_refl _))
  have hw := le_antisymm hd.2 (excess_mono hn ho hr hs hq' (dvd_refl _))
  have h₃ := last_location (hi ▸ ho : ¬2 ∣ p*q*(t*x)) hr
    (hi ▸ hs : a (p*q*(t*x)) = r^s) hp hq hl (Nat.mul_pos ht.pos hx₀)
    he hf h₁ (by omega) (by rw [← hi];exact hv)
  have h₄ := last_location (hj ▸ ho : ¬2 ∣ p*t*(q*x)) hr
    (hj ▸ hs : a (p*t*(q*x)) = r^s) hp ht (hl.trans hu) (Nat.mul_pos hq.pos hx₀)
    he hg (by omega) hb (by rw [← hj];exact hw)
  rw [← hi] at h₃
  rw [← hj] at h₄
  have hp₃ := odd_factor ho hp hdp
  have h₅ := ExactFactors.distinct_offsets hp hp₃ hq ht hl hu hx₀
  have h₆ : q%(p-1)*(t*x) < n := by
    rw [hi]
    exact Nat.mul_lt_mul_of_pos_right ((pair_remainder hp hp₃ hq hl).2.1.trans_le
      (Nat.le_mul_of_pos_right _ hq.pos)) (Nat.mul_pos ht.pos hx₀)
  have h₇ : t%(p-1)*(q*x) < n := by
    rw [hj]
    exact Nat.mul_lt_mul_of_pos_right ((pair_remainder hp hp₃ ht (hl.trans hu)).2.1.trans_le
      (Nat.le_mul_of_pos_right _ ht.pos)) (Nat.mul_pos hq.pos hx₀)
  rcases lt_or_gt_of_ne h₅ with h₈|h₈
  · have := strict_index (Nat.sub_lt_sub_left h₆ h₈)
    omega
  have := strict_index (Nat.sub_lt_sub_left h₇ h₈)
  omega

theorem pack_band_aux (b : ℕ) (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (L : List ℕ) (hL : L.length ≤ b) (hx : n = L.prod*x)
    (hp : ∀ p ∈ L, p.Prime) (hl : L.Pairwise (· < ·))
    (hb : ∀ p ∈ L, ∀ t ∈ L, ExactFactors.weight r t < 2*ExactFactors.weight r p) :
    excess r x + ((L.length-1)/2) ≤ excess r n := by
  induction b using Nat.strongRecOn generalizing L n s with
  | ind b rec =>
   induction L using List.twoStepInduction with
   | nil => simp at hx; simp [hx]
   | singleton p =>
     rw [List.prod_singleton] at hx
     simp only [List.length_singleton,Nat.sub_self,Nat.zero_div,Nat.add_zero]
     exact excess_mono hn ho hr hs (by rw [hx];exact Nat.dvd_mul_left ..) (dvd_refl _)
   | cons_cons p q L _ _ =>
     cases L with
     | nil =>
       simp only [List.length_cons,List.length_nil]
       have h₀ := excess_mono hn ho hr hs
         (by rw [hx];exact Nat.dvd_mul_left .. : x ∣ n) (dvd_refl _)
       omega
     | cons t L =>
       have h₁ := hp p (by simp)
       have h₂ := hp q (by simp)
       have h₃ := hp t (by simp)
       rw [List.pairwise_cons,List.pairwise_cons,List.pairwise_cons] at hl
       have hpq := hl.1 q (by simp)
       have hqt := hl.2.1 t (by simp)
       have hx' : n = p*q*t*(L.prod*x) := by
         simp only [List.prod_cons,Nat.mul_assoc] at hx ⊢
         exact hx
       have h₄ := pair_choice hn ho hr hs h₁ h₂ h₃ hpq hqt hx' (hb p (by simp) t (by simp))
       have hc : ∀ w, w = q ∨ w = t → excess r (w*(L.prod*x)) < excess r n →
           excess r x + (L.length+3-1)/2 ≤ excess r n := by
         intro w hw hw'
         have hw₀ : (w::L).Sublist (p::q::t::L) := by
           apply List.sublist_cons_of_sublist
           rcases hw with rfl | rfl
           · exact List.cons_sublist_cons.mpr (List.sublist_cons_of_sublist _ (List.Sublist.refl _))
           exact List.sublist_cons_of_sublist _ (List.Sublist.refl _)
         have hd : w*(L.prod*x) ∣ n := by
           rw [hx,← Nat.mul_assoc,← List.prod_cons]
           exact Nat.mul_dvd_mul hw₀.prod_dvd_prod (dvd_refl _)
         have ha := divides hd
         rw [hs] at ha
         obtain ⟨s',_,hs'⟩ := (Nat.dvd_prime_pow hr).mp ha
         have hlt : (w::L).Pairwise (· < ·) := by
           rw [List.pairwise_cons]
           exact ⟨fun z hz => hw.elim (fun h => h ▸ hl.2.1 z (List.mem_cons_of_mem _ hz))
             (fun h => h ▸ hl.2.2.1 z hz),hl.2.2.2⟩
         have h₅ := rec (w::L).length (by simp only [List.length_cons] at hL ⊢;omega) (Nat.pos_of_dvd_of_pos hd hn) (fun h => ho (Nat.dvd_trans h hd)) hs' (w::L) le_rfl
           (by rw [List.prod_cons,Nat.mul_assoc]) (fun i hi => hp i (hw₀.subset hi)) hlt
           (fun i hi j hj => hb i (hw₀.subset hi) j (hw₀.subset hj))
         rw [List.length_cons] at h₅
         omega
       simp only [List.length_cons]
       exact h₄.elim (hc t (.inr rfl)) (hc q (.inl rfl))

theorem pack_band (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (L : List ℕ) (hx : n = L.prod*x)
    (hp : ∀ p ∈ L, p.Prime) (hl : L.Pairwise (· < ·))
    (hb : ∀ p ∈ L, ∀ t ∈ L, ExactFactors.weight r t < 2*ExactFactors.weight r p) :
    excess r x + ((L.length-1)/2) ≤ excess r n :=
  pack_band_aux L.length hn ho hr hs L le_rfl hx hp hl hb

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.pack_band
