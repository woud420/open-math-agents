import A211384Track22FinitePowerShortPrimes

/-!
# Packing gains over one interval of prime factors

This argument bounds the excess just from the indices of
the primes, without requiring an estimate on their terms.
-/

namespace A211384Rounding.PowerLoss

variable {n p q t r s c x y : ℕ}

theorem pack_short_aux (b : ℕ) (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (L : List ℕ) (hL : L.length ≤ b) (hx : n = L.prod*x)
    (hp : ∀ p ∈ L, p.Prime) (hl : L.Pairwise (· < ·))
    (hb : ∀ p ∈ L, ∀ t ∈ L, t ≤ 2*p) :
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
       have h₄ := short_double hn ho hr hs h₁ h₂ h₃ hpq.le hqt hx' (hb p (by simp) t (by simp))
       have hc : ∀ w, w = p ∨ w = t → excess r (w*(L.prod*x)) < excess r n →
           excess r x + (L.length+3-1)/2 ≤ excess r n := by
         intro w hw hw'
         have hw₀ : (w::L).Sublist (p::q::t::L) := by
           rcases hw with rfl | rfl
           · exact List.cons_sublist_cons.mpr (List.sublist_cons_of_sublist _
              (List.sublist_cons_of_sublist _ (List.Sublist.refl _)))
           exact List.sublist_cons_of_sublist _
             (List.sublist_cons_of_sublist _ (List.Sublist.refl _))
         have hd : w*(L.prod*x) ∣ n := by
           rw [hx,← Nat.mul_assoc,← List.prod_cons]
           exact Nat.mul_dvd_mul hw₀.prod_dvd_prod (dvd_refl _)
         have ha := divides hd
         rw [hs] at ha
         obtain ⟨s',_,hs'⟩ := (Nat.dvd_prime_pow hr).mp ha
         have hlt : (w::L).Pairwise (· < ·) := by
           rw [List.pairwise_cons]
           exact ⟨fun z hz => hw.elim (fun h => h ▸ hl.1 z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
             (fun h => h ▸ hl.2.2.1 z hz),hl.2.2.2⟩
         have h₅ := rec (w::L).length (by simp only [List.length_cons] at hL ⊢;omega) (Nat.pos_of_dvd_of_pos hd hn) (fun h => ho (Nat.dvd_trans h hd)) hs' (w::L) le_rfl
           (by rw [List.prod_cons,Nat.mul_assoc]) (fun i hi => hp i (hw₀.subset hi)) hlt
           (fun i hi j hj => hb i (hw₀.subset hi) j (hw₀.subset hj))
         rw [List.length_cons] at h₅
         omega
       simp only [List.length_cons]
       exact h₄.elim (hc t (.inr rfl)) (hc p (.inl rfl))

theorem pack_short (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (L : List ℕ) (hx : n = L.prod*x)
    (hp : ∀ p ∈ L, p.Prime) (hl : L.Pairwise (· < ·))
    (hb : ∀ p ∈ L, ∀ t ∈ L, t ≤ 2*p) :
    excess r x + ((L.length-1)/2) ≤ excess r n :=
  pack_short_aux L.length hn ho hr hs L le_rfl hx hp hl hb

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.pack_short
