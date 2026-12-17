import A211384Reflect19Chains

/-!
# A 38-term lower bound for a unit sum

Let D be a list of pairwise incomparable integers greater than one,
none a prime power.  If the reciprocals sum to one, D has at least
38 elements.  To see this, assign weight 100 to each integer and
distribute 8250 additional units over divisibility chains. Every
admissible denominator d then carries weight at least 12000/d.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 6000000

variable {n p q x b m X Y Z U G K T : ℕ}

private def cover : List Chain := [
  ([6,12],269),
  ([14],25),
  ([15],424),
  ([6,18],444),
  ([10,20],430),
  ([21],381),
  ([22],144),
  ([6,24],400),
  ([26],161),
  ([14,28],329),
  ([6,30],33),
  ([10,30],267),
  ([33],242),
  ([34],158),
  ([35],243),
  ([6,12,36],234),
  ([38],152),
  ([39],205),
  ([10,40],200),
  ([14,42],186),
  ([22,44],173),
  ([15,45],167),
  ([46],130),
  ([6,12,48],150),
  ([10,50],133),
  ([50],7),
  ([51],136),
  ([26,52],131),
  ([6,18,54],123),
  ([55],119),
  ([14,56],115),
  ([57],111),
  ([58],103),
  ([6,12,60],100),
  ([62],94),
  ([21,63],91),
  ([65],85),
  ([22,66],82),
  ([34,68],77),
  ([69],74),
  ([14,70],72),
  ([6,12,72],67),
  ([74],63),
  ([15,75],60),
  ([38,76],58),
  ([77],56),
  ([26,78],54),
  ([10,20,80],50),
  ([82],47),
  ([6,12,84],43),
  ([85],42),
  ([86],40),
  ([87],38),
  ([22,88],37),
  ([15,90],34),
  ([91],32),
  ([46,92],31),
  ([93],30),
  ([94],28),
  ([95],27),
  ([6,12,96],25),
  ([14,98],23),
  ([33,99],22),
  ([10,20,100],20),
  ([34,102],18),
  ([26,104],16),
  ([15,105],15),
  ([106],14),
  ([6,12,108],12),
  ([22,110],10),
  ([111],9),
  ([14,112],8),
  ([38,114],6),
  ([115],5),
  ([58,116],4),
  ([39,117],3),
  ([118],2),
  ([119],1)]

private theorem total : (cover.map Prod.snd).sum = 8250 := by decide +kernel

private theorem chains : ∀ c∈cover, IsChain c := chain_check (by decide +kernel)

def Allow (d : ℕ) := 1 < d ∧ ∀ s j : ℕ, s.Prime → d≠s^j

private theorem cover_small : ∀ d : Fin 120, Allow d.val → 12000 ≤ (100+rates cover d.val)*d.val := by
  intro d
  fin_cases d
  · exact fun h => (by decide : ¬ 1 < 0) h.1 |>.elim
  · exact fun h => (by decide : ¬ 1 < 1) h.1 |>.elim
  · exact fun h => (h.2 2 1 (by decide) (by decide)).elim
  · exact fun h => (h.2 3 1 (by decide) (by decide)).elim
  · exact fun h => (h.2 2 2 (by decide) (by decide)).elim
  · exact fun h => (h.2 5 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 7 1 (by decide) (by decide)).elim
  · exact fun h => (h.2 2 3 (by decide) (by decide)).elim
  · exact fun h => (h.2 3 2 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 11 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 13 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 2 4 (by decide) (by decide)).elim
  · exact fun h => (h.2 17 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 19 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 23 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 5 2 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 3 3 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 29 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 31 1 (by decide) (by decide)).elim
  · exact fun h => (h.2 2 5 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 37 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 41 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 43 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 47 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 7 2 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 53 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 59 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 61 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 2 6 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 67 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 71 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 73 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 79 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 3 4 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 83 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 89 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 97 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 101 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 103 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 107 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · exact fun h => (h.2 109 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · exact fun h => (h.2 113 1 (by decide) (by decide)).elim
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel
  · intro _; decide +kernel

private theorem cover_point {d : ℕ} (hd : Allow d) : 12000 ≤ (100+rates cover d)*d := by
  by_cases h : d < 120
  · exact cover_small ⟨d,h⟩ hd
  exact (show 12000 ≤ 100*d by omega).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

variable {E : ℕ} {D : List ℕ}

private theorem scale_sum (h : ∀ d∈D, Allow d ∧ E%d=0) :
    12000*(D.map (fun d => E/d)).sum ≤ (100*D.length+(D.map (rates cover)).sum)*E := by
  induction D with
  | nil => simp
  | cons d D ih =>
    obtain ⟨h₀,h₁⟩ := h d List.mem_cons_self
    have h₂ := Nat.mul_le_mul_right (E/d) (cover_point h₀)
    rw [mul_assoc,mul_comm d,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h₁)] at h₂
    have h₃ := Nat.add_le_add h₂ (ih (List.forall_mem_of_forall_mem_cons h))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [mul_add,show 100*(D.length+1)+(rates cover d + (D.map (rates cover)).sum) =
        (100+rates cover d)+(100*D.length+(D.map (rates cover)).sum) by omega,add_mul]
    exact h₃

theorem unit_sum (hE : 0 < E) (h : ∀ d∈D, Allow d ∧ E%d=0)
    (hp : D.Pairwise Incomparable) (he : (D.map (fun d => E/d)).sum = E) :
    38 ≤ D.length := by
  have h₀ := chain_bound chains hp
  rw [total] at h₀
  have h₁ := scale_sum h
  rw [he] at h₁
  have := Nat.le_of_mul_le_mul_right h₁ hE
  omega

end A211384Reflect19
#print axioms A211384Reflect19.unit_sum
