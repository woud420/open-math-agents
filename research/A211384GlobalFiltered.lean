import A211384GlobalOdd113

/-!
# Checking closure with lists restricted to multiples of the current prime
-/
namespace A211384GreedyTable.Fifth

def filtered (P S D : List ℕ) : Bool :=
  P.all fun p =>
    let V := S.filter (fun x => x%p==0)
    let T := D.filter (fun d => d%p==0)
    S.all fun s => V.contains (s*p) || T.any fun d => s*p%d==0

theorem filtered_sound {P S D : List ℕ} (h : filtered P S D=true) : closed P S D=true := by
  simp only [filtered,List.all_eq_true,Bool.or_eq_true,List.any_eq_true,List.contains_iff_mem,
    List.mem_filter] at h
  simp only [closed,List.all_eq_true,Bool.or_eq_true,List.any_eq_true,List.contains_iff_mem]
  intro s hs p hp
  rcases h p hp s hs with h|⟨d,hd,h⟩
  · exact .inl h.1
  exact .inr ⟨d,hd.1,h⟩

set_option maxRecDepth 48000
set_option maxHeartbeats 48000000

theorem oddClosedFast113 : closed oddPrimes113 oddStates113 oddEnds113=true :=
  filtered_sound (by decide +kernel)

#print axioms oddClosedFast113
end A211384GreedyTable.Fifth
