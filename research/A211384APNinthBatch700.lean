import A211384APNinthData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.Ninth
set_option maxHeartbeats 40000000
set_option maxRecDepth 25000

theorem sample_700 : ∀ n : Fin 100,
    passes (8*(700+n.val)) && passes (9*(700+n.val)) := by decide +kernel

theorem sample_800 : ∀ n : Fin 100,
    passes (8*(800+n.val)) && passes (9*(800+n.val)) := by decide +kernel

theorem sample_900 : ∀ n : Fin 100,
    passes (8*(900+n.val)) && passes (9*(900+n.val)) := by decide +kernel

theorem sample_1000 : ∀ n : Fin 100,
    passes (8*(1000+n.val)) && passes (9*(1000+n.val)) := by decide +kernel

theorem sample_1100 : ∀ n : Fin 100,
    passes (8*(1100+n.val)) && passes (9*(1100+n.val)) := by decide +kernel

theorem sample_1200 : ∀ n : Fin 100,
    passes (8*(1200+n.val)) && passes (9*(1200+n.val)) := by decide +kernel

theorem sample_1300 : ∀ n : Fin 100,
    passes (8*(1300+n.val)) && passes (9*(1300+n.val)) := by decide +kernel

end A211384AP.Ninth
#print axioms A211384AP.Ninth.sample_700
