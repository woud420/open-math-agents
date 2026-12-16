import A211384APNinthData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.Ninth
set_option maxHeartbeats 40000000
set_option maxRecDepth 25000

theorem sample_2100 : ∀ n : Fin 100,
    passes (8*(2100+n.val)) && passes (9*(2100+n.val)) := by decide +kernel

theorem sample_2200 : ∀ n : Fin 100,
    passes (8*(2200+n.val)) && passes (9*(2200+n.val)) := by decide +kernel

theorem sample_2300 : ∀ n : Fin 100,
    passes (8*(2300+n.val)) && passes (9*(2300+n.val)) := by decide +kernel

theorem sample_2400 : ∀ n : Fin 100,
    passes (8*(2400+n.val)) && passes (9*(2400+n.val)) := by decide +kernel

theorem sample_2500 : ∀ n : Fin 100,
    passes (8*(2500+n.val)) && passes (9*(2500+n.val)) := by decide +kernel

theorem sample_2600 : ∀ n : Fin 100,
    passes (8*(2600+n.val)) && passes (9*(2600+n.val)) := by decide +kernel

theorem sample_2700 : ∀ n : Fin 100,
    passes (8*(2700+n.val)) && passes (9*(2700+n.val)) := by decide +kernel

end A211384AP.Ninth
#print axioms A211384AP.Ninth.sample_2100
