import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 1033728 through 1090175
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_2692 : window 2692 8 1624700000 := by decide +kernel
private theorem piece_2700 : window 2700 8 1624700000 := by decide +kernel
private theorem piece_2708 : window 2708 8 1624700000 := by decide +kernel
private theorem piece_2716 : window 2716 8 1624700000 := by decide +kernel
private theorem piece_2724 : window 2724 8 1624700000 := by decide +kernel
private theorem piece_2732 : window 2732 8 1624700000 := by decide +kernel
private theorem piece_2740 : window 2740 8 1624700000 := by decide +kernel
private theorem piece_2748 : window 2748 8 1624700000 := by decide +kernel
private theorem piece_2756 : window 2756 8 1624700000 := by decide +kernel
private theorem piece_2764 : window 2764 8 1624700000 := by decide +kernel
private theorem piece_2772 : window 2772 8 1624700000 := by decide +kernel
private theorem piece_2780 : window 2780 8 1624700000 := by decide +kernel
private theorem piece_2788 : window 2788 8 1624700000 := by decide +kernel
private theorem piece_2796 : window 2796 8 1624700000 := by decide +kernel
private theorem piece_2804 : window 2804 8 1624700000 := by decide +kernel
private theorem piece_2812 : window 2812 8 1624700000 := by decide +kernel
private theorem piece_2820 : window 2820 8 1624700000 := by decide +kernel
private theorem piece_2828 : window 2828 8 1624700000 := by decide +kernel
private theorem piece_2836 : window 2836 3 1624700000 := by decide +kernel

theorem strip_2692 : window 2692 147 1624700000 :=
  (window.add (window.add (window.add (window.add piece_2692 piece_2700)
    (window.add piece_2708 piece_2716))
    (window.add (window.add piece_2724 piece_2732)
    (window.add piece_2740 (window.add piece_2748 piece_2756))))
    (window.add (window.add (window.add piece_2764 piece_2772)
    (window.add piece_2780 (window.add piece_2788 piece_2796)))
    (window.add (window.add piece_2804 piece_2812)
    (window.add piece_2820 (window.add piece_2828 piece_2836)))))

end A211384Bit19
#print axioms A211384Bit19.strip_2692
