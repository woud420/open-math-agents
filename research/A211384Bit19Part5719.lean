import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 2196096 through 2288255
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_5719 : window 5719 8 1988700000 := by decide +kernel
private theorem piece_5727 : window 5727 8 1988700000 := by decide +kernel
private theorem piece_5735 : window 5735 8 1988700000 := by decide +kernel
private theorem piece_5743 : window 5743 8 1988700000 := by decide +kernel
private theorem piece_5751 : window 5751 8 1988700000 := by decide +kernel
private theorem piece_5759 : window 5759 8 1988700000 := by decide +kernel
private theorem piece_5767 : window 5767 8 1988700000 := by decide +kernel
private theorem piece_5775 : window 5775 8 1988700000 := by decide +kernel
private theorem piece_5783 : window 5783 8 1988700000 := by decide +kernel
private theorem piece_5791 : window 5791 8 1988700000 := by decide +kernel
private theorem piece_5799 : window 5799 8 1988700000 := by decide +kernel
private theorem piece_5807 : window 5807 8 1988700000 := by decide +kernel
private theorem piece_5815 : window 5815 8 1988700000 := by decide +kernel
private theorem piece_5823 : window 5823 8 1988700000 := by decide +kernel
private theorem piece_5831 : window 5831 8 1988700000 := by decide +kernel
private theorem piece_5839 : window 5839 8 1988700000 := by decide +kernel
private theorem piece_5847 : window 5847 8 1988700000 := by decide +kernel
private theorem piece_5855 : window 5855 8 1988700000 := by decide +kernel
private theorem piece_5863 : window 5863 8 1988700000 := by decide +kernel
private theorem piece_5871 : window 5871 8 1988700000 := by decide +kernel
private theorem piece_5879 : window 5879 8 1988700000 := by decide +kernel
private theorem piece_5887 : window 5887 8 1988700000 := by decide +kernel
private theorem piece_5895 : window 5895 8 1988700000 := by decide +kernel
private theorem piece_5903 : window 5903 8 1988700000 := by decide +kernel
private theorem piece_5911 : window 5911 8 1988700000 := by decide +kernel
private theorem piece_5919 : window 5919 8 1988700000 := by decide +kernel
private theorem piece_5927 : window 5927 8 1988700000 := by decide +kernel
private theorem piece_5935 : window 5935 8 1988700000 := by decide +kernel
private theorem piece_5943 : window 5943 8 1988700000 := by decide +kernel
private theorem piece_5951 : window 5951 8 1988700000 := by decide +kernel

theorem strip_5719 : window 5719 240 1988700000 :=
  (window.add (window.add (window.add (window.add piece_5719 (window.add piece_5727 piece_5735))
    (window.add (window.add piece_5743 piece_5751)
    (window.add piece_5759 piece_5767)))
    (window.add (window.add (window.add piece_5775 piece_5783)
    (window.add piece_5791 piece_5799))
    (window.add (window.add piece_5807 piece_5815)
    (window.add piece_5823 piece_5831))))
    (window.add (window.add (window.add piece_5839 (window.add piece_5847 piece_5855))
    (window.add (window.add piece_5863 piece_5871)
    (window.add piece_5879 piece_5887)))
    (window.add (window.add (window.add piece_5895 piece_5903)
    (window.add piece_5911 piece_5919))
    (window.add (window.add piece_5927 piece_5935)
    (window.add piece_5943 piece_5951)))))

end A211384Bit19
#print axioms A211384Bit19.strip_5719
