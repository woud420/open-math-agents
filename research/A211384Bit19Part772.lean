import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 296448 through 388607
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_772 : window 772 8 1624700000 := by decide +kernel
private theorem piece_780 : window 780 8 1624700000 := by decide +kernel
private theorem piece_788 : window 788 8 1624700000 := by decide +kernel
private theorem piece_796 : window 796 8 1624700000 := by decide +kernel
private theorem piece_804 : window 804 8 1624700000 := by decide +kernel
private theorem piece_812 : window 812 8 1624700000 := by decide +kernel
private theorem piece_820 : window 820 8 1624700000 := by decide +kernel
private theorem piece_828 : window 828 8 1624700000 := by decide +kernel
private theorem piece_836 : window 836 8 1624700000 := by decide +kernel
private theorem piece_844 : window 844 8 1624700000 := by decide +kernel
private theorem piece_852 : window 852 8 1624700000 := by decide +kernel
private theorem piece_860 : window 860 8 1624700000 := by decide +kernel
private theorem piece_868 : window 868 8 1624700000 := by decide +kernel
private theorem piece_876 : window 876 8 1624700000 := by decide +kernel
private theorem piece_884 : window 884 8 1624700000 := by decide +kernel
private theorem piece_892 : window 892 8 1624700000 := by decide +kernel
private theorem piece_900 : window 900 8 1624700000 := by decide +kernel
private theorem piece_908 : window 908 8 1624700000 := by decide +kernel
private theorem piece_916 : window 916 8 1624700000 := by decide +kernel
private theorem piece_924 : window 924 8 1624700000 := by decide +kernel
private theorem piece_932 : window 932 8 1624700000 := by decide +kernel
private theorem piece_940 : window 940 8 1624700000 := by decide +kernel
private theorem piece_948 : window 948 8 1624700000 := by decide +kernel
private theorem piece_956 : window 956 8 1624700000 := by decide +kernel
private theorem piece_964 : window 964 8 1624700000 := by decide +kernel
private theorem piece_972 : window 972 8 1624700000 := by decide +kernel
private theorem piece_980 : window 980 8 1624700000 := by decide +kernel
private theorem piece_988 : window 988 8 1624700000 := by decide +kernel
private theorem piece_996 : window 996 8 1624700000 := by decide +kernel
private theorem piece_1004 : window 1004 8 1624700000 := by decide +kernel

theorem strip_772 : window 772 240 1624700000 :=
  (window.add (window.add (window.add (window.add piece_772 (window.add piece_780 piece_788))
    (window.add (window.add piece_796 piece_804)
    (window.add piece_812 piece_820)))
    (window.add (window.add (window.add piece_828 piece_836)
    (window.add piece_844 piece_852))
    (window.add (window.add piece_860 piece_868)
    (window.add piece_876 piece_884))))
    (window.add (window.add (window.add piece_892 (window.add piece_900 piece_908))
    (window.add (window.add piece_916 piece_924)
    (window.add piece_932 piece_940)))
    (window.add (window.add (window.add piece_948 piece_956)
    (window.add piece_964 piece_972))
    (window.add (window.add piece_980 piece_988)
    (window.add piece_996 piece_1004)))))

end A211384Bit19
#print axioms A211384Bit19.strip_772
