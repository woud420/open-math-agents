import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 665088 through 757247
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_1732 : window 1732 8 1624700000 := by decide +kernel
private theorem piece_1740 : window 1740 8 1624700000 := by decide +kernel
private theorem piece_1748 : window 1748 8 1624700000 := by decide +kernel
private theorem piece_1756 : window 1756 8 1624700000 := by decide +kernel
private theorem piece_1764 : window 1764 8 1624700000 := by decide +kernel
private theorem piece_1772 : window 1772 8 1624700000 := by decide +kernel
private theorem piece_1780 : window 1780 8 1624700000 := by decide +kernel
private theorem piece_1788 : window 1788 8 1624700000 := by decide +kernel
private theorem piece_1796 : window 1796 8 1624700000 := by decide +kernel
private theorem piece_1804 : window 1804 8 1624700000 := by decide +kernel
private theorem piece_1812 : window 1812 8 1624700000 := by decide +kernel
private theorem piece_1820 : window 1820 8 1624700000 := by decide +kernel
private theorem piece_1828 : window 1828 8 1624700000 := by decide +kernel
private theorem piece_1836 : window 1836 8 1624700000 := by decide +kernel
private theorem piece_1844 : window 1844 8 1624700000 := by decide +kernel
private theorem piece_1852 : window 1852 8 1624700000 := by decide +kernel
private theorem piece_1860 : window 1860 8 1624700000 := by decide +kernel
private theorem piece_1868 : window 1868 8 1624700000 := by decide +kernel
private theorem piece_1876 : window 1876 8 1624700000 := by decide +kernel
private theorem piece_1884 : window 1884 8 1624700000 := by decide +kernel
private theorem piece_1892 : window 1892 8 1624700000 := by decide +kernel
private theorem piece_1900 : window 1900 8 1624700000 := by decide +kernel
private theorem piece_1908 : window 1908 8 1624700000 := by decide +kernel
private theorem piece_1916 : window 1916 8 1624700000 := by decide +kernel
private theorem piece_1924 : window 1924 8 1624700000 := by decide +kernel
private theorem piece_1932 : window 1932 8 1624700000 := by decide +kernel
private theorem piece_1940 : window 1940 8 1624700000 := by decide +kernel
private theorem piece_1948 : window 1948 8 1624700000 := by decide +kernel
private theorem piece_1956 : window 1956 8 1624700000 := by decide +kernel
private theorem piece_1964 : window 1964 8 1624700000 := by decide +kernel

theorem strip_1732 : window 1732 240 1624700000 :=
  (window.add (window.add (window.add (window.add piece_1732 (window.add piece_1740 piece_1748))
    (window.add (window.add piece_1756 piece_1764)
    (window.add piece_1772 piece_1780)))
    (window.add (window.add (window.add piece_1788 piece_1796)
    (window.add piece_1804 piece_1812))
    (window.add (window.add piece_1820 piece_1828)
    (window.add piece_1836 piece_1844))))
    (window.add (window.add (window.add piece_1852 (window.add piece_1860 piece_1868))
    (window.add (window.add piece_1876 piece_1884)
    (window.add piece_1892 piece_1900)))
    (window.add (window.add (window.add piece_1908 piece_1916)
    (window.add piece_1924 piece_1932))
    (window.add (window.add piece_1940 piece_1948)
    (window.add piece_1956 piece_1964)))))

end A211384Bit19
#print axioms A211384Bit19.strip_1732
