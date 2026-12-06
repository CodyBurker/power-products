import Mathlib.Tactic.IntervalCases
import Certs.N01701
import Certs.N01702
import Certs.N01703
import Certs.N01704
import Certs.N01705
import Certs.N01706
import Certs.N01707
import Certs.N01708
import Certs.N01709
import Certs.N01710
import Certs.N01711
import Certs.N01712
import Certs.N01713
import Certs.N01714
import Certs.N01715
import Certs.N01716
import Certs.N01717
import Certs.N01718
import Certs.N01719
import Certs.N01720
import Certs.N01721
import Certs.N01722
import Certs.N01723
import Certs.N01724
import Certs.N01725
import Certs.N01726
import Certs.N01727
import Certs.N01728
import Certs.N01729
import Certs.N01730
import Certs.N01731
import Certs.N01732
import Certs.N01733
import Certs.N01734
import Certs.N01735
import Certs.N01736
import Certs.N01737
import Certs.N01738
import Certs.N01739
import Certs.N01740
import Certs.N01741
import Certs.N01742
import Certs.N01743
import Certs.N01744
import Certs.N01745
import Certs.N01746
import Certs.N01747
import Certs.N01748
import Certs.N01749
import Certs.N01750
import Certs.N01751
import Certs.N01752
import Certs.N01753
import Certs.N01754
import Certs.N01755
import Certs.N01756
import Certs.N01757
import Certs.N01758
import Certs.N01759
import Certs.N01760
import Certs.N01761
import Certs.N01762
import Certs.N01763
import Certs.N01764
import Certs.N01765
import Certs.N01766
import Certs.N01767
import Certs.N01768
import Certs.N01769
import Certs.N01770
import Certs.N01771
import Certs.N01772
import Certs.N01773
import Certs.N01774
import Certs.N01775
import Certs.N01776
import Certs.N01777
import Certs.N01778
import Certs.N01779
import Certs.N01780
import Certs.N01781
import Certs.N01782
import Certs.N01783
import Certs.N01784
import Certs.N01785
import Certs.N01786
import Certs.N01787
import Certs.N01788
import Certs.N01789
import Certs.N01790
import Certs.N01791

/-! The range `[1701, 1791]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1701_1791 :
    ∀ n, 1701 ≤ n → n ≤ 1791 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1701
  · exact certified_n_1702
  · exact certified_n_1703
  · exact certified_n_1704
  · exact certified_n_1705
  · exact certified_n_1706
  · exact certified_n_1707
  · exact certified_n_1708
  · exact certified_n_1709
  · exact certified_n_1710
  · exact certified_n_1711
  · exact certified_n_1712
  · exact certified_n_1713
  · exact certified_n_1714
  · exact certified_n_1715
  · exact certified_n_1716
  · exact certified_n_1717
  · exact certified_n_1718
  · exact certified_n_1719
  · exact certified_n_1720
  · exact certified_n_1721
  · exact certified_n_1722
  · exact certified_n_1723
  · exact certified_n_1724
  · exact certified_n_1725
  · exact certified_n_1726
  · exact certified_n_1727
  · exact certified_n_1728
  · exact certified_n_1729
  · exact certified_n_1730
  · exact certified_n_1731
  · exact certified_n_1732
  · exact certified_n_1733
  · exact certified_n_1734
  · exact certified_n_1735
  · exact certified_n_1736
  · exact certified_n_1737
  · exact certified_n_1738
  · exact certified_n_1739
  · exact certified_n_1740
  · exact certified_n_1741
  · exact certified_n_1742
  · exact certified_n_1743
  · exact certified_n_1744
  · exact certified_n_1745
  · exact certified_n_1746
  · exact certified_n_1747
  · exact certified_n_1748
  · exact certified_n_1749
  · exact certified_n_1750
  · exact certified_n_1751
  · exact certified_n_1752
  · exact certified_n_1753
  · exact certified_n_1754
  · exact certified_n_1755
  · exact certified_n_1756
  · exact certified_n_1757
  · exact certified_n_1758
  · exact certified_n_1759
  · exact certified_n_1760
  · exact certified_n_1761
  · exact certified_n_1762
  · exact certified_n_1763
  · exact certified_n_1764
  · exact certified_n_1765
  · exact certified_n_1766
  · exact certified_n_1767
  · exact certified_n_1768
  · exact certified_n_1769
  · exact certified_n_1770
  · exact certified_n_1771
  · exact certified_n_1772
  · exact certified_n_1773
  · exact certified_n_1774
  · exact certified_n_1775
  · exact certified_n_1776
  · exact certified_n_1777
  · exact certified_n_1778
  · exact certified_n_1779
  · exact certified_n_1780
  · exact certified_n_1781
  · exact certified_n_1782
  · exact certified_n_1783
  · exact certified_n_1784
  · exact certified_n_1785
  · exact certified_n_1786
  · exact certified_n_1787
  · exact certified_n_1788
  · exact certified_n_1789
  · exact certified_n_1790
  · exact certified_n_1791

end PowerProducts
