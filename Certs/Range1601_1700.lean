import Mathlib.Tactic.IntervalCases
import Certs.N01601
import Certs.N01602
import Certs.N01603
import Certs.N01604
import Certs.N01605
import Certs.N01606
import Certs.N01607
import Certs.N01608
import Certs.N01609
import Certs.N01610
import Certs.N01611
import Certs.N01612
import Certs.N01613
import Certs.N01614
import Certs.N01615
import Certs.N01616
import Certs.N01617
import Certs.N01618
import Certs.N01619
import Certs.N01620
import Certs.N01621
import Certs.N01622
import Certs.N01623
import Certs.N01624
import Certs.N01625
import Certs.N01626
import Certs.N01627
import Certs.N01628
import Certs.N01629
import Certs.N01630
import Certs.N01631
import Certs.N01632
import Certs.N01633
import Certs.N01634
import Certs.N01635
import Certs.N01636
import Certs.N01637
import Certs.N01638
import Certs.N01639
import Certs.N01640
import Certs.N01641
import Certs.N01642
import Certs.N01643
import Certs.N01644
import Certs.N01645
import Certs.N01646
import Certs.N01647
import Certs.N01648
import Certs.N01649
import Certs.N01650
import Certs.N01651
import Certs.N01652
import Certs.N01653
import Certs.N01654
import Certs.N01655
import Certs.N01656
import Certs.N01657
import Certs.N01658
import Certs.N01659
import Certs.N01660
import Certs.N01661
import Certs.N01662
import Certs.N01663
import Certs.N01664
import Certs.N01665
import Certs.N01666
import Certs.N01667
import Certs.N01668
import Certs.N01669
import Certs.N01670
import Certs.N01671
import Certs.N01672
import Certs.N01673
import Certs.N01674
import Certs.N01675
import Certs.N01676
import Certs.N01677
import Certs.N01678
import Certs.N01679
import Certs.N01680
import Certs.N01681
import Certs.N01682
import Certs.N01683
import Certs.N01684
import Certs.N01685
import Certs.N01686
import Certs.N01687
import Certs.N01688
import Certs.N01689
import Certs.N01690
import Certs.N01691
import Certs.N01692
import Certs.N01693
import Certs.N01694
import Certs.N01695
import Certs.N01696
import Certs.N01697
import Certs.N01698
import Certs.N01699
import Certs.N01700

/-! The range `[1601, 1700]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1601_1700 :
    ∀ n, 1601 ≤ n → n ≤ 1700 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1601
  · exact certified_n_1602
  · exact certified_n_1603
  · exact certified_n_1604
  · exact certified_n_1605
  · exact certified_n_1606
  · exact certified_n_1607
  · exact certified_n_1608
  · exact certified_n_1609
  · exact certified_n_1610
  · exact certified_n_1611
  · exact certified_n_1612
  · exact certified_n_1613
  · exact certified_n_1614
  · exact certified_n_1615
  · exact certified_n_1616
  · exact certified_n_1617
  · exact certified_n_1618
  · exact certified_n_1619
  · exact certified_n_1620
  · exact certified_n_1621
  · exact certified_n_1622
  · exact certified_n_1623
  · exact certified_n_1624
  · exact certified_n_1625
  · exact certified_n_1626
  · exact certified_n_1627
  · exact certified_n_1628
  · exact certified_n_1629
  · exact certified_n_1630
  · exact certified_n_1631
  · exact certified_n_1632
  · exact certified_n_1633
  · exact certified_n_1634
  · exact certified_n_1635
  · exact certified_n_1636
  · exact certified_n_1637
  · exact certified_n_1638
  · exact certified_n_1639
  · exact certified_n_1640
  · exact certified_n_1641
  · exact certified_n_1642
  · exact certified_n_1643
  · exact certified_n_1644
  · exact certified_n_1645
  · exact certified_n_1646
  · exact certified_n_1647
  · exact certified_n_1648
  · exact certified_n_1649
  · exact certified_n_1650
  · exact certified_n_1651
  · exact certified_n_1652
  · exact certified_n_1653
  · exact certified_n_1654
  · exact certified_n_1655
  · exact certified_n_1656
  · exact certified_n_1657
  · exact certified_n_1658
  · exact certified_n_1659
  · exact certified_n_1660
  · exact certified_n_1661
  · exact certified_n_1662
  · exact certified_n_1663
  · exact certified_n_1664
  · exact certified_n_1665
  · exact certified_n_1666
  · exact certified_n_1667
  · exact certified_n_1668
  · exact certified_n_1669
  · exact certified_n_1670
  · exact certified_n_1671
  · exact certified_n_1672
  · exact certified_n_1673
  · exact certified_n_1674
  · exact certified_n_1675
  · exact certified_n_1676
  · exact certified_n_1677
  · exact certified_n_1678
  · exact certified_n_1679
  · exact certified_n_1680
  · exact certified_n_1681
  · exact certified_n_1682
  · exact certified_n_1683
  · exact certified_n_1684
  · exact certified_n_1685
  · exact certified_n_1686
  · exact certified_n_1687
  · exact certified_n_1688
  · exact certified_n_1689
  · exact certified_n_1690
  · exact certified_n_1691
  · exact certified_n_1692
  · exact certified_n_1693
  · exact certified_n_1694
  · exact certified_n_1695
  · exact certified_n_1696
  · exact certified_n_1697
  · exact certified_n_1698
  · exact certified_n_1699
  · exact certified_n_1700

end PowerProducts
