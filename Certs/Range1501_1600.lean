import Mathlib.Tactic.IntervalCases
import Certs.N01501
import Certs.N01502
import Certs.N01503
import Certs.N01504
import Certs.N01505
import Certs.N01506
import Certs.N01507
import Certs.N01508
import Certs.N01509
import Certs.N01510
import Certs.N01511
import Certs.N01512
import Certs.N01513
import Certs.N01514
import Certs.N01515
import Certs.N01516
import Certs.N01517
import Certs.N01518
import Certs.N01519
import Certs.N01520
import Certs.N01521
import Certs.N01522
import Certs.N01523
import Certs.N01524
import Certs.N01525
import Certs.N01526
import Certs.N01527
import Certs.N01528
import Certs.N01529
import Certs.N01530
import Certs.N01531
import Certs.N01532
import Certs.N01533
import Certs.N01534
import Certs.N01535
import Certs.N01536
import Certs.N01537
import Certs.N01538
import Certs.N01539
import Certs.N01540
import Certs.N01541
import Certs.N01542
import Certs.N01543
import Certs.N01544
import Certs.N01545
import Certs.N01546
import Certs.N01547
import Certs.N01548
import Certs.N01549
import Certs.N01550
import Certs.N01551
import Certs.N01552
import Certs.N01553
import Certs.N01554
import Certs.N01555
import Certs.N01556
import Certs.N01557
import Certs.N01558
import Certs.N01559
import Certs.N01560
import Certs.N01561
import Certs.N01562
import Certs.N01563
import Certs.N01564
import Certs.N01565
import Certs.N01566
import Certs.N01567
import Certs.N01568
import Certs.N01569
import Certs.N01570
import Certs.N01571
import Certs.N01572
import Certs.N01573
import Certs.N01574
import Certs.N01575
import Certs.N01576
import Certs.N01577
import Certs.N01578
import Certs.N01579
import Certs.N01580
import Certs.N01581
import Certs.N01582
import Certs.N01583
import Certs.N01584
import Certs.N01585
import Certs.N01586
import Certs.N01587
import Certs.N01588
import Certs.N01589
import Certs.N01590
import Certs.N01591
import Certs.N01592
import Certs.N01593
import Certs.N01594
import Certs.N01595
import Certs.N01596
import Certs.N01597
import Certs.N01598
import Certs.N01599
import Certs.N01600

/-! The range `[1501, 1600]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1501_1600 :
    ∀ n, 1501 ≤ n → n ≤ 1600 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1501
  · exact certified_n_1502
  · exact certified_n_1503
  · exact certified_n_1504
  · exact certified_n_1505
  · exact certified_n_1506
  · exact certified_n_1507
  · exact certified_n_1508
  · exact certified_n_1509
  · exact certified_n_1510
  · exact certified_n_1511
  · exact certified_n_1512
  · exact certified_n_1513
  · exact certified_n_1514
  · exact certified_n_1515
  · exact certified_n_1516
  · exact certified_n_1517
  · exact certified_n_1518
  · exact certified_n_1519
  · exact certified_n_1520
  · exact certified_n_1521
  · exact certified_n_1522
  · exact certified_n_1523
  · exact certified_n_1524
  · exact certified_n_1525
  · exact certified_n_1526
  · exact certified_n_1527
  · exact certified_n_1528
  · exact certified_n_1529
  · exact certified_n_1530
  · exact certified_n_1531
  · exact certified_n_1532
  · exact certified_n_1533
  · exact certified_n_1534
  · exact certified_n_1535
  · exact certified_n_1536
  · exact certified_n_1537
  · exact certified_n_1538
  · exact certified_n_1539
  · exact certified_n_1540
  · exact certified_n_1541
  · exact certified_n_1542
  · exact certified_n_1543
  · exact certified_n_1544
  · exact certified_n_1545
  · exact certified_n_1546
  · exact certified_n_1547
  · exact certified_n_1548
  · exact certified_n_1549
  · exact certified_n_1550
  · exact certified_n_1551
  · exact certified_n_1552
  · exact certified_n_1553
  · exact certified_n_1554
  · exact certified_n_1555
  · exact certified_n_1556
  · exact certified_n_1557
  · exact certified_n_1558
  · exact certified_n_1559
  · exact certified_n_1560
  · exact certified_n_1561
  · exact certified_n_1562
  · exact certified_n_1563
  · exact certified_n_1564
  · exact certified_n_1565
  · exact certified_n_1566
  · exact certified_n_1567
  · exact certified_n_1568
  · exact certified_n_1569
  · exact certified_n_1570
  · exact certified_n_1571
  · exact certified_n_1572
  · exact certified_n_1573
  · exact certified_n_1574
  · exact certified_n_1575
  · exact certified_n_1576
  · exact certified_n_1577
  · exact certified_n_1578
  · exact certified_n_1579
  · exact certified_n_1580
  · exact certified_n_1581
  · exact certified_n_1582
  · exact certified_n_1583
  · exact certified_n_1584
  · exact certified_n_1585
  · exact certified_n_1586
  · exact certified_n_1587
  · exact certified_n_1588
  · exact certified_n_1589
  · exact certified_n_1590
  · exact certified_n_1591
  · exact certified_n_1592
  · exact certified_n_1593
  · exact certified_n_1594
  · exact certified_n_1595
  · exact certified_n_1596
  · exact certified_n_1597
  · exact certified_n_1598
  · exact certified_n_1599
  · exact certified_n_1600

end PowerProducts
