import Mathlib.Tactic.IntervalCases
import Certs.N01401
import Certs.N01402
import Certs.N01403
import Certs.N01404
import Certs.N01405
import Certs.N01406
import Certs.N01407
import Certs.N01408
import Certs.N01409
import Certs.N01410
import Certs.N01411
import Certs.N01412
import Certs.N01413
import Certs.N01414
import Certs.N01415
import Certs.N01416
import Certs.N01417
import Certs.N01418
import Certs.N01419
import Certs.N01420
import Certs.N01421
import Certs.N01422
import Certs.N01423
import Certs.N01424
import Certs.N01425
import Certs.N01426
import Certs.N01427
import Certs.N01428
import Certs.N01429
import Certs.N01430
import Certs.N01431
import Certs.N01432
import Certs.N01433
import Certs.N01434
import Certs.N01435
import Certs.N01436
import Certs.N01437
import Certs.N01438
import Certs.N01439
import Certs.N01440
import Certs.N01441
import Certs.N01442
import Certs.N01443
import Certs.N01444
import Certs.N01445
import Certs.N01446
import Certs.N01447
import Certs.N01448
import Certs.N01449
import Certs.N01450
import Certs.N01451
import Certs.N01452
import Certs.N01453
import Certs.N01454
import Certs.N01455
import Certs.N01456
import Certs.N01457
import Certs.N01458
import Certs.N01459
import Certs.N01460
import Certs.N01461
import Certs.N01462
import Certs.N01463
import Certs.N01464
import Certs.N01465
import Certs.N01466
import Certs.N01467
import Certs.N01468
import Certs.N01469
import Certs.N01470
import Certs.N01471
import Certs.N01472
import Certs.N01473
import Certs.N01474
import Certs.N01475
import Certs.N01476
import Certs.N01477
import Certs.N01478
import Certs.N01479
import Certs.N01480
import Certs.N01481
import Certs.N01482
import Certs.N01483
import Certs.N01484
import Certs.N01485
import Certs.N01486
import Certs.N01487
import Certs.N01488
import Certs.N01489
import Certs.N01490
import Certs.N01491
import Certs.N01492
import Certs.N01493
import Certs.N01494
import Certs.N01495
import Certs.N01496
import Certs.N01497
import Certs.N01498
import Certs.N01499
import Certs.N01500

/-! The range `[1401, 1500]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1401_1500 :
    ∀ n, 1401 ≤ n → n ≤ 1500 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1401
  · exact certified_n_1402
  · exact certified_n_1403
  · exact certified_n_1404
  · exact certified_n_1405
  · exact certified_n_1406
  · exact certified_n_1407
  · exact certified_n_1408
  · exact certified_n_1409
  · exact certified_n_1410
  · exact certified_n_1411
  · exact certified_n_1412
  · exact certified_n_1413
  · exact certified_n_1414
  · exact certified_n_1415
  · exact certified_n_1416
  · exact certified_n_1417
  · exact certified_n_1418
  · exact certified_n_1419
  · exact certified_n_1420
  · exact certified_n_1421
  · exact certified_n_1422
  · exact certified_n_1423
  · exact certified_n_1424
  · exact certified_n_1425
  · exact certified_n_1426
  · exact certified_n_1427
  · exact certified_n_1428
  · exact certified_n_1429
  · exact certified_n_1430
  · exact certified_n_1431
  · exact certified_n_1432
  · exact certified_n_1433
  · exact certified_n_1434
  · exact certified_n_1435
  · exact certified_n_1436
  · exact certified_n_1437
  · exact certified_n_1438
  · exact certified_n_1439
  · exact certified_n_1440
  · exact certified_n_1441
  · exact certified_n_1442
  · exact certified_n_1443
  · exact certified_n_1444
  · exact certified_n_1445
  · exact certified_n_1446
  · exact certified_n_1447
  · exact certified_n_1448
  · exact certified_n_1449
  · exact certified_n_1450
  · exact certified_n_1451
  · exact certified_n_1452
  · exact certified_n_1453
  · exact certified_n_1454
  · exact certified_n_1455
  · exact certified_n_1456
  · exact certified_n_1457
  · exact certified_n_1458
  · exact certified_n_1459
  · exact certified_n_1460
  · exact certified_n_1461
  · exact certified_n_1462
  · exact certified_n_1463
  · exact certified_n_1464
  · exact certified_n_1465
  · exact certified_n_1466
  · exact certified_n_1467
  · exact certified_n_1468
  · exact certified_n_1469
  · exact certified_n_1470
  · exact certified_n_1471
  · exact certified_n_1472
  · exact certified_n_1473
  · exact certified_n_1474
  · exact certified_n_1475
  · exact certified_n_1476
  · exact certified_n_1477
  · exact certified_n_1478
  · exact certified_n_1479
  · exact certified_n_1480
  · exact certified_n_1481
  · exact certified_n_1482
  · exact certified_n_1483
  · exact certified_n_1484
  · exact certified_n_1485
  · exact certified_n_1486
  · exact certified_n_1487
  · exact certified_n_1488
  · exact certified_n_1489
  · exact certified_n_1490
  · exact certified_n_1491
  · exact certified_n_1492
  · exact certified_n_1493
  · exact certified_n_1494
  · exact certified_n_1495
  · exact certified_n_1496
  · exact certified_n_1497
  · exact certified_n_1498
  · exact certified_n_1499
  · exact certified_n_1500

end PowerProducts
