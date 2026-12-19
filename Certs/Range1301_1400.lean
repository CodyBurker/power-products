import Mathlib.Tactic.IntervalCases
import Certs.N01301
import Certs.N01302
import Certs.N01303
import Certs.N01304
import Certs.N01305
import Certs.N01306
import Certs.N01307
import Certs.N01308
import Certs.N01309
import Certs.N01310
import Certs.N01311
import Certs.N01312
import Certs.N01313
import Certs.N01314
import Certs.N01315
import Certs.N01316
import Certs.N01317
import Certs.N01318
import Certs.N01319
import Certs.N01320
import Certs.N01321
import Certs.N01322
import Certs.N01323
import Certs.N01324
import Certs.N01325
import Certs.N01326
import Certs.N01327
import Certs.N01328
import Certs.N01329
import Certs.N01330
import Certs.N01331
import Certs.N01332
import Certs.N01333
import Certs.N01334
import Certs.N01335
import Certs.N01336
import Certs.N01337
import Certs.N01338
import Certs.N01339
import Certs.N01340
import Certs.N01341
import Certs.N01342
import Certs.N01343
import Certs.N01344
import Certs.N01345
import Certs.N01346
import Certs.N01347
import Certs.N01348
import Certs.N01349
import Certs.N01350
import Certs.N01351
import Certs.N01352
import Certs.N01353
import Certs.N01354
import Certs.N01355
import Certs.N01356
import Certs.N01357
import Certs.N01358
import Certs.N01359
import Certs.N01360
import Certs.N01361
import Certs.N01362
import Certs.N01363
import Certs.N01364
import Certs.N01365
import Certs.N01366
import Certs.N01367
import Certs.N01368
import Certs.N01369
import Certs.N01370
import Certs.N01371
import Certs.N01372
import Certs.N01373
import Certs.N01374
import Certs.N01375
import Certs.N01376
import Certs.N01377
import Certs.N01378
import Certs.N01379
import Certs.N01380
import Certs.N01381
import Certs.N01382
import Certs.N01383
import Certs.N01384
import Certs.N01385
import Certs.N01386
import Certs.N01387
import Certs.N01388
import Certs.N01389
import Certs.N01390
import Certs.N01391
import Certs.N01392
import Certs.N01393
import Certs.N01394
import Certs.N01395
import Certs.N01396
import Certs.N01397
import Certs.N01398
import Certs.N01399
import Certs.N01400

/-! The range `[1301, 1400]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1301_1400 :
    ∀ n, 1301 ≤ n → n ≤ 1400 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1301
  · exact certified_n_1302
  · exact certified_n_1303
  · exact certified_n_1304
  · exact certified_n_1305
  · exact certified_n_1306
  · exact certified_n_1307
  · exact certified_n_1308
  · exact certified_n_1309
  · exact certified_n_1310
  · exact certified_n_1311
  · exact certified_n_1312
  · exact certified_n_1313
  · exact certified_n_1314
  · exact certified_n_1315
  · exact certified_n_1316
  · exact certified_n_1317
  · exact certified_n_1318
  · exact certified_n_1319
  · exact certified_n_1320
  · exact certified_n_1321
  · exact certified_n_1322
  · exact certified_n_1323
  · exact certified_n_1324
  · exact certified_n_1325
  · exact certified_n_1326
  · exact certified_n_1327
  · exact certified_n_1328
  · exact certified_n_1329
  · exact certified_n_1330
  · exact certified_n_1331
  · exact certified_n_1332
  · exact certified_n_1333
  · exact certified_n_1334
  · exact certified_n_1335
  · exact certified_n_1336
  · exact certified_n_1337
  · exact certified_n_1338
  · exact certified_n_1339
  · exact certified_n_1340
  · exact certified_n_1341
  · exact certified_n_1342
  · exact certified_n_1343
  · exact certified_n_1344
  · exact certified_n_1345
  · exact certified_n_1346
  · exact certified_n_1347
  · exact certified_n_1348
  · exact certified_n_1349
  · exact certified_n_1350
  · exact certified_n_1351
  · exact certified_n_1352
  · exact certified_n_1353
  · exact certified_n_1354
  · exact certified_n_1355
  · exact certified_n_1356
  · exact certified_n_1357
  · exact certified_n_1358
  · exact certified_n_1359
  · exact certified_n_1360
  · exact certified_n_1361
  · exact certified_n_1362
  · exact certified_n_1363
  · exact certified_n_1364
  · exact certified_n_1365
  · exact certified_n_1366
  · exact certified_n_1367
  · exact certified_n_1368
  · exact certified_n_1369
  · exact certified_n_1370
  · exact certified_n_1371
  · exact certified_n_1372
  · exact certified_n_1373
  · exact certified_n_1374
  · exact certified_n_1375
  · exact certified_n_1376
  · exact certified_n_1377
  · exact certified_n_1378
  · exact certified_n_1379
  · exact certified_n_1380
  · exact certified_n_1381
  · exact certified_n_1382
  · exact certified_n_1383
  · exact certified_n_1384
  · exact certified_n_1385
  · exact certified_n_1386
  · exact certified_n_1387
  · exact certified_n_1388
  · exact certified_n_1389
  · exact certified_n_1390
  · exact certified_n_1391
  · exact certified_n_1392
  · exact certified_n_1393
  · exact certified_n_1394
  · exact certified_n_1395
  · exact certified_n_1396
  · exact certified_n_1397
  · exact certified_n_1398
  · exact certified_n_1399
  · exact certified_n_1400

end PowerProducts
