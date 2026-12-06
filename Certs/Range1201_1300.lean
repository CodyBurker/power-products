import Mathlib.Tactic.IntervalCases
import Certs.N01201
import Certs.N01202
import Certs.N01203
import Certs.N01204
import Certs.N01205
import Certs.N01206
import Certs.N01207
import Certs.N01208
import Certs.N01209
import Certs.N01210
import Certs.N01211
import Certs.N01212
import Certs.N01213
import Certs.N01214
import Certs.N01215
import Certs.N01216
import Certs.N01217
import Certs.N01218
import Certs.N01219
import Certs.N01220
import Certs.N01221
import Certs.N01222
import Certs.N01223
import Certs.N01224
import Certs.N01225
import Certs.N01226
import Certs.N01227
import Certs.N01228
import Certs.N01229
import Certs.N01230
import Certs.N01231
import Certs.N01232
import Certs.N01233
import Certs.N01234
import Certs.N01235
import Certs.N01236
import Certs.N01237
import Certs.N01238
import Certs.N01239
import Certs.N01240
import Certs.N01241
import Certs.N01242
import Certs.N01243
import Certs.N01244
import Certs.N01245
import Certs.N01246
import Certs.N01247
import Certs.N01248
import Certs.N01249
import Certs.N01250
import Certs.N01251
import Certs.N01252
import Certs.N01253
import Certs.N01254
import Certs.N01255
import Certs.N01256
import Certs.N01257
import Certs.N01258
import Certs.N01259
import Certs.N01260
import Certs.N01261
import Certs.N01262
import Certs.N01263
import Certs.N01264
import Certs.N01265
import Certs.N01266
import Certs.N01267
import Certs.N01268
import Certs.N01269
import Certs.N01270
import Certs.N01271
import Certs.N01272
import Certs.N01273
import Certs.N01274
import Certs.N01275
import Certs.N01276
import Certs.N01277
import Certs.N01278
import Certs.N01279
import Certs.N01280
import Certs.N01281
import Certs.N01282
import Certs.N01283
import Certs.N01284
import Certs.N01285
import Certs.N01286
import Certs.N01287
import Certs.N01288
import Certs.N01289
import Certs.N01290
import Certs.N01291
import Certs.N01292
import Certs.N01293
import Certs.N01294
import Certs.N01295
import Certs.N01296
import Certs.N01297
import Certs.N01298
import Certs.N01299
import Certs.N01300

/-! The range `[1201, 1300]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1201_1300 :
    ∀ n, 1201 ≤ n → n ≤ 1300 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1201
  · exact certified_n_1202
  · exact certified_n_1203
  · exact certified_n_1204
  · exact certified_n_1205
  · exact certified_n_1206
  · exact certified_n_1207
  · exact certified_n_1208
  · exact certified_n_1209
  · exact certified_n_1210
  · exact certified_n_1211
  · exact certified_n_1212
  · exact certified_n_1213
  · exact certified_n_1214
  · exact certified_n_1215
  · exact certified_n_1216
  · exact certified_n_1217
  · exact certified_n_1218
  · exact certified_n_1219
  · exact certified_n_1220
  · exact certified_n_1221
  · exact certified_n_1222
  · exact certified_n_1223
  · exact certified_n_1224
  · exact certified_n_1225
  · exact certified_n_1226
  · exact certified_n_1227
  · exact certified_n_1228
  · exact certified_n_1229
  · exact certified_n_1230
  · exact certified_n_1231
  · exact certified_n_1232
  · exact certified_n_1233
  · exact certified_n_1234
  · exact certified_n_1235
  · exact certified_n_1236
  · exact certified_n_1237
  · exact certified_n_1238
  · exact certified_n_1239
  · exact certified_n_1240
  · exact certified_n_1241
  · exact certified_n_1242
  · exact certified_n_1243
  · exact certified_n_1244
  · exact certified_n_1245
  · exact certified_n_1246
  · exact certified_n_1247
  · exact certified_n_1248
  · exact certified_n_1249
  · exact certified_n_1250
  · exact certified_n_1251
  · exact certified_n_1252
  · exact certified_n_1253
  · exact certified_n_1254
  · exact certified_n_1255
  · exact certified_n_1256
  · exact certified_n_1257
  · exact certified_n_1258
  · exact certified_n_1259
  · exact certified_n_1260
  · exact certified_n_1261
  · exact certified_n_1262
  · exact certified_n_1263
  · exact certified_n_1264
  · exact certified_n_1265
  · exact certified_n_1266
  · exact certified_n_1267
  · exact certified_n_1268
  · exact certified_n_1269
  · exact certified_n_1270
  · exact certified_n_1271
  · exact certified_n_1272
  · exact certified_n_1273
  · exact certified_n_1274
  · exact certified_n_1275
  · exact certified_n_1276
  · exact certified_n_1277
  · exact certified_n_1278
  · exact certified_n_1279
  · exact certified_n_1280
  · exact certified_n_1281
  · exact certified_n_1282
  · exact certified_n_1283
  · exact certified_n_1284
  · exact certified_n_1285
  · exact certified_n_1286
  · exact certified_n_1287
  · exact certified_n_1288
  · exact certified_n_1289
  · exact certified_n_1290
  · exact certified_n_1291
  · exact certified_n_1292
  · exact certified_n_1293
  · exact certified_n_1294
  · exact certified_n_1295
  · exact certified_n_1296
  · exact certified_n_1297
  · exact certified_n_1298
  · exact certified_n_1299
  · exact certified_n_1300

end PowerProducts
