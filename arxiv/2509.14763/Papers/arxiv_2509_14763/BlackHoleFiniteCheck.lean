module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.BlackHoleAsymptotics

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Integer Certificate (`1 ≤ n ≤ 44`) for Section 2 (`arXiv:2509.14763`)

Exact-integer check for `1 ≤ n ≤ 7` and ceiling-integer majorant table for `8 ≤ n ≤ 44` closing
the finite base regime of the sign-normalized inner-region recurrence in Section 2.
-/

public section

noncomputable section

open Finset
open scoped Real

namespace Papers.arxiv_2509_14763

/-! ### Exact integer representation of `bhTemplate` and finite check `1 ≤ n ≤ 44` -/

private def rwRhoNat : ℕ → ℕ
  | 0 => 2
  | k + 1 => (2 * k + 1) * rwRhoNat k

private theorem rwRho_eq_nat_div_pow (k : ℕ) :
    rwRho k = (rwRhoNat k : ℝ) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp [rwRho_zero, rwRhoNat]
  | succ m ih =>
    rw [rwRho_succ, ih, rwRhoNat, pow_succ]
    push_cast
    field_simp [pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)]

private def bhTempNum (n j : ℕ) : ℕ :=
  (2 * n - j) * rwRhoNat (2 * n - j - 1)

private def bhTempDen (n j : ℕ) : ℕ :=
  2 ^ (4 * n - 3 * j + 1) * (n - j).factorial * j * j.factorial

private theorem bhTemplate_eq_num_div_den {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    bhTemplate n j = (bhTempNum n j : ℝ) / (bhTempDen n j : ℝ) := by
  rw [bhTemplate_def]
  unfold bhTempNum bhTempDen
  rw [rwRho_eq_nat_div_pow]
  have hp4 : (4 : ℝ) ^ (n - j + 1) * (2 : ℝ) ^ (2 * n - j - 1) =
      (2 : ℝ) ^ (4 * n - 3 * j + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add,
      show 2 * (n - j + 1) + (2 * n - j - 1) = 4 * n - 3 * j + 1 by omega]
  have hp_ne : (2 : ℝ) ^ (2 * n - j - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hd_ne : (4 : ℝ) ^ (n - j + 1) * ((n - j).factorial : ℝ) * (j : ℝ) *
      (j.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (Nat.cast_ne_zero.mpr (by omega)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  push_cast
  rw [← hp4]
  field_simp [hp_ne, hd_ne]

private def bhPosInt7List : List (List ℕ) :=
  [[0],
   [0, 15360],
   [0, 19200, 3840],
   [0, 34560, 7680, 1920],
   [0, 82320, 20880, 6880, 1200],
   [0, 259920, 78000, 28520, 6880, 840],
   [0, 1088070, 378630, 145460, 39850, 7066, 630],
   [0, 5850810, 2253840, 890485, 260910, 54205, 7312, 495]]

private def bhPosInt7 (n j : ℕ) : ℕ :=
  (bhPosInt7List.getD n []).getD j 0

private theorem bhPosInt7_spec :
    bhPosInt7 1 1 = 15360 ∧
    ∀ n ∈ Finset.Icc 2 7,
      2 * n * bhPosInt7 n n = (2 * n - 3) * bhPosInt7 (n - 1) (n - 1) ∧
      30720 * (2 * bhPosInt7 n 1) =
        30720 * (4 * bhPosInt7 n 2 + bhPosInt7 (n - 1) 1) +
          ∑ r ∈ Finset.Icc 1 (n - 1), bhPosInt7 r 1 * bhPosInt7 (n - r) 1 ∧
      ∀ j ∈ Finset.Icc 2 (n - 1),
        30720 * (2 * j * bhPosInt7 n j) +
            ∑ r ∈ Finset.Icc 1 (n - j), bhPosInt7 r 1 * bhPosInt7 (n - 1 - r) (j - 1) =
          30720 * ((j + 1) ^ 2 * bhPosInt7 n (j + 1) + (2 * j - 3) * bhPosInt7 (n - 1) (j - 1)) +
            ∑ r ∈ Finset.Icc 1 (n - j), bhPosInt7 r 1 * bhPosInt7 (n - r) j := by
  decide

private def bhHiList : List (List ℕ) :=
  [[0],
   [0, 1000],
   [0, 2223, 1000],
   [0, 2195, 1067, 1000],
   [0, 1811, 983, 983, 1000],
   [0, 1459, 924, 941, 971, 1000],
   [0, 1238, 901, 919, 944, 972, 1000],
   [0, 1120, 896, 912, 931, 951, 974, 1000],
   [0, 1889, 1641, 1295, 1178, 1113, 1066, 998, 1000],
   [0, 2122, 1833, 1529, 1358, 1255, 1179, 1110, 1013, 1000],
   [0, 2179, 1910, 1638, 1476, 1362, 1276, 1201, 1124, 1022, 1000],
   [0, 2149, 1910, 1678, 1537, 1433, 1348, 1275, 1204, 1127, 1028, 1000],
   [0, 2089, 1879, 1682, 1564, 1476, 1400, 1331, 1265, 1199, 1127, 1031, 1000],
   [0, 2023, 1839, 1673, 1573, 1497, 1431, 1371, 1313, 1253, 1191, 1123, 1034, 1000],
   [0, 1958, 1797, 1653, 1569, 1505, 1449, 1397, 1345, 1295, 1240, 1184, 1118, 1035, 1000],
   [0, 1904, 1760, 1635, 1562, 1507, 1459, 1413, 1368, 1322, 1277, 1228, 1174, 1113, 1037,
    1000],
   [0, 1850, 1721, 1613, 1550, 1502, 1461, 1422, 1383, 1343, 1303, 1261, 1216, 1167, 1110,
    1039, 1000],
   [0, 1805, 1690, 1596, 1540, 1498, 1462, 1427, 1393, 1360, 1324, 1286, 1248, 1206, 1160,
    1105, 1039, 1000],
   [0, 1768, 1662, 1578, 1528, 1491, 1458, 1428, 1397, 1367, 1336, 1305, 1272, 1237, 1198,
    1153, 1102, 1039, 1000],
   [0, 1730, 1633, 1557, 1513, 1481, 1453, 1426, 1400, 1373, 1347, 1320, 1291, 1259, 1225,
    1189, 1147, 1099, 1039, 1000],
   [0, 1700, 1611, 1542, 1503, 1473, 1448, 1424, 1401, 1378, 1355, 1330, 1305, 1276, 1247,
    1216, 1182, 1141, 1096, 1040, 1000],
   [0, 1670, 1587, 1525, 1491, 1465, 1442, 1420, 1399, 1379, 1359, 1337, 1313, 1289, 1263,
    1236, 1206, 1174, 1136, 1093, 1041, 1000],
   [0, 1647, 1571, 1515, 1482, 1457, 1436, 1418, 1398, 1381, 1362, 1341, 1319, 1297, 1275,
    1252, 1227, 1199, 1168, 1132, 1092, 1042, 1000],
   [0, 1624, 1553, 1501, 1472, 1450, 1431, 1414, 1397, 1380, 1362, 1343, 1324, 1305, 1285,
    1265, 1244, 1220, 1193, 1164, 1130, 1091, 1041, 1000],
   [0, 1605, 1538, 1491, 1464, 1443, 1425, 1408, 1393, 1377, 1360, 1344, 1328, 1312, 1295,
    1277, 1258, 1237, 1214, 1189, 1161, 1128, 1088, 1040, 1000],
   [0, 1589, 1526, 1481, 1456, 1436, 1419, 1404, 1389, 1374, 1359, 1346, 1332, 1318, 1303,
    1287, 1270, 1252, 1232, 1210, 1185, 1156, 1124, 1086, 1039, 1000],
   [0, 1574, 1514, 1471, 1448, 1430, 1415, 1400, 1386, 1373, 1361, 1349, 1337, 1324, 1311,
    1296, 1281, 1265, 1247, 1227, 1203, 1178, 1150, 1120, 1083, 1038, 1000],
   [0, 1557, 1501, 1461, 1439, 1424, 1410, 1397, 1385, 1373, 1363, 1353, 1342, 1330, 1318,
    1305, 1290, 1274, 1257, 1238, 1218, 1196, 1172, 1145, 1116, 1081, 1038, 1000],
   [0, 1548, 1494, 1458, 1437, 1422, 1409, 1397, 1386, 1375, 1366, 1356, 1346, 1335, 1323,
    1310, 1296, 1281, 1264, 1248, 1230, 1211, 1190, 1167, 1141, 1113, 1080, 1038, 1000],
   [0, 1540, 1488, 1454, 1435, 1420, 1407, 1396, 1386, 1377, 1368, 1358, 1348, 1337, 1326,
    1314, 1300, 1285, 1271, 1256, 1240, 1223, 1205, 1185, 1163, 1138, 1111, 1079, 1038,
    1000],
   [0, 1537, 1487, 1453, 1434, 1419, 1406, 1396, 1386, 1378, 1369, 1359, 1349, 1339, 1328,
    1316, 1302, 1289, 1276, 1263, 1248, 1233, 1217, 1200, 1180, 1159, 1135, 1109, 1078,
    1038, 1000],
   [0, 1527, 1480, 1449, 1431, 1417, 1405, 1396, 1386, 1378, 1369, 1359, 1350, 1340, 1329,
    1317, 1305, 1293, 1281, 1269, 1256, 1242, 1228, 1212, 1195, 1176, 1156, 1133, 1108,
    1078, 1038, 1000],
   [0, 1520, 1474, 1445, 1429, 1416, 1404, 1395, 1385, 1377, 1368, 1359, 1350, 1340, 1329,
    1317, 1307, 1297, 1286, 1275, 1263, 1250, 1237, 1223, 1208, 1191, 1173, 1154, 1132,
    1107, 1078, 1038, 1000],
   [0, 1509, 1466, 1438, 1423, 1411, 1402, 1392, 1384, 1376, 1367, 1358, 1349, 1339, 1328,
    1319, 1309, 1300, 1290, 1280, 1269, 1258, 1246, 1233, 1219, 1204, 1188, 1171, 1152,
    1131, 1107, 1078, 1038, 1000],
   [0, 1505, 1463, 1435, 1420, 1408, 1399, 1390, 1382, 1374, 1366, 1358, 1349, 1339, 1329,
    1320, 1312, 1303, 1294, 1285, 1275, 1265, 1254, 1242, 1229, 1216, 1201, 1186, 1169,
    1151, 1130, 1107, 1078, 1038, 1000],
   [0, 1499, 1458, 1433, 1418, 1406, 1398, 1389, 1381, 1373, 1365, 1357, 1348, 1338, 1330,
    1322, 1314, 1306, 1298, 1290, 1281, 1271, 1261, 1250, 1238, 1226, 1213, 1199, 1184,
    1168, 1150, 1130, 1107, 1078, 1038, 1000],
   [0, 1492, 1454, 1430, 1415, 1404, 1396, 1387, 1379, 1372, 1364, 1356, 1347, 1338, 1331,
    1324, 1317, 1310, 1302, 1294, 1286, 1277, 1268, 1258, 1247, 1236, 1224, 1211, 1197,
    1183, 1167, 1149, 1130, 1107, 1078, 1038, 1000],
   [0, 1489, 1451, 1426, 1412, 1402, 1394, 1385, 1377, 1370, 1363, 1355, 1347, 1340, 1333,
    1327, 1320, 1313, 1306, 1299, 1291, 1283, 1274, 1265, 1255, 1245, 1234, 1222, 1209,
    1196, 1182, 1166, 1149, 1130, 1107, 1078, 1038, 1000],
   [0, 1482, 1445, 1422, 1410, 1400, 1392, 1384, 1378, 1371, 1364, 1356, 1348, 1342, 1336,
    1330, 1324, 1318, 1311, 1304, 1297, 1289, 1281, 1272, 1263, 1253, 1243, 1232, 1220,
    1208, 1195, 1181, 1166, 1149, 1130, 1107, 1079, 1039, 1000],
   [0, 1479, 1443, 1421, 1409, 1400, 1392, 1385, 1379, 1373, 1366, 1359, 1351, 1345, 1340,
    1334, 1328, 1322, 1316, 1309, 1302, 1295, 1287, 1279, 1270, 1261, 1252, 1242, 1231,
    1219, 1207, 1195, 1181, 1166, 1149, 1130, 1108, 1080, 1040, 1000],
   [0, 1476, 1443, 1422, 1410, 1401, 1393, 1386, 1380, 1373, 1366, 1359, 1354, 1348, 1343,
    1338, 1332, 1326, 1320, 1314, 1307, 1300, 1293, 1285, 1277, 1269, 1260, 1251, 1241,
    1230, 1218, 1207, 1195, 1181, 1166, 1149, 1131, 1109, 1081, 1041, 1000],
   [0, 1477, 1444, 1423, 1411, 1402, 1394, 1388, 1382, 1376, 1369, 1362, 1357, 1352, 1347,
    1342, 1337, 1331, 1325, 1319, 1313, 1306, 1299, 1292, 1284, 1276, 1268, 1259, 1250,
    1240, 1229, 1218, 1207, 1195, 1181, 1166, 1150, 1132, 1110, 1082, 1042, 1000],
   [0, 1477, 1444, 1424, 1412, 1405, 1397, 1391, 1385, 1379, 1373, 1366, 1361, 1356, 1351,
    1346, 1341, 1336, 1330, 1324, 1318, 1312, 1305, 1298, 1291, 1283, 1275, 1267, 1258,
    1249, 1239, 1229, 1218, 1207, 1195, 1181, 1167, 1151, 1133, 1111, 1083, 1043, 1000],
   [0, 1478, 1446, 1427, 1416, 1409, 1401, 1395, 1389, 1383, 1377, 1370, 1365, 1360, 1355,
    1350, 1345, 1340, 1335, 1329, 1323, 1317, 1311, 1304, 1297, 1290, 1283, 1275, 1267,
    1258, 1249, 1239, 1229, 1218, 1207, 1195, 1182, 1168, 1152, 1134, 1112, 1084, 1044,
    1000],
   [0, 1479, 1448, 1430, 1419, 1412, 1404, 1398, 1392, 1386, 1380, 1375, 1370, 1365, 1360,
    1355, 1350, 1345, 1340, 1335, 1329, 1323, 1317, 1311, 1304, 1297, 1290, 1283, 1275,
    1267, 1258, 1249, 1239, 1229, 1219, 1208, 1196, 1183, 1169, 1153, 1135, 1113, 1085,
    1045, 1000]]

private def bhHi (n j : ℕ) : ℕ :=
  (bhHiList.getD n []).getD j 0

private def bhHiStepInt (getP : ℕ → ℕ → ℕ) (hiNext n j : ℕ) : ℕ :=
  let S := 2 * n - j
  let m := n - j
  let denW := S * (2 * S - 3) * (j - 1)
  let numW := 4 * m * (S - 1) * (j - 1) * hiNext +
    (2 * j - 3) * (S - 1) * j * getP (n - 1) (j - 1)
  let termW := natCeilDiv numW denW
  let termSm1 := natCeilDiv (getP (n - 2) (j - 1)) (2 * S * (j - 1))
  let termSp1 := natCeilDiv (getP (n - 1) j) (2 * S * (j - 1))
  let capM := if j == 2 then 2400 else 1950
  let termSmr := if 2 ≤ m then natCeilDiv (3 * 2400 * capM) ((n - 3) * S * (j - 1) * 1000) else 0
  let termSpr :=
    if 2 ≤ m then natCeilDiv (45 * 2400 * 1950) (32 * (n - 2) * S * (j - 1) * 1000) else 0
  termW + termSm1 + termSp1 + termSmr + termSpr

private def bhHiStepOne (getP : ℕ → ℕ → ℕ) (hi2 n : ℕ) : ℕ :=
  let num21 := (8 * n ^ 2 - 16 * n + 8) * hi2
  let den21 := 8 * n ^ 2 - 14 * n + 5
  let numN1 := 16 * (n - 1) * (2 * n - 3) * getP (n - 1) 1
  let denN1 := (2 * n - 1) * (4 * n - 5) * (4 * n - 7)
  let termInt := natCeilDiv (2400 * 2400) ((n - 1) * (n - 2) * 1000)
  natCeilDiv num21 den21 + natCeilDiv numN1 denN1 + termInt

private theorem bhHi_spec_base :
    ∀ n ∈ Finset.Icc 1 7, ∀ j ∈ Finset.Icc 1 n,
      1000 * bhPosInt7 n j * bhTempDen n j ≤ 30720 * bhHi n j * bhTempNum n j := by
  decide

private theorem bhHi_spec_step :
    ∀ n ∈ Finset.Icc 8 44,
      bhHi n n = 1000 ∧
      bhHiStepOne bhHi (bhHi n 2) n ≤ bhHi n 1 ∧
      ∀ j ∈ Finset.Icc 2 (n - 1), bhHiStepInt bhHi (bhHi n (j + 1)) n j ≤ bhHi n j := by
  decide

private theorem bhHi_spec_caps :
    (∀ n ∈ Finset.Icc 1 44,
      bhHi n 1 ≤ 2400 ∧ ∀ j ∈ Finset.Icc 2 n, bhHi n j ≤ 1950) ∧
    (∀ j ∈ Finset.Icc 2 44,
      1000 ≤ bhHi 44 j ∧ (bhHi 44 j - 1000) ^ 2 ≤ 14400 * (44 - j)) := by
  decide

private theorem bhHi_44_le_bar {j : ℕ} (hj2 : 2 ≤ j) (hj44 : j ≤ 44) :
    (bhHi 44 j : ℝ) / 1000 ≤ 1 + (9 / 10 : ℝ) * bhError 44 j := by
  have hb := bhHi_spec_caps.2 j (Finset.mem_Icc.mpr ⟨hj2, hj44⟩)
  have h1 : (bhHi 44 j : ℝ) / 1000 ≤ 1 + (3 / 25 : ℝ) * Real.sqrt ((44 - j : ℕ) : ℝ) := by
    have hsq := Nat.cast_le (α := ℝ).mpr hb.2
    push_cast at hsq
    rw [Nat.cast_sub hb.1] at hsq
    push_cast at hsq
    have hrt : (bhHi 44 j : ℝ) - 1000 ≤ 120 * Real.sqrt ((44 - j : ℕ) : ℝ) := by
      refine le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      linarith
    linarith
  refine h1.trans ?_
  set S := 2 * 44 - j
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_le : (S : ℝ) ≤ 86 := by exact_mod_cast (show S ≤ 86 by omega)
  have hden_pos : 0 < Real.sqrt (S : ℝ) * qroot (S : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr hS_pos) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hS_pos))
  have hden_le : Real.sqrt (S : ℝ) * qroot (S : ℝ) ≤ 30 := by
    refine le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (by norm_num) ?_
    have hl : (Real.sqrt (S : ℝ) * qroot (S : ℝ)) ^ 4 = (S : ℝ) ^ 3 := by
      calc
        (Real.sqrt (S : ℝ) * qroot (S : ℝ)) ^ 4
          = (Real.sqrt (S : ℝ) ^ 2) ^ 2 * qroot (S : ℝ) ^ 4 := by ring
        _ = (S : ℝ) ^ 3 := by rw [Real.sq_sqrt hS_pos.le, qroot_pow_four hS_pos.le]; ring
    rw [hl]
    have hcube : (S : ℝ) ^ 3 ≤ 86 ^ 3 := pow_le_pow_left₀ hS_pos.le hS_le 3
    linarith
  have hd_nn : 0 ≤ (2 * (harmonicReal (44 - 1) - harmonicReal (j - 1))) / Real.sqrt (S : ℝ) :=
    div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (harmonicReal_mono (by omega))))
      (Real.sqrt_nonneg _)
  have ht1 :
      (3 / 25 : ℝ) * Real.sqrt ((44 - j : ℕ) : ℝ) ≤
        (9 / 10 : ℝ) *
          ((4 * Real.sqrt ((44 - j : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ))) := by
    rw [show (9 / 10 : ℝ) *
        ((4 * Real.sqrt ((44 - j : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ))) =
      ((18 / 5 : ℝ) * Real.sqrt ((44 - j : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ)) by ring,
      le_div_iff₀ hden_pos]
    have hm := mul_le_mul_of_nonneg_left hden_le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 25) (Real.sqrt_nonneg ((44 - j : ℕ) : ℝ)))
    linarith
  rw [bhError_def]
  change _ ≤ 1 + (9 / 10 : ℝ) *
    ((4 * Real.sqrt ((44 - j : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ)) +
      (2 * (harmonicReal (44 - 1) - harmonicReal (j - 1))) / Real.sqrt (S : ℝ))
  linarith

/-! ### General recurrence consequences for any sequence satisfying the Section 2 system -/

section SeqBounds

variable {p : ℕ → ℕ → ℝ}

theorem bhSeq_diag_eq
    (hp11 : p 1 1 = 1 / 2)
    (hdiag : ∀ {n : ℕ}, 2 ≤ n → 2 * (n : ℝ) * p n n = (2 * (n : ℝ) - 3) * p (n - 1) (n - 1))
    {n : ℕ} (hn1 : 1 ≤ n) :
    p n n = bhTemplate n n := by
  induction n, hn1 using Nat.le_induction with
  | base => rw [hp11, bhTemplate_one_one]
  | succ k hk ih =>
    have hrec := hdiag (n := k + 1) (by omega)
    rw [Nat.add_sub_cancel, ih, bhTemplate_diag hk] at hrec
    rw [bhTemplate_diag (by omega : 1 ≤ k + 1), Nat.add_sub_cancel]
    have hrho : rwRho k = (((k - 1 : ℕ) : ℝ) + 1 / 2) * rwRho (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, rwRho_succ]
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
    have hk_ne : 2 * ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk_ne
    rw [hrec, hrho, hfac, hc]
    have hf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hf_ne, hk1_ne]
    ring

theorem bhSeq_one_rec_ge3
    (hp11 : p 1 1 = 1 / 2)
    (hone : ∀ {n : ℕ}, 2 ≤ n →
      2 * p n 1 = 4 * p n 2 + p (n - 1) 1 + ∑ r ∈ Finset.Icc 1 (n - 1), p r 1 * p (n - r) 1)
    {n : ℕ} (hn3 : 3 ≤ n) :
    2 * p n 1 =
      4 * p n 2 + 2 * p (n - 1) 1 + ∑ r ∈ Finset.Icc 2 (n - 2), p r 1 * p (n - r) 1 := by
  rw [hone (by omega)]
  have hIcc : Finset.Icc 1 (n - 1) = insert 1 (insert (n - 1) (Finset.Icc 2 (n - 2))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    show n - (n - 1) = 1 by omega, hp11]
  ring

private theorem p_eq_int7
    (hp11 : p 1 1 = 1 / 2)
    (hdiag : ∀ {n : ℕ}, 2 ≤ n → 2 * (n : ℝ) * p n n = (2 * (n : ℝ) - 3) * p (n - 1) (n - 1))
    (hint : ∀ {n j : ℕ}, 2 ≤ j → j ≤ n - 1 →
      2 * (j : ℝ) * p n j =
        ((j + 1 : ℕ) : ℝ) ^ 2 * p n (j + 1) + (2 * (j : ℝ) - 3) * p (n - 1) (j - 1) -
          (∑ r ∈ Finset.Icc 1 (n - j), p r 1 * p (n - 1 - r) (j - 1)) +
          ∑ r ∈ Finset.Icc 1 (n - j), p r 1 * p (n - r) j)
    (hone : ∀ {n : ℕ}, 2 ≤ n →
      2 * p n 1 = 4 * p n 2 + p (n - 1) 1 + ∑ r ∈ Finset.Icc 1 (n - 1), p r 1 * p (n - r) 1)
    {n j : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    p n j = (bhPosInt7 n j : ℝ) / 30720 := by
  induction n using Nat.strongRecOn generalizing j with
  | ind m ih_n =>
    rcases eq_or_lt_of_le hn1 with heq1 | hm2
    · have hm_eq : m = 1 := heq1.symm
      have hj_eq : j = 1 := by omega
      rw [hm_eq, hj_eq, hp11, bhPosInt7_spec.1]; norm_num
    · have hspec := bhPosInt7_spec.2 m (Finset.mem_Icc.mpr ⟨hm2, hn7⟩)
      have hge2 : ∀ k, 2 ≤ k → k ≤ m → p m k = (bhPosInt7 m k : ℝ) / 30720 := by
        intro k hk2 hkm
        obtain ⟨d, hd⟩ : ∃ d, k = m - d := ⟨m - k, by omega⟩
        induction d generalizing k with
        | zero =>
          rw [Nat.sub_zero] at hd
          rw [hd]
          have hrec := hdiag hm2
          rw [ih_n (m - 1) (by omega) (by omega) (by omega) (by omega) le_rfl] at hrec
          have hd_nat : 2 * (m : ℝ) * (bhPosInt7 m m : ℝ) =
              (2 * (m : ℝ) - 3) * (bhPosInt7 (m - 1) (m - 1) : ℝ) := by
            have hc : ((2 * m - 3 : ℕ) : ℝ) = 2 * (m : ℝ) - 3 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have h1 := congrArg (Nat.cast (R := ℝ)) hspec.1
            push_cast at h1; rw [hc] at h1; exact h1
          have hm_ne : 2 * (m : ℝ) ≠ 0 := by positivity
          apply mul_left_cancel₀ hm_ne
          rw [hrec]
          linarith [hd_nat]
        | succ d ih_d =>
          have hnext := ih_d (k := k + 1) (by omega) (by omega) (by omega)
          have hprev := ih_n (m - 1) (by omega) (by omega) (by omega)
            (j := k - 1) (by omega) (by omega)
          have hrec := hint hk2 (by omega : k ≤ m - 1)
          rw [hnext, hprev] at hrec
          have hs1 :
              ∑ r ∈ Finset.Icc 1 (m - k), p r 1 * p (m - 1 - r) (k - 1) =
                (∑ r ∈ Finset.Icc 1 (m - k),
                  (bhPosInt7 r 1 : ℝ) * (bhPosInt7 (m - 1 - r) (k - 1) : ℝ)) /
                  (30720 * 30720) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [Finset.mem_Icc] at hr
            rw [ih_n r (by omega) hr.1 (by omega) le_rfl hr.1,
              ih_n (m - 1 - r) (by omega) (by omega) (by omega) (by omega) (by omega)]
            ring
          have hs2 :
              ∑ r ∈ Finset.Icc 1 (m - k), p r 1 * p (m - r) k =
                (∑ r ∈ Finset.Icc 1 (m - k),
                  (bhPosInt7 r 1 : ℝ) * (bhPosInt7 (m - r) k : ℝ)) / (30720 * 30720) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [Finset.mem_Icc] at hr
            rw [ih_n r (by omega) hr.1 (by omega) le_rfl hr.1,
              ih_n (m - r) (by omega) (by omega) (by omega) (by omega) (by omega)]
            ring
          rw [hs1, hs2] at hrec
          push_cast at hrec
          have hint_nat := congrArg (Nat.cast (R := ℝ))
            (hspec.2.2 k (Finset.mem_Icc.mpr ⟨hk2, by omega⟩))
          push_cast at hint_nat
          rw [Nat.cast_sub (by omega : 3 ≤ 2 * k)] at hint_nat
          push_cast at hint_nat
          have hk_ne : 2 * (k : ℝ) ≠ 0 := by positivity
          apply mul_left_cancel₀ hk_ne
          rw [hrec]
          linarith [hint_nat]
      rcases eq_or_lt_of_le hj1 with heqj | hj2
      · rw [← heqj]
        have hrec := hone hm2
        rw [hge2 2 le_rfl hm2,
          ih_n (m - 1) (by omega) (by omega) (by omega) le_rfl (by omega)] at hrec
        have hs :
            ∑ r ∈ Finset.Icc 1 (m - 1), p r 1 * p (m - r) 1 =
              (∑ r ∈ Finset.Icc 1 (m - 1),
                (bhPosInt7 r 1 : ℝ) * (bhPosInt7 (m - r) 1 : ℝ)) / (30720 * 30720) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_Icc] at hr
          rw [ih_n r (by omega) hr.1 (by omega) le_rfl hr.1,
            ih_n (m - r) (by omega) (by omega) (by omega) le_rfl (by omega)]
          ring
        rw [hs] at hrec
        have hj1_nat := congrArg (Nat.cast (R := ℝ)) hspec.2.1
        push_cast at hj1_nat
        linarith [hrec, hj1_nat]
      · exact hge2 j hj2 hjn

theorem bhSeq_interior_abs_div_le
    (hint : ∀ {n j : ℕ}, 2 ≤ j → j ≤ n - 1 →
      2 * (j : ℝ) * p n j =
        ((j + 1 : ℕ) : ℝ) ^ 2 * p n (j + 1) + (2 * (j : ℝ) - 3) * p (n - 1) (j - 1) -
          (∑ r ∈ Finset.Icc 1 (n - j), p r 1 * p (n - 1 - r) (j - 1)) +
          ∑ r ∈ Finset.Icc 1 (n - j), p r 1 * p (n - r) j)
    {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    |p n j| / bhTemplate n j ≤
      bhWeight₁ n j * (|p n (j + 1)| / bhTemplate n (j + 1)) +
        bhWeight₂ n j * (|p (n - 1) (j - 1)| / bhTemplate (n - 1) (j - 1)) +
        (|p 1 1| * |p (n - 2) (j - 1)|) / (2 * (j : ℝ) * bhTemplate n j) +
        (|p 1 1| * |p (n - 1) j|) / (2 * (j : ℝ) * bhTemplate n j) +
        (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - 1 - r) (j - 1)|) /
          (2 * (j : ℝ) * bhTemplate n j) +
        (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - r) j|) /
          (2 * (j : ℝ) * bhTemplate n j) := by
  have hrec := hint hj2 hjn
  have ht_pos : 0 < bhTemplate n j := bhTemplate_pos (by omega) (by omega)
  have h2j_pos : 0 < 2 * (j : ℝ) * bhTemplate n j := mul_pos (by positivity) ht_pos
  have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
  have hIcc_m : Finset.Icc 1 (n - j) = insert 1 (Finset.Icc 2 (n - j)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_m, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    show n - 1 - 1 = n - 2 by omega] at hrec
  set A := ((j + 1 : ℕ) : ℝ) ^ 2 * p n (j + 1)
  set B := (2 * (j : ℝ) - 3) * p (n - 1) (j - 1)
  set M1 := p 1 1 * p (n - 2) (j - 1)
  set P1 := p 1 1 * p (n - 1) j
  set S1 := ∑ r ∈ Finset.Icc 2 (n - j), p r 1 * p (n - 1 - r) (j - 1)
  set S2 := ∑ r ∈ Finset.Icc 2 (n - j), p r 1 * p (n - r) j
  have habs1 : |S1| ≤ ∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - 1 - r) (j - 1)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)
  have habs2 : |S2| ≤ ∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - r) j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)
  have h2j : |2 * (j : ℝ) * p n j| = 2 * (j : ℝ) * |p n j| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  have hA : |A| = ((j + 1 : ℕ) : ℝ) ^ 2 * |p n (j + 1)| := by
    dsimp only [A]; rw [abs_mul, abs_of_nonneg (by positivity)]
  have hB : |B| = (2 * (j : ℝ) - 3) * |p (n - 1) (j - 1)| := by
    dsimp only [B]; rw [abs_mul, abs_of_pos (by linarith)]
  have hM1 : |M1| = |p 1 1| * |p (n - 2) (j - 1)| := abs_mul _ _
  have hP1 : |P1| = |p 1 1| * |p (n - 1) j| := abs_mul _ _
  have habs_lhs : 2 * (j : ℝ) * |p n j| ≤
      ((j + 1 : ℕ) : ℝ) ^ 2 * |p n (j + 1)| + (2 * (j : ℝ) - 3) * |p (n - 1) (j - 1)| +
        |p 1 1| * |p (n - 2) (j - 1)| + |p 1 1| * |p (n - 1) j| +
        (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - 1 - r) (j - 1)|) +
        ∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - r) j| := by
    have htri_all : |A + B - (M1 + S1) + (P1 + S2)| ≤
        |A| + |B| + |M1| + |P1| + |S1| + |S2| := by
      linarith [abs_add_le (A + B - (M1 + S1)) (P1 + S2),
        abs_sub (A + B) (M1 + S1), abs_add_le A B,
        abs_add_le M1 S1, abs_add_le P1 S2]
    rw [← h2j, hrec]
    linarith [htri_all, hA, hB, hM1, hP1, habs1, habs2]
  have hdiv := div_le_div_of_nonneg_right habs_lhs h2j_pos.le
  have hl_eq : (2 * (j : ℝ) * |p n j|) / (2 * (j : ℝ) * bhTemplate n j) =
      |p n j| / bhTemplate n j := by
    field_simp [(show (j : ℝ) ≠ 0 by linarith), ht_pos.ne']
  have hr_eq :
      (((j + 1 : ℕ) : ℝ) ^ 2 * |p n (j + 1)| + (2 * (j : ℝ) - 3) * |p (n - 1) (j - 1)| +
        |p 1 1| * |p (n - 2) (j - 1)| + |p 1 1| * |p (n - 1) j| +
        (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - 1 - r) (j - 1)|) +
        ∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - r) j|) /
        (2 * (j : ℝ) * bhTemplate n j) =
      bhWeight₁ n j * (|p n (j + 1)| / bhTemplate n (j + 1)) +
        bhWeight₂ n j * (|p (n - 1) (j - 1)| / bhTemplate (n - 1) (j - 1)) +
        (|p 1 1| * |p (n - 2) (j - 1)|) / (2 * (j : ℝ) * bhTemplate n j) +
        (|p 1 1| * |p (n - 1) j|) / (2 * (j : ℝ) * bhTemplate n j) +
        (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - 1 - r) (j - 1)|) /
          (2 * (j : ℝ) * bhTemplate n j) +
        (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - r) j|) /
          (2 * (j : ℝ) * bhTemplate n j) := by
    rw [bhWeight₁_def, bhWeight₂_def]
    have ht1 : bhTemplate n (j + 1) ≠ 0 := (bhTemplate_pos (by omega) (by omega)).ne'
    have ht2 : bhTemplate (n - 1) (j - 1) ≠ 0 := (bhTemplate_pos (by omega) (by omega)).ne'
    field_simp [(show (j : ℝ) ≠ 0 by linarith), ht_pos.ne', ht1, ht2]
  rwa [hl_eq, hr_eq] at hdiv

private theorem p_abs_le_le44
    (hp11 : p 1 1 = 1 / 2)
    (hdiag : ∀ {n : ℕ}, 2 ≤ n → 2 * (n : ℝ) * p n n = (2 * (n : ℝ) - 3) * p (n - 1) (n - 1))
    (hint : ∀ {n j : ℕ}, 2 ≤ j → j ≤ n - 1 →
      2 * (j : ℝ) * p n j =
        ((j + 1 : ℕ) : ℝ) ^ 2 * p n (j + 1) + (2 * (j : ℝ) - 3) * p (n - 1) (j - 1) -
          (∑ r ∈ Finset.Icc 1 (n - j), p r 1 * p (n - 1 - r) (j - 1)) +
          ∑ r ∈ Finset.Icc 1 (n - j), p r 1 * p (n - r) j)
    (hone : ∀ {n : ℕ}, 2 ≤ n →
      2 * p n 1 = 4 * p n 2 + p (n - 1) 1 + ∑ r ∈ Finset.Icc 1 (n - 1), p r 1 * p (n - r) 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hn44 : n ≤ 44) :
    ∀ j ∈ Finset.Icc 1 n, |p n j| ≤ ((bhHi n j : ℝ) / 1000) * bhTemplate n j := by
  induction n using Nat.strongRecOn with
  | ind n ih_n =>
    by_cases hn7 : n ≤ 7
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [p_eq_int7 hp11 hdiag hint hone hn1 hn7 hj.1 hj.2,
        bhTemplate_eq_num_div_den hj.1 hj.2, abs_of_nonneg (by positivity)]
      have hle := Nat.cast_le (α := ℝ).mpr <|
        bhHi_spec_base n (Finset.mem_Icc.mpr ⟨hn1, hn7⟩) j (Finset.mem_Icc.mpr hj)
      push_cast at hle
      have hden_pos : (0 : ℝ) < (bhTempDen n j : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (Nat.pow_pos zero_lt_two) (Nat.factorial_pos _)) (by omega)) (Nat.factorial_pos _))
      rw [show ((bhHi n j : ℝ) / 1000) * ((bhTempNum n j : ℝ) / (bhTempDen n j : ℝ)) =
        ((bhHi n j : ℝ) * (bhTempNum n j : ℝ)) / (1000 * (bhTempDen n j : ℝ)) by ring,
        div_le_div_iff₀ (by norm_num) (mul_pos (by norm_num) hden_pos)]
      linarith
    · have hn8 : 8 ≤ n := by omega
      have hstep := bhHi_spec_step n (Finset.mem_Icc.mpr ⟨hn8, hn44⟩)
      have hprev_cap1 : ∀ r, 1 ≤ r → r < n → |p r 1| ≤ (2400 / 1000 : ℝ) * bhTemplate r 1 := by
        intro r hr1 hrlt
        have hr_hi := ih_n r hrlt hr1 (by omega) 1 (Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩)
        have hc := (bhHi_spec_caps.1 r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)).1
        have hc_r : (bhHi r 1 : ℝ) / 1000 ≤ 2400 / 1000 :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by norm_num)
        exact hr_hi.trans (mul_le_mul_of_nonneg_right hc_r (bhTemplate_pos le_rfl hr1).le)
      have hprev_cap2 : ∀ r k, 2 ≤ k → k ≤ r → r < n →
          |p r k| ≤ (1950 / 1000 : ℝ) * bhTemplate r k := by
        intro r k hk2 hkr hrlt
        have hr_hi := ih_n r hrlt (by omega) (by omega) k (Finset.mem_Icc.mpr ⟨by omega, hkr⟩)
        have hc := (bhHi_spec_caps.1 r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2 k
          (Finset.mem_Icc.mpr ⟨hk2, hkr⟩)
        have hc_r : (bhHi r k : ℝ) / 1000 ≤ 1950 / 1000 :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by norm_num)
        exact hr_hi.trans (mul_le_mul_of_nonneg_right hc_r (bhTemplate_pos (by omega) hkr).le)
      have hge2 : ∀ j, 2 ≤ j → j ≤ n → |p n j| ≤ ((bhHi n j : ℝ) / 1000) * bhTemplate n j := by
        intro j hj2 hjn
        obtain ⟨d, hd⟩ : ∃ d, j = n - d := ⟨n - j, by omega⟩
        induction d generalizing j with
        | zero =>
          rw [Nat.sub_zero] at hd
          rw [hd, bhSeq_diag_eq hp11 hdiag hn1, hstep.1,
            abs_of_pos (bhTemplate_pos (by omega) le_rfl)]
          norm_num
        | succ d ih_d =>
          have hjn1 : j ≤ n - 1 := by omega
          have hnext := ih_d (j := j + 1) (by omega) (by omega) (by omega)
          have hprev := ih_n (n - 1) (by omega) (by omega) (by omega) (j - 1)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have ht_pos : 0 < bhTemplate n j := bhTemplate_pos (by omega) hjn
          have h2j_pos : 0 < 2 * (j : ℝ) * bhTemplate n j := mul_pos (by positivity) ht_pos
          set S := 2 * n - j
          set m := n - j
          have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
          have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
          have hn_ge : (8 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn8
          have htri := bhSeq_interior_abs_div_le hint hj2 hjn1
          have hw_part :
              bhWeight₁ n j * (|p n (j + 1)| / bhTemplate n (j + 1)) +
                bhWeight₂ n j * (|p (n - 1) (j - 1)| / bhTemplate (n - 1) (j - 1)) ≤
              (natCeilDiv (4 * m * (S - 1) * (j - 1) * bhHi n (j + 1) +
                (2 * j - 3) * (S - 1) * j * bhHi (n - 1) (j - 1))
                (S * (2 * S - 3) * (j - 1)) : ℝ) / 1000 := by
            have hn_div := (div_le_iff₀ (bhTemplate_pos (by omega) (by omega))).mpr hnext
            have hp_div := (div_le_iff₀ (bhTemplate_pos (by omega) (by omega))).mpr hprev
            refine (add_le_add (mul_le_mul_of_nonneg_left hn_div (bhWeight₁_pos hj2 hjn1).le)
              (mul_le_mul_of_nonneg_left hp_div (bhWeight₂_pos hj2 hjn1).le)).trans ?_
            rw [bhWeight₁_eq hj2 hjn1, bhWeight₂_eq hj2 hjn1]
            have hden_nat : 0 < S * (2 * S - 3) * (j - 1) :=
              Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
            refine le_trans (le_of_eq ?_)
              (div_le_div_of_nonneg_right (div_le_natCeilDiv _ hden_nat) (by norm_num))
            have hcS3 : ((2 * S - 3 : ℕ) : ℝ) = 2 * (S : ℝ) - 3 := by
              rw [Nat.cast_sub (by omega : 3 ≤ 2 * S)]; push_cast; ring
            have hcj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
            have hcj3 : ((2 * j - 3 : ℕ) : ℝ) = 2 * (j : ℝ) - 3 := by
              rw [Nat.cast_sub (by omega : 3 ≤ 2 * j)]; push_cast; ring
            have hcS1 : ((2 * n - j - 1 : ℕ) : ℝ) = ((S - 1 : ℕ) : ℝ) := rfl
            push_cast
            rw [hcS3, hcj1, hcj3, hcS1]
            change ((4 * (m : ℝ) * ((S - 1 : ℕ) : ℝ)) / ((S : ℝ) * (2 * (S : ℝ) - 3))) *
                ((bhHi n (j + 1) : ℝ) / 1000) +
              (((2 * (j : ℝ) - 3) * (((S - 1 : ℕ) : ℝ) * (j : ℝ))) /
                ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1))) *
                ((bhHi (n - 1) (j - 1) : ℝ) / 1000) = _
            generalize hd3 : 2 * (S : ℝ) - 3 = d3
            generalize hdj : (j : ℝ) - 1 = dj
            have hS0 : (S : ℝ) ≠ 0 := hS_pos.ne'
            have hd3_ne : d3 ≠ 0 := by
              rw [← hd3]; have : (8 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega); linarith
            have hdj_ne : dj ≠ 0 := by rw [← hdj]; linarith
            field_simp [hS0, hd3_ne, hdj_ne]
          have hp11_abs : |p 1 1| = bhTemplate 1 1 := by
            rw [hp11, bhTemplate_one_one]; norm_num
          have hsm1_part :
              (|p 1 1| * |p (n - 2) (j - 1)|) / (2 * (j : ℝ) * bhTemplate n j) ≤
                (natCeilDiv (bhHi (n - 2) (j - 1)) (2 * S * (j - 1)) : ℝ) / 1000 := by
            have hp_m := ih_n (n - 2) (by omega) (by omega) (by omega) (j - 1)
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            have hmul :
                (|p 1 1| * |p (n - 2) (j - 1)|) / (2 * (j : ℝ) * bhTemplate n j) ≤
                ((bhHi (n - 2) (j - 1) : ℝ) / 1000) *
                  ((bhTemplate 1 1 * bhTemplate (n - 2) (j - 1)) /
                    (2 * (j : ℝ) * bhTemplate n j)) := by
              rw [hp11_abs]
              have hm := mul_le_mul_of_nonneg_left hp_m (bhTemplate_pos le_rfl le_rfl).le
              exact (div_le_div_of_nonneg_right hm h2j_pos.le).trans_eq (by ring)
            refine hmul.trans ((mul_le_mul_of_nonneg_left (bhSm1_le (by omega) hj2 hjn1)
              (by positivity)).trans ?_)
            have hden : 0 < 2 * S * (j - 1) :=
              Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
            refine le_trans (le_of_eq ?_)
              (div_le_div_of_nonneg_right (div_le_natCeilDiv _ hden) (by norm_num))
            push_cast; rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
            change ((bhHi (n - 2) (j - 1) : ℝ) / 1000) *
              ((1 / 2 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) = _
            generalize hdj : (j : ℝ) - 1 = dj
            have hdj_ne : dj ≠ 0 := by rw [← hdj]; linarith
            field_simp [hS_pos.ne', hdj_ne]
          have hsp1_part :
              (|p 1 1| * |p (n - 1) j|) / (2 * (j : ℝ) * bhTemplate n j) ≤
                (natCeilDiv (bhHi (n - 1) j) (2 * S * (j - 1)) : ℝ) / 1000 := by
            have hp_p := ih_n (n - 1) (by omega) (by omega) (by omega) j
              (Finset.mem_Icc.mpr ⟨by omega, hjn1⟩)
            have hmul :
                (|p 1 1| * |p (n - 1) j|) / (2 * (j : ℝ) * bhTemplate n j) ≤
                ((bhHi (n - 1) j : ℝ) / 1000) *
                  ((bhTemplate 1 1 * bhTemplate (n - 1) j) /
                    (2 * (j : ℝ) * bhTemplate n j)) := by
              rw [hp11_abs]
              have hm := mul_le_mul_of_nonneg_left hp_p (bhTemplate_pos le_rfl le_rfl).le
              exact (div_le_div_of_nonneg_right hm h2j_pos.le).trans_eq (by ring)
            refine hmul.trans ((mul_le_mul_of_nonneg_left (bhSp1_le (by omega) hj2 hjn1)
              (by positivity)).trans ?_)
            have hden : 0 < 2 * S * (j - 1) :=
              Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
            refine le_trans (le_of_eq ?_)
              (div_le_div_of_nonneg_right (div_le_natCeilDiv _ hden) (by norm_num))
            push_cast; rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
            change ((bhHi (n - 1) j : ℝ) / 1000) *
              ((1 / 2 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) = _
            generalize hdj : (j : ℝ) - 1 = dj
            have hdj_ne : dj ≠ 0 := by rw [← hdj]; linarith
            field_simp [hS_pos.ne', hdj_ne]
          have hrest_parts :
              (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - 1 - r) (j - 1)|) /
                (2 * (j : ℝ) * bhTemplate n j) +
              (∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - r) j|) /
                (2 * (j : ℝ) * bhTemplate n j) ≤
              ((if 2 ≤ m then
                natCeilDiv (3 * 2400 * (if j == 2 then 2400 else 1950))
                  ((n - 3) * S * (j - 1) * 1000) else 0 : ℕ) : ℝ) / 1000 +
              ((if 2 ≤ m then
                natCeilDiv (45 * 2400 * 1950) (32 * (n - 2) * S * (j - 1) * 1000)
                else 0 : ℕ) : ℝ) / 1000 := by
            by_cases hm2 : 2 ≤ m
            · simp only [hm2, ↓reduceIte]
              refine add_le_add ?_ ?_
              · set capM : ℕ := if j == 2 then 2400 else 1950
                have hsum_le :
                    ∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - 1 - r) (j - 1)| ≤
                    ((2400 : ℝ) / 1000) * ((capM : ℝ) / 1000) *
                      ∑ r ∈ Finset.Icc 2 (n - j),
                        bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun r hr ↦ ?_
                  rw [Finset.mem_Icc] at hr
                  have hb1 := hprev_cap1 r (by omega) (by omega)
                  have hb2 : |p (n - 1 - r) (j - 1)| ≤
                      ((capM : ℝ) / 1000) * bhTemplate (n - 1 - r) (j - 1) := by
                    rcases eq_or_lt_of_le hj2 with rfl | hj3
                    · simp only [capM]; exact hprev_cap1 (n - 1 - r) (by omega) (by omega)
                    · have hne2 : (j == 2) = false := by rw [beq_eq_false_iff_ne]; omega
                      simp only [capM, hne2]
                      exact hprev_cap2 (n - 1 - r) (j - 1) (by omega) (by omega) (by omega)
                  exact (mul_le_mul hb1 hb2 (abs_nonneg _)
                    (mul_nonneg (by norm_num) (bhTemplate_pos le_rfl (by omega)).le)).trans_eq
                    (by ring)
                have h1 := (div_le_div_of_nonneg_right hsum_le h2j_pos.le).trans_eq
                  (mul_div_assoc _ _ _)
                have h2 := h1.trans (mul_le_mul_of_nonneg_left
                  (bhSm_rest_le (by omega) hj2 hjn1) (by positivity))
                refine h2.trans ?_
                have hden : 0 < (n - 3) * S * (j - 1) * 1000 :=
                  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
                    (by omega)
                refine le_trans (le_of_eq ?_)
                  (div_le_div_of_nonneg_right (div_le_natCeilDiv _ hden) (by norm_num))
                push_cast; rw [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 1 ≤ j)]
                push_cast
                change ((2400 : ℝ) / 1000) * ((capM : ℝ) / 1000) *
                  ((3 : ℝ) / ((n : ℝ) - 3) * (1 / ((S : ℝ) * ((j : ℝ) - 1)))) = _
                generalize hdn : (n : ℝ) - 3 = dn
                generalize hdj : (j : ℝ) - 1 = dj
                have hdn_ne : dn ≠ 0 := by rw [← hdn]; linarith
                have hdj_ne : dj ≠ 0 := by rw [← hdj]; linarith
                field_simp [hdn_ne, hS_pos.ne', hdj_ne]; ring
              · have hsum_le :
                    ∑ r ∈ Finset.Icc 2 (n - j), |p r 1| * |p (n - r) j| ≤
                    ((2400 : ℝ) / 1000) * ((1950 : ℝ) / 1000) *
                      ∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - r) j := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun r hr ↦ ?_
                  rw [Finset.mem_Icc] at hr
                  exact (mul_le_mul (hprev_cap1 r (by omega) (by omega))
                    (hprev_cap2 (n - r) j hj2 (by omega) (by omega))
                    (abs_nonneg _)
                    (mul_nonneg (by norm_num) (bhTemplate_pos le_rfl (by omega)).le)).trans_eq
                    (by ring)
                have h1 := (div_le_div_of_nonneg_right hsum_le h2j_pos.le).trans_eq
                  (mul_div_assoc _ _ _)
                have h2 := h1.trans (mul_le_mul_of_nonneg_left
                  (bhSp_rest_le (by omega) hj2 hjn1) (by positivity))
                refine h2.trans ?_
                have hden : 0 < 32 * (n - 2) * S * (j - 1) * 1000 :=
                  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
                    (by omega)
                refine le_trans (le_of_eq ?_)
                  (div_le_div_of_nonneg_right (div_le_natCeilDiv _ hden) (by norm_num))
                push_cast; rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ j)]
                push_cast
                change ((2400 : ℝ) / 1000) * ((1950 : ℝ) / 1000) *
                  ((45 / 32 : ℝ) / ((n : ℝ) - 2) * (1 / ((S : ℝ) * ((j : ℝ) - 1)))) = _
                generalize hdn : (n : ℝ) - 2 = dn
                generalize hdj : (j : ℝ) - 1 = dj
                have hdn_ne : dn ≠ 0 := by rw [← hdn]; linarith
                have hdj_ne : dj ≠ 0 := by rw [← hdj]; linarith
                field_simp [hdn_ne, hS_pos.ne', hdj_ne]; ring
            · have hempty : Finset.Icc 2 (n - j) = ∅ := Finset.Icc_eq_empty (by omega)
              simp [hm2, hempty]
          have hstep_j :
              (natCeilDiv (4 * m * (S - 1) * (j - 1) * bhHi n (j + 1) +
                  (2 * j - 3) * (S - 1) * j * bhHi (n - 1) (j - 1))
                  (S * (2 * S - 3) * (j - 1)) : ℝ) +
                (natCeilDiv (bhHi (n - 2) (j - 1)) (2 * S * (j - 1)) : ℝ) +
                (natCeilDiv (bhHi (n - 1) j) (2 * S * (j - 1)) : ℝ) +
                ((if 2 ≤ m then
                  natCeilDiv (3 * 2400 * (if j == 2 then 2400 else 1950))
                    ((n - 3) * S * (j - 1) * 1000) else 0 : ℕ) : ℝ) +
                ((if 2 ≤ m then
                  natCeilDiv (45 * 2400 * 1950) (32 * (n - 2) * S * (j - 1) * 1000)
                  else 0 : ℕ) : ℝ) ≤ (bhHi n j : ℝ) := by
            have h0 := Nat.cast_le (α := ℝ).mpr
              (hstep.2.2 j (Finset.mem_Icc.mpr ⟨hj2, hjn1⟩))
            unfold bhHiStepInt at h0
            dsimp only at h0
            rwa [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add] at h0
          rw [← div_le_iff₀ ht_pos]
          linarith [htri, hw_part, hsm1_part, hsp1_part, hrest_parts, hstep_j]
      intro j hj
      rw [Finset.mem_Icc] at hj
      rcases eq_or_lt_of_le hj.1 with rfl | hj2
      · have hrec := bhSeq_one_rec_ge3 hp11 hone (by omega : 3 ≤ n)
        have ht1_pos : 0 < bhTemplate n 1 := bhTemplate_pos le_rfl hn1
        have h2t1_pos : 0 < 2 * bhTemplate n 1 := mul_pos zero_lt_two ht1_pos
        have hn_ge : (8 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn8
        have habs_lhs : 2 * |p n 1| ≤
            4 * |p n 2| + 2 * |p (n - 1) 1| +
              ∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - r) 1| := by
          have hl : |2 * p n 1| = 2 * |p n 1| := by rw [abs_mul, abs_of_pos zero_lt_two]
          have h4p : |4 * p n 2| = 4 * |p n 2| := by rw [abs_mul, abs_of_pos zero_lt_four]
          have h2p : |2 * p (n - 1) 1| = 2 * |p (n - 1) 1| := by
            rw [abs_mul, abs_of_pos zero_lt_two]
          have hs_abs :
              |∑ r ∈ Finset.Icc 2 (n - 2), p r 1 * p (n - r) 1| ≤
                ∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - r) 1| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)
          rw [← hl, hrec]
          linarith [abs_add_le (4 * p n 2 + 2 * p (n - 1) 1)
            (∑ r ∈ Finset.Icc 2 (n - 2), p r 1 * p (n - r) 1),
            abs_add_le (4 * p n 2) (2 * p (n - 1) 1), h4p, h2p, hs_abs]
        have hdiv := div_le_div_of_nonneg_right habs_lhs h2t1_pos.le
        have hrat := bhJ1_ratios_eq (n := n) (by omega)
        have hb_n2 := hge2 2 le_rfl (by omega)
        have hb_prev := ih_n (n - 1) (by omega) (by omega) (by omega) 1
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have ht_21 :
            (4 * |p n 2|) / (2 * bhTemplate n 1) ≤
              (natCeilDiv ((8 * n ^ 2 - 16 * n + 8) * bhHi n 2)
                (8 * n ^ 2 - 14 * n + 5) : ℝ) / 1000 := by
          have h1 : (4 * |p n 2|) / (2 * bhTemplate n 1) ≤
              ((2 * bhTemplate n 2) / bhTemplate n 1) * ((bhHi n 2 : ℝ) / 1000) :=
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb_n2 zero_le_four)
              h2t1_pos.le).trans_eq (by ring)
          rw [hrat.1] at h1
          refine h1.trans ?_
          have hden : 0 < 8 * n ^ 2 - 14 * n + 5 := by nlinarith
          refine le_trans (le_of_eq ?_)
            (div_le_div_of_nonneg_right (div_le_natCeilDiv _ hden) (by norm_num))
          have hc1 : ((8 * n ^ 2 - 16 * n : ℕ) : ℝ) = 8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) := by
            rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
          have hc2 : ((8 * n ^ 2 - 14 * n : ℕ) : ℝ) = 8 * (n : ℝ) ^ 2 - 14 * (n : ℝ) := by
            rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
          push_cast; rw [hc1, hc2]; ring
        have ht_n1 :
            (2 * |p (n - 1) 1|) / (2 * bhTemplate n 1) ≤
              (natCeilDiv (16 * (n - 1) * (2 * n - 3) * bhHi (n - 1) 1)
                ((2 * n - 1) * (4 * n - 5) * (4 * n - 7)) : ℝ) / 1000 := by
          have h1 : (2 * |p (n - 1) 1|) / (2 * bhTemplate n 1) ≤
              2 * (bhTemplate (n - 1) 1 / (2 * bhTemplate n 1)) *
                ((bhHi (n - 1) 1 : ℝ) / 1000) :=
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb_prev zero_le_two)
              h2t1_pos.le).trans_eq (by ring)
          rw [hrat.2] at h1
          refine h1.trans ?_
          have hden : 0 < (2 * n - 1) * (4 * n - 5) * (4 * n - 7) :=
            Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
          refine le_trans (le_of_eq ?_)
            (div_le_div_of_nonneg_right (div_le_natCeilDiv _ hden) (by norm_num))
          push_cast
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 3 ≤ 2 * n),
            Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub (by omega : 5 ≤ 4 * n),
            Nat.cast_sub (by omega : 7 ≤ 4 * n)]
          push_cast; ring
        have ht_int :
            (∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - r) 1|) / (2 * bhTemplate n 1) ≤
              (natCeilDiv (2400 * 2400) ((n - 1) * (n - 2) * 1000) : ℝ) / 1000 := by
          have hsum_le :
              ∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - r) 1| ≤
                ((2400 : ℝ) / 1000) ^ 2 *
                  ∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - r) 1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun r hr ↦ ?_
            rw [Finset.mem_Icc] at hr
            exact (mul_le_mul (hprev_cap1 r (by omega) (by omega))
              (hprev_cap1 (n - r) (by omega) (by omega)) (abs_nonneg _)
              (mul_nonneg (by norm_num) (bhTemplate_pos le_rfl (by omega)).le)).trans_eq (by ring)
          have h1 := (div_le_div_of_nonneg_right hsum_le h2t1_pos.le).trans_eq
            (mul_div_assoc _ _ _)
          have h2 := h1.trans (mul_le_mul_of_nonneg_left (bhS1_int_le (by omega)) (by positivity))
          refine h2.trans ?_
          have hden : 0 < (n - 1) * (n - 2) * 1000 :=
            Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
          refine le_trans (le_of_eq ?_)
            (div_le_div_of_nonneg_right (div_le_natCeilDiv _ hden) (by norm_num))
          push_cast
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
          push_cast
          generalize hd1 : (n : ℝ) - 1 = d1
          generalize hd2 : (n : ℝ) - 2 = d2
          have hd1_ne : d1 ≠ 0 := by rw [← hd1]; linarith
          have hd2_ne : d2 ≠ 0 := by rw [← hd2]; linarith
          field_simp [hd1_ne, hd2_ne]; ring
        have hstep_1 := Nat.cast_le (α := ℝ).mpr hstep.2.1
        unfold bhHiStepOne at hstep_1
        dsimp only at hstep_1
        rw [Nat.cast_add, Nat.cast_add] at hstep_1
        have hl_eq : (2 * |p n 1|) / (2 * bhTemplate n 1) = |p n 1| / bhTemplate n 1 := by
          field_simp [ht1_pos.ne']
        have hr_eq :
            (4 * |p n 2| + 2 * |p (n - 1) 1| +
              ∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - r) 1|) / (2 * bhTemplate n 1) =
            (4 * |p n 2|) / (2 * bhTemplate n 1) +
              (2 * |p (n - 1) 1|) / (2 * bhTemplate n 1) +
              (∑ r ∈ Finset.Icc 2 (n - 2), |p r 1| * |p (n - r) 1|) /
                (2 * bhTemplate n 1) := by ring
        rw [hl_eq, hr_eq] at hdiv
        rw [← div_le_iff₀ ht1_pos]
        linarith [hdiv, ht_21, ht_n1, ht_int, hstep_1]
      · exact hge2 j hj2 hj.2

/-- Packaged finite-regime majorant bounds (`1 ≤ n ≤ 44`) and `n = 44` barrier initialization. -/
theorem bhSeq_bounds_le44
    (hp11 : p 1 1 = 1 / 2)
    (hdiag : ∀ {n : ℕ}, 2 ≤ n → 2 * (n : ℝ) * p n n = (2 * (n : ℝ) - 3) * p (n - 1) (n - 1))
    (hint : ∀ {n j : ℕ}, 2 ≤ j → j ≤ n - 1 →
      2 * (j : ℝ) * p n j =
        ((j + 1 : ℕ) : ℝ) ^ 2 * p n (j + 1) + (2 * (j : ℝ) - 3) * p (n - 1) (j - 1) -
          (∑ r ∈ Finset.Icc 1 (n - j), p r 1 * p (n - 1 - r) (j - 1)) +
          ∑ r ∈ Finset.Icc 1 (n - j), p r 1 * p (n - r) j)
    (hone : ∀ {n : ℕ}, 2 ≤ n →
      2 * p n 1 = 4 * p n 2 + p (n - 1) 1 + ∑ r ∈ Finset.Icc 1 (n - 1), p r 1 * p (n - r) 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hn44 : n ≤ 44) :
    (|p n 1| ≤ (18 / 5 : ℝ) * bhTemplate n 1) ∧
      (∀ j ∈ Finset.Icc 2 n, |p n j| ≤ 3 * bhTemplate n j) ∧
      (44 ≤ n → ∀ j ∈ Finset.Icc 2 n,
        |p n j| ≤ (1 + (9 / 10 : ℝ) * bhError n j) * bhTemplate n j) := by
  have hle := p_abs_le_le44 hp11 hdiag hint hone hn1 hn44
  have hb := bhHi_spec_caps.1 n (Finset.mem_Icc.mpr ⟨hn1, hn44⟩)
  refine ⟨?_, fun j hj ↦ ?_, fun hge44 j hj ↦ ?_⟩
  · have h1 := hle 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)
    have hc : (bhHi n 1 : ℝ) / 1000 ≤ 18 / 5 := by
      have : (bhHi n 1 : ℝ) ≤ 2400 := Nat.cast_le.mpr hb.1; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hc (bhTemplate_pos le_rfl hn1).le)
  · have hj_mem := hj; rw [Finset.mem_Icc] at hj
    have h1 := hle j (Finset.mem_Icc.mpr ⟨by omega, hj.2⟩)
    have hc : (bhHi n j : ℝ) / 1000 ≤ 3 := by
      have : (bhHi n j : ℝ) ≤ 1950 := Nat.cast_le.mpr (hb.2 j hj_mem); linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hc (bhTemplate_pos (by omega) hj.2).le)
  · have hn_eq : n = 44 := by omega
    subst hn_eq
    have hj_mem := hj; rw [Finset.mem_Icc] at hj
    exact (hle j (Finset.mem_Icc.mpr ⟨by omega, hj.2⟩)).trans
      (mul_le_mul_of_nonneg_right (bhHi_44_le_bar hj.1 hj.2)
        (bhTemplate_pos (by omega) hj.2).le)

end SeqBounds

end Papers.arxiv_2509_14763

end
