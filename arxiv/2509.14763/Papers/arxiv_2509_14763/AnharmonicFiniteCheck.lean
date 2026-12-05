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

public import Papers.arxiv_2509_14763.AnharmonicAsymptotics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Integer Certificate (`1 ≤ n ≤ 35`) for Section 3 (`arXiv:2509.14763`)

Exact-integer check for `1 ≤ n ≤ 4` and pure-`ℕ` interval-arithmetic table (`B = 10000`) for
`5 ≤ n ≤ 35`, closing the finite base regime and `n = 35` Lyapunov barrier initialization for the
sign-normalized Bender–Wu recurrence.
-/

public section

noncomputable section

open Finset
open scoped Real

namespace Papers.arxiv_2509_14763

private def aoTempNum (n k : ℕ) : ℕ :=
  (4 * n).factorial * (3 * n - k).factorial * (k - 1).factorial

private def aoTempDen (n k : ℕ) : ℕ :=
  16 ^ n * 3 ^ (2 * n - k) * (2 * n - 1).factorial * (n.factorial) ^ 2 *
    (2 * n - k).factorial * (2 * k).factorial

private theorem aoTemplate_eq_num_div_den {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ 2 * n) :
    aoTemplate n k = (aoTempNum n k : ℝ) / (aoTempDen n k : ℝ) := by
  rw [aoTemplate_eq hn hk1 hk2, aoPrefactor_def, aoDenom_def]
  unfold aoTempNum aoTempDen
  have hp64 : (64 : ℝ) ^ n = (16 : ℝ) ^ n * (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hp23 : (2 / 3 : ℝ) ^ (2 * n - k) = (2 : ℝ) ^ (2 * n - k) / (3 : ℝ) ^ (2 * n - k) :=
    div_pow 2 3 _
  have hp2 : (2 : ℝ) ^ (2 * n - k) * (2 : ℝ) ^ k = (4 : ℝ) ^ n := by
    rw [← pow_add, show 2 * n - k + k = 2 * n by omega, pow_mul]; norm_num
  rw [hp64, hp23]
  have hp16_ne : (16 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp4_ne : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp3_ne : (3 : ℝ) ^ (2 * n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf1 : ((2 * n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((2 * n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf5 : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hp16_ne, hp4_ne, hp3_ne, hp2k_ne, hf1, hf2, hf3, hf4, hf5]
  exact hp2

private def aoPosInt4List : List (List ℕ) :=
  [[0],
   [0, 1769472, 294912],
   [0, 6193152, 1142784, 159744, 9216],
   [0, 49102848, 8957952, 1248768, 108288, 6528, 192],
   [0, 569272320, 102371328, 14178048, 1324080, 93984, 4792, 168, 3]]

private def aoLoList : List (List ℕ) :=
  [[0],
   [0, 7500, 10000],
   [0, 5400, 6642, 9285, 10000],
   [0, 5560, 6492, 7918, 8545, 9659, 10000],
   [0, 6058, 6848, 7903, 8267, 8802, 9215, 9800, 10000],
   [0, 2338, 4938, 6696, 7338, 7927, 8357, 8802, 9210, 9671, 10000],
   [0, 2890, 4757, 6016, 6826, 7434, 7851, 8237, 8584, 8936, 9281, 9653, 10000],
   [0, 3742, 5198, 6203, 6761, 7221, 7602, 7933, 8225, 8508, 8785, 9069, 9359, 9669, 10000],
   [0, 4524, 5723, 6571, 6957, 7285, 7558, 7811, 8049, 8276, 8497, 8720, 8946, 9182, 9426,
    9693, 10000],
   [0, 5180, 6202, 6941, 7214, 7450, 7641, 7824, 8000, 8174, 8349, 8522, 8700, 8883, 9072,
    9272, 9484, 9718, 10000],
   [0, 5719, 6609, 7265, 7464, 7638, 7773, 7906, 8034, 8162, 8293, 8427, 8565, 8707, 8855,
    9010, 9173, 9346, 9533, 9741, 10000],
   [0, 6158, 6947, 7537, 7685, 7815, 7914, 8010, 8103, 8199, 8297, 8399, 8505, 8615, 8731,
    8851, 8978, 9112, 9253, 9407, 9574, 9762, 10000],
   [0, 6514, 7222, 7759, 7870, 7971, 8044, 8116, 8185, 8257, 8331, 8409, 8491, 8577, 8667,
    8761, 8859, 8964, 9076, 9193, 9320, 9458, 9609, 9780, 10000],
   [0, 6806, 7448, 7940, 8025, 8105, 8160, 8215, 8268, 8324, 8381, 8442, 8504, 8571, 8642,
    8716, 8793, 8876, 8963, 9056, 9156, 9262, 9376, 9502, 9639, 9797, 10000],
   [0, 7045, 7633, 8088, 8154, 8218, 8262, 8306, 8347, 8392, 8437, 8484, 8534, 8587, 8642,
    8700, 8762, 8827, 8896, 8970, 9049, 9133, 9224, 9320, 9425, 9539, 9665, 9812, 10000],
   [0, 7252, 7793, 8215, 8266, 8318, 8353, 8388, 8421, 8456, 8492, 8530, 8570, 8611, 8655,
    8703, 8751, 8804, 8859, 8918, 8982, 9049, 9121, 9198, 9281, 9370, 9466, 9570, 9687, 9824,
    10000],
   [0, 7428, 7930, 8322, 8362, 8404, 8432, 8460, 8488, 8516, 8546, 8577, 8609, 8643, 8678,
    8717, 8756, 8799, 8843, 8890, 8942, 8996, 9054, 9116, 9182, 9253, 9330, 9413, 9501, 9598,
    9707, 9835, 10000],
   [0, 7578, 8045, 8413, 8444, 8480, 8503, 8526, 8548, 8572, 8596, 8621, 8648, 8675, 8704,
    8735, 8767, 8803, 8839, 8878, 8920, 8964, 9011, 9061, 9116, 9174, 9235, 9301, 9373, 9449,
    9532, 9623, 9725, 9845, 10000],
   [0, 7707, 8144, 8491, 8516, 8545, 8563, 8583, 8603, 8622, 8642, 8663, 8685, 8708, 8733,
    8758, 8786, 8814, 8844, 8876, 8911, 8947, 8985, 9026, 9071, 9118, 9169, 9224, 9281, 9344,
    9410, 9482, 9559, 9644, 9740, 9854, 10000],
   [0, 7820, 8230, 8557, 8576, 8602, 8617, 8633, 8649, 8666, 8684, 8701, 8719, 8739, 8760,
    8781, 8804, 8828, 8854, 8881, 8909, 8940, 8972, 9007, 9044, 9082, 9124, 9168, 9216, 9267,
    9322, 9381, 9442, 9510, 9583, 9664, 9755, 9863, 10000],
   [0, 7918, 8306, 8617, 8631, 8652, 8664, 8678, 8693, 8707, 8721, 8737, 8753, 8771, 8788,
    8807, 8826, 8846, 8867, 8891, 8915, 8941, 8968, 8997, 9028, 9060, 9094, 9130, 9169, 9212,
    9257, 9306, 9359, 9414, 9471, 9536, 9605, 9680, 9767, 9870, 10000],
   [0, 8009, 8375, 8669, 8679, 8697, 8709, 8721, 8732, 8744, 8757, 8770, 8785, 8800, 8815,
    8831, 8847, 8864, 8883, 8903, 8923, 8945, 8968, 8993, 9019, 9046, 9074, 9105, 9138, 9173,
    9211, 9252, 9295, 9341, 9391, 9442, 9498, 9558, 9623, 9695, 9778, 9876, 10000],
   [0, 8084, 8431, 8712, 8719, 8734, 8744, 8754, 8765, 8777, 8788, 8800, 8813, 8826, 8840,
    8853, 8868, 8884, 8900, 8916, 8933, 8951, 8971, 8993, 9015, 9039, 9064, 9090, 9118, 9147,
    9179, 9213, 9250, 9288, 9329, 9372, 9418, 9467, 9520, 9577, 9639, 9708, 9788, 9882, 10000],
   [0, 8156, 8486, 8752, 8758, 8772, 8780, 8789, 8798, 8807, 8818, 8829, 8840, 8851, 8863,
    8875, 8888, 8901, 8916, 8930, 8945, 8961, 8978, 8997, 9016, 9036, 9057, 9080, 9104, 9129,
    9155, 9184, 9215, 9249, 9283, 9319, 9358, 9399, 9443, 9490, 9540, 9594, 9654, 9720, 9796,
    9887, 10000],
   [0, 8218, 8534, 8789, 8793, 8805, 8812, 8819, 8827, 8836, 8844, 8855, 8865, 8875, 8885,
    8895, 8906, 8918, 8930, 8943, 8957, 8972, 8987, 9003, 9019, 9037, 9054, 9073, 9094, 9116,
    9139, 9163, 9189, 9218, 9247, 9279, 9312, 9346, 9384, 9423, 9465, 9510, 9559, 9611, 9668,
    9732, 9804, 9892, 10000],
   [0, 8276, 8576, 8820, 8822, 8832, 8838, 8845, 8853, 8860, 8868, 8876, 8885, 8895, 8904,
    8913, 8923, 8934, 8944, 8956, 8969, 8981, 8995, 9009, 9023, 9038, 9054, 9071, 9088, 9107,
    9127, 9148, 9171, 9195, 9221, 9248, 9276, 9306, 9338, 9373, 9409, 9446, 9486, 9530, 9576,
    9626, 9681, 9742, 9811, 9896, 10000],
   [0, 8320, 8609, 8844, 8844, 8853, 8858, 8865, 8873, 8881, 8888, 8896, 8904, 8913, 8922,
    8931, 8941, 8950, 8960, 8970, 8981, 8993, 9005, 9016, 9028, 9041, 9055, 9070, 9085, 9102,
    9119, 9138, 9157, 9178, 9202, 9226, 9252, 9278, 9305, 9334, 9364, 9397, 9431, 9467, 9505,
    9548, 9592, 9640, 9693, 9751, 9818, 9900, 10000],
   [0, 8367, 8644, 8870, 8870, 8878, 8883, 8889, 8895, 8902, 8909, 8916, 8924, 8931, 8939,
    8947, 8956, 8965, 8973, 8982, 8991, 9001, 9011, 9022, 9033, 9045, 9057, 9071, 9084, 9099,
    9115, 9132, 9150, 9169, 9189, 9210, 9233, 9255, 9279, 9304, 9331, 9358, 9387, 9418, 9451,
    9485, 9522, 9563, 9606, 9653, 9703, 9759, 9824, 9903, 10000],
   [0, 8407, 8673, 8890, 8889, 8896, 8901, 8907, 8913, 8919, 8926, 8933, 8940, 8947, 8954,
    8962, 8969, 8977, 8984, 8992, 9001, 9010, 9020, 9030, 9040, 9051, 9062, 9074, 9086, 9099,
    9113, 9129, 9145, 9162, 9180, 9198, 9218, 9238, 9259, 9281, 9304, 9328, 9354, 9380, 9408,
    9438, 9469, 9502, 9538, 9577, 9619, 9664, 9713, 9766, 9829, 9906, 10000],
   [0, 8446, 8702, 8912, 8910, 8917, 8920, 8925, 8931, 8937, 8943, 8949, 8955, 8961, 8968,
    8976, 8982, 8988, 8995, 9003, 9011, 9020, 9029, 9038, 9047, 9056, 9067, 9078, 9090, 9102,
    9114, 9127, 9142, 9157, 9174, 9191, 9208, 9225, 9244, 9263, 9283, 9304, 9326, 9349, 9374,
    9399, 9426, 9455, 9485, 9517, 9553, 9590, 9630, 9674, 9721, 9772, 9833, 9909, 10000],
   [0, 8480, 8727, 8930, 8927, 8932, 8935, 8940, 8946, 8952, 8957, 8963, 8969, 8975, 8982,
    8987, 8993, 8999, 9006, 9013, 9021, 9029, 9037, 9046, 9055, 9064, 9074, 9085, 9095, 9105,
    9117, 9128, 9141, 9155, 9170, 9185, 9201, 9216, 9232, 9249, 9267, 9286, 9305, 9325, 9347,
    9369, 9392, 9417, 9443, 9471, 9500, 9531, 9565, 9601, 9640, 9683, 9728, 9778, 9838, 9911,
    10000],
   [0, 8511, 8749, 8945, 8942, 8948, 8951, 8955, 8959, 8965, 8970, 8976, 8982, 8988, 8994,
    8999, 9004, 9009, 9016, 9023, 9031, 9038, 9046, 9054, 9062, 9071, 9080, 9089, 9099, 9108,
    9118, 9129, 9141, 9154, 9167, 9180, 9194, 9209, 9223, 9238, 9253, 9270, 9287, 9305, 9324,
    9344, 9365, 9387, 9409, 9433, 9458, 9485, 9513, 9544, 9577, 9612, 9650, 9691, 9735, 9784,
    9842, 9913, 10000],
   [0, 8543, 8772, 8962, 8958, 8963, 8967, 8971, 8975, 8979, 8984, 8989, 8994, 8999, 9005,
    9010, 9015, 9020, 9027, 9034, 9042, 9049, 9056, 9064, 9071, 9078, 9086, 9094, 9103, 9112,
    9122, 9132, 9143, 9155, 9166, 9178, 9190, 9202, 9215, 9229, 9243, 9258, 9273, 9289, 9305,
    9323, 9342, 9362, 9382, 9402, 9424, 9447, 9472, 9497, 9525, 9556, 9588, 9622, 9658, 9698,
    9741, 9789, 9845, 9915, 10000],
   [0, 8572, 8794, 8977, 8974, 8979, 8981, 8985, 8989, 8993, 8998, 9003, 9007, 9012, 9017,
    9022, 9027, 9033, 9039, 9046, 9052, 9059, 9066, 9073, 9079, 9086, 9094, 9101, 9109, 9117,
    9126, 9135, 9145, 9156, 9166, 9176, 9187, 9198, 9210, 9222, 9235, 9248, 9262, 9276, 9291,
    9306, 9322, 9340, 9358, 9377, 9396, 9416, 9437, 9460, 9485, 9510, 9537, 9567, 9598, 9631,
    9666, 9705, 9747, 9794, 9849, 9917, 10000],
   [0, 8597, 8813, 8990, 8985, 8989, 8992, 8996, 9000, 9004, 9009, 9013, 9017, 9022, 9027,
    9032, 9038, 9044, 9050, 9057, 9063, 9069, 9075, 9081, 9087, 9093, 9100, 9107, 9114, 9122,
    9130, 9138, 9147, 9157, 9167, 9176, 9186, 9196, 9207, 9218, 9229, 9241, 9253, 9266, 9280,
    9293, 9307, 9322, 9338, 9356, 9373, 9391, 9409, 9429, 9450, 9472, 9496, 9521, 9548, 9577,
    9608, 9639, 9673, 9711, 9753, 9798, 9852, 9919, 10000],
   [0, 8623, 8831, 9003, 8998, 9002, 9005, 9009, 9013, 9017, 9022, 9025, 9030, 9035, 9039,
    9044, 9050, 9055, 9062, 9067, 9072, 9077, 9082, 9088, 9094, 9099, 9105, 9112, 9119, 9127,
    9135, 9143, 9152, 9160, 9168, 9177, 9186, 9195, 9205, 9214, 9225, 9236, 9247, 9258, 9270,
    9283, 9296, 9309, 9323, 9338, 9353, 9369, 9386, 9403, 9421, 9441, 9462, 9484, 9507, 9532,
    9558, 9586, 9617, 9647, 9680, 9717, 9758, 9802, 9855, 9920, 10000]]

private def aoHiList : List (List ℕ) :=
  [[0],
   [0, 7500, 10000],
   [0, 5400, 6643, 9286, 10000],
   [0, 5561, 6493, 7919, 8546, 9660, 10000],
   [0, 6059, 6849, 7904, 8268, 8803, 9216, 9800, 10000],
   [0, 7495, 7772, 8419, 8549, 8798, 8989, 9259, 9529, 9869, 10000],
   [0, 8182, 8429, 8990, 8953, 9036, 9095, 9205, 9332, 9502, 9691, 9908, 10000],
   [0, 8657, 8878, 9371, 9296, 9311, 9294, 9318, 9360, 9432, 9525, 9646, 9784, 9932, 10000],
   [0, 8998, 9197, 9634, 9544, 9528, 9484, 9469, 9465, 9483, 9518, 9573, 9646, 9738, 9842,
    9948, 10000],
   [0, 9241, 9422, 9814, 9719, 9688, 9635, 9603, 9580, 9571, 9574, 9592, 9624, 9669, 9728,
    9800, 9881, 9959, 10000],
   [0, 9416, 9581, 9935, 9840, 9802, 9747, 9709, 9678, 9658, 9647, 9645, 9653, 9671, 9699,
    9737, 9785, 9844, 9907, 9968, 10000],
   [0, 9542, 9693, 10016, 9924, 9883, 9830, 9792, 9759, 9734, 9716, 9704, 9699, 9702, 9712,
    9729, 9754, 9787, 9827, 9875, 9926, 9974, 10000],
   [0, 9636, 9775, 10071, 9982, 9941, 9891, 9854, 9822, 9796, 9775, 9759, 9748, 9742, 9742,
    9747, 9758, 9774, 9796, 9825, 9859, 9899, 9941, 9979, 10000],
   [0, 9708, 9837, 10110, 10025, 9984, 9937, 9902, 9871, 9846, 9825, 9807, 9793, 9783, 9777,
    9775, 9777, 9783, 9794, 9809, 9830, 9855, 9884, 9917, 9952, 9983, 10000],
   [0, 9762, 9882, 10135, 10054, 10015, 9971, 9938, 9910, 9886, 9866, 9848, 9833, 9821, 9812,
    9806, 9803, 9803, 9807, 9814, 9824, 9838, 9857, 9878, 9903, 9931, 9961, 9986, 10000],
   [0, 9806, 9918, 10154, 10077, 10039, 9998, 9967, 9940, 9918, 9899, 9882, 9868, 9855, 9844,
    9836, 9830, 9826, 9825, 9826, 9831, 9838, 9848, 9861, 9878, 9897, 9918, 9942, 9968, 9989,
    10000],
   [0, 9841, 9946, 10167, 10094, 10058, 10020, 9991, 9966, 9945, 9927, 9910, 9896, 9884, 9873,
    9863, 9856, 9850, 9846, 9844, 9845, 9847, 9852, 9859, 9869, 9881, 9895, 9912, 9931, 9952,
    9974, 9992, 10000],
   [0, 9870, 9969, 10176, 10106, 10071, 10036, 10009, 9986, 9966, 9948, 9933, 9920, 9908, 9898,
    9888, 9880, 9873, 9868, 9864, 9862, 9861, 9863, 9865, 9870, 9877, 9886, 9897, 9910, 9925,
    9942, 9960, 9978, 9994, 10000],
   [0, 9894, 9988, 10183, 10117, 10084, 10051, 10026, 10004, 9986, 9969, 9955, 9942, 9930,
    9919, 9910, 9902, 9894, 9888, 9883, 9879, 9877, 9876, 9876, 9878, 9881, 9886, 9892, 9901,
    9911, 9922, 9936, 9950, 9966, 9982, 9996, 10000],
   [0, 9915, 10004, 10189, 10126, 10093, 10062, 10038, 10018, 10001, 9986, 9972, 9959, 9948,
    9938, 9929, 9920, 9913, 9907, 9901, 9897, 9894, 9891, 9889, 9888, 9889, 9891, 9894, 9899,
    9905, 9914, 9923, 9933, 9945, 9958, 9972, 9986, 9997, 10000],
   [0, 9935, 10019, 10194, 10134, 10103, 10073, 10051, 10032, 10016, 10002, 9989, 9977, 9966,
    9957, 9948, 9940, 9932, 9925, 9919, 9913, 9909, 9906, 9903, 9901, 9899, 9899, 9900, 9902,
    9905, 9910, 9916, 9924, 9933, 9942, 9953, 9965, 9977, 9989, 9999, 10000],
   [0, 9951, 10031, 10198, 10140, 10110, 10082, 10061, 10043, 10028, 10014, 10002, 9991, 9981,
    9972, 9963, 9955, 9948, 9941, 9935, 9929, 9924, 9919, 9916, 9913, 9911, 9909, 9908, 9908,
    9910, 9912, 9915, 9920, 9926, 9933, 9942, 9950, 9960, 9971, 9981, 9992, 10000, 10000],
   [0, 9963, 10040, 10199, 10143, 10115, 10089, 10069, 10052, 10038, 10025, 10014, 10004, 9994,
    9985, 9977, 9970, 9962, 9955, 9949, 9943, 9938, 9933, 9929, 9925, 9923, 9921, 9919, 9917,
    9918, 9918, 9919, 9922, 9925, 9930, 9935, 9942, 9950, 9957, 9967, 9976, 9985, 9995, 10002,
    10000],
   [0, 9978, 10051, 10203, 10150, 10123, 10098, 10079, 10063, 10049, 10037, 10026, 10016,
    10007, 9998, 9990, 9983, 9976, 9969, 9963, 9957, 9952, 9947, 9942, 9938, 9935, 9932, 9929,
    9927, 9926, 9926, 9926, 9926, 9927, 9930, 9933, 9938, 9943, 9950, 9957, 9963, 9972, 9980,
    9989, 9997, 10003, 10000],
   [0, 9991, 10061, 10206, 10154, 10127, 10103, 10085, 10070, 10057, 10045, 10035, 10025,
    10016, 10008, 10001, 9994, 9987, 9981, 9975, 9969, 9964, 9959, 9954, 9949, 9945, 9942,
    9940, 9938, 9936, 9935, 9934, 9934, 9934, 9934, 9935, 9938, 9941, 9946, 9951, 9957, 9963,
    9969, 9977, 9984, 9992, 9999, 10003, 10000],
   [0, 10002, 10070, 10209, 10159, 10134, 10112, 10094, 10079, 10066, 10055, 10045, 10036,
    10027, 10019, 10011, 10004, 9997, 9991, 9985, 9979, 9974, 9969, 9965, 9960, 9956, 9953,
    9951, 9948, 9946, 9944, 9943, 9941, 9940, 9940, 9940, 9941, 9943, 9945, 9948, 9953, 9957,
    9963, 9968, 9974, 9981, 9987, 9995, 10001, 10004, 10000],
   [0, 10008, 10073, 10207, 10160, 10135, 10114, 10097, 10083, 10071, 10061, 10052, 10043,
    10035, 10027, 10019, 10013, 10007, 10001, 9995, 9990, 9985, 9980, 9976, 9971, 9967, 9963,
    9960, 9957, 9955, 9952, 9950, 9949, 9948, 9947, 9946, 9946, 9947, 9948, 9949, 9952, 9955,
    9959, 9964, 9969, 9974, 9979, 9985, 9991, 9998, 10002, 10005, 10000],
   [0, 10017, 10080, 10209, 10163, 10139, 10118, 10103, 10090, 10079, 10069, 10060, 10051,
    10043, 10036, 10029, 10022, 10016, 10010, 10005, 10000, 9995, 9991, 9986, 9981, 9977, 9972,
    9969, 9966, 9964, 9961, 9959, 9957, 9955, 9955, 9954, 9953, 9952, 9951, 9952, 9953, 9955,
    9958, 9961, 9965, 9970, 9974, 9978, 9983, 9989, 9994, 10000, 10004, 10006, 10000],
   [0, 10026, 10086, 10210, 10166, 10143, 10123, 10108, 10095, 10084, 10074, 10066, 10058,
    10050, 10043, 10036, 10030, 10024, 10018, 10013, 10008, 10003, 9998, 9994, 9990, 9986,
    9983, 9979, 9975, 9973, 9970, 9967, 9965, 9963, 9961, 9960, 9960, 9959, 9958, 9957, 9957,
    9958, 9959, 9961, 9964, 9967, 9971, 9974, 9978, 9983, 9987, 9993, 9997, 10002, 10005,
    10007, 10000],
   [0, 10034, 10092, 10212, 10169, 10147, 10128, 10113, 10100, 10089, 10080, 10071, 10063,
    10056, 10049, 10043, 10037, 10031, 10026, 10021, 10016, 10012, 10008, 10003, 9999, 9995,
    9991, 9987, 9984, 9981, 9978, 9976, 9973, 9971, 9969, 9967, 9965, 9965, 9964, 9963, 9962,
    9962, 9962, 9963, 9965, 9967, 9970, 9973, 9976, 9979, 9983, 9987, 9991, 9996, 9999, 10004,
    10006, 10007, 10000],
   [0, 10039, 10095, 10211, 10169, 10148, 10129, 10115, 10104, 10094, 10085, 10076, 10069,
    10062, 10055, 10049, 10043, 10038, 10033, 10028, 10023, 10019, 10015, 10011, 10007, 10003,
    9999, 9995, 9992, 9989, 9986, 9984, 9982, 9979, 9976, 9974, 9973, 9971, 9970, 9969, 9968,
    9968, 9967, 9967, 9967, 9968, 9970, 9972, 9975, 9978, 9980, 9984, 9987, 9991, 9994, 9999,
    10001, 10006, 10008, 10007, 10000],
   [0, 10048, 10102, 10214, 10173, 10152, 10134, 10120, 10109, 10099, 10090, 10082, 10074,
    10067, 10061, 10056, 10050, 10045, 10040, 10035, 10030, 10026, 10022, 10018, 10014, 10011,
    10007, 10003, 10000, 9997, 9994, 9991, 9989, 9987, 9984, 9982, 9980, 9979, 9977, 9975,
    9974, 9973, 9972, 9972, 9971, 9972, 9973, 9974, 9975, 9977, 9980, 9982, 9984, 9987, 9991,
    9994, 9997, 10001, 10003, 10007, 10009, 10007, 10000],
   [0, 10052, 10105, 10213, 10174, 10153, 10136, 10123, 10112, 10103, 10095, 10087, 10080,
    10073, 10067, 10061, 10056, 10051, 10046, 10041, 10037, 10033, 10029, 10025, 10021, 10017,
    10014, 10011, 10008, 10006, 10003, 10000, 9997, 9995, 9992, 9989, 9987, 9985, 9983, 9981,
    9980, 9978, 9978, 9977, 9976, 9976, 9976, 9977, 9977, 9978, 9979, 9982, 9984, 9986, 9988,
    9992, 9995, 9997, 10000, 10004, 10005, 10008, 10010, 10008, 10000],
   [0, 10060, 10111, 10216, 10178, 10158, 10141, 10128, 10117, 10108, 10100, 10093, 10086,
    10080, 10074, 10069, 10064, 10059, 10055, 10050, 10045, 10040, 10037, 10033, 10029, 10026,
    10022, 10019, 10017, 10014, 10011, 10008, 10005, 10002, 9999, 9997, 9994, 9991, 9989, 9988,
    9986, 9984, 9983, 9982, 9982, 9981, 9981, 9981, 9981, 9981, 9981, 9982, 9983, 9986, 9987,
    9989, 9992, 9995, 9998, 10000, 10003, 10006, 10007, 10010, 10011, 10009, 10000],
   [0, 10064, 10114, 10216, 10179, 10160, 10144, 10132, 10121, 10112, 10104, 10097, 10090,
    10084, 10079, 10074, 10069, 10064, 10060, 10056, 10052, 10048, 10044, 10040, 10037, 10033,
    10030, 10027, 10024, 10021, 10018, 10015, 10012, 10009, 10006, 10003, 10001, 9999, 9997,
    9994, 9993, 9991, 9990, 9988, 9987, 9987, 9986, 9985, 9985, 9985, 9985, 9985, 9985, 9986,
    9987, 9990, 9991, 9993, 9996, 9998, 10000, 10003, 10005, 10007, 10009, 10011, 10012, 10010,
    10000],
   [0, 10072, 10120, 10219, 10183, 10164, 10148, 10136, 10126, 10118, 10110, 10103, 10096,
    10091, 10085, 10080, 10075, 10071, 10067, 10063, 10059, 10055, 10051, 10047, 10043, 10040,
    10037, 10034, 10031, 10028, 10025, 10022, 10019, 10016, 10013, 10010, 10007, 10005, 10003,
    10001, 9999, 9997, 9995, 9994, 9993, 9992, 9992, 9991, 9990, 9989, 9988, 9988, 9988, 9989,
    9989, 9990, 9992, 9994, 9995, 9996, 9999, 10001, 10003, 10005, 10008, 10009, 10011, 10012,
    10013, 10010, 10000]]

private def aoPosInt4 (n k : ℕ) : ℕ :=
  (aoPosInt4List.getD n []).getD k 0

private def aoLo (n k : ℕ) : ℕ :=
  (aoLoList.getD n []).getD k 0

private def aoHi (n k : ℕ) : ℕ :=
  (aoHiList.getD n []).getD k 0

private theorem aoPosInt4_spec :
    aoPosInt4 1 1 = 1769472 ∧
    (∀ n ∈ Finset.Icc 1 4, 16 ^ n * n.factorial * aoPosInt4 n (2 * n) = 4718592) ∧
    (∀ n ∈ Finset.Icc 2 4, ∀ k ∈ Finset.Icc 1 (2 * n - 1),
      4718592 * (8 * k * aoPosInt4 n k) +
          8 * (∑ i ∈ Finset.Icc 1 (n - 1), aoPosInt4 i 1 * aoPosInt4 (n - i) k) =
        4718592 * (4 * (2 * k + 2) * (2 * k + 1) * aoPosInt4 n (k + 1) +
          (if 3 ≤ k then aoPosInt4 (n - 1) (k - 2) else 0))) := by
  decide

private theorem aoBase4_spec :
    ∀ n ∈ Finset.Icc 1 4, ∀ k ∈ Finset.Icc 1 (2 * n),
      aoLo n k * 4718592 * aoTempNum n k ≤ 10000 * aoPosInt4 n k * aoTempDen n k ∧
      10000 * aoPosInt4 n k * aoTempDen n k ≤ aoHi n k * 4718592 * aoTempNum n k := by
  decide

private def aoHiStepNat (n k : ℕ) : ℕ :=
  let S := 3 * n - k
  let u1 := natCeilDiv (3 * (2 * n - k) * aoHi n (k + 1)) (2 * S)
  let u2 := if 3 ≤ k then
    natCeilDiv (2 * n * (n - 1) * (2 * k - 1) * (2 * k - 3) * aoHi (n - 1) (k - 2))
      ((4 * n - 1) * (4 * n - 3) * S * (k - 2)) else 0
  u1 + u2

private def aoLoStepNat (n k : ℕ) : ℕ :=
  let S := 3 * n - k
  let d1 := (3 * (2 * n - k) * aoLo n (k + 1)) / (2 * S)
  let d2 := if 3 ≤ k then
    (2 * n * (n - 1) * (2 * k - 1) * (2 * k - 3) * aoLo (n - 1) (k - 2)) /
      ((4 * n - 1) * (4 * n - 3) * S * (k - 2)) else 0
  let c1 := if k ≤ 2 * n - 2 then
    natCeilDiv (27 * n * (n - 1) * (2 * n - k) * (2 * n - k - 1) * aoHi (n - 1) k)
      (2 * k * (4 * n - 1) * (4 * n - 3) * S * (S - 1) * (S - 2)) else 0
  let cn1 := if k ≤ 2 then natCeilDiv (9 * aoHi (n - 1) 1) (8 * S * k) else 0
  let cmid := natCeilDiv (2 * 10300 * 10300) (10000 * (n - 1) * (n - 2) * k)
  d1 + d2 - c1 - cn1 - cmid

private lemma aoStep_1a :
    ∀ n ∈ Finset.Icc 5 20, aoLo n (2 * n) = 10000 ∧ aoHi n (2 * n) = 10000 ∧
      (∀ k ∈ Finset.Icc 1 (min (2 * n - 1) 20),
        aoHiStepNat n k ≤ aoHi n k ∧ aoLo n k ≤ aoLoStepNat n k) ∧
      (∀ k ∈ Finset.Icc 21 (2 * n - 1),
        aoHiStepNat n k ≤ aoHi n k ∧ aoLo n k ≤ aoLoStepNat n k) := by decide

private lemma aoStep_1b :
    ∀ n ∈ Finset.Icc 21 35, aoLo n (2 * n) = 10000 ∧ aoHi n (2 * n) = 10000 ∧
      (∀ k ∈ Finset.Icc 1 18, aoHiStepNat n k ≤ aoHi n k ∧ aoLo n k ≤ aoLoStepNat n k) ∧
      (∀ k ∈ Finset.Icc 19 36, aoHiStepNat n k ≤ aoHi n k ∧ aoLo n k ≤ aoLoStepNat n k) ∧
      (∀ k ∈ Finset.Icc 37 (min (2 * n - 1) 54),
        aoHiStepNat n k ≤ aoHi n k ∧ aoLo n k ≤ aoLoStepNat n k) ∧
      (∀ k ∈ Finset.Icc 55 (2 * n - 1),
        aoHiStepNat n k ≤ aoHi n k ∧ aoLo n k ≤ aoLoStepNat n k) := by decide

private lemma aoStep_2a :
    ∀ n ∈ Finset.Icc 1 20,
      (∀ k ∈ Finset.Icc 1 (min (2 * n) 20),
        1 ≤ aoLo n k ∧ aoLo n k ≤ 10000 ∧ aoHi n k ≤ 10300) ∧
      (∀ k ∈ Finset.Icc 21 (2 * n),
        1 ≤ aoLo n k ∧ aoLo n k ≤ 10000 ∧ aoHi n k ≤ 10300) := by decide

private lemma aoStep_2b :
    ∀ n ∈ Finset.Icc 21 35,
      (∀ k ∈ Finset.Icc 1 18, 1 ≤ aoLo n k ∧ aoLo n k ≤ 10000 ∧ aoHi n k ≤ 10300) ∧
      (∀ k ∈ Finset.Icc 19 36, 1 ≤ aoLo n k ∧ aoLo n k ≤ 10000 ∧ aoHi n k ≤ 10300) ∧
      (∀ k ∈ Finset.Icc 37 (min (2 * n) 54),
        1 ≤ aoLo n k ∧ aoLo n k ≤ 10000 ∧ aoHi n k ≤ 10300) ∧
      (∀ k ∈ Finset.Icc 55 (2 * n),
        1 ≤ aoLo n k ∧ aoLo n k ≤ 10000 ∧ aoHi n k ≤ 10300) := by decide

private lemma aoStep_3a :
    ∀ k ∈ Finset.Icc 1 18,
      (5 * (10000 - aoLo 35 k) * (105 - k)) ^ 4 ≤ 80000 ^ 4 * (70 - k) ^ 3 ∧
      ((aoHi 35 k - 10000) * (105 - k)) ^ 4 ≤ 10000 ^ 4 * (70 - k) ^ 3 := by decide

private lemma aoStep_3b :
    ∀ k ∈ Finset.Icc 19 36,
      (5 * (10000 - aoLo 35 k) * (105 - k)) ^ 4 ≤ 80000 ^ 4 * (70 - k) ^ 3 ∧
      ((aoHi 35 k - 10000) * (105 - k)) ^ 4 ≤ 10000 ^ 4 * (70 - k) ^ 3 := by decide

private lemma aoStep_3c :
    ∀ k ∈ Finset.Icc 37 54,
      (5 * (10000 - aoLo 35 k) * (105 - k)) ^ 4 ≤ 80000 ^ 4 * (70 - k) ^ 3 ∧
      ((aoHi 35 k - 10000) * (105 - k)) ^ 4 ≤ 10000 ^ 4 * (70 - k) ^ 3 := by decide

private lemma aoStep_3d :
    ∀ k ∈ Finset.Icc 55 69,
      (5 * (10000 - aoLo 35 k) * (105 - k)) ^ 4 ≤ 80000 ^ 4 * (70 - k) ^ 3 ∧
      ((aoHi 35 k - 10000) * (105 - k)) ^ 4 ≤ 10000 ^ 4 * (70 - k) ^ 3 := by decide

private theorem aoStep_spec :
    (∀ n ∈ Finset.Icc 5 35,
      aoLo n (2 * n) = 10000 ∧ aoHi n (2 * n) = 10000 ∧
      ∀ k ∈ Finset.Icc 1 (2 * n - 1),
        aoHiStepNat n k ≤ aoHi n k ∧ aoLo n k ≤ aoLoStepNat n k) ∧
    (∀ n ∈ Finset.Icc 1 35, ∀ k ∈ Finset.Icc 1 (2 * n),
      1 ≤ aoLo n k ∧ aoLo n k ≤ 10000 ∧ aoHi n k ≤ 10300) ∧
    (∀ k ∈ Finset.Icc 1 69,
      (5 * (10000 - aoLo 35 k) * (105 - k)) ^ 4 ≤ 80000 ^ 4 * (70 - k) ^ 3 ∧
      ((aoHi 35 k - 10000) * (105 - k)) ^ 4 ≤ 10000 ^ 4 * (70 - k) ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_Icc] at hn
    by_cases hn20 : n ≤ 20
    · obtain ⟨h1, h2, hk1, hk2⟩ := aoStep_1a n (Finset.mem_Icc.mpr ⟨hn.1, hn20⟩)
      refine ⟨h1, h2, fun k hk ↦ ?_⟩
      rw [Finset.mem_Icc] at hk
      by_cases h20 : k ≤ 20
      · exact hk1 k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)
      · exact hk2 k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)
    · obtain ⟨h1, h2, hk1, hk2, hk3, hk4⟩ := aoStep_1b n (Finset.mem_Icc.mpr ⟨by omega, hn.2⟩)
      refine ⟨h1, h2, fun k hk ↦ ?_⟩
      rw [Finset.mem_Icc] at hk
      by_cases h18 : k ≤ 18
      · exact hk1 k (Finset.mem_Icc.mpr ⟨hk.1, h18⟩)
      · by_cases h36 : k ≤ 36
        · exact hk2 k (Finset.mem_Icc.mpr ⟨by omega, h36⟩)
        · by_cases h54 : k ≤ 54
          · exact hk3 k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          · exact hk4 k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)
  · intro n hn k hk
    rw [Finset.mem_Icc] at hn hk
    by_cases hn20 : n ≤ 20
    · obtain ⟨hk1, hk2⟩ := aoStep_2a n (Finset.mem_Icc.mpr ⟨hn.1, hn20⟩)
      by_cases h20 : k ≤ 20
      · exact hk1 k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)
      · exact hk2 k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)
    · obtain ⟨hk1, hk2, hk3, hk4⟩ := aoStep_2b n (Finset.mem_Icc.mpr ⟨by omega, hn.2⟩)
      by_cases h18 : k ≤ 18
      · exact hk1 k (Finset.mem_Icc.mpr ⟨hk.1, h18⟩)
      · by_cases h36 : k ≤ 36
        · exact hk2 k (Finset.mem_Icc.mpr ⟨by omega, h36⟩)
        · by_cases h54 : k ≤ 54
          · exact hk3 k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          · exact hk4 k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases h18 : k ≤ 18
    · exact aoStep_3a k (Finset.mem_Icc.mpr ⟨hk.1, h18⟩)
    · by_cases h36 : k ≤ 36
      · exact aoStep_3b k (Finset.mem_Icc.mpr ⟨by omega, h36⟩)
      · by_cases h54 : k ≤ 54
        · exact aoStep_3c k (Finset.mem_Icc.mpr ⟨by omega, h54⟩)
        · exact aoStep_3d k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)

private lemma sub_three_le_iff {a b1 b2 b3 x : ℕ} (hx : 1 ≤ x)
    (h : x ≤ a - b1 - b2 - b3) : x + b1 + b2 + b3 ≤ a := by omega

private lemma aoTemplate_one_le_mul_two_fin {n : ℕ} (hn : 2 ≤ n) :
    aoTemplate n 1 ≤ (20 / 3 : ℝ) * aoTemplate n 2 := by
  have hw := aoWeight₁_eq (n := n) (k := 1) (by omega) le_rfl (by omega)
  rw [aoWeight₁_def] at hw
  have htn1_pos : 0 < aoTemplate n 1 := aoTemplate_pos (by omega) le_rfl (by omega)
  have hS_pos : (0 : ℝ) < ((3 * n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw' : (6 * aoTemplate n 2) / aoTemplate n 1 =
      (3 * ((2 * n - 1 : ℕ) : ℝ)) / (2 * ((3 * n - 1 : ℕ) : ℝ)) := by
    rw [← hw]; push_cast; field_simp [htn1_pos.ne']; ring
  have hge : (9 / 10 : ℝ) ≤ (3 * ((2 * n - 1 : ℕ) : ℝ)) / (2 * ((3 * n - 1 : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (mul_pos zero_lt_two hS_pos)]
    have hnat : 18 * (3 * n - 1) ≤ 30 * (2 * n - 1) := by omega
    have hnat_r : (18 : ℝ) * ((3 * n - 1 : ℕ) : ℝ) ≤ 30 * ((2 * n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [← hw'] at hge
  have hmul := (le_div_iff₀ htn1_pos).mp hge
  linarith

private lemma nat_floor_div_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

section SeqBounds

variable {p : ℕ → ℕ → ℝ}

private theorem aoPosInt4_eq
    (htop : ∀ {n : ℕ}, 1 ≤ n → p n (2 * n) = 1 / ((16 : ℝ) ^ n * (n.factorial : ℝ)))
    (hgt : ∀ {n k : ℕ}, 2 * n < k → p n k = 0)
    (hp11 : p 1 1 = 3 / 8)
    (hrec : ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k → k ≤ 2 * n - 1 →
      2 * (k : ℝ) * p n k =
        ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * p n (k + 1) +
          (if 3 ≤ k then (1 / 4 : ℝ) * p (n - 1) (k - 2) else 0) -
          2 * ∑ i ∈ Finset.Icc 1 (n - 1), p i 1 * p (n - i) k)
    {n k : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) (hk1 : 1 ≤ k) :
    p n k = (aoPosInt4 n k : ℝ) / 4718592 := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases hk2n : k ≤ 2 * n
    · rcases eq_or_lt_of_le hn1 with rfl | hn2
      · rcases eq_or_lt_of_le hk1 with rfl | hk2
        · rw [hp11, aoPosInt4_spec.1]; norm_num
        · have hk_eq : k = 2 := by omega
          subst hk_eq
          have ht := htop le_rfl
          have hs := aoPosInt4_spec.2.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          simp only [pow_one, Nat.factorial_one, mul_one] at ht hs
          have hs_r : (16 : ℝ) * (aoPosInt4 1 2 : ℝ) = 4718592 := by exact_mod_cast hs
          rw [ht]; linarith
      · obtain ⟨d, hd⟩ : ∃ d, k = 2 * n - d := ⟨2 * n - k, by omega⟩
        rw [hd] at hk1 ⊢
        clear hk2n hd k
        induction d with
        | zero =>
          rw [Nat.sub_zero, htop (by omega)]
          have hs := aoPosInt4_spec.2.1 n (Finset.mem_Icc.mpr ⟨hn1, hn4⟩)
          have hs_r : ((16 : ℝ) ^ n * (n.factorial : ℝ)) * (aoPosInt4 n (2 * n) : ℝ) = 4718592 := by
            exact_mod_cast hs
          have hden_ne : (16 : ℝ) ^ n * (n.factorial : ℝ) ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ (by norm_num))
              (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          rw [div_eq_div_iff hden_ne (by norm_num)]
          linarith
        | succ d ih_d =>
          set k := 2 * n - (d + 1)
          have hk_pos : 1 ≤ k := hk1
          have hk_ub : k ≤ 2 * n - 1 := by omega
          have hnext : p n (k + 1) = (aoPosInt4 n (k + 1) : ℝ) / 4718592 := by
            rw [show k + 1 = 2 * n - d by omega]
            exact ih_d (by omega)
          have hr := hrec hn2 hk_pos hk_ub
          have hs := aoPosInt4_spec.2.2 n (Finset.mem_Icc.mpr ⟨hn2, hn4⟩) k
            (Finset.mem_Icc.mpr ⟨hk_pos, hk_ub⟩)
          have hs_r :
              4718592 * (8 * (k : ℝ) * (aoPosInt4 n k : ℝ)) +
                  8 * (∑ i ∈ Finset.Icc 1 (n - 1),
                    (aoPosInt4 i 1 : ℝ) * (aoPosInt4 (n - i) k : ℝ)) =
                4718592 * (4 * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) *
                  (aoPosInt4 n (k + 1) : ℝ) +
                  (if 3 ≤ k then (aoPosInt4 (n - 1) (k - 2) : ℝ) else 0)) := by
            have hc := congrArg (Nat.cast (R := ℝ)) hs
            push_cast at hc
            simpa only [apply_ite (Nat.cast (R := ℝ)), Nat.cast_zero] using hc
          have ht2 : (if 3 ≤ k then (1 / 4 : ℝ) * p (n - 1) (k - 2) else 0) =
              (if 3 ≤ k then (aoPosInt4 (n - 1) (k - 2) : ℝ) else 0) / (4 * 4718592) := by
            split_ifs with h3
            · rw [ih (n - 1) (by omega) (by omega) (by omega) (by omega)]; ring
            · ring
          have hconv :
              ∑ i ∈ Finset.Icc 1 (n - 1), p i 1 * p (n - i) k =
                (∑ i ∈ Finset.Icc 1 (n - 1),
                  (aoPosInt4 i 1 : ℝ) * (aoPosInt4 (n - i) k : ℝ)) / (4718592 * 4718592) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_Icc] at hi
            rw [ih i (by omega) hi.1 (by omega) le_rfl,
              ih (n - i) (by omega) (by omega) (by omega) hk_pos]
            ring
          rw [hnext, ht2, hconv] at hr
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hgoal_mul :
              2 * (k : ℝ) * p n k = 2 * (k : ℝ) * ((aoPosInt4 n k : ℝ) / 4718592) := by
            linarith
          exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hk_ne) hgoal_mul
    · have hzero : aoPosInt4 n k = 0 := by
        unfold aoPosInt4
        rcases n with _ | _ | _ | _ | _ | n5
        · omega
        · have : 3 ≤ k := by omega
          match k with | 0 | 1 | 2 => omega | k' + 3 => rfl
        · have : 5 ≤ k := by omega
          match k with | 0 | 1 | 2 | 3 | 4 => omega | k' + 5 => rfl
        · have : 7 ≤ k := by omega
          match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega | k' + 7 => rfl
        · have : 9 ≤ k := by omega
          match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => omega | k' + 9 => rfl
        · omega
      rw [hgt (by omega), hzero, Nat.cast_zero, zero_div]

private theorem aoLo_aoHi_bounds_le35
    (htop : ∀ {n : ℕ}, 1 ≤ n → p n (2 * n) = 1 / ((16 : ℝ) ^ n * (n.factorial : ℝ)))
    (hgt : ∀ {n k : ℕ}, 2 * n < k → p n k = 0)
    (hp11 : p 1 1 = 3 / 8)
    (hrec : ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k → k ≤ 2 * n - 1 →
      2 * (k : ℝ) * p n k =
        ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * p n (k + 1) +
          (if 3 ≤ k then (1 / 4 : ℝ) * p (n - 1) (k - 2) else 0) -
          2 * ∑ i ∈ Finset.Icc 1 (n - 1), p i 1 * p (n - i) k)
    {n : ℕ} (hn1 : 1 ≤ n) (hn35 : n ≤ 35) :
    ∀ k ∈ Finset.Icc 1 (2 * n),
      ((aoLo n k : ℝ) / 10000) * aoTemplate n k ≤ p n k ∧
        p n k ≤ ((aoHi n k : ℝ) / 10000) * aoTemplate n k := by
  induction n using Nat.strongRecOn with
  | ind n ih_n =>
    by_cases hn4 : n ≤ 4
    · intro k hk
      have hk_mem := hk; rw [Finset.mem_Icc] at hk
      rw [aoPosInt4_eq htop hgt hp11 hrec hn1 hn4 hk.1,
        aoTemplate_eq_num_div_den hn1 hk.1 hk.2]
      have hb := aoBase4_spec n (Finset.mem_Icc.mpr ⟨hn1, hn4⟩) k hk_mem
      have hden_pos : (0 : ℝ) < (aoTempDen n k : ℝ) := by
        unfold aoTempDen; positivity
      have hb1 : (aoLo n k : ℝ) * 4718592 * (aoTempNum n k : ℝ) ≤
          10000 * (aoPosInt4 n k : ℝ) * (aoTempDen n k : ℝ) := by exact_mod_cast hb.1
      have hb2 : 10000 * (aoPosInt4 n k : ℝ) * (aoTempDen n k : ℝ) ≤
          (aoHi n k : ℝ) * 4718592 * (aoTempNum n k : ℝ) := by exact_mod_cast hb.2
      refine ⟨?_, ?_⟩
      · rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      · rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
    · have hn5 : 5 ≤ n := by omega
      have hstep := aoStep_spec.1 n (Finset.mem_Icc.mpr ⟨hn5, hn35⟩)
      have hprev_nn : ∀ r, 1 ≤ r → r < n → ∀ j, 1 ≤ j → 0 ≤ p r j := by
        intro r hr1 hrlt j hj1
        by_cases hj2r : j ≤ 2 * r
        · exact (mul_nonneg (by positivity) (aoTemplate_nonneg r j)).trans
            (ih_n r hrlt hr1 (by omega) j (Finset.mem_Icc.mpr ⟨hj1, hj2r⟩)).1
        · rw [hgt (by omega)]
      have hprev_cap : ∀ r, 1 ≤ r → r < n → ∀ j, 1 ≤ j →
          p r j ≤ (10300 / 10000 : ℝ) * aoTemplate r j := by
        intro r hr1 hrlt j hj1
        by_cases hj2r : j ≤ 2 * r
        · have hj_mem := Finset.mem_Icc.mpr ⟨hj1, hj2r⟩
          have hu := (ih_n r hrlt hr1 (by omega) j hj_mem).2
          have hcap := (aoStep_spec.2.1 r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩) j hj_mem).2.2
          have hc : (aoHi r j : ℝ) / 10000 ≤ 10300 / 10000 := by
            have : (aoHi r j : ℝ) ≤ 10300 := Nat.cast_le.mpr hcap; linarith
          exact hu.trans (mul_le_mul_of_nonneg_right hc (aoTemplate_nonneg r j))
        · rw [hgt (by omega), aoTemplate_of_gt (by omega), mul_zero]
      suffices hback : ∀ d ≤ 2 * n - 1,
          ((aoLo n (2 * n - d) : ℝ) / 10000) * aoTemplate n (2 * n - d) ≤ p n (2 * n - d) ∧
            p n (2 * n - d) ≤ ((aoHi n (2 * n - d) : ℝ) / 10000) * aoTemplate n (2 * n - d) by
        intro k hk
        rw [Finset.mem_Icc] at hk
        simpa [show 2 * n - (2 * n - k) = k by omega] using hback (2 * n - k) (by omega)
      intro d hd
      induction d with
      | zero =>
        simp only [Nat.sub_zero, hstep.1, hstep.2.1]
        rw [htop hn1, aoTemplate_top hn1]
        norm_num
      | succ d ih_d =>
        set k := 2 * n - (d + 1)
        have hk1 : 1 ≤ k := by omega
        have hk_ub : k ≤ 2 * n - 1 := by omega
        have hnext :
            ((aoLo n (k + 1) : ℝ) / 10000) * aoTemplate n (k + 1) ≤ p n (k + 1) ∧
              p n (k + 1) ≤ ((aoHi n (k + 1) : ℝ) / 10000) * aoTemplate n (k + 1) := by
          rw [show k + 1 = 2 * n - d by omega]
          exact ih_d (by omega)
        have htn_pos : 0 < aoTemplate n k := aoTemplate_pos hn1 hk1 (by omega)
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have h2kt_pos : 0 < 2 * (k : ℝ) * aoTemplate n k := mul_pos (by positivity) htn_pos
        have hr := hrec (by omega) hk1 hk_ub
        have hdiv_eq :
            p n k / aoTemplate n k =
              aoWeight₁ n k * (p n (k + 1) / aoTemplate n (k + 1)) +
                (if 3 ≤ k then aoWeight₂ n k * (p (n - 1) (k - 2) / aoTemplate (n - 1) (k - 2))
                 else 0) -
                (∑ i ∈ Finset.Icc 1 (n - 1), p i 1 * p (n - i) k) /
                  ((k : ℝ) * aoTemplate n k) := by
          have ht1_ne : aoTemplate n (k + 1) ≠ 0 :=
            (aoTemplate_pos hn1 (by omega) (by omega)).ne'
          have h1 : (((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * p n (k + 1)) /
              (2 * (k : ℝ) * aoTemplate n k) =
              aoWeight₁ n k * (p n (k + 1) / aoTemplate n (k + 1)) := by
            rw [aoWeight₁_def]
            field_simp [hk_pos.ne', htn_pos.ne', ht1_ne]
          have h2 : (if 3 ≤ k then (1 / 4 : ℝ) * p (n - 1) (k - 2) else 0) /
              (2 * (k : ℝ) * aoTemplate n k) =
              if 3 ≤ k then aoWeight₂ n k * (p (n - 1) (k - 2) / aoTemplate (n - 1) (k - 2))
              else 0 := by
            split_ifs with h3
            · rw [aoWeight₂_def]
              simp only [h3, ↓reduceIte]
              have ht2_ne : aoTemplate (n - 1) (k - 2) ≠ 0 :=
                (aoTemplate_pos (by omega) (by omega) (by omega)).ne'
              field_simp [hk_pos.ne', htn_pos.ne', ht2_ne]
            · simp
          have h3 : (2 * ∑ i ∈ Finset.Icc 1 (n - 1), p i 1 * p (n - i) k) /
              (2 * (k : ℝ) * aoTemplate n k) =
              (∑ i ∈ Finset.Icc 1 (n - 1), p i 1 * p (n - i) k) /
                ((k : ℝ) * aoTemplate n k) := by
            field_simp [hk_pos.ne', htn_pos.ne']
          have hl : (2 * (k : ℝ) * p n k) / (2 * (k : ℝ) * aoTemplate n k) =
              p n k / aoTemplate n k := by
            field_simp [hk_pos.ne', htn_pos.ne']
          have hcongr := congrArg (fun x ↦ x / (2 * (k : ℝ) * aoTemplate n k)) hr
          rw [hl, sub_div, add_div, h1, h2, h3] at hcongr
          exact hcongr
        have hconv_nn :
            0 ≤ (∑ i ∈ Finset.Icc 1 (n - 1), p i 1 * p (n - i) k) /
              ((k : ℝ) * aoTemplate n k) :=
          div_nonneg (Finset.sum_nonneg fun i hi ↦ by
            rw [Finset.mem_Icc] at hi
            exact mul_nonneg (hprev_nn i hi.1 (by omega) 1 le_rfl)
              (hprev_nn (n - i) (by omega) (by omega) k hk1))
            (mul_nonneg hk_pos.le htn_pos.le)
        set S := 3 * n - k
        have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
        have hw1_val := aoWeight₁_eq hn1 hk1 hk_ub
        have hstep_k := hstep.2.2 k (Finset.mem_Icc.mpr ⟨hk1, hk_ub⟩)
        refine ⟨?_, ?_⟩
        · -- Lower bound
          rw [← le_div_iff₀ htn_pos, hdiv_eq]
          have hd1_le :
              ((3 * (2 * n - k) * aoLo n (k + 1) / (2 * S) : ℕ) : ℝ) / 10000 ≤
                aoWeight₁ n k * (p n (k + 1) / aoTemplate n (k + 1)) := by
            have hr1 : (aoLo n (k + 1) : ℝ) / 10000 ≤ p n (k + 1) / aoTemplate n (k + 1) :=
              (le_div_iff₀ (aoTemplate_pos hn1 (by omega) (by omega))).mpr hnext.1
            have hm := mul_le_mul_of_nonneg_left hr1 (aoWeight₁_nonneg n k)
            refine le_trans ?_ hm
            rw [hw1_val]
            refine (div_le_div_of_nonneg_right
              (nat_floor_div_le _ (by omega : 0 < 2 * S)) (by norm_num)).trans_eq ?_
            push_cast; ring
          have hd2_le :
              ((if 3 ≤ k then
                  (2 * n * (n - 1) * (2 * k - 1) * (2 * k - 3) * aoLo (n - 1) (k - 2)) /
                    ((4 * n - 1) * (4 * n - 3) * S * (k - 2))
                else 0 : ℕ) : ℝ) / 10000 ≤
                if 3 ≤ k then aoWeight₂ n k * (p (n - 1) (k - 2) / aoTemplate (n - 1) (k - 2))
                else 0 := by
            split_ifs with h3
            · have hp_prev := (ih_n (n - 1) (by omega) (by omega) (by omega) (k - 2)
                (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
              have hr2 : (aoLo (n - 1) (k - 2) : ℝ) / 10000 ≤
                  p (n - 1) (k - 2) / aoTemplate (n - 1) (k - 2) :=
                (le_div_iff₀ (aoTemplate_pos (by omega) (by omega) (by omega))).mpr hp_prev
              have hm := mul_le_mul_of_nonneg_left hr2 (aoWeight₂_nonneg n k)
              refine le_trans ?_ hm
              rw [aoWeight₂_eq (by omega) h3 (by omega)]
              have hden_nat : 0 < (4 * n - 1) * (4 * n - 3) * S * (k - 2) :=
                Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
              refine (div_le_div_of_nonneg_right (nat_floor_div_le _ hden_nat)
                (by norm_num)).trans_eq ?_
              push_cast
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ 2 * k),
                Nat.cast_sub (by omega : 3 ≤ 2 * k), Nat.cast_sub (by omega : 1 ≤ 4 * n),
                Nat.cast_sub (by omega : 3 ≤ 4 * n), Nat.cast_sub (by omega : 2 ≤ k)]
              push_cast; ring
            · simp
          -- Split convolution sum into i = 1, i = n - 1, and 2 <= i <= n - 2
          have hIcc_split : Finset.Icc 1 (n - 1) =
              insert 1 (insert (n - 1) (Finset.Icc 2 (n - 2))) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hconv_split :
              (∑ i ∈ Finset.Icc 1 (n - 1), p i 1 * p (n - i) k) / ((k : ℝ) * aoTemplate n k) =
                (p 1 1 * p (n - 1) k) / ((k : ℝ) * aoTemplate n k) +
                  (p (n - 1) 1 * p 1 k) / ((k : ℝ) * aoTemplate n k) +
                  (∑ i ∈ Finset.Icc 2 (n - 2), p i 1 * p (n - i) k) /
                    ((k : ℝ) * aoTemplate n k) := by
            rw [hIcc_split, Finset.sum_insert (by simp; omega),
              Finset.sum_insert (by simp; omega), show n - (n - 1) = 1 by omega]
            ring
          have hc1_le :
              (p 1 1 * p (n - 1) k) / ((k : ℝ) * aoTemplate n k) ≤
                ((if k ≤ 2 * n - 2 then
                    natCeilDiv (27 * n * (n - 1) * (2 * n - k) * (2 * n - k - 1) * aoHi (n - 1) k)
                      (2 * k * (4 * n - 1) * (4 * n - 3) * S * (S - 1) * (S - 2))
                  else 0 : ℕ) : ℝ) / 10000 := by
            split_ifs with hk2n2
            · have hp_prev := (ih_n (n - 1) (by omega) (by omega) (by omega) k
                (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)).2
              rw [hp11]
              have h1 : ((3 / 8 : ℝ) * p (n - 1) k) / ((k : ℝ) * aoTemplate n k) ≤
                  ((3 / 8 : ℝ) * ((aoHi (n - 1) k : ℝ) / 10000) *
                    (aoTemplate (n - 1) k / aoTemplate n k)) / (k : ℝ) := by
                have hm := div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hp_prev (by norm_num : (0 : ℝ) ≤ 3 / 8))
                  (mul_nonneg hk_pos.le htn_pos.le)
                refine hm.trans_eq ?_
                field_simp [hk_pos.ne', htn_pos.ne']
              rw [aoTemplate_prev_div_eq (by omega) hk1 hk2n2] at h1
              refine h1.trans ?_
              have hden_nat : 0 < 2 * k * (4 * n - 1) * (4 * n - 3) * S * (S - 1) * (S - 2) :=
                Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
                  (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
              refine le_trans (le_of_eq ?_)
                (div_le_div_of_nonneg_right (div_le_natCeilDiv _ hden_nat) (by norm_num))
              dsimp only [S] at hS_pos ⊢
              push_cast
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ 4 * n),
                Nat.cast_sub (by omega : 3 ≤ 4 * n)]
              push_cast
              have hd1_ne : 4 * (n : ℝ) - 1 ≠ 0 := by
                have : (5 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn5; linarith
              have hd3_ne : 4 * (n : ℝ) - 3 ≠ 0 := by
                have : (5 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn5; linarith
              have hs1_ne : ((3 * n - k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hs2_ne : ((3 * n - k - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hk_pos.ne', hS_pos.ne', hs1_ne, hs2_ne, hd1_ne, hd3_ne]
              ring
            · rw [hgt (by omega : 2 * (n - 1) < k), mul_zero, zero_div]
              positivity
          have hcn1_le :
              (p (n - 1) 1 * p 1 k) / ((k : ℝ) * aoTemplate n k) ≤
                ((if k ≤ 2 then natCeilDiv (9 * aoHi (n - 1) 1) (8 * S * k)
                  else 0 : ℕ) : ℝ) / 10000 := by
            split_ifs with hle2
            · have hp_prev := (ih_n (n - 1) (by omega) (by omega) (by omega) 1
                (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).2
              have htn1_pos : 0 < aoTemplate n 1 := aoTemplate_pos (by omega) le_rfl (by omega)
              have hprev_mul : aoTemplate (n - 1) 1 ≤
                  ((9 / 4 : ℝ) / (S : ℝ)) * aoTemplate n 1 :=
                (div_le_iff₀ htn1_pos).mp
                  ((aoTemplate_prev_div_le (n := n) (k := 1) (by omega) le_rfl).trans
                    (div_le_div_of_nonneg_left (by norm_num) hS_pos
                      (Nat.cast_le.mpr (by omega : S ≤ 3 * n - 1))))
              have hhi_nn : (0 : ℝ) ≤ (aoHi (n - 1) 1 : ℝ) / 10000 := by positivity
              have hden_nat : 0 < 8 * S * k :=
                Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hk1
              rcases (by omega : k = 1 ∨ k = 2) with hk_eq | hk_eq
              · have hp_bound : p (n - 1) 1 * p 1 k ≤
                    ((aoHi (n - 1) 1 : ℝ) / 10000) * (((9 / 4 : ℝ) / (S : ℝ)) * aoTemplate n 1) *
                      (3 / 8 : ℝ) := by
                  rw [hk_eq, hp11]
                  exact mul_le_mul_of_nonneg_right
                    (hp_prev.trans (mul_le_mul_of_nonneg_left hprev_mul hhi_nn)) (by norm_num)
                have hdiv1 := (div_le_div_of_nonneg_right hp_bound
                  (mul_nonneg hk_pos.le htn_pos.le)).trans_eq
                  (show (((aoHi (n - 1) 1 : ℝ) / 10000) *
                      (((9 / 4 : ℝ) / (S : ℝ)) * aoTemplate n 1) * (3 / 8 : ℝ)) /
                      ((k : ℝ) * aoTemplate n k) =
                    ((27 * (aoHi (n - 1) 1 : ℝ)) / (32 * (S : ℝ) * (k : ℝ))) / 10000 by
                    rw [hk_eq, Nat.cast_one]
                    field_simp [htn1_pos.ne', hS_pos.ne']
                    ring)
                have hcmp : (27 * (aoHi (n - 1) 1 : ℝ)) / (32 * (S : ℝ) * (k : ℝ)) ≤
                    ((9 * aoHi (n - 1) 1 : ℕ) : ℝ) / ((8 * S * k : ℕ) : ℝ) := by
                  push_cast
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  have hnn : (0 : ℝ) ≤ (aoHi (n - 1) 1 : ℝ) * (S : ℝ) * (k : ℝ) := by positivity
                  linarith
                exact hdiv1.trans (div_le_div_of_nonneg_right
                  (hcmp.trans (div_le_natCeilDiv _ hden_nat)) (by norm_num))
              · have hp12 : p 1 2 = 1 / 16 := by
                  have h := htop (le_rfl : 1 ≤ 1); norm_num at h; exact h
                have htn2_pos : 0 < aoTemplate n 2 :=
                  aoTemplate_pos (by omega) (by omega) (by omega)
                have hprev2 : aoTemplate (n - 1) 1 ≤
                    ((15 : ℝ) / (S : ℝ)) * aoTemplate n 2 := by
                  have hm := mul_le_mul_of_nonneg_left
                    (aoTemplate_one_le_mul_two_fin (n := n) (by omega))
                    (div_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) hS_pos.le)
                  exact hprev_mul.trans (hm.trans_eq (by ring))
                have hp_bound : p (n - 1) 1 * p 1 k ≤
                    ((aoHi (n - 1) 1 : ℝ) / 10000) * (((15 : ℝ) / (S : ℝ)) * aoTemplate n 2) *
                      (1 / 16 : ℝ) := by
                  rw [hk_eq, hp12]
                  exact mul_le_mul_of_nonneg_right
                    (hp_prev.trans (mul_le_mul_of_nonneg_left hprev2 hhi_nn)) (by norm_num)
                have hdiv2 := (div_le_div_of_nonneg_right hp_bound
                  (mul_nonneg hk_pos.le htn_pos.le)).trans_eq
                  (show (((aoHi (n - 1) 1 : ℝ) / 10000) *
                      (((15 : ℝ) / (S : ℝ)) * aoTemplate n 2) * (1 / 16 : ℝ)) /
                      ((k : ℝ) * aoTemplate n k) =
                    ((15 * (aoHi (n - 1) 1 : ℝ)) / (16 * (S : ℝ) * (k : ℝ))) / 10000 by
                    rw [hk_eq]
                    field_simp [htn2_pos.ne', hS_pos.ne'])
                have hcmp : (15 * (aoHi (n - 1) 1 : ℝ)) / (16 * (S : ℝ) * (k : ℝ)) ≤
                    ((9 * aoHi (n - 1) 1 : ℕ) : ℝ) / ((8 * S * k : ℕ) : ℝ) := by
                  push_cast
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  have hnn : (0 : ℝ) ≤ (aoHi (n - 1) 1 : ℝ) * (S : ℝ) * (k : ℝ) := by positivity
                  linarith
                exact hdiv2.trans (div_le_div_of_nonneg_right
                  (hcmp.trans (div_le_natCeilDiv _ hden_nat)) (by norm_num))
            · rw [hgt (by omega : 2 * 1 < k), mul_zero, zero_div]
              positivity
          have hcmid_le :
              (∑ i ∈ Finset.Icc 2 (n - 2), p i 1 * p (n - i) k) / ((k : ℝ) * aoTemplate n k) ≤
                (natCeilDiv (2 * 10300 * 10300) (10000 * (n - 1) * (n - 2) * k) : ℝ) / 10000 := by
            have hsum_le :
                ∑ i ∈ Finset.Icc 2 (n - 2), p i 1 * p (n - i) k ≤
                  (10300 / 10000 : ℝ) ^ 2 *
                    ∑ i ∈ Finset.Icc 2 (n - 2), aoTemplate i 1 * aoTemplate (n - i) k := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [Finset.mem_Icc] at hi
              exact (mul_le_mul (hprev_cap i (by omega) (by omega) 1 le_rfl)
                (hprev_cap (n - i) (by omega) (by omega) k hk1)
                (hprev_nn (n - i) (by omega) (by omega) k hk1)
                (mul_nonneg (by norm_num) (aoTemplate_nonneg i 1))).trans_eq (by ring)
            have h1 := (div_le_div_of_nonneg_right hsum_le (mul_nonneg hk_pos.le htn_pos.le)).trans
              ((le_of_eq (mul_div_assoc _ _ _)).trans
                (mul_le_mul_of_nonneg_left (aoConv_interior_le (by omega) hk1 hk_ub)
                  (by positivity)))
            refine h1.trans ?_
            have hden_nat : 0 < 10000 * (n - 1) * (n - 2) * k :=
              Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hk1
            refine le_trans (le_of_eq ?_)
              (div_le_div_of_nonneg_right (div_le_natCeilDiv _ hden_nat) (by norm_num))
            push_cast
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
            push_cast
            have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
              have : (5 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn5; linarith
            have hn2_ne : (n : ℝ) - 2 ≠ 0 := by
              have : (5 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn5; linarith
            field_simp [hn1_ne, hn2_ne, hk_pos.ne']; ring
          have hlo_pos : 1 ≤ aoLo n k :=
            (aoStep_spec.2.1 n (Finset.mem_Icc.mpr ⟨hn1, hn35⟩) k
              (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)).1
          have hlo_nat := hstep_k.2
          unfold aoLoStepNat at hlo_nat
          change aoLo n k ≤
            (((3 * (2 * n - k) * aoLo n (k + 1)) / (2 * S) +
                (if 3 ≤ k then
                  (2 * n * (n - 1) * (2 * k - 1) * (2 * k - 3) * aoLo (n - 1) (k - 2)) /
                    ((4 * n - 1) * (4 * n - 3) * S * (k - 2)) else 0)) -
              (if k ≤ 2 * n - 2 then
                natCeilDiv (27 * n * (n - 1) * (2 * n - k) * (2 * n - k - 1) * aoHi (n - 1) k)
                  (2 * k * (4 * n - 1) * (4 * n - 3) * S * (S - 1) * (S - 2)) else 0) -
              (if k ≤ 2 then natCeilDiv (9 * aoHi (n - 1) 1) (8 * S * k) else 0) -
              natCeilDiv (2 * 10300 * 10300) (10000 * (n - 1) * (n - 2) * k)) at hlo_nat
          have hle_A := sub_three_le_iff hlo_pos hlo_nat
          have hcast_div := div_le_div_of_nonneg_right
            (Nat.cast_le (α := ℝ).mpr hle_A) (by norm_num : (0 : ℝ) ≤ 10000)
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            add_div, add_div, add_div, add_div] at hcast_div
          rw [hconv_split]
          linarith only [hd1_le, hd2_le, hc1_le, hcn1_le, hcmid_le, hcast_div]
        · -- Upper bound
          rw [← div_le_iff₀ htn_pos, hdiv_eq]
          have hu1_le :
              aoWeight₁ n k * (p n (k + 1) / aoTemplate n (k + 1)) ≤
                (natCeilDiv (3 * (2 * n - k) * aoHi n (k + 1)) (2 * S) : ℝ) / 10000 := by
            have hr1 : p n (k + 1) / aoTemplate n (k + 1) ≤ (aoHi n (k + 1) : ℝ) / 10000 :=
              (div_le_iff₀ (aoTemplate_pos hn1 (by omega) (by omega))).mpr hnext.2
            have hm := mul_le_mul_of_nonneg_left hr1 (aoWeight₁_nonneg n k)
            refine hm.trans ?_
            rw [hw1_val]
            refine le_trans (le_of_eq ?_)
              (div_le_div_of_nonneg_right (div_le_natCeilDiv _ (by omega : 0 < 2 * S))
                (by norm_num))
            push_cast; ring
          have hu2_le :
              (if 3 ≤ k then aoWeight₂ n k * (p (n - 1) (k - 2) / aoTemplate (n - 1) (k - 2))
               else 0) ≤
                ((if 3 ≤ k then
                    natCeilDiv (2 * n * (n - 1) * (2 * k - 1) * (2 * k - 3) *
                      aoHi (n - 1) (k - 2)) ((4 * n - 1) * (4 * n - 3) * S * (k - 2))
                  else 0 : ℕ) : ℝ) / 10000 := by
            split_ifs with h3
            · have hp_prev := (ih_n (n - 1) (by omega) (by omega) (by omega) (k - 2)
                (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
              have hr2 : p (n - 1) (k - 2) / aoTemplate (n - 1) (k - 2) ≤
                  (aoHi (n - 1) (k - 2) : ℝ) / 10000 :=
                (div_le_iff₀ (aoTemplate_pos (by omega) (by omega) (by omega))).mpr hp_prev
              have hm := mul_le_mul_of_nonneg_left hr2 (aoWeight₂_nonneg n k)
              refine hm.trans ?_
              rw [aoWeight₂_eq (by omega) h3 (by omega)]
              have hden_nat : 0 < (4 * n - 1) * (4 * n - 3) * S * (k - 2) :=
                Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
              refine le_trans (le_of_eq ?_)
                (div_le_div_of_nonneg_right (div_le_natCeilDiv _ hden_nat) (by norm_num))
              push_cast
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ 2 * k),
                Nat.cast_sub (by omega : 3 ≤ 2 * k), Nat.cast_sub (by omega : 1 ≤ 4 * n),
                Nat.cast_sub (by omega : 3 ≤ 4 * n), Nat.cast_sub (by omega : 2 ≤ k)]
              push_cast; ring
            · simp
          have hhi_nat := Nat.cast_le (α := ℝ).mpr hstep_k.1
          unfold aoHiStepNat at hhi_nat
          dsimp only at hhi_nat
          rw [Nat.cast_add] at hhi_nat
          linarith [hconv_nn, hu1_le, hu2_le, hhi_nat]

private theorem ao35_barrier_bounds {k : ℕ} (hk1 : 1 ≤ k) (hk70 : k ≤ 70) :
    1 - (2 / 5 : ℝ) * aoError 35 k ≤ (aoLo 35 k : ℝ) / 10000 ∧
      (aoHi 35 k : ℝ) / 10000 ≤ 1 + (1 / 4 : ℝ) * aoError 35 k := by
  rcases eq_or_lt_of_le hk70 with rfl | hk69
  · have hs := aoStep_spec.1 35 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hlo70 : aoLo 35 70 = 10000 := hs.1
    have hhi70 : aoHi 35 70 = 10000 := hs.2.1
    have herr70 : aoError 35 70 = 0 := aoError_top 35
    rw [hlo70, hhi70, herr70]
    norm_num
  · have hb := aoStep_spec.2.2 k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
    have hlo_le10 : aoLo 35 k ≤ 10000 :=
      (aoStep_spec.2.1 35 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) k
        (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)).2.1
    have herr := aoError_ge_first_term (n := 35) (k := k) (by omega) hk1 (by omega)
    have hS_pos : (0 : ℝ) < ((105 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show 2 * 35 - k = 70 - k by omega, show 3 * 35 - k = 105 - k by omega] at herr
    refine ⟨?_, ?_⟩
    · have hp :
          (5 * (10000 - (aoLo 35 k : ℝ)) * ((105 - k : ℕ) : ℝ)) / 80000 ≤ aoPow34 (70 - k) := by
        have hlo_r : (aoLo 35 k : ℝ) ≤ 10000 := Nat.cast_le.mpr hlo_le10
        rw [le_aoPow34_iff (div_nonneg (mul_nonneg (by linarith) hS_pos.le) (by norm_num)),
          div_pow, div_le_iff₀ (by norm_num)]
        have hc := Nat.cast_le (α := ℝ).mpr hb.1
        push_cast at hc
        rw [Nat.cast_sub hlo_le10] at hc
        push_cast at hc
        linarith
      have h1 : 1 - (aoLo 35 k : ℝ) / 10000 ≤
          (2 / 5 : ℝ) * ((4 * aoPow34 (70 - k)) / ((105 - k : ℕ) : ℝ)) := by
        have hm := (div_le_iff₀ (by norm_num : (0 : ℝ) < 80000)).mp hp
        rw [mul_div_assoc', le_div_iff₀ hS_pos]
        linarith
      linarith
    · by_cases h10 : 10000 ≤ aoHi 35 k
      · have hp :
            (((aoHi 35 k : ℝ) - 10000) * ((105 - k : ℕ) : ℝ)) / 10000 ≤ aoPow34 (70 - k) := by
          have hhi_r : (10000 : ℝ) ≤ (aoHi 35 k : ℝ) := Nat.cast_le.mpr h10
          rw [le_aoPow34_iff (div_nonneg (mul_nonneg (by linarith) hS_pos.le) (by norm_num)),
            div_pow, div_le_iff₀ (by norm_num)]
          have hc := Nat.cast_le (α := ℝ).mpr hb.2
          push_cast at hc
          rw [Nat.cast_sub h10] at hc
          push_cast at hc
          linarith
        have h1 : (aoHi 35 k : ℝ) / 10000 - 1 ≤
            (1 / 4 : ℝ) * ((4 * aoPow34 (70 - k)) / ((105 - k : ℕ) : ℝ)) := by
          have hm := (div_le_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp hp
          rw [mul_div_assoc', le_div_iff₀ hS_pos]
          linarith
        linarith
      · have hhi_r : (aoHi 35 k : ℝ) ≤ 10000 := Nat.cast_le.mpr (Nat.le_of_not_le h10)
        have herr_nn : 0 ≤ aoError 35 k := aoError_nonneg 35 k
        linarith

/-- Packaged finite-regime majorant bounds (`1 ≤ n ≤ 35`) and `n = 35` barrier initialization. -/
theorem aoSeq_bounds_le35
    (htop : ∀ {n : ℕ}, 1 ≤ n → p n (2 * n) = 1 / ((16 : ℝ) ^ n * (n.factorial : ℝ)))
    (hgt : ∀ {n k : ℕ}, 2 * n < k → p n k = 0)
    (hp11 : p 1 1 = 3 / 8)
    (hrec : ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k → k ≤ 2 * n - 1 →
      2 * (k : ℝ) * p n k =
        ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * p n (k + 1) +
          (if 3 ≤ k then (1 / 4 : ℝ) * p (n - 1) (k - 2) else 0) -
          2 * ∑ i ∈ Finset.Icc 1 (n - 1), p i 1 * p (n - i) k)
    {n k : ℕ} (hn1 : 1 ≤ n) (hn35 : n ≤ 35) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n) :
    (0 ≤ p n k ∧ p n k ≤ (13 / 8 : ℝ) * aoTemplate n k) ∧
      (35 ≤ n →
        (1 - (2 / 5 : ℝ) * aoError n k) * aoTemplate n k ≤ p n k ∧
          p n k ≤ (1 + (1 / 4 : ℝ) * aoError n k) * aoTemplate n k) := by
  have hk_mem := Finset.mem_Icc.mpr ⟨hk1, hk2⟩
  have hle := aoLo_aoHi_bounds_le35 htop hgt hp11 hrec hn1 hn35 k hk_mem
  have hcaps := aoStep_spec.2.1 n (Finset.mem_Icc.mpr ⟨hn1, hn35⟩) k hk_mem
  have htn_nn : 0 ≤ aoTemplate n k := aoTemplate_nonneg n k
  refine ⟨⟨?_, ?_⟩, fun hge35 ↦ ?_⟩
  · exact (mul_nonneg (by positivity) htn_nn).trans hle.1
  · have hc : (aoHi n k : ℝ) / 10000 ≤ 13 / 8 := by
      have : (aoHi n k : ℝ) ≤ 10300 := Nat.cast_le.mpr hcaps.2.2; linarith
    exact hle.2.trans (mul_le_mul_of_nonneg_right hc htn_nn)
  · have hn_eq : n = 35 := by omega
    subst hn_eq
    have hb := ao35_barrier_bounds hk1 hk2
    exact ⟨(mul_le_mul_of_nonneg_right hb.1 htn_nn).trans hle.1,
      hle.2.trans (mul_le_mul_of_nonneg_right hb.2 htn_nn)⟩

end SeqBounds

end Papers.arxiv_2509_14763

end
