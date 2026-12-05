module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.OracleCatalyticDerandBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Round 0 Per-Weight and Frozen-State Lemmas for Catalytic Derandomization

Provides `drR0Ans`, oracle query-answer characterizations (`drR0Ans_qYes`, `drR0Ans_qNo`,
`drR0Ans_q1`, `drR0Ans_q2`, `drR0Ans_q3`, `drR0Ans_q2_write`), frozen-state propagation
(`drR0_frozen_range`, `drR0_frozen_final`), and per-weight scan lemmas (`drR0_weight_miss`,
`drR0_weight_skip`, `drR0_wMin_thresh_scan`, `drR0_wMin_write_phase`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity

section Round0Core

theorem drR0_ansStep_apply (e : ℕ) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x u τ : List Bool) (idx : ℕ) (bit : Bool)
    (hu : u.length ≤ 16 * cW * (Nat.size x.length + 1))
    (hidx : idx < 2 ^ drWBits cW x.length) :
    (derandRound0 e pN pCat cW).toStrong.ansStep.apply x idx bit u τ =
      (drR0StateCore e pN cW x.length u idx bit,
       oneWayBlockOpFn (drR0Cmd e pN pCat cW ((x.length, u), (idx, bit)), τ)) := by
  rw [InPlaceRoundStep.apply_eq, NonAdaptiveRound.toStrong_ansStep,
    OneWayInPlaceRoundStep.toInPlace_stateFn, OneWayInPlaceRoundStep.toInPlace_tapeFn,
    derandRound0_ansStep_stateFn, derandRound0_ansStep_tapeFn]
  dsimp only
  have htakeU : u.take (16 * cW * (Nat.size x.length + 1)) = u := List.take_of_length_le hu
  have htakeI : decFixed ((Nat.bits idx).take (4 * cW * (Nat.size x.length + 1))) = idx :=
    drTake_natBits_of_lt hidx (drWBits_le_capI cW x.length)
  simp only [ctxReadSlice_eq, htakeU, htakeI, auxReadFn_eq, auxParse_encPair, Option.elim_some]

theorem drR0_nop_step (e : ℕ) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x u τ : List Bool) (idx : ℕ) (bit : Bool)
    (hu : u.length ≤ 16 * cW * (Nat.size x.length + 1))
    (hidx : idx < 2 ^ drWBits cW x.length)
    (hnop : drR0Cmd e pN pCat cW ((x.length, u), (idx, bit)) = encBlockCmd .nop) :
    (derandRound0 e pN pCat cW).toStrong.ansStep.apply x idx bit u τ =
      (drR0StateCore e pN cW x.length u idx bit, τ) := by
  rw [drR0_ansStep_apply e pN pCat cW x u τ idx bit hu hidx, hnop, oneWayBlockOpFn_nop]

/-- Oracle answer function for Round 0 queries on `(S, x, τ₀)`. -/
noncomputable def drR0Ans (S : DerandOracleSpec) (pN pCat : Polynomial ℕ)
    (x τ₀ : List Bool) (idx : ℕ) : Bool :=
  let _ := Classical.propDecidable
  let n := x.length
  let q := encPair (encPair encBits encBits) encBits
    ((x, drR0QMeta S.e (((n, []), τ₀.length), idx)),
     (τ₀.drop (drR0QOff S.e pN pCat (((n, []), τ₀.length), idx))).take
       (drR0QLen S.e (((n, []), τ₀.length), idx)))
  decide (q ∈ derandOracle S)

theorem drR0_ansList_eq (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ₀ : List Bool) :
    ((derandRound0 S.e pN pCat cW).toStrong.qGen ((x, []), τ₀)).map
        (fun q => @decide (q ∈ derandOracle S) (Classical.propDecidable _)) =
      (List.range (2 +
        pN.eval x.length * drStride0 S.e x.length)).map (drR0Ans S pN pCat x τ₀) := by
  rw [NonAdaptiveRound.toStrong_qGen, derandRound0_qGen, sliceQueryList_eq]
  dsimp only; rw [drR0QCount_eq]
  rw [List.map_map]
  refine List.map_congr_left fun _ _ => rfl

theorem drR0Ans_qYes (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (x τ₀ : List Bool) :
    drR0Ans S pN pCat x τ₀ 0 = true ↔
      ∃ w : List Bool, w.length = S.pNice.eval x.length ∧ S.VYes (x, w) = true := by
  classical
  unfold drR0Ans; dsimp only; rw [drR0QMeta_eq, drR0QOff_eq, drR0QLen_eq]
  simpa [encDerandQuery_apply, encDerandMeta_apply] using mem_derandOracle_qYes S x []

theorem drR0Ans_qNo (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (x τ₀ : List Bool) :
    drR0Ans S pN pCat x τ₀ 1 = true ↔
      ∃ w : List Bool, w.length = S.pNice.eval x.length ∧ S.VNo (x, w) = true := by
  classical
  unfold drR0Ans; dsimp only; rw [drR0QMeta_eq, drR0QOff_eq, drR0QLen_eq]
  simpa [encDerandQuery_apply, encDerandMeta_apply] using mem_derandOracle_qNo S x []

theorem drR0Ans_q1 (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (x τ₀ : List Bool)
    {i wv : ℕ} (hwv : wv ≤ drWMax S.e x.length) :
    let n := x.length
    let P := 3 * drM S.e n + 1
    let T := drBlkT (drBaseOff S.e pN pCat n) S.e n τ₀ i
    let W := drBlkW (drBaseOff S.e pN pCat n) S.e n τ₀ i
    drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + wv * P) = true ↔
      ∃ C : List Bool, C.length = drM S.e n ∧ derandCanonCert S.e n T C = true ∧
        weightSum (drM S.e n) (drBW S.e n) W C ≤ wv := by
  classical
  intro n P T W
  have hwv' : wv ≤ drWMax S.e n := hwv
  have hstride : drStride0 S.e n = (drWMax S.e n + 1) * P + 2 := rfl
  have hPpos : 0 < P := by omega
  have hlim : wv * P < (drWMax S.e n + 1) * P := Nat.mul_lt_mul_of_pos_right (by omega) hPpos
  have hs0 : 0 < drStride0 S.e n := by omega
  have hr_lt : wv * P < drStride0 S.e n := by omega
  have hidx_sub : 2 + i * drStride0 S.e n + wv * P - 2 = i * drStride0 S.e n + wv * P := by omega
  have hdiv : (i * drStride0 S.e n + wv * P) / drStride0 S.e n = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div hs0, Nat.div_eq_of_lt hr_lt, add_zero]
  have hmod : (i * drStride0 S.e n + wv * P) % drStride0 S.e n = wv * P := by
    rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  have hwv_div : (wv * P) / P = wv := Nat.mul_div_cancel wv hPpos
  have hsub_mod : (wv * P) % P = 0 := Nat.mul_mod_left wv P
  have hne0 : 2 + i * drStride0 S.e n + wv * P ≠ 0 := by omega
  have hne1 : 2 + i * drStride0 S.e n + wv * P ≠ 1 := by omega
  have hnot2 : ¬ 2 + i * drStride0 S.e n + wv * P < 2 := by omega
  have hlim' : wv * P < (drWMax S.e n + 1) * (3 * drM S.e n + 1) := hlim
  have hwv_div' : (wv * P) / (3 * drM S.e n + 1) = wv := hwv_div
  have hsub_mod' : (wv * P) % (3 * drM S.e n + 1) = 0 := hsub_mod
  unfold drR0Ans; dsimp only
  rw [drR0QMeta_eq, drR0QOff_eq, drR0QLen_eq]; dsimp only
  rw [ite_eq_right hne0, ite_eq_right hne1, ite_eq_right hnot2, ite_eq_right hnot2, hidx_sub, hdiv,
    hmod, ite_eq_left hlim', hwv_div', hsub_mod', ite_eq_left rfl, decide_eq_true_eq]
  exact mem_derandOracle_q1 S x (drBlk (drBaseOff S.e pN pCat n) (drL S.e n) τ₀ i) wv

theorem drR0Ans_q2 (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (x τ₀ : List Bool)
    {i wv j : ℕ} (hwv : wv ≤ drWMax S.e x.length) (hj : j < drM S.e x.length) :
    let n := x.length
    let P := 3 * drM S.e n + 1
    let T := drBlkT (drBaseOff S.e pN pCat n) S.e n τ₀ i
    let W := drBlkW (drBaseOff S.e pN pCat n) S.e n τ₀ i
    drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wv * P + (1 + 2 * j))) = true ↔
      ∃ C : List Bool, C.length = drM S.e n ∧ derandCanonCert S.e n T C = true ∧
        C.getD j false = true ∧ weightSum (drM S.e n) (drBW S.e n) W C = wv := by
  classical
  intro n P T W
  have hwv' : wv ≤ drWMax S.e n := hwv
  have hj' : j < drM S.e n := hj
  have hstride : drStride0 S.e n = (drWMax S.e n + 1) * P + 2 := rfl
  have hPpos : 0 < P := by omega
  have hsub_lt : 1 + 2 * j < P := by omega
  have hlim : wv * P + (1 + 2 * j) < (drWMax S.e n + 1) * P := by
    have : (wv + 1) * P ≤ (drWMax S.e n + 1) * P := Nat.mul_le_mul_right P (by omega)
    have : (wv + 1) * P = wv * P + P := by ring
    omega
  have hs0 : 0 < drStride0 S.e n := by omega
  have hr_lt : wv * P + (1 + 2 * j) < drStride0 S.e n := by omega
  have hidx_sub : 2 + i * drStride0 S.e n + (wv * P + (1 + 2 * j)) - 2 =
      i * drStride0 S.e n + (wv * P + (1 + 2 * j)) := by omega
  have hdiv : (i * drStride0 S.e n + (wv * P + (1 + 2 * j))) / drStride0 S.e n = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div hs0, Nat.div_eq_of_lt hr_lt, add_zero]
  have hmod : (i * drStride0 S.e n + (wv * P + (1 + 2 * j))) % drStride0 S.e n =
      wv * P + (1 + 2 * j) := by
    rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  have hwv_div : (wv * P + (1 + 2 * j)) / P = wv := by
    rw [Nat.mul_comm wv, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hsub_lt, add_zero]
  have hsub_mod : (wv * P + (1 + 2 * j)) % P = 1 + 2 * j := by
    rw [Nat.mul_comm wv, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
  have hne0 : 2 + i * drStride0 S.e n + (wv * P + (1 + 2 * j)) ≠ 0 := by omega
  have hne1 : 2 + i * drStride0 S.e n + (wv * P + (1 + 2 * j)) ≠ 1 := by omega
  have hnot2 : ¬ 2 + i * drStride0 S.e n + (wv * P + (1 + 2 * j)) < 2 := by omega
  have hlim' : wv * P + (1 + 2 * j) < (drWMax S.e n + 1) * (3 * drM S.e n + 1) := hlim
  have hwv_div' : (wv * P + (1 + 2 * j)) / (3 * drM S.e n + 1) = wv := hwv_div
  have hsub_mod' : (wv * P + (1 + 2 * j)) % (3 * drM S.e n + 1) = 1 + 2 * j := hsub_mod
  unfold drR0Ans; dsimp only
  rw [drR0QMeta_eq, drR0QOff_eq, drR0QLen_eq]; dsimp only
  rw [ite_eq_right hne0, ite_eq_right hne1, ite_eq_right hnot2, ite_eq_right hnot2, hidx_sub, hdiv,
    hmod, ite_eq_left hlim', hwv_div', hsub_mod',
    ite_eq_right (show 1 + 2 * j ≠ 0 by omega),
    ite_eq_left (show 1 + 2 * j ≤ 2 * drM S.e n by omega),
    show 1 + 2 * j - 1 = 2 * j by omega, show (2 * j) / 2 = j by omega,
    ite_eq_left (show (2 * j) % 2 = 0 by omega), decide_eq_true_eq]
  exact mem_derandOracle_q2 S x (drBlk (drBaseOff S.e pN pCat n) (drL S.e n) τ₀ i) wv j

theorem drR0Ans_q3 (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (x τ₀ : List Bool)
    {i wv j : ℕ} (hwv : wv ≤ drWMax S.e x.length) (hj : j < drM S.e x.length) :
    let n := x.length
    let P := 3 * drM S.e n + 1
    let T := drBlkT (drBaseOff S.e pN pCat n) S.e n τ₀ i
    let W := drBlkW (drBaseOff S.e pN pCat n) S.e n τ₀ i
    drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wv * P + (2 + 2 * j))) = true ↔
      ∃ C : List Bool, C.length = drM S.e n ∧ derandCanonCert S.e n T C = true ∧
        C.getD j false = false ∧ weightSum (drM S.e n) (drBW S.e n) W C = wv := by
  classical
  intro n P T W
  have hwv' : wv ≤ drWMax S.e n := hwv
  have hj' : j < drM S.e n := hj
  have hstride : drStride0 S.e n = (drWMax S.e n + 1) * P + 2 := rfl
  have hPpos : 0 < P := by omega
  have hsub_lt : 2 + 2 * j < P := by omega
  have hlim : wv * P + (2 + 2 * j) < (drWMax S.e n + 1) * P := by
    have : (wv + 1) * P ≤ (drWMax S.e n + 1) * P := Nat.mul_le_mul_right P (by omega)
    have : (wv + 1) * P = wv * P + P := by ring
    omega
  have hs0 : 0 < drStride0 S.e n := by omega
  have hr_lt : wv * P + (2 + 2 * j) < drStride0 S.e n := by omega
  have hidx_sub : 2 + i * drStride0 S.e n + (wv * P + (2 + 2 * j)) - 2 =
      i * drStride0 S.e n + (wv * P + (2 + 2 * j)) := by omega
  have hdiv : (i * drStride0 S.e n + (wv * P + (2 + 2 * j))) / drStride0 S.e n = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div hs0, Nat.div_eq_of_lt hr_lt, add_zero]
  have hmod : (i * drStride0 S.e n + (wv * P + (2 + 2 * j))) % drStride0 S.e n =
      wv * P + (2 + 2 * j) := by
    rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  have hwv_div : (wv * P + (2 + 2 * j)) / P = wv := by
    rw [Nat.mul_comm wv, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hsub_lt, add_zero]
  have hsub_mod : (wv * P + (2 + 2 * j)) % P = 2 + 2 * j := by
    rw [Nat.mul_comm wv, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
  have hne0 : 2 + i * drStride0 S.e n + (wv * P + (2 + 2 * j)) ≠ 0 := by omega
  have hne1 : 2 + i * drStride0 S.e n + (wv * P + (2 + 2 * j)) ≠ 1 := by omega
  have hnot2 : ¬ 2 + i * drStride0 S.e n + (wv * P + (2 + 2 * j)) < 2 := by omega
  have hlim' : wv * P + (2 + 2 * j) < (drWMax S.e n + 1) * (3 * drM S.e n + 1) := hlim
  have hwv_div' : (wv * P + (2 + 2 * j)) / (3 * drM S.e n + 1) = wv := hwv_div
  have hsub_mod' : (wv * P + (2 + 2 * j)) % (3 * drM S.e n + 1) = 2 + 2 * j := hsub_mod
  unfold drR0Ans; dsimp only
  rw [drR0QMeta_eq, drR0QOff_eq, drR0QLen_eq]; dsimp only
  rw [ite_eq_right hne0, ite_eq_right hne1, ite_eq_right hnot2, ite_eq_right hnot2, hidx_sub, hdiv,
    hmod, ite_eq_left hlim', hwv_div', hsub_mod',
    ite_eq_right (show 2 + 2 * j ≠ 0 by omega),
    ite_eq_left (show 2 + 2 * j ≤ 2 * drM S.e n by omega),
    show 2 + 2 * j - 1 = 2 * j + 1 by omega, show (2 * j + 1) / 2 = j by omega,
    ite_eq_right (show (2 * j + 1) % 2 ≠ 0 by omega), decide_eq_true_eq]
  exact mem_derandOracle_q3 S x (drBlk (drBaseOff S.e pN pCat n) (drL S.e n) τ₀ i) wv j

theorem drR0Ans_q2_write (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (x τ₀ : List Bool)
    {i wv k : ℕ} (hwv : wv ≤ drWMax S.e x.length) (hk : k < drM S.e x.length) :
    let n := x.length
    let P := 3 * drM S.e n + 1
    let T := drBlkT (drBaseOff S.e pN pCat n) S.e n τ₀ i
    let W := drBlkW (drBaseOff S.e pN pCat n) S.e n τ₀ i
    drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wv * P + (2 * drM S.e n + 1 + k))) = true ↔
      ∃ C : List Bool, C.length = drM S.e n ∧ derandCanonCert S.e n T C = true ∧
        C.getD k false = true ∧ weightSum (drM S.e n) (drBW S.e n) W C = wv := by
  classical
  intro n P T W
  have hwv' : wv ≤ drWMax S.e n := hwv
  have hk' : k < drM S.e n := hk
  have hstride : drStride0 S.e n = (drWMax S.e n + 1) * P + 2 := rfl
  have hPpos : 0 < P := by omega
  have hsub_lt : 2 * drM S.e n + 1 + k < P := by omega
  have hlim : wv * P + (2 * drM S.e n + 1 + k) < (drWMax S.e n + 1) * P := by
    have : (wv + 1) * P ≤ (drWMax S.e n + 1) * P := Nat.mul_le_mul_right P (by omega)
    have : (wv + 1) * P = wv * P + P := by ring
    omega
  have hs0 : 0 < drStride0 S.e n := by omega
  have hr_lt : wv * P + (2 * drM S.e n + 1 + k) < drStride0 S.e n := by omega
  have hidx_sub : 2 + i * drStride0 S.e n + (wv * P + (2 * drM S.e n + 1 + k)) - 2 =
      i * drStride0 S.e n + (wv * P + (2 * drM S.e n + 1 + k)) := by omega
  have hdiv : (i * drStride0 S.e n + (wv * P + (2 * drM S.e n + 1 + k))) / drStride0 S.e n = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div hs0, Nat.div_eq_of_lt hr_lt, add_zero]
  have hmod : (i * drStride0 S.e n + (wv * P + (2 * drM S.e n + 1 + k))) % drStride0 S.e n =
      wv * P + (2 * drM S.e n + 1 + k) := by
    rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  have hwv_div : (wv * P + (2 * drM S.e n + 1 + k)) / P = wv := by
    rw [Nat.mul_comm wv, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hsub_lt, add_zero]
  have hsub_mod : (wv * P + (2 * drM S.e n + 1 + k)) % P = 2 * drM S.e n + 1 + k := by
    rw [Nat.mul_comm wv, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
  have hne0 : 2 + i * drStride0 S.e n + (wv * P + (2 * drM S.e n + 1 + k)) ≠ 0 := by omega
  have hne1 : 2 + i * drStride0 S.e n + (wv * P + (2 * drM S.e n + 1 + k)) ≠ 1 := by omega
  have hnot2 : ¬ 2 + i * drStride0 S.e n + (wv * P + (2 * drM S.e n + 1 + k)) < 2 := by omega
  have hlim' : wv * P + (2 * drM S.e n + 1 + k) < (drWMax S.e n + 1) * (3 * drM S.e n + 1) := hlim
  have hwv_div' : (wv * P + (2 * drM S.e n + 1 + k)) / (3 * drM S.e n + 1) = wv := hwv_div
  have hsub_mod' : (wv * P + (2 * drM S.e n + 1 + k)) % (3 * drM S.e n + 1) =
      2 * drM S.e n + 1 + k := hsub_mod
  unfold drR0Ans; dsimp only
  rw [drR0QMeta_eq, drR0QOff_eq, drR0QLen_eq]; dsimp only
  rw [ite_eq_right hne0, ite_eq_right hne1, ite_eq_right hnot2, ite_eq_right hnot2, hidx_sub, hdiv,
    hmod, ite_eq_left hlim', hwv_div', hsub_mod',
    ite_eq_right (show 2 * drM S.e n + 1 + k ≠ 0 by omega),
    ite_eq_right (show ¬ 2 * drM S.e n + 1 + k ≤ 2 * drM S.e n by omega),
    show 2 * drM S.e n + 1 + k - (2 * drM S.e n + 1) = k by omega, decide_eq_true_eq]
  exact mem_derandOracle_q2 S x (drBlk (drBaseOff S.e pN pCat n) (drL S.e n) τ₀ i) wv k

/-- Helper step: once `md ≠ 0`, any range of steps `[start, start + len)` with `start ≥ 2` and
`start + len < 2 + N * s0` preserves the packed registers and leaves the tape untouched. -/
theorem drR0_frozen_range (e : ℕ) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ : List Bool) (g : ℕ → Bool)
    {start len md a1 a2 a3 a4 a5 kComp ans : ℕ}
    (hstart : 2 ≤ start)
    (hend : start + len < 2 + pN.eval x.length * drStride0 e x.length)
    (hidxB : 2 + pN.eval x.length * drStride0 e x.length < 2 ^ drWBits cW x.length)
    (hmd0 : md ≠ 0) (hmdB : md < 2 ^ drWBits cW x.length)
    (h1B : a1 < 2 ^ drWBits cW x.length) (h2B : a2 < 2 ^ drWBits cW x.length)
    (h3B : a3 < 2 ^ drWBits cW x.length) (h4B : a4 < 2 ^ drWBits cW x.length)
    (h5B : a5 < 2 ^ drWBits cW x.length) (hkB : kComp < 2 ^ drWBits cW x.length)
    (haB : ans < 2 ^ drWBits cW x.length) :
    let u0 := drPack8 (drWBits cW x.length) md a1 a2 a3 a4 a5 kComp ans
    (List.range len).foldl
      (fun st d => (derandRound0 e pN pCat cW).toStrong.ansStep.apply x (start + d) (g (start + d))
        st.1 st.2) (u0, τ) = (u0, τ) := by
  intro u0
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [drFoldl_range_succ, ih (by omega)]
    set idx := start + len
    have hidx_lt : idx < 2 ^ drWBits cW x.length := by omega
    have hnot_last : idx + 1 ≠ 2 + pN.eval x.length * drStride0 e x.length := by omega
    have hnop : drR0Cmd e pN pCat cW ((x.length, u0), (idx, g idx)) = encBlockCmd .nop := by
      rw [drR0Cmd_eq]
      have hge2 : ¬ idx < 2 := by omega
      rw [ite_eq_right hge2]
      dsimp only
      rw [drGetReg_pack8_0 hmdB, ite_eq_right (by omega)]
    rw [drR0_nop_step e pN pCat cW x u0 τ idx (g idx) (drPack8_len_le ..) hidx_lt hnop]
    congr 1
    rw [drR0StateCore_eq]
    dsimp only
    rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 h1B, drGetReg_pack8_2 h2B, drGetReg_pack8_3 h3B,
      drGetReg_pack8_4 h4B, drGetReg_pack8_5 h5B, drGetReg_pack8_6 hkB, drGetReg_pack8_7 haB,
      ite_eq_right (by omega : idx ≠ 0), ite_eq_right (by omega : idx ≠
        1), ite_eq_left hmd0, ite_eq_right hnot_last]

/-- Final step when frozen (`md ≠ 0`, `idx + 1 = 2 + N * s0`, `N ≥ 1`). -/
theorem drR0_frozen_final (e : ℕ) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ : List Bool) (bit : Bool)
    {md a1 a2 a3 a4 a5 kComp ans : ℕ}
    (hN : 1 ≤ pN.eval x.length)
    (hidxB : 2 + pN.eval x.length * drStride0 e x.length < 2 ^ drWBits cW x.length)
    (hmd0 : md ≠ 0) (hmdB : md < 2 ^ drWBits cW x.length)
    (h1B : a1 < 2 ^ drWBits cW x.length) (h2B : a2 < 2 ^ drWBits cW x.length)
    (h3B : a3 < 2 ^ drWBits cW x.length) (h4B : a4 < 2 ^ drWBits cW x.length)
    (h5B : a5 < 2 ^ drWBits cW x.length) (hkB : kComp < 2 ^ drWBits cW x.length)
    (haB : ans < 2 ^ drWBits cW x.length) :
    let w := drWBits cW x.length
    let u0 := drPack8 w md a1 a2 a3 a4 a5 kComp ans
    let last := 2 + pN.eval x.length * drStride0 e x.length - 1
    (derandRound0 e pN pCat cW).toStrong.ansStep.apply x last bit u0 τ =
      (false :: drPack8 w md kComp ans 0 0 0 0 0, τ) := by
  intro w u0 last
  have hs0 : 2 ≤ drStride0 e x.length := by rw [drStride0_eq]; omega
  have hlast_ge2 : 2 ≤ last := by
    have : 2 ≤ pN.eval x.length * drStride0 e x.length := by nlinarith
    omega
  have hnop : drR0Cmd e pN pCat cW ((x.length, u0), (last, bit)) = encBlockCmd .nop := by
    rw [drR0Cmd_eq]
    rw [ite_eq_right (by omega : ¬ last < 2)]
    dsimp only
    rw [drGetReg_pack8_0 hmdB, ite_eq_right (by omega)]
  rw [drR0_nop_step e pN pCat cW x u0 τ last bit (drPack8_len_le ..) (by omega) hnop]
  congr 1
  rw [drR0StateCore_eq]
  dsimp only
  have hlast1 : last + 1 = 2 + pN.eval x.length * drStride0 e x.length := by omega
  rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 h1B, drGetReg_pack8_2 h2B, drGetReg_pack8_3 h3B,
    drGetReg_pack8_4 h4B, drGetReg_pack8_5 h5B, drGetReg_pack8_6 hkB, drGetReg_pack8_7 haB,
    ite_eq_right (by omega : last ≠ 0), ite_eq_right (by omega : last ≠ 1),
    ite_eq_left hmd0, ite_eq_left hlast1,
    drGetReg_pack8_0 hmdB, drGetReg_pack8_6 hkB, drGetReg_pack8_7 haB, ite_eq_right hmd0]

/-- Per-weight scan when `fFound = 0` and `q1(wv) = false`: all `P = 3 * m + 1` steps are no-ops
keeping state `u0 = drPack8 w 0 0 0 0 0 0 0 0`. -/
private theorem drR0_scan_idx_bounds {e N n i wv d P : ℕ}
    (hi : i < N) (hwv : wv ≤ drWMax e n) (hd : d < P) (hP : P = 3 * drM e n + 1) :
    let r := wv * P + d
    let idx := 2 + i * drStride0 e n + r
    r < (drWMax e n + 1) * P ∧ r < drStride0 e n ∧
      idx < 2 + N * drStride0 e n ∧ idx + 1 ≠ 2 + N * drStride0 e n := by
  intro r idx
  have hstride : drStride0 e n = (drWMax e n + 1) * P + 2 := by rw [hP]; rfl
  have hlim : r < (drWMax e n + 1) * P := by
    have : (wv + 1) * P ≤ (drWMax e n + 1) * P := Nat.mul_le_mul_right P (by omega)
    have : (wv + 1) * P = wv * P + P := by ring
    omega
  have hr_lt : r < drStride0 e n := by omega
  have hmul : (i + 1) * drStride0 e n ≤ N * drStride0 e n := Nat.mul_le_mul_right _ (by omega)
  have hadd : (i + 1) * drStride0 e n = i * drStride0 e n + drStride0 e n := by ring
  exact ⟨hlim, hr_lt, by omega, by omega⟩

theorem drR0_weight_miss (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ₀ τ : List Bool) {i wv : ℕ}
    (hi : i < pN.eval x.length) (hwv : wv ≤ drWMax S.e x.length)
    (hidxB : 2 + pN.eval x.length * drStride0 S.e x.length < 2 ^ drWBits cW x.length)
    (hmiss : drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e x.length + wv * (3 * drM S.e x.length +
      1))
      = false) :
    let n := x.length
    let w := drWBits cW n
    let P := 3 * drM S.e n + 1
    let u0 := drPack8 w 0 0 0 0 0 0 0 0
    ∀ d ≤ P,
      (List.range d).foldl
        (fun st sub =>
          (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
            (2 + i * drStride0 S.e n + (wv * P + sub))
            (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wv * P + sub))) st.1 st.2)
        (u0, τ) = (u0, τ) := by
  intro n w P u0 d hd
  have hi' : i < pN.eval n := hi
  have hwv' : wv ≤ drWMax S.e n := hwv
  have hidxB' : 2 + pN.eval n * drStride0 S.e n < 2 ^ w := hidxB
  have hstride : drStride0 S.e n = (drWMax S.e n + 1) * P + 2 := rfl
  have hw0 : 0 < 2 ^ w := Nat.two_pow_pos w
  have hs0 : 0 < drStride0 S.e n := by rw [drStride0_eq]; omega
  have hPpos : 0 < P := by omega
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [drFoldl_range_succ, ih (by omega)]
    set r := wv * P + d
    set idx := 2 + i * drStride0 S.e n + r
    obtain ⟨hlim, hr_lt, hidx_lt, hnot_last⟩ :=
      drR0_scan_idx_bounds hi' hwv' (by omega : d < P) rfl
    have hnop : drR0Cmd S.e pN pCat cW ((n, u0), (idx, drR0Ans S pN pCat x τ₀ idx)) =
        encBlockCmd .nop := by
      rw [drR0Cmd_eq]
      rw [ite_eq_right (by omega : ¬ idx < 2)]
      dsimp only
      rw [drGetReg_pack8_0 hw0, drGetReg_pack8_1 hw0, ite_eq_right (by omega)]
    rw [drR0_nop_step S.e pN pCat cW x u0 τ idx _ (drPack8_len_le ..)
      (by change idx < 2 ^ w; omega) hnop]
    congr 1
    have hsub_eq : idx - 2 = i * drStride0 S.e n + r := by omega
    have hmod : (i * drStride0 S.e n + r) % drStride0 S.e n = r := by
      rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hrmod : r % P = d := by
      dsimp only [r]; rw [Nat.mul_comm wv, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [drR0StateCore_eq]
    dsimp only
    rw [drGetReg_pack8_0 hw0, drGetReg_pack8_1 hw0, drGetReg_pack8_2 hw0, drGetReg_pack8_3 hw0,
      drGetReg_pack8_4 hw0, drGetReg_pack8_5 hw0, drGetReg_pack8_6 hw0, drGetReg_pack8_7 hw0,
      ite_eq_right (by omega : idx ≠ 0), ite_eq_right (by omega : idx ≠
        1), ite_eq_right (by omega : ¬ (0 : ℕ) ≠ 0),
      hsub_eq, hmod, ite_eq_left hlim, hrmod, ite_eq_right hnot_last]
    by_cases hd0 : d = 0
    · subst hd0
      have hm' : drR0Ans S pN pCat x τ₀ idx = false := by
        simpa [idx, r] using hmiss
      rw [ite_eq_left rfl, hm', ite_eq_right (by simp)]
    · rw [ite_eq_right hd0]
      by_cases hle : d ≤ 2 * drM S.e n
      · rw [ite_eq_left hle, ite_eq_right (by omega)]
      · rw [ite_eq_right hle]

/-- Per-weight scan when `fFound = 1` and `wv ≠ wMin`: all `P = 3 * m + 1` steps are no-ops
keeping state `u0 = drPack8 w 0 1 wMin tFound tIdx b2 0 0`. -/
theorem drR0_weight_skip (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ₀ τ : List Bool) {i wv wMin tFound tIdx b2 : ℕ}
    (hi : i < pN.eval x.length) (hwv : wv ≤ drWMax S.e x.length) (hne : wv ≠ wMin)
    (hidxB : 2 + pN.eval x.length * drStride0 S.e x.length < 2 ^ drWBits cW x.length)
    (h1B : 1 < 2 ^ drWBits cW x.length) (hwB : wMin < 2 ^ drWBits cW x.length)
    (htfB : tFound < 2 ^ drWBits cW x.length) (htB : tIdx < 2 ^ drWBits cW x.length)
    (hb2B : b2 < 2 ^ drWBits cW x.length) :
    let n := x.length
    let w := drWBits cW n
    let P := 3 * drM S.e n + 1
    let u0 := drPack8 w 0 1 wMin tFound tIdx b2 0 0
    ∀ d ≤ P,
      (List.range d).foldl
        (fun st sub =>
          (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
            (2 + i * drStride0 S.e n + (wv * P + sub))
            (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wv * P + sub))) st.1 st.2)
        (u0, τ) = (u0, τ) := by
  intro n w P u0 d hd
  have hi' : i < pN.eval n := hi
  have hwv' : wv ≤ drWMax S.e n := hwv
  have hidxB' : 2 + pN.eval n * drStride0 S.e n < 2 ^ w := hidxB
  have hstride : drStride0 S.e n = (drWMax S.e n + 1) * P + 2 := rfl
  have hw0 : 0 < 2 ^ w := Nat.two_pow_pos w
  have hPpos : 0 < P := by omega
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [drFoldl_range_succ, ih (by omega)]
    set r := wv * P + d
    set idx := 2 + i * drStride0 S.e n + r
    obtain ⟨hlim, hr_lt, hidx_lt, hnot_last⟩ :=
      drR0_scan_idx_bounds hi' hwv' (by omega : d < P) rfl
    have hsub_eq : idx - 2 = i * drStride0 S.e n + r := by omega
    have hmod : (i * drStride0 S.e n + r) % drStride0 S.e n = r := by
      rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hrdiv : r / P = wv := by
      dsimp only [r]
      rw [Nat.mul_comm wv, Nat.mul_add_div hPpos, Nat.div_eq_of_lt (by omega), add_zero]
    have hrmod : r % P = d := by
      dsimp only [r]; rw [Nat.mul_comm wv, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hnop : drR0Cmd S.e pN pCat cW ((n, u0), (idx, drR0Ans S pN pCat x τ₀ idx)) =
        encBlockCmd .nop := by
      rw [drR0Cmd_eq]
      rw [ite_eq_right (by omega : ¬ idx < 2)]
      dsimp only
      rw [hsub_eq, hmod, drGetReg_pack8_0 hw0, drGetReg_pack8_1 h1B, drGetReg_pack8_2 hwB,
        ite_eq_left ⟨rfl, rfl⟩, ite_eq_left hlim, hrdiv, ite_eq_right (by omega)]
    rw [drR0_nop_step S.e pN pCat cW x u0 τ idx _ (drPack8_len_le ..)
      (by change idx < 2 ^ w; omega) hnop]
    congr 1
    rw [drR0StateCore_eq]
    dsimp only
    rw [drGetReg_pack8_0 hw0, drGetReg_pack8_1 h1B, drGetReg_pack8_2 hwB, drGetReg_pack8_3 htfB,
      drGetReg_pack8_4 htB, drGetReg_pack8_5 hb2B, drGetReg_pack8_6 hw0, drGetReg_pack8_7 hw0,
      ite_eq_right (by omega : idx ≠ 0), ite_eq_right (by omega : idx ≠
        1), ite_eq_right (by omega : ¬ (0 : ℕ) ≠ 0),
      hsub_eq, hmod, ite_eq_left hlim, hrdiv, hrmod, ite_eq_right hnot_last]
    by_cases hd0 : d = 0
    · rw [ite_eq_left hd0, ite_eq_right (by omega)]
    · rw [ite_eq_right hd0]
      by_cases hle : d ≤ 2 * drM S.e n
      · rw [ite_eq_left hle, ite_eq_right (by omega)]
      · rw [ite_eq_right hle]

/-- Active weight scan at `wv = wMin` (`sub = 0 .. 2 * m`), computing `(tFound, tIdx, b2)` with
zero tape modifications and exact threshold / isolation characterization. -/
theorem drR0_wMin_thresh_scan (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ₀ τ : List Bool) {i wMin : ℕ}
    (hi : i < pN.eval x.length) (hwMin : wMin ≤ drWMax S.e x.length)
    (hidxB : 2 + pN.eval x.length * drStride0 S.e x.length < 2 ^ drWBits cW x.length)
    (hregB : drWMax S.e x.length + drM S.e x.length + 4 < 2 ^ drWBits cW x.length)
    (hq1 : drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e x.length + wMin * (3 * drM S.e x.length +
      1))
      = true) :
    let n := x.length
    let w := drWBits cW n
    let m := drM S.e n
    let P := 3 * m + 1
    let u0 := drPack8 w 0 0 0 0 0 0 0 0
    ∃ tFound tIdx b2 : ℕ,
      (tFound = 0 ∨ tFound = 1) ∧ tIdx < m ∧ b2 ≤ 1 ∧
      (∀ d ≤ 2 * m + 1,
        ((List.range d).foldl
          (fun st sub =>
            (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
              (2 + i * drStride0 S.e n + (wMin * P + sub))
              (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + sub))) st.1 st.2)
          (u0, τ)).1.length ≤ 16 * cW * (Nat.size n + 1)) ∧
      (List.range (2 * m + 1)).foldl
        (fun st sub =>
          (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
            (2 + i * drStride0 S.e n + (wMin * P + sub))
            (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + sub))) st.1 st.2)
        (u0, τ) = (drPack8 w 0 1 wMin tFound tIdx b2 0 0, τ) ∧
      (tFound = 1 →
        drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (1 + 2 * tIdx))) = true ∧
        drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (2 + 2 * tIdx))) = true) ∧
      (tFound = 0 → ∀ j < m,
        ¬ (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (1 + 2 * j))) = true ∧
           drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (2 + 2 * j))) =
             true)) := by
  intro n w m P u0
  have hi' : i < pN.eval n := hi
  have hwMin' : wMin ≤ drWMax S.e n := hwMin
  have hidxB' : 2 + pN.eval n * drStride0 S.e n < 2 ^ w := hidxB
  have hregB' : drWMax S.e n + m + 4 < 2 ^ w := hregB
  have hstride : drStride0 S.e n = (drWMax S.e n + 1) * P + 2 := rfl
  have hm_pos : 1 ≤ m := drM_pos S.e n
  have hw0 : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1B : 1 < 2 ^ w := by omega
  have hwB : wMin < 2 ^ w := by omega
  have hPpos : 0 < P := by omega
  -- Step `sub = 0`: `q1(wMin) = true` sets `fFound = 1, wMin = wMin`.
  have hstep0 :
      (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
        (2 + i * drStride0 S.e n + (wMin * P + 0))
        (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + 0))) u0 τ =
      (drPack8 w 0 1 wMin 0 0 0 0 0, τ) := by
    set r := wMin * P + 0
    set idx := 2 + i * drStride0 S.e n + r
    obtain ⟨hlim, hr_lt, hidx_lt, hnot_last⟩ :=
      drR0_scan_idx_bounds (d := 0) hi' hwMin' (by omega) rfl
    change r < (drWMax S.e n + 1) * P at hlim
    change r < drStride0 S.e n at hr_lt
    change idx < 2 + pN.eval n * drStride0 S.e n at hidx_lt
    change idx + 1 ≠ 2 + pN.eval n * drStride0 S.e n at hnot_last
    have hnop : drR0Cmd S.e pN pCat cW ((n, u0), (idx, drR0Ans S pN pCat x τ₀ idx)) =
        encBlockCmd .nop := by
      rw [drR0Cmd_eq]
      rw [ite_eq_right (by omega : ¬ idx < 2)]
      dsimp only
      rw [drGetReg_pack8_0 hw0, drGetReg_pack8_1 hw0, ite_eq_right (by omega)]
    rw [drR0_nop_step S.e pN pCat cW x u0 τ idx _ (drPack8_len_le ..)
      (lt_trans hidx_lt hidxB') hnop]
    congr 1
    have hsub_eq : idx - 2 = i * drStride0 S.e n + r := by omega
    have hmod : (i * drStride0 S.e n + r) % drStride0 S.e n = r := by
      rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hrdiv : r / P = wMin := by
      dsimp only [r]; rw [add_zero]; exact Nat.mul_div_cancel wMin hPpos
    have hrmod : r % P = 0 := by dsimp only [r]; rw [add_zero]; exact Nat.mul_mod_left wMin P
    have hq1' : drR0Ans S pN pCat x τ₀ idx = true := by simpa [idx, r] using hq1
    rw [drR0StateCore_eq]
    dsimp only
    rw [drGetReg_pack8_0 hw0, drGetReg_pack8_1 hw0, drGetReg_pack8_2 hw0, drGetReg_pack8_3 hw0,
      drGetReg_pack8_4 hw0, drGetReg_pack8_5 hw0, drGetReg_pack8_6 hw0, drGetReg_pack8_7 hw0,
      ite_eq_right (by omega : idx ≠ 0), ite_eq_right (by omega : idx ≠ 1),
      ite_eq_right (by omega : ¬ (0 : ℕ) ≠ 0), ite_eq_right hnot_last,
      hsub_eq, hmod, ite_eq_left hlim, hrdiv, hrmod, ite_eq_left rfl, hq1',
      ite_eq_left ⟨rfl, rfl⟩]
  -- Pair induction over `k = 0 .. m` for steps `sub = 1 + 2 * j`, `sub = 2 + 2 * j`.
  have hloop : ∀ k ≤ m,
      ∃ tFound tIdx b2 : ℕ,
        (tFound = 0 ∨ tFound = 1) ∧ tIdx < m ∧ b2 ≤ 1 ∧
        (∀ d ≤ 2 * k + 1,
          ((List.range d).foldl
            (fun st sub =>
              (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
                (2 + i * drStride0 S.e n + (wMin * P + sub))
                (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + sub))) st.1 st.2)
            (u0, τ)).1.length ≤ 16 * cW * (Nat.size n + 1)) ∧
        (List.range (2 * k + 1)).foldl
          (fun st sub =>
            (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
              (2 + i * drStride0 S.e n + (wMin * P + sub))
              (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + sub))) st.1 st.2)
          (u0, τ) = (drPack8 w 0 1 wMin tFound tIdx b2 0 0, τ) ∧
        (tFound = 1 →
          drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (1 + 2 * tIdx))) = true ∧
          drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (2 + 2 * tIdx))) = true) ∧
        (tFound = 0 → ∀ j < k,
          ¬ (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (1 + 2 * j))) = true ∧
             drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (2 + 2 * j))) =
               true)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, 0, 0, Or.inl rfl, hm_pos, by omega, ?_, ?_, fun h => by omega,
        fun _ j hj => by omega⟩
      · intro d hd
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
        · exact drPack8_len_le ..
        · simp only [List.range_one, List.foldl_cons, List.foldl_nil, hstep0]
          exact drPack8_len_le ..
      · simp only [Nat.mul_zero, zero_add, List.range_one, List.foldl_cons, List.foldl_nil]
        exact hstep0
    | succ k ih =>
      intro hk
      obtain ⟨tf, ti, b2, htf01, hti, hb2, hbd_prev, hfold_prev, hyes_prev, hno_prev⟩ :=
        ih (by omega)
      set uPrev := drPack8 w 0 1 wMin tf ti b2 0 0
      have htfB : tf < 2 ^ w := by omega
      have htiB : ti < 2 ^ w := by omega
      have hb2B : b2 < 2 ^ w := by omega
      set ans2 := drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (1 + 2 * k)))
      set ans3 := drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (2 + 2 * k)))
      set b2' : ℕ := if ans2 then 1 else 0
      -- Step `sub = 1 + 2 * k` (`q2`).
      have hstepA :
          (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
            (2 + i * drStride0 S.e n + (wMin * P + (1 + 2 * k))) ans2 uPrev τ =
          (drPack8 w 0 1 wMin tf ti b2' 0 0, τ) := by
        set r := wMin * P + (1 + 2 * k)
        set idx := 2 + i * drStride0 S.e n + r
        have hlim : r < (drWMax S.e n + 1) * P := by
          have : (wMin + 1) * P ≤ (drWMax S.e n + 1) * P := Nat.mul_le_mul_right P (by omega)
          have : (wMin + 1) * P = wMin * P + P := by ring
          omega
        have hr_lt : r < drStride0 S.e n := by omega
        have hidx_lt : idx < 2 + pN.eval n * drStride0 S.e n := by
          have : (i + 1) * drStride0 S.e n ≤ pN.eval n * drStride0 S.e n :=
            Nat.mul_le_mul_right _ (by omega)
          have : (i + 1) * drStride0 S.e n = i * drStride0 S.e n + drStride0 S.e n := by ring
          omega
        have hnot_last : idx + 1 ≠ 2 + pN.eval n * drStride0 S.e n := by
          have : (i + 1) * drStride0 S.e n ≤ pN.eval n * drStride0 S.e n :=
            Nat.mul_le_mul_right _ (by omega)
          have : (i + 1) * drStride0 S.e n = i * drStride0 S.e n + drStride0 S.e n := by ring
          omega
        have hsub_eq : idx - 2 = i * drStride0 S.e n + r := by omega
        have hmod : (i * drStride0 S.e n + r) % drStride0 S.e n = r := by
          rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        have hrdiv : r / P = wMin := by
          dsimp only [r]
          rw [Nat.mul_comm wMin, Nat.mul_add_div hPpos, Nat.div_eq_of_lt (by omega), add_zero]
        have hrmod : r % P = 1 + 2 * k := by
          dsimp only [r]
          rw [Nat.mul_comm wMin, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hnop : drR0Cmd S.e pN pCat cW ((n, uPrev), (idx, ans2)) = encBlockCmd .nop := by
          rw [drR0Cmd_eq]
          rw [ite_eq_right (by omega : ¬ idx < 2)]
          dsimp only
          rw [hsub_eq, hmod, drGetReg_pack8_0 hw0, drGetReg_pack8_1 h1B,
            ite_eq_left ⟨rfl, rfl⟩, ite_eq_left hlim, hrmod, ite_eq_right (by omega)]
        rw [drR0_nop_step S.e pN pCat cW x uPrev τ idx ans2 (drPack8_len_le ..)
          (by change idx < 2 ^ w; omega) hnop]
        congr 1
        rw [drR0StateCore_eq]
        dsimp only
        rw [drGetReg_pack8_0 hw0, drGetReg_pack8_1 h1B, drGetReg_pack8_2 hwB, drGetReg_pack8_3 htfB,
          drGetReg_pack8_4 htiB, drGetReg_pack8_5 hb2B, drGetReg_pack8_6 hw0, drGetReg_pack8_7 hw0,
          ite_eq_right (by omega : idx ≠ 0), ite_eq_right (by omega : idx ≠ 1),
          ite_eq_right (by omega : ¬ (0 : ℕ) ≠ 0), ite_eq_right hnot_last,
          hsub_eq, hmod, ite_eq_left hlim, hrdiv, hrmod,
          ite_eq_right (by omega : 1 + 2 * k ≠ 0), ite_eq_left (by omega : 1 + 2 * k ≤ 2 * m),
          ite_eq_left ⟨rfl, rfl⟩, ite_eq_left (by omega : (1 + 2 * k - 1) % 2 = 0)]
      -- Step `sub = 2 + 2 * k` (`q3`).
      set tf' : ℕ := if tf = 0 ∧ b2' = 1 ∧ ans3 = true then 1 else tf
      set ti' : ℕ := if tf = 0 ∧ b2' = 1 ∧ ans3 = true then k else ti
      have hb2'B : b2' < 2 ^ w := by dsimp [b2']; split_ifs <;> omega
      have hstepB :
          (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
            (2 + i * drStride0 S.e n + (wMin * P + (2 + 2 * k))) ans3
            (drPack8 w 0 1 wMin tf ti b2' 0 0) τ =
          (drPack8 w 0 1 wMin tf' ti' b2' 0 0, τ) := by
        set r := wMin * P + (2 + 2 * k)
        set idx := 2 + i * drStride0 S.e n + r
        have hlim : r < (drWMax S.e n + 1) * P := by
          have : (wMin + 1) * P ≤ (drWMax S.e n + 1) * P := Nat.mul_le_mul_right P (by omega)
          have : (wMin + 1) * P = wMin * P + P := by ring
          omega
        have hr_lt : r < drStride0 S.e n := by omega
        have hidx_lt : idx < 2 + pN.eval n * drStride0 S.e n := by
          have : (i + 1) * drStride0 S.e n ≤ pN.eval n * drStride0 S.e n :=
            Nat.mul_le_mul_right _ (by omega)
          have : (i + 1) * drStride0 S.e n = i * drStride0 S.e n + drStride0 S.e n := by ring
          omega
        have hnot_last : idx + 1 ≠ 2 + pN.eval n * drStride0 S.e n := by
          have : (i + 1) * drStride0 S.e n ≤ pN.eval n * drStride0 S.e n :=
            Nat.mul_le_mul_right _ (by omega)
          have : (i + 1) * drStride0 S.e n = i * drStride0 S.e n + drStride0 S.e n := by ring
          omega
        have hsub_eq : idx - 2 = i * drStride0 S.e n + r := by omega
        have hmod : (i * drStride0 S.e n + r) % drStride0 S.e n = r := by
          rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        have hrdiv : r / P = wMin := by
          dsimp only [r]
          rw [Nat.mul_comm wMin, Nat.mul_add_div hPpos, Nat.div_eq_of_lt (by omega), add_zero]
        have hrmod : r % P = 2 + 2 * k := by
          dsimp only [r]
          rw [Nat.mul_comm wMin, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hnop : drR0Cmd S.e pN pCat cW ((n, drPack8 w 0 1 wMin tf ti b2' 0 0), (idx, ans3)) =
            encBlockCmd .nop := by
          rw [drR0Cmd_eq]
          rw [ite_eq_right (by omega : ¬ idx < 2)]
          dsimp only
          rw [hsub_eq, hmod, drGetReg_pack8_0 hw0, drGetReg_pack8_1 h1B,
            ite_eq_left ⟨rfl, rfl⟩, ite_eq_left hlim, hrmod, ite_eq_right (by omega)]
        rw [drR0_nop_step S.e pN pCat cW x _ τ idx ans3 (drPack8_len_le ..)
          (by change idx < 2 ^ w; omega) hnop]
        congr 1
        rw [drR0StateCore_eq]
        dsimp only
        rw [drGetReg_pack8_0 hw0, drGetReg_pack8_1 h1B, drGetReg_pack8_2 hwB, drGetReg_pack8_3 htfB,
          drGetReg_pack8_4 htiB, drGetReg_pack8_5 hb2'B, drGetReg_pack8_6 hw0, drGetReg_pack8_7 hw0,
          ite_eq_right (by omega : idx ≠ 0), ite_eq_right (by omega : idx ≠ 1),
          ite_eq_right (by omega : ¬ (0 : ℕ) ≠ 0), ite_eq_right hnot_last,
          hsub_eq, hmod, ite_eq_left hlim, hrdiv, hrmod,
          ite_eq_right (by omega : 2 + 2 * k ≠ 0), ite_eq_left (by omega : 2 + 2 * k ≤ 2 * m),
          ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega : ¬ (2 + 2 * k - 1) % 2 = 0),
          show (2 + 2 * k - 1) / 2 = k by omega]
        dsimp only [tf', ti']
        split_ifs <;> rfl
      have hfold1 :
          (List.range (2 * k + 2)).foldl
            (fun st sub =>
              (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
                (2 + i * drStride0 S.e n + (wMin * P + sub))
                (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + sub))) st.1 st.2)
            (u0, τ) = (drPack8 w 0 1 wMin tf ti b2' 0 0, τ) := by
        rw [drFoldl_range_succ, hfold_prev, show 2 * k + 1 = 1 + 2 * k by omega]
        exact hstepA
      have hfold2 :
          (List.range (2 * (k + 1) + 1)).foldl
            (fun st sub =>
              (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
                (2 + i * drStride0 S.e n + (wMin * P + sub))
                (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + sub))) st.1 st.2)
            (u0, τ) = (drPack8 w 0 1 wMin tf' ti' b2' 0 0, τ) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, drFoldl_range_succ, hfold1,
          show 2 * k + 2 = 2 + 2 * k by omega]
        exact hstepB
      refine ⟨tf', ti', b2', ?_, ?_, ?_, ?_, hfold2, ?_, ?_⟩
      · dsimp [tf']; split_ifs <;> omega
      · dsimp [ti']; split_ifs <;> omega
      · dsimp [b2']; split_ifs <;> omega
      · intro d hd
        by_cases hle : d ≤ 2 * k + 1
        · exact hbd_prev d hle
        · have hcases : d = 2 * k + 2 ∨ d = 2 * (k + 1) + 1 := by omega
          rcases hcases with rfl | rfl
          · rw [hfold1]; exact drPack8_len_le ..
          · rw [hfold2]; exact drPack8_len_le ..
      · intro htf1
        dsimp only [tf', ti'] at htf1 ⊢
        split_ifs at htf1 ⊢ with hcond
        · obtain ⟨-, hb2eq, ha3⟩ := hcond
          have ha2 : ans2 = true := by
            dsimp only [b2'] at hb2eq; cases h2 : ans2 <;> simp [h2] at hb2eq; rfl
          exact ⟨ha2, ha3⟩
        · exact hyes_prev htf1
      · intro htf0 j hj
        dsimp only [tf'] at htf0
        have hnot_cond : ¬ (tf = 0 ∧ b2' = 1 ∧ ans3 = true) := by
          intro hc; rw [ite_eq_left hc] at htf0; omega
        rw [ite_eq_right hnot_cond] at htf0
        by_cases hjk : j < k
        · exact hno_prev htf0 j hjk
        · have hj_eq : j = k := by omega
          subst hj_eq
          rintro ⟨ha2, ha3⟩
          apply hnot_cond
          refine ⟨htf0, ?_, ha3⟩
          simp [b2', ans2, ha2]
  exact hloop m le_rfl

/-- Active weight write phase (`sub = 2 * m + 1 .. 3 * m`) at `wv = wMin`:
* If `tFound = 1` (Case A): all `m` steps are no-ops preserving state and tape.
* If `tFound = 0` (Case B, isolated circuit `C*`): overwrites `T_i[0 .. m)` in-place with `C*`. -/
theorem drR0_wMin_write_phase (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ₀ τ : List Bool) {i wMin tFound tIdx b2 : ℕ}
    (hi : i < pN.eval x.length) (hwMin : wMin ≤ drWMax S.e x.length)
    (hidxB : 2 + pN.eval x.length * drStride0 S.e x.length < 2 ^ drWBits cW x.length)
    (hregB : drWMax S.e x.length + drM S.e x.length + 4 < 2 ^ drWBits cW x.length)
    (htf : tFound = 0 ∨ tFound = 1) (htIdx : tIdx < drM S.e x.length) (hb2 : b2 ≤ 1)
    (hpref_len : drBaseOff S.e pN pCat x.length + i * drL' S.e x.length + drM S.e x.length ≤
      τ.length) :
    let n := x.length
    let w := drWBits cW n
    let m := drM S.e n
    let P := 3 * m + 1
    let u0 := drPack8 w 0 1 wMin tFound tIdx b2 0 0
    let prefOff := drBaseOff S.e pN pCat n + i * drL' S.e n
    let src : List Bool := (List.range m).map fun k =>
      drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (2 * m + 1 + k)))
    (∀ d ≤ m,
      ((List.range d).foldl
        (fun st k =>
          (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
            (2 + i * drStride0 S.e n + (wMin * P + (2 * m + 1 + k)))
            (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (2 * m + 1 + k))))
            st.1 st.2)
        (u0, τ)).1 = u0) ∧
    (tFound = 1 →
      (List.range m).foldl
        (fun st k =>
          (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
            (2 + i * drStride0 S.e n + (wMin * P + (2 * m + 1 + k)))
            (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (2 * m + 1 + k))))
            st.1 st.2)
        (u0, τ) = (u0, τ)) ∧
    (tFound = 0 →
      (List.range m).foldl
        (fun st k =>
          (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
            (2 + i * drStride0 S.e n + (wMin * P + (2 * m + 1 + k)))
            (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (2 * m + 1 + k))))
            st.1 st.2)
        (u0, τ) = (u0, τ.take prefOff ++ src ++ τ.drop (prefOff + m))) := by
  intro n w m P u0 prefOff src
  have hi' : i < pN.eval n := hi
  have hwMin' : wMin ≤ drWMax S.e n := hwMin
  have hidxB' : 2 + pN.eval n * drStride0 S.e n < 2 ^ w := hidxB
  have hregB' : drWMax S.e n + m + 4 < 2 ^ w := hregB
  have htIdx' : tIdx < m := htIdx
  have hpref_len' : prefOff + m ≤ τ.length := hpref_len
  have hstride : drStride0 S.e n = (drWMax S.e n + 1) * P + 2 := rfl
  have hm_def : m = drM S.e n := rfl
  have hpref_def : prefOff = drBaseOff S.e pN pCat n + i * drL' S.e n := rfl
  have hw0 : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1B : 1 < 2 ^ w := by omega
  have hwB : wMin < 2 ^ w := by omega
  have htfB : tFound < 2 ^ w := by omega
  have htB : tIdx < 2 ^ w := by omega
  have hb2B : b2 < 2 ^ w := by omega
  have hPpos : 0 < P := by omega
  have hstep : ∀ (k : ℕ) (hk : k < m) (cur : List Bool) (hcur : cur.length = τ.length),
      (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
        (2 + i * drStride0 S.e n + (wMin * P + (2 * m + 1 + k)))
        (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (2 * m + 1 + k))))
        u0 cur =
      (u0, if tFound = 0 then
          applyBlockCmd (.delWindow (prefOff + k) 0 [src.getD k false]) cur
        else cur) := by
    intro k hk cur hcur
    set r := wMin * P + (2 * m + 1 + k)
    set idx := 2 + i * drStride0 S.e n + r
    set bit := drR0Ans S pN pCat x τ₀ idx
    obtain ⟨hlim, hr_lt, hidx_lt, hnot_last⟩ :=
      drR0_scan_idx_bounds (d := 2 * m + 1 + k) hi' hwMin' (by omega) rfl
    change r < (drWMax S.e n + 1) * P at hlim
    change r < drStride0 S.e n at hr_lt
    change idx < 2 + pN.eval n * drStride0 S.e n at hidx_lt
    change idx + 1 ≠ 2 + pN.eval n * drStride0 S.e n at hnot_last
    have hsub_eq : idx - 2 = i * drStride0 S.e n + r := by omega
    have hdiv : (i * drStride0 S.e n + r) / drStride0 S.e n = i := by
      rw [Nat.mul_comm i, Nat.mul_add_div (by rw [drStride0_eq]; omega),
        Nat.div_eq_of_lt hr_lt, add_zero]
    have hmod : (i * drStride0 S.e n + r) % drStride0 S.e n = r := by
      rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hrdiv : r / P = wMin := by
      dsimp only [r]
      rw [Nat.mul_comm wMin, Nat.mul_add_div hPpos, Nat.div_eq_of_lt (by omega), add_zero]
    have hrmod : r % P = 2 * m + 1 + k := by
      dsimp only [r]
      rw [Nat.mul_comm wMin, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hget : src.getD k false = bit := by
      dsimp only [src]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
      rfl
    rw [drR0_ansStep_apply S.e pN pCat cW x u0 cur idx bit (drPack8_len_le ..)
      (lt_trans hidx_lt hidxB')]
    refine Prod.ext ?_ ?_
    · rw [drR0StateCore_eq]
      dsimp only
      rw [drGetReg_pack8_0 hw0, drGetReg_pack8_1 h1B, drGetReg_pack8_2 hwB, drGetReg_pack8_3 htfB,
        drGetReg_pack8_4 htB, drGetReg_pack8_5 hb2B, drGetReg_pack8_6 hw0, drGetReg_pack8_7 hw0,
        ite_eq_right (by omega : idx ≠ 0), ite_eq_right (by omega : idx ≠ 1),
        ite_eq_right (by omega : ¬ (0 : ℕ) ≠ 0), ite_eq_right hnot_last,
        hsub_eq, hmod, ite_eq_left hlim, hrmod,
        ite_eq_right (by omega : 2 * m + 1 + k ≠ 0),
        ite_eq_right (by omega : ¬ 2 * m + 1 + k ≤ 2 * m)]
    · rw [drR0Cmd_eq]
      rw [ite_eq_right (by omega : ¬ idx < 2)]
      dsimp only
      rw [hsub_eq, hdiv, hmod, drGetReg_pack8_0 hw0, drGetReg_pack8_1 h1B, drGetReg_pack8_2 hwB,
        drGetReg_pack8_3 htfB, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left hlim, hrdiv, hrmod]
      by_cases h0 : tFound = 0
      · rw [ite_eq_left ⟨by change 2 * m + 1 ≤ 2 * m + 1 + k; omega, rfl, h0⟩, ite_eq_left h0,
          show 2 * m + 1 + k - (2 * m + 1) = k by omega, hget]
        exact oneWayBlockOpFn_delWindow (by change (prefOff + k) + 0 + 1 ≤ cur.length; omega)
      · rw [ite_eq_right (fun h => h0 h.2.2), ite_eq_right h0, oneWayBlockOpFn_nop]
  have hgen : ∀ d ≤ m,
      (List.range d).foldl
        (fun st k =>
          (derandRound0 S.e pN pCat cW).toStrong.ansStep.apply x
            (2 + i * drStride0 S.e n + (wMin * P + (2 * m + 1 + k)))
            (drR0Ans S pN pCat x τ₀ (2 + i * drStride0 S.e n + (wMin * P + (2 * m + 1 + k))))
            st.1 st.2)
        (u0, τ) =
      (u0, if tFound = 0 then
          (List.range d).foldl
            (fun cur k => applyBlockCmd (.delWindow (prefOff + k) 0 [src.getD k false]) cur) τ
        else τ) := by
    intro d
    induction d with
    | zero => intro _; split_ifs <;> rfl
    | succ d ih =>
      intro hd
      rw [drFoldl_range_succ, ih (by omega)]
      have hlen : (if tFound = 0 then
            (List.range d).foldl
              (fun cur k => applyBlockCmd (.delWindow (prefOff + k) 0 [src.getD k false]) cur) τ
          else τ).length = τ.length := by
        split_ifs
        · rw [overwriteRange_spec prefOff d src τ (by omega) (by simp [src]; omega)]
          simp [List.length_take, List.length_drop, src]; omega
        · rfl
      rw [hstep d (by omega) _ hlen]
      split_ifs
      · rw [drFoldl_range_succ]
      · rfl
  refine ⟨fun d hd => by rw [hgen d hd], fun h1 => ?_, fun h0 => ?_⟩
  · rw [hgen m le_rfl, ite_eq_right (by omega)]
  · rw [hgen m le_rfl, ite_eq_left h0,
      overwriteRange_spec prefOff m src τ hpref_len (by simp [src]),
      List.take_of_length_le (show src.length ≤ m by simp [src])]


end Round0Core

end Papers.arxiv_2512_09374
