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

public import Papers.arxiv_2512_09374.OracleCatalyticSATBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Round 0 Trace for Two-Round `CL^{NP}_{2-round}` SAT Algorithms

Proves the complete Round 0 trace theorem `satRound0_trace` over all `N` end-aligned catalytic
blocks, yielding the exact three-way outcome (UNSAT, isolation at block `kComp < N`, or all `N`
blocks compressed with `N` freed trailing zero bits).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Logic.PL

/-! ### Round 0 Trace (`satRound0_trace`) -/

section Round0Trace

private theorem satRound0_ansStep_apply (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x u τ out : List Bool) (idx : ℕ) (bit : Bool)
    (hu : u.length ≤ 16 * cW * (Nat.size x.length + 1))
    (hidx : idx < 2 ^ satWBits cW x.length) :
    (satRound0 pN pCat cW).ansStep.apply x idx bit u τ out =
      (satR0StateCore pN cW x.length u idx bit,
       oneWayBlockOpFn (satR0Cmd pN pCat cW ((x.length, u), (idx, bit)), τ),
       out) := by
  rw [OneWayInPlaceStreamStep.apply_eq, satRound0_ansStep_stateFn,
    satRound0_ansStep_tapeFn, satRound0_ansStep_emitFn]
  dsimp only
  have htakeU : u.take (16 * cW * (Nat.size x.length + 1)) = u := List.take_of_length_le hu
  have htakeI : decFixed ((Nat.bits idx).take (4 * cW * (Nat.size x.length + 1))) = idx :=
    take_natBits_of_lt hidx (satWBits_le_capI cW x.length)
  simp only [ctxReadSlice_eq, htakeU, htakeI, auxReadFn_eq, auxParse_encPair, Option.elim_some,
    List.append_nil]

private theorem satR0_nop_step (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x u τ out : List Bool) (idx : ℕ) (bit : Bool)
    (hu : u.length ≤ 16 * cW * (Nat.size x.length + 1))
    (hidx : idx < 2 ^ satWBits cW x.length)
    (hnop : satR0Cmd pN pCat cW ((x.length, u), (idx, bit)) = encBlockCmd .nop) :
    (satRound0 pN pCat cW).ansStep.apply x idx bit u τ out =
      (satR0StateCore pN cW x.length u idx bit, τ, out) := by
  rw [satRound0_ansStep_apply pN pCat cW x u τ out idx bit hu hidx, hnop, oneWayBlockOpFn_nop]

/-- Oracle answer function for Round 0 queries on `(φ, τ₀)`. -/
private noncomputable def satR0Ans (pN pCat : Polynomial ℕ) (φ : CNF ℕ) (τ₀ : List Bool)
    (idx : ℕ) : Bool :=
  let _ := Classical.propDecidable
  let x := encCNF φ
  let n := x.length
  let q := encPair (encPair encBits encBits) encBits
    ((x, satR0QMeta (((n, []), τ₀.length), idx)),
     (τ₀.drop (satR0QOff pN pCat (((n, []), τ₀.length), idx))).take (satL n))
  decide (q ∈ satOracle)

private theorem satR0_ansList_eq (pN pCat : Polynomial ℕ) (cW : ℕ) (φ : CNF ℕ) (τ₀ : List Bool) :
    let x := encCNF φ
    ((satRound0 pN pCat cW).qGen ((x, []), τ₀)).map
        (fun q => @decide (q ∈ satOracle) (Classical.propDecidable _)) =
      (List.range (pN.eval x.length * satStride0 x.length)).map (satR0Ans pN pCat φ τ₀) := by
  intro x
  simp_rw [satRound0_qGen, sliceQueryList_eq, satR0QCount_eq, satR0QLen_eq]
  rw [List.map_map]
  refine List.map_congr_left fun idx _ => ?_
  rfl

private theorem satR0Ans_q1 (pN pCat : Polynomial ℕ) (φ : CNF ℕ) (τ₀ : List Bool)
    {i r : ℕ} (hr : r < satWMax (encCNF φ).length + 1) :
    let x := encCNF φ
    let n := x.length
    let blk := satBlk (satBaseOff pN pCat n) (satL n) τ₀ i
    satR0Ans pN pCat φ τ₀ (i * satStride0 n + r) = true ↔
      ∃ y : List Bool, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
        weightSum (satM n) (satB n) blk y = r := by
  classical
  intro x n blk
  change r < satWMax n + 1 at hr
  have hs0 : 0 < satStride0 n := by rw [satStride0_eq]; omega
  have hr_lt : r < satStride0 n := by rw [satStride0_eq]; nlinarith
  have hdiv : (i * satStride0 n + r) / satStride0 n = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div hs0, Nat.div_eq_of_lt hr_lt, add_zero]
  have hmod : (i * satStride0 n + r) % satStride0 n = r := by
    rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  unfold satR0Ans; dsimp only
  rw [decide_eq_true_iff, satR0QMeta_eq, satR0QOff_eq]; dsimp only
  rw [hdiv, hmod, ite_eq_left hr]
  change encSatQuery ((x, (0, r, 0)), blk) ∈ satOracle ↔ _
  exact mem_satOracle_q1 φ r blk

private theorem satR0Ans_q2 (pN pCat : Polynomial ℕ) (φ : CNF ℕ) (τ₀ : List Bool)
    {i wv j : ℕ} (hwv : wv < satWMax (encCNF φ).length + 1) (hj : j < satM (encCNF φ).length) :
    let x := encCNF φ
    let n := x.length
    let blk := satBlk (satBaseOff pN pCat n) (satL n) τ₀ i
    let r := (satWMax n + 1) + (wv * (2 * satM n) + 2 * j)
    satR0Ans pN pCat φ τ₀ (i * satStride0 n + r) = true ↔
      ∃ y : List Bool, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
        y.getD j false = true ∧ weightSum (satM n) (satB n) blk y = wv := by
  classical
  intro x n blk r
  change wv < satWMax n + 1 at hwv
  change j < satM n at hj
  have h2m : 0 < 2 * satM n := by rw [satM_eq]; omega
  have hr_ge : ¬ r < satWMax n + 1 := by dsimp only [r]; omega
  have hr_lim : r < (satWMax n + 1) * (2 * satM n + 1) := by
    dsimp only [r]
    have h1 : (wv + 1) * (2 * satM n) ≤ (satWMax n + 1) * (2 * satM n) :=
      Nat.mul_le_mul_right _ hwv
    nlinarith
  have hs0 : 0 < satStride0 n := by rw [satStride0_eq]; omega
  have hr_lt : r < satStride0 n := by rw [satStride0_eq]; omega
  have hdiv : (i * satStride0 n + r) / satStride0 n = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div hs0, Nat.div_eq_of_lt hr_lt, add_zero]
  have hmod : (i * satStride0 n + r) % satStride0 n = r := by
    rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  have ht : r - (satWMax n + 1) = wv * (2 * satM n) + 2 * j := by dsimp only [r]; omega
  have hdv : (wv * (2 * satM n) + 2 * j) / (2 * satM n) = wv := by
    rw [Nat.mul_comm wv, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), add_zero]
  have hmd : (wv * (2 * satM n) + 2 * j) % (2 * satM n) = 2 * j := by
    rw [Nat.mul_comm wv, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold satR0Ans; dsimp only
  rw [decide_eq_true_iff, satR0QMeta_eq, satR0QOff_eq]; dsimp only
  rw [hdiv, hmod, ite_eq_right hr_ge, ite_eq_left hr_lim, ht, hdv, hmd]
  have hj2 : (2 * j) / 2 = j := by omega
  have hm2 : (2 * j) % 2 = 0 := by omega
  rw [hj2, hm2, ite_eq_left rfl]
  change encSatQuery ((x, (1, wv, j)), blk) ∈ satOracle ↔ _
  exact mem_satOracle_q2 φ wv j blk

private theorem satR0Ans_q3 (pN pCat : Polynomial ℕ) (φ : CNF ℕ) (τ₀ : List Bool)
    {i wv j : ℕ} (hwv : wv < satWMax (encCNF φ).length + 1) (hj : j < satM (encCNF φ).length) :
    let x := encCNF φ
    let n := x.length
    let blk := satBlk (satBaseOff pN pCat n) (satL n) τ₀ i
    let r := (satWMax n + 1) + (wv * (2 * satM n) + 2 * j + 1)
    satR0Ans pN pCat φ τ₀ (i * satStride0 n + r) = true ↔
      ∃ y : List Bool, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
        y.getD j false = false ∧ weightSum (satM n) (satB n) blk y = wv := by
  classical
  intro x n blk r
  change wv < satWMax n + 1 at hwv
  change j < satM n at hj
  have h2m : 0 < 2 * satM n := by rw [satM_eq]; omega
  have hr_ge : ¬ r < satWMax n + 1 := by dsimp only [r]; omega
  have hr_lim : r < (satWMax n + 1) * (2 * satM n + 1) := by
    dsimp only [r]
    have h1 : (wv + 1) * (2 * satM n) ≤ (satWMax n + 1) * (2 * satM n) :=
      Nat.mul_le_mul_right _ hwv
    nlinarith
  have hs0 : 0 < satStride0 n := by rw [satStride0_eq]; omega
  have hr_lt : r < satStride0 n := by rw [satStride0_eq]; omega
  have hdiv : (i * satStride0 n + r) / satStride0 n = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div hs0, Nat.div_eq_of_lt hr_lt, add_zero]
  have hmod : (i * satStride0 n + r) % satStride0 n = r := by
    rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  have ht : r - (satWMax n + 1) = wv * (2 * satM n) + (2 * j + 1) := by dsimp only [r]; omega
  have hdv : (wv * (2 * satM n) + (2 * j + 1)) / (2 * satM n) = wv := by
    rw [Nat.mul_comm wv, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), add_zero]
  have hmd : (wv * (2 * satM n) + (2 * j + 1)) % (2 * satM n) = 2 * j + 1 := by
    rw [Nat.mul_comm wv, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold satR0Ans; dsimp only
  rw [decide_eq_true_iff, satR0QMeta_eq, satR0QOff_eq]; dsimp only
  rw [hdiv, hmod, ite_eq_right hr_ge, ite_eq_left hr_lim, ht, hdv, hmd]
  have hj2 : (2 * j + 1) / 2 = j := by omega
  have hm2 : ¬ (2 * j + 1) % 2 = 0 := by omega
  rw [hj2, ite_eq_right hm2]
  change encSatQuery ((x, (2, wv, j)), blk) ∈ satOracle ↔ _
  exact mem_satOracle_q3 φ wv j blk

/-- Once `mode ≠ 0` (`1` or `2`), every remaining Round 0 step keeps registers and tape untouched,
except that the final step `idx + 1 = N * s0` formats the bypass handoff. -/
private theorem satR0_frozen_steps (pN pCat : Polynomial ℕ) (cW : ℕ) (φ : CNF ℕ) (τ₀ τ : List Bool)
    {start len a0 a1 a2 a3 a4 a5 a6 a7 : ℕ}
    (hmode : a0 ≠ 0) (ha0 : a0 < 2 ^ satWBits cW (encCNF φ).length)
    (ha1 : a1 < 2 ^ satWBits cW (encCNF φ).length) (ha2 : a2 < 2 ^ satWBits cW (encCNF φ).length)
    (ha3 : a3 < 2 ^ satWBits cW (encCNF φ).length) (ha4 : a4 < 2 ^ satWBits cW (encCNF φ).length)
    (ha5 : a5 < 2 ^ satWBits cW (encCNF φ).length) (ha6 : a6 < 2 ^ satWBits cW (encCNF φ).length)
    (ha7 : a7 < 2 ^ satWBits cW (encCNF φ).length)
    (hlim : start + len ≤ pN.eval (encCNF φ).length * satStride0 (encCNF φ).length)
    (hidxB : pN.eval (encCNF φ).length * satStride0 (encCNF φ).length <
      2 ^ satWBits cW (encCNF φ).length) :
    let x := encCNF φ
    let w := satWBits cW x.length
    let u0 := pack8 w a0 a1 a2 a3 a4 a5 a6 a7
    let stepFn := fun (st : List Bool × List Bool × List Bool) (idx : ℕ) =>
      (satRound0 pN pCat cW).ansStep.apply x idx (satR0Ans pN pCat φ τ₀ idx) st.1 st.2.1 st.2.2
    (∀ d ≤ len,
      let st := (List.range d).foldl (fun s r => stepFn s (start + r)) (u0, τ, [])
      st.1.length ≤ 32 * (cW + 1) * (Nat.size x.length + 1) ∧
      st.2.1 = τ ∧ st.2.2 = [] ∧
      st.1 = if d ≠ 0 ∧ start + d = pN.eval x.length * satStride0 x.length then
        false :: frame (pack8 w a0 a6 a7 0 0 0 0 0) else u0) := by
  intro x w u0 stepFn d hd
  change a0 < 2 ^ w at ha0; change a1 < 2 ^ w at ha1; change a2 < 2 ^ w at ha2
  change a3 < 2 ^ w at ha3; change a4 < 2 ^ w at ha4; change a5 < 2 ^ w at ha5
  change a6 < 2 ^ w at ha6; change a7 < 2 ^ w at ha7
  change start + len ≤ pN.eval x.length * satStride0 x.length at hlim
  change pN.eval x.length * satStride0 x.length < 2 ^ w at hidxB
  induction d with
  | zero =>
    refine ⟨satR0_uLen_le_uBound cW x.length _ _ _ _ _ _ _ _, rfl, rfl, ?_⟩
    simp
  | succ d ih =>
    obtain ⟨_, hτ, hout, hu_eq⟩ := ih (by omega)
    have hlt : start + d < pN.eval x.length * satStride0 x.length := by omega
    have hne_prev : ¬ (d ≠ 0 ∧ start + d = pN.eval x.length * satStride0 x.length) := by omega
    rw [ite_eq_right hne_prev] at hu_eq
    rw [foldl_range_succ]
    set st := (List.range d).foldl (fun s r => stepFn s (start + r)) (u0, τ, [])
    have hst_eq : st = (u0, τ, []) := Prod.ext hu_eq (Prod.ext hτ hout)
    rw [hst_eq]
    dsimp only [stepFn]
    have hnop : satR0Cmd pN pCat cW
        ((x.length, u0), (start + d, satR0Ans pN pCat φ τ₀ (start + d))) = encBlockCmd .nop := by
      rw [satR0Cmd_eq]; dsimp only [u0]; rw [getReg_pack8_0 ha0]; simp [hmode]
    rw [satR0_nop_step pN pCat cW x u0 τ [] (start + d) _
      (satR0_uLen_pack8 cW x.length _ _ _ _ _ _ _ _) (by change start + d < 2 ^ w; omega) hnop]
    have hcore : satR0StateCore pN cW x.length u0 (start + d)
        (satR0Ans pN pCat φ τ₀ (start + d)) =
        if start + (d + 1) = pN.eval x.length * satStride0 x.length then
          false :: frame (pack8 w a0 a6 a7 0 0 0 0 0) else u0 := by
      rw [satR0StateCore_eq]; dsimp only [u0, w]
      rw [getReg_pack8_0 ha0, getReg_pack8_1 ha1, getReg_pack8_2 ha2, getReg_pack8_3 ha3,
        getReg_pack8_4 ha4, getReg_pack8_5 ha5, getReg_pack8_6 ha6, getReg_pack8_7 ha7]
      rw [ite_eq_left hmode, getReg_pack8_0 ha0, getReg_pack8_6 ha6, getReg_pack8_7 ha7,
        ite_eq_right hmode, show start + d + 1 = start + (d + 1) by omega]
    rw [hcore]
    have hcond : (d + 1 ≠ 0 ∧ start + (d + 1) = pN.eval x.length * satStride0 x.length) ↔
        start + (d + 1) = pN.eval x.length * satStride0 x.length := by omega
    rw [ite_congr (propext hcond) (fun _ => rfl) (fun _ => rfl)]
    refine ⟨?_, rfl, rfl, rfl⟩
    split_ifs
    · exact length_frame_pack8_le cW x.length _ _ _ _ _ _ _ _
    · exact satR0_uLen_le_uBound cW x.length _ _ _ _ _ _ _ _

private theorem satR0Cmd_nop_of_mod_ne (pN pCat : Polynomial ℕ) (cW n : ℕ) (u : List Bool)
    (idx : ℕ) (ans : Bool)
    (h1 : idx % satStride0 n ≠ satStride0 n - 2)
    (h2 : idx % satStride0 n ≠ satStride0 n - 1) :
    satR0Cmd pN pCat cW ((n, u), (idx, ans)) = encBlockCmd .nop := by
  rw [satR0Cmd_eq]; dsimp only; simp [h1, h2]

private theorem satR0_block_phase1 (pN pCat : Polynomial ℕ) (cW : ℕ) (φ : CNF ℕ)
    (τ₀ τIn : List Bool) {i wMin : ℕ}
    (hi : i < pN.eval (encCNF φ).length)
    (hidxB : pN.eval (encCNF φ).length * satStride0 (encCNF φ).length <
      2 ^ satWBits cW (encCNF φ).length)
    (hwMin_ex : ∃ y : List Bool, y.length = satM (encCNF φ).length ∧
      satCanonical (satM (encCNF φ).length) φ y = true ∧
      weightSum (satM (encCNF φ).length) (satB (encCNF φ).length)
        (satBlk (satBaseOff pN pCat (encCNF φ).length) (satL (encCNF φ).length) τ₀ i) y = wMin)
    (hwMin_le : ∀ y : List Bool, y.length = satM (encCNF φ).length →
      satCanonical (satM (encCNF φ).length) φ y = true →
      wMin ≤ weightSum (satM (encCNF φ).length) (satB (encCNF φ).length)
        (satBlk (satBaseOff pN pCat (encCNF φ).length) (satL (encCNF φ).length) τ₀ i) y)
    (hwMin_max : wMin ≤ satWMax (encCNF φ).length) :
    let x := encCNF φ
    let n := x.length
    let w := satWBits cW n
    let s0 := satStride0 n
    let u0 := pack8 w 0 0 0 0 0 0 0 0
    let stepFn := fun (st : List Bool × List Bool × List Bool) (idx : ℕ) =>
      (satRound0 pN pCat cW).ansStep.apply x idx (satR0Ans pN pCat φ τ₀ idx) st.1 st.2.1 st.2.2
    ∀ d ≤ satWMax n + 1,
      (List.range d).foldl (fun s r => stepFn s (i * s0 + r)) (u0, τIn, []) =
        (if d ≤ wMin then u0 else pack8 w 0 1 wMin 0 0 0 0 0, τIn, []) := by
  intro x n w s0 u0 stepFn d hd
  change i < pN.eval n at hi
  change pN.eval n * s0 < 2 ^ w at hidxB
  change wMin ≤ satWMax n at hwMin_max
  have hs0_pos : 0 < s0 := by dsimp only [s0]; rw [satStride0_eq]; omega
  have hN_pos : 1 ≤ pN.eval n := by omega
  have h0_lt : 0 < 2 ^ w := by
    have : 1 ≤ pN.eval n * s0 := Nat.mul_pos hN_pos hs0_pos; omega
  have h1_lt : 1 < 2 ^ w := by
    have h3 : 3 ≤ s0 := by dsimp only [s0]; rw [satStride0_eq]; nlinarith [Nat.succ_pos n]
    have : s0 ≤ pN.eval n * s0 := Nat.le_mul_of_pos_left s0 hN_pos; omega
  have hwMin_lt : wMin < 2 ^ w := by
    have : satWMax n + 1 < s0 := by dsimp only [s0]; rw [satStride0_eq]; nlinarith [Nat.succ_pos n]
    have : s0 ≤ pN.eval n * s0 := Nat.le_mul_of_pos_left s0 hN_pos; omega
  induction d with
  | zero => simp
  | succ d ih =>
    rw [foldl_range_succ, ih (by omega)]
    have hd_lt : d < satWMax n + 1 := by omega
    have hprod_le : satWMax n + 1 ≤ (satWMax n + 1) * (2 * satM n + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hd_s0 : d < s0 := by dsimp only [s0]; rw [satStride0_eq]; omega
    have hnot_last : i * s0 + d + 1 ≠ pN.eval n * s0 := by
      have hle : (i + 1) * s0 ≤ pN.eval n * s0 := Nat.mul_le_mul_right s0 hi
      have hm : (i + 1) * s0 = i * s0 + s0 := by ring
      have : d < s0 - 1 := by dsimp only [s0]; rw [satStride0_eq]; omega
      omega
    have hlt_tot : i * s0 + d < 2 ^ w := by
      have hle : (i + 1) * s0 ≤ pN.eval n * s0 := Nat.mul_le_mul_right s0 hi
      have hm : (i + 1) * s0 = i * s0 + s0 := by ring
      omega
    have hmod_d : (i * s0 + d) % s0 = d := by
      rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_s0]
    have hnop_any : ∀ u, satR0Cmd pN pCat cW
        ((n, u), (i * s0 + d, satR0Ans pN pCat φ τ₀ (i * s0 + d))) = encBlockCmd .nop := fun u =>
      satR0Cmd_nop_of_mod_ne pN pCat cW n u _ _ (by rw [hmod_d]; rw [satStride0_eq]; omega)
        (by rw [hmod_d]; rw [satStride0_eq]; omega)
    dsimp only [stepFn]
    by_cases hdw : d < wMin
    · rw [ite_eq_left (by omega : d ≤ wMin), ite_eq_left (by omega : d + 1 ≤ wMin)]
      rw [satR0_nop_step pN pCat cW x u0 τIn [] (i * s0 + d) _
        (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) hlt_tot (hnop_any u0)]
      have hfalse : satR0Ans pN pCat φ τ₀ (i * s0 + d) = false := by
        refine Bool.eq_false_iff.mpr fun ht => ?_
        obtain ⟨y, hy, hcan, hwy⟩ := (satR0Ans_q1 pN pCat φ τ₀ hd_lt).mp ht
        have := hwMin_le y hy hcan; omega
      congr 1
      rw [satR0StateCore_eq]; dsimp only [u0, w, s0]
      rw [ite_eq_right hnot_last, hmod_d, getReg_pack8_0 h0_lt, getReg_pack8_1 h0_lt,
        getReg_pack8_2 h0_lt, getReg_pack8_3 h0_lt, getReg_pack8_4 h0_lt, getReg_pack8_5 h0_lt,
        getReg_pack8_6 h0_lt, getReg_pack8_7 h0_lt, ite_eq_right (not_not.mpr rfl),
        ite_eq_left hd_lt, hfalse, ite_eq_right (by simp)]
    · by_cases hdeq : d = wMin
      · subst hdeq
        rw [ite_eq_left le_rfl, ite_eq_right (by omega : ¬ d + 1 ≤ d)]
        rw [satR0_nop_step pN pCat cW x u0 τIn [] (i * s0 + d) _
          (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) hlt_tot (hnop_any u0)]
        have htrue : satR0Ans pN pCat φ τ₀ (i * s0 + d) = true :=
          (satR0Ans_q1 pN pCat φ τ₀ hd_lt).mpr hwMin_ex
        congr 1
        rw [satR0StateCore_eq]; dsimp only [u0, w, s0]
        rw [ite_eq_right hnot_last, hmod_d, getReg_pack8_0 h0_lt, getReg_pack8_1 h0_lt,
          getReg_pack8_2 h0_lt, getReg_pack8_3 h0_lt, getReg_pack8_4 h0_lt, getReg_pack8_5 h0_lt,
          getReg_pack8_6 h0_lt, getReg_pack8_7 h0_lt, ite_eq_right (not_not.mpr rfl),
          ite_eq_left hd_lt, htrue, ite_eq_left ⟨rfl, rfl⟩]
      · rw [ite_eq_right (by omega : ¬ d ≤ wMin), ite_eq_right (by omega : ¬ d + 1 ≤ wMin)]
        set u1 := pack8 w 0 1 wMin 0 0 0 0 0
        rw [satR0_nop_step pN pCat cW x u1 τIn [] (i * s0 + d) _
          (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) hlt_tot (hnop_any u1)]
        congr 1
        rw [satR0StateCore_eq]; dsimp only [u1, w, s0]
        rw [ite_eq_right hnot_last, hmod_d, getReg_pack8_0 h0_lt, getReg_pack8_1 h1_lt,
          getReg_pack8_2 hwMin_lt, getReg_pack8_3 h0_lt, getReg_pack8_4 h0_lt, getReg_pack8_5 h0_lt,
          getReg_pack8_6 h0_lt, getReg_pack8_7 h0_lt, ite_eq_right (not_not.mpr rfl),
          ite_eq_left hd_lt, ite_eq_right (by omega)]

private theorem satR0_block_phase2 (pN pCat : Polynomial ℕ) (cW : ℕ) (φ : CNF ℕ)
    (τ₀ τIn : List Bool) {i wMin : ℕ}
    (hi : i < pN.eval (encCNF φ).length)
    (hidxB : pN.eval (encCNF φ).length * satStride0 (encCNF φ).length <
      2 ^ satWBits cW (encCNF φ).length)
    (hwMin_max : wMin ≤ satWMax (encCNF φ).length)
    (hstart :
      (List.range (satWMax (encCNF φ).length + 1)).foldl
        (fun s r => (satRound0 pN pCat cW).ansStep.apply (encCNF φ)
          (i * satStride0 (encCNF φ).length + r)
          (satR0Ans pN pCat φ τ₀ (i * satStride0 (encCNF φ).length + r)) s.1 s.2.1 s.2.2)
        (pack8 (satWBits cW (encCNF φ).length) 0 0 0 0 0 0 0 0, τIn, []) =
      (pack8 (satWBits cW (encCNF φ).length) 0 1 wMin 0 0 0 0 0, τIn, [])) :
    let x := encCNF φ
    let n := x.length
    let w := satWBits cW n
    let base := satBaseOff pN pCat n
    let L := satL n
    let B := satB n
    let s0 := satStride0 n
    let u0 := pack8 w 0 0 0 0 0 0 0 0
    let stepFn := fun (st : List Bool × List Bool × List Bool) (idx : ℕ) =>
      (satRound0 pN pCat cW).ansStep.apply x idx (satR0Ans pN pCat φ τ₀ idx) st.1 st.2.1 st.2.2
    ∀ d ≤ (satWMax n + 1) * (2 * satM n),
      ∃ hasT jT b2 : ℕ, hasT ≤ 1 ∧ jT < satM n ∧ b2 ≤ 1 ∧
        (List.range ((satWMax n + 1) + d)).foldl (fun s r => stepFn s (i * s0 + r))
          (u0, τIn, []) = (pack8 w 0 1 wMin hasT jT b2 0 0, τIn, []) ∧
        (hasT = 1 →
          (∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
            y.getD jT false = true ∧ weightSum (satM n) B (satBlk base L τ₀ i) y = wMin) ∧
          (∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
            y.getD jT false = false ∧ weightSum (satM n) B (satBlk base L τ₀ i) y = wMin)) ∧
        (∀ j < satM n, wMin * (2 * satM n) + 2 * j + 1 < d →
          (∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
            y.getD j false = true ∧ weightSum (satM n) B (satBlk base L τ₀ i) y = wMin) →
          (∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
            y.getD j false = false ∧ weightSum (satM n) B (satBlk base L τ₀ i) y = wMin) →
          hasT = 1) ∧
        (∀ j < satM n, d = wMin * (2 * satM n) + 2 * j + 1 →
          (b2 = 1 ↔ ∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
            y.getD j false = true ∧ weightSum (satM n) B (satBlk base L τ₀ i) y = wMin)) := by
  intro x n w base L B s0 u0 stepFn d hd
  change i < pN.eval n at hi
  change pN.eval n * s0 < 2 ^ w at hidxB
  change wMin ≤ satWMax n at hwMin_max
  have hs0_pos : 0 < s0 := by dsimp only [s0]; rw [satStride0_eq]; omega
  have hN_pos : 1 ≤ pN.eval n := by omega
  have h3_le : 3 ≤ s0 := by dsimp only [s0]; rw [satStride0_eq]; nlinarith [Nat.succ_pos n]
  have hs0_le : s0 ≤ pN.eval n * s0 := Nat.le_mul_of_pos_left s0 hN_pos
  have h0_lt : 0 < 2 ^ w := by omega
  have h1_lt : 1 < 2 ^ w := by omega
  have hwMax_lt : satWMax n < 2 ^ w := by
    have : satWMax n + 1 < s0 := by dsimp only [s0]; rw [satStride0_eq]; nlinarith [Nat.succ_pos n]
    omega
  have hwMin_lt : wMin < 2 ^ w := lt_of_le_of_lt hwMin_max hwMax_lt
  have hm_lt : satM n < 2 ^ w := by
    have : satM n ≤ satWMax n := by rw [satWMax_eq, satM_eq]; nlinarith
    omega
  have h2m : 0 < 2 * satM n := by rw [satM_eq]; omega
  induction d with
  | zero =>
    refine ⟨0, 0, 0, by omega, Nat.succ_pos n, by omega, hstart, by simp,
      fun _ _ h => by omega, fun _ _ h => by omega⟩
  | succ d ih =>
    obtain ⟨hasT, jT, b2, hT_le, hjT_lt, hb2_le, hrun, hT_spec, hT_comp, hb2_spec⟩ := ih (by omega)
    set r := (satWMax n + 1) + d
    have hsum_lim : (satWMax n + 1) + (satWMax n + 1) * (2 * satM n) =
        (satWMax n + 1) * (2 * satM n + 1) := by ring
    have hr_ge : ¬ r < satWMax n + 1 := by dsimp only [r]; omega
    have hr_lim : r < (satWMax n + 1) * (2 * satM n + 1) := by dsimp only [r]; omega
    have hr_s0 : r < s0 := by dsimp only [s0]; rw [satStride0_eq]; omega
    have hnot_last : i * s0 + r + 1 ≠ pN.eval n * s0 := by
      have hle : (i + 1) * s0 ≤ pN.eval n * s0 := Nat.mul_le_mul_right s0 hi
      have hm : (i + 1) * s0 = i * s0 + s0 := by ring
      have : r < s0 - 1 := by dsimp only [s0]; rw [satStride0_eq]; omega
      omega
    have hlt_tot : i * s0 + r < 2 ^ w := by
      have hle : (i + 1) * s0 ≤ pN.eval n * s0 := Nat.mul_le_mul_right s0 hi
      have hm : (i + 1) * s0 = i * s0 + s0 := by ring
      omega
    have hmod_r : (i * s0 + r) % s0 = r := by
      rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_s0]
    rw [show (satWMax n + 1) + (d + 1) = r + 1 by omega, foldl_range_succ, hrun]
    set uCur := pack8 w 0 1 wMin hasT jT b2 0 0
    have hT_lt : hasT < 2 ^ w := by omega
    have hjT_w : jT < 2 ^ w := lt_trans hjT_lt hm_lt
    have hb2_lt : b2 < 2 ^ w := by omega
    have hnop : satR0Cmd pN pCat cW ((n, uCur), (i * s0 + r, satR0Ans pN pCat φ τ₀ (i * s0 + r)))
        = encBlockCmd .nop :=
      satR0Cmd_nop_of_mod_ne pN pCat cW n uCur _ _ (by rw [hmod_r]; rw [satStride0_eq]; omega)
        (by rw [hmod_r]; rw [satStride0_eq]; omega)
    dsimp only [stepFn]
    rw [satR0_nop_step pN pCat cW x uCur τIn [] (i * s0 + r) _
      (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) hlt_tot hnop]
    have hr_sub : r - (satWMax n + 1) = d := by dsimp only [r]; omega
    set wv := d / (2 * satM n)
    set rem := d % (2 * satM n)
    set j := rem / 2
    set isQ3 := rem % 2
    have hrem_lt : rem < 2 * satM n := Nat.mod_lt d h2m
    have hj_lt : j < satM n := by omega
    have hd_decomp : d = wv * (2 * satM n) + rem := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod d (2 * satM n)).symm
    have hcore_rw : satR0StateCore pN cW n uCur (i * s0 + r) (satR0Ans pN pCat φ τ₀ (i * s0 + r)) =
        if wv = wMin then
          if isQ3 = 0 then
            pack8 w 0 1 wMin hasT jT (if satR0Ans pN pCat φ τ₀ (i * s0 + r) then 1 else 0) 0 0
          else if hasT = 0 ∧ b2 = 1 ∧ satR0Ans pN pCat φ τ₀ (i * s0 + r) = true then
            pack8 w 0 1 wMin 1 j b2 0 0
          else pack8 w 0 1 wMin hasT jT b2 0 0
        else pack8 w 0 1 wMin hasT jT b2 0 0 := by
      rw [satR0StateCore_eq]; dsimp only [uCur, w, s0]
      rw [ite_eq_right hnot_last, hmod_r, getReg_pack8_0 h0_lt, getReg_pack8_1 h1_lt,
        getReg_pack8_2 hwMin_lt, getReg_pack8_3 hT_lt, getReg_pack8_4 hjT_w, getReg_pack8_5 hb2_lt,
        getReg_pack8_6 h0_lt, getReg_pack8_7 h0_lt, ite_eq_right (not_not.mpr rfl),
        ite_eq_right hr_ge, ite_eq_left hr_lim, hr_sub]
      simp only [wv, rem, j, isQ3, true_and]
    rw [hcore_rw]
    by_cases hwv_eq : wv = wMin
    · rw [ite_eq_left hwv_eq]
      rw [hwv_eq] at hd_decomp
      by_cases hq3 : isQ3 = 0
      · rw [ite_eq_left hq3]
        have hr_eq : r = (satWMax n + 1) + (wMin * (2 * satM n) + 2 * j) := by
          dsimp only [r]; omega
        refine ⟨hasT, jT, if satR0Ans pN pCat φ τ₀ (i * s0 + r) then 1 else 0,
          hT_le, hjT_lt, by split_ifs <;> omega, rfl, hT_spec, ?_, ?_⟩
        · intro j' hj' hlt' h2 h3; exact hT_comp j' hj' (by omega) h2 h3
        · intro j' hj' heq'
          have hj_eq : j' = j := by omega
          subst hj_eq
          rw [hr_eq]
          have hiff := satR0Ans_q2 pN pCat φ τ₀ (i := i) (by omega : wMin < satWMax n + 1) hj'
          change satR0Ans pN pCat φ τ₀
            (i * s0 + ((satWMax n + 1) + (wMin * (2 * satM n) + 2 * j))) = true ↔ _ at hiff
          rw [← hiff]
          cases satR0Ans pN pCat φ τ₀
            (i * s0 + ((satWMax n + 1) + (wMin * (2 * satM n) + 2 * j))) <;> simp
      · rw [ite_eq_right hq3]
        have hd_eq : d = wMin * (2 * satM n) + 2 * j + 1 := by omega
        have hr_eq : r = (satWMax n + 1) + (wMin * (2 * satM n) + 2 * j + 1) := by
          dsimp only [r]; omega
        have hb2_iff := hb2_spec j hj_lt hd_eq
        have hq3_iff : satR0Ans pN pCat φ τ₀ (i * s0 + r) = true ↔
            ∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
              y.getD j false = false ∧ weightSum (satM n) B (satBlk base L τ₀ i) y = wMin := by
          rw [hr_eq]; exact satR0Ans_q3 pN pCat φ τ₀ (by omega : wMin < satWMax n + 1) hj_lt
        by_cases htrig : hasT = 0 ∧ b2 = 1 ∧ satR0Ans pN pCat φ τ₀ (i * s0 + r) = true
        · rw [ite_eq_left htrig]
          refine ⟨1, j, b2, le_rfl, hj_lt, hb2_le, rfl,
            fun _ => ⟨hb2_iff.mp htrig.2.1, hq3_iff.mp htrig.2.2⟩,
            fun _ _ _ _ _ => rfl, fun j' _ heq' => by omega⟩
        · rw [ite_eq_right htrig]
          refine ⟨hasT, jT, b2, hT_le, hjT_lt, hb2_le, rfl, hT_spec, ?_,
            fun j' _ heq' => by omega⟩
          intro j' hj' hlt' h2 h3
          by_cases hjeq : j' = j
          · subst hjeq
            have hb2_1 : b2 = 1 := hb2_iff.mpr h2
            have hq3_t : satR0Ans pN pCat φ τ₀ (i * s0 + r) = true := hq3_iff.mpr h3
            by_contra hne1; exact htrig ⟨by omega, hb2_1, hq3_t⟩
          · exact hT_comp j' hj' (by omega) h2 h3
    · rw [ite_eq_right hwv_eq]
      refine ⟨hasT, jT, b2, hT_le, hjT_lt, hb2_le, rfl, hT_spec, ?_, ?_⟩
      · intro j' hj' hlt' h2 h3
        have hne : wv * (2 * satM n) + rem ≠ wMin * (2 * satM n) + (2 * j' + 1) := by
          intro heq
          have hdiv1 := congrArg (· / (2 * satM n)) heq
          rw [Nat.mul_comm wv, Nat.mul_add_div h2m, Nat.div_eq_of_lt hrem_lt, add_zero,
            Nat.mul_comm wMin, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), add_zero] at hdiv1
          exact hwv_eq hdiv1
        exact hT_comp j' hj' (by omega) h2 h3
      · intro j' hj' heq'
        exfalso
        by_cases hlt1 : rem + 1 < 2 * satM n
        · have h2 : wv * (2 * satM n) + (rem + 1) = wMin * (2 * satM n) + (2 * j' + 1) := by omega
          have hd2 := congrArg (· / (2 * satM n)) h2
          rw [Nat.mul_comm wv, Nat.mul_add_div h2m, Nat.div_eq_of_lt hlt1, add_zero,
            Nat.mul_comm wMin, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), add_zero] at hd2
          exact hwv_eq hd2
        · have h2 : (wv + 1) * (2 * satM n) + 0 = wMin * (2 * satM n) + (2 * j' + 1) := by
            have hmul : (wv + 1) * (2 * satM n) = wv * (2 * satM n) + 2 * satM n := by ring
            omega
          have hm2 := congrArg (· % (2 * satM n)) h2
          rw [Nat.mul_comm (wv + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt h2m,
            Nat.mul_comm wMin, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hm2
          omega

private theorem satR0_stride_bounds {n w N i : ℕ} (hi : i < N)
    (hidxB : N * satStride0 n < 2 ^ w) :
    satStride0 n = (satWMax n + 1) * (2 * satM n + 1) + 2 ∧
    3 ≤ satStride0 n ∧ 0 < satStride0 n ∧ 1 ≤ N ∧ 3 ≤ N * satStride0 n ∧
    0 < 2 ^ w ∧ 1 < 2 ^ w ∧
    (∀ r < satStride0 n, i * satStride0 n + r < N * satStride0 n) ∧
    (∀ r < satStride0 n, (i * satStride0 n + r) / satStride0 n = i) ∧
    (∀ r < satStride0 n, (i * satStride0 n + r) % satStride0 n = r) ∧
    (∀ r < satStride0 n - 1, i * satStride0 n + r + 1 ≠ N * satStride0 n) ∧
    (i * satStride0 n + (satStride0 n - 1) + 1 = N * satStride0 n ↔ i + 1 = N) := by
  have hs0_ge3 : 3 ≤ satStride0 n := by rw [satStride0_eq]; nlinarith [Nat.succ_pos n]
  have hs0_pos : 0 < satStride0 n := by omega
  have hN_pos : 1 ≤ N := by omega
  have h3_le : 3 ≤ N * satStride0 n := by nlinarith
  have hle : (i + 1) * satStride0 n ≤ N * satStride0 n := Nat.mul_le_mul_right _ hi
  have hmul : (i + 1) * satStride0 n = i * satStride0 n + satStride0 n := by ring
  refine ⟨rfl, hs0_ge3, hs0_pos, hN_pos, h3_le, by omega, by omega,
    fun r hr => by omega,
    fun r hr => by rw [Nat.mul_comm i, Nat.mul_add_div hs0_pos, Nat.div_eq_of_lt hr, add_zero],
    fun r hr => by rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr],
    fun r hr => by omega, ?_⟩
  have h1 : i * satStride0 n + (satStride0 n - 1) + 1 = (i + 1) * satStride0 n := by omega
  rw [h1]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_right hs0_pos h, fun h => by rw [h]⟩

private theorem satR0_block_unsat (pN pCat : Polynomial ℕ) (cW : ℕ) (φ : CNF ℕ)
    (τ₀ τIn : List Bool) {i : ℕ} (hi : i < pN.eval (encCNF φ).length)
    (hidxB : pN.eval (encCNF φ).length * satStride0 (encCNF φ).length <
      2 ^ satWBits cW (encCNF φ).length)
    (hnsat : ¬ φ.Satisfiable) :
    let x := encCNF φ
    let n := x.length
    let w := satWBits cW n
    let N := pN.eval n
    let s0 := satStride0 n
    let u0 := pack8 w 0 0 0 0 0 0 0 0
    let stepFn := fun (st : List Bool × List Bool × List Bool) (idx : ℕ) =>
      (satRound0 pN pCat cW).ansStep.apply x idx (satR0Ans pN pCat φ τ₀ idx) st.1 st.2.1 st.2.2
    let blockRun := fun d => (List.range d).foldl (fun s r => stepFn s (i * s0 + r)) (u0, τIn, [])
    (∀ d ≤ s0, (blockRun d).1.length ≤ 32 * (cW + 1) * (Nat.size n + 1) ∧ (blockRun d).2.2 = []) ∧
    blockRun s0 =
      (if i + 1 = N then false :: frame (pack8 w 1 0 0 0 0 0 0 0)
       else pack8 w 1 0 0 0 0 0 0 0, τIn, []) := by
  intro x n w N s0 u0 stepFn blockRun
  change i < N at hi
  change N * s0 < 2 ^ w at hidxB
  obtain ⟨hs0_def, hs0_ge3, hs0_pos, hN_pos, h3_le, h0_lt, h1_lt, his0_lt, _, hmod_r, hnot_last,
    hlast_iff⟩ := satR0_stride_bounds hi hidxB
  have hsatM_vars : φ.vars.length ≤ satM n := (SAT.length_vars_le φ).trans (Nat.le_succ _)
  have hblockRun_succ : ∀ k, blockRun (k + 1) = stepFn (blockRun k) (i * s0 + k) := fun k =>
    foldl_range_succ (fun s r => stepFn s (i * s0 + r)) (u0, τIn, []) k
  have hpre_unsat : ∀ d ≤ s0 - 2, blockRun d = (u0, τIn, []) := by
    intro d hd
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [hblockRun_succ d, ih (by omega)]
      have hd_s0 : d < s0 := by omega
      have hnop : satR0Cmd pN pCat cW ((n, u0), (i * s0 + d, satR0Ans pN pCat φ τ₀ (i * s0 + d)))
          = encBlockCmd .nop := by
        rw [satR0Cmd_eq]; dsimp only [u0]; rw [getReg_pack8_0 h0_lt, getReg_pack8_1 h0_lt]; simp
      dsimp only [stepFn]
      rw [satR0_nop_step pN pCat cW x u0 τIn [] (i * s0 + d) _
        (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) (lt_trans (his0_lt d hd_s0) hidxB) hnop]
      congr 1
      change satR0StateCore pN cW n u0 (i * s0 + d) _ = u0
      rw [satR0StateCore_eq]; dsimp only [u0, w, s0, N]
      rw [ite_eq_right (hnot_last d (by omega)), hmod_r d hd_s0, getReg_pack8_0 h0_lt,
        getReg_pack8_1 h0_lt, getReg_pack8_2 h0_lt, getReg_pack8_3 h0_lt, getReg_pack8_4 h0_lt,
        getReg_pack8_5 h0_lt, getReg_pack8_6 h0_lt, getReg_pack8_7 h0_lt,
        ite_eq_right (not_not.mpr rfl)]
      by_cases h1 : d < satWMax n + 1
      · rw [ite_eq_left h1]
        have hfalse : satR0Ans pN pCat φ τ₀ (i * s0 + d) = false := by
          refine Bool.eq_false_iff.mpr fun ht => ?_
          obtain ⟨y, hy, hcan, _⟩ := (satR0Ans_q1 pN pCat φ τ₀ h1).mp ht
          exact hnsat ((satCanonical_iff_satisfiable φ hsatM_vars).mp ⟨y, hy, hcan⟩)
        rw [hfalse, ite_eq_right (by simp)]
      · rw [ite_eq_right h1, ite_eq_left (by omega : d < (satWMax n + 1) * (2 * satM n + 1)),
          ite_eq_right (by simp)]
  have hstep_m2 : blockRun (s0 - 1) = (pack8 w 1 0 0 0 0 0 0 0, τIn, []) := by
    rw [show s0 - 1 = (s0 - 2) + 1 by omega, hblockRun_succ (s0 - 2), hpre_unsat (s0 - 2) le_rfl]
    have hnop : satR0Cmd pN pCat cW
        ((n, u0), (i * s0 + (s0 - 2), satR0Ans pN pCat φ τ₀ (i * s0 + (s0 - 2)))) =
        encBlockCmd .nop := by
      rw [satR0Cmd_eq]; dsimp only [u0]; rw [getReg_pack8_0 h0_lt, getReg_pack8_1 h0_lt]; simp
    dsimp only [stepFn]
    rw [satR0_nop_step pN pCat cW x u0 τIn [] (i * s0 + (s0 - 2)) _
      (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) (lt_trans (his0_lt (s0 - 2) (by omega)) hidxB) hnop]
    congr 1
    change satR0StateCore pN cW n u0 (i * s0 + (s0 - 2)) _ = _
    have hw_le : satWMax n + 1 ≤ s0 - 2 := by
      have : satWMax n + 1 ≤ (satWMax n + 1) * (2 * satM n + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [satR0StateCore_eq]; dsimp only [u0, w, s0, N]
    rw [ite_eq_right (hnot_last (s0 - 2) (by omega)), hmod_r (s0 - 2) (by omega),
      getReg_pack8_0 h0_lt, getReg_pack8_1 h0_lt, getReg_pack8_2 h0_lt, getReg_pack8_3 h0_lt,
      getReg_pack8_4 h0_lt, getReg_pack8_5 h0_lt, getReg_pack8_6 h0_lt, getReg_pack8_7 h0_lt,
      ite_eq_right (not_not.mpr rfl), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl, ite_eq_left rfl]
  have hstep_m1 : blockRun s0 =
      (if i + 1 = N then false :: frame (pack8 w 1 0 0 0 0 0 0 0)
       else pack8 w 1 0 0 0 0 0 0 0, τIn, []) := by
    rw [show s0 = (s0 - 1) + 1 by omega, hblockRun_succ (s0 - 1), hstep_m2]
    set u1 := pack8 w 1 0 0 0 0 0 0 0
    have hnop : satR0Cmd pN pCat cW
        ((n, u1), (i * s0 + (s0 - 1), satR0Ans pN pCat φ τ₀ (i * s0 + (s0 - 1)))) =
        encBlockCmd .nop := by
      rw [satR0Cmd_eq]; dsimp only [u1]; rw [getReg_pack8_0 h1_lt]; simp
    dsimp only [stepFn]
    rw [satR0_nop_step pN pCat cW x u1 τIn [] (i * s0 + (s0 - 1)) _
      (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) (lt_trans (his0_lt (s0 - 1) (by omega)) hidxB) hnop]
    congr 1
    rw [satR0StateCore_eq]; dsimp only [u1, w, s0, N]
    rw [getReg_pack8_0 h1_lt, getReg_pack8_1 h0_lt, getReg_pack8_2 h0_lt, getReg_pack8_3 h0_lt,
      getReg_pack8_4 h0_lt, getReg_pack8_5 h0_lt, getReg_pack8_6 h0_lt, getReg_pack8_7 h0_lt,
      ite_eq_left (by omega : (1 : ℕ) ≠ 0), getReg_pack8_0 h1_lt, getReg_pack8_6 h0_lt,
      getReg_pack8_7 h0_lt, ite_eq_right (by omega : ¬ (1 : ℕ) = 0),
      ite_congr (propext hlast_iff) (fun _ => rfl) (fun _ => rfl)]
  refine ⟨fun d hd => ?_, hstep_m1⟩
  by_cases hd2 : d ≤ s0 - 2
  · rw [hpre_unsat d hd2]; exact ⟨satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _, rfl⟩
  · by_cases hd1 : d = s0 - 1
    · rw [hd1, hstep_m2]; exact ⟨satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _, rfl⟩
    · have : d = s0 := by omega
      rw [this, hstep_m1]; refine ⟨?_, rfl⟩
      split_ifs
      · exact length_frame_pack8_le cW n _ _ _ _ _ _ _ _
      · exact satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _

private noncomputable abbrev satR0Tape (pN pFree : Polynomial ℕ) (φ : CNF ℕ) (τ₀ : List Bool)
    (js : ℕ → ℕ) (i : ℕ) : List Bool :=
  let n := (encCNF φ).length
  satCompPref (satBaseOff pN (pFree + pN) n) (satL n) (satHLen n) (satB n) τ₀ js i ++
    satRawSuf (satBaseOff pN (pFree + pN) n) (pN.eval n) (satL n) τ₀ i ++
    List.replicate i false

private noncomputable abbrev satR0StepFn (pN pFree : Polynomial ℕ) (cW : ℕ) (φ : CNF ℕ)
    (τ₀ : List Bool) :
    List Bool × List Bool × List Bool → ℕ → List Bool × List Bool × List Bool :=
  fun st idx =>
    (satRound0 pN (pFree + pN) cW).ansStep.apply (encCNF φ) idx
      (satR0Ans pN (pFree + pN) φ τ₀ idx) st.1 st.2.1 st.2.2

private theorem satR0_block_thresh_finish (pN pFree : Polynomial ℕ) (cW : ℕ) (φ : CNF ℕ)
    (τ₀ : List Bool) (js : ℕ → ℕ) {i wMin jT b2 : ℕ}
    (hcat : (pFree + pN).eval (encCNF φ).length = τ₀.length)
    (hL_le : pN.eval (encCNF φ).length * satL (encCNF φ).length ≤ pFree.eval (encCNF φ).length)
    (hi : i < pN.eval (encCNF φ).length)
    (hjs : ∀ r < i, js r < satM (encCNF φ).length)
    (hidxB : pN.eval (encCNF φ).length * satStride0 (encCNF φ).length <
      2 ^ satWBits cW (encCNF φ).length)
    (hwMin_max : wMin ≤ satWMax (encCNF φ).length) (hjT_lt : jT < satM (encCNF φ).length)
    (hb2_le : b2 ≤ 1)
    (hpre2 :
      (List.range (satStride0 (encCNF φ).length - 2)).foldl
        (fun s r => (satRound0 pN (pFree + pN) cW).ansStep.apply (encCNF φ)
          (i * satStride0 (encCNF φ).length + r)
          (satR0Ans pN (pFree + pN) φ τ₀ (i * satStride0 (encCNF φ).length + r)) s.1 s.2.1 s.2.2)
        (pack8 (satWBits cW (encCNF φ).length) 0 0 0 0 0 0 0 0,
         satCompPref (satBaseOff pN (pFree + pN) (encCNF φ).length) (satL (encCNF φ).length)
           (satHLen (encCNF φ).length) (satB (encCNF φ).length) τ₀ js i ++
         satRawSuf (satBaseOff pN (pFree + pN) (encCNF φ).length) (pN.eval (encCNF φ).length)
           (satL (encCNF φ).length) τ₀ i ++ List.replicate i false, []) =
      (pack8 (satWBits cW (encCNF φ).length) 0 1 wMin 1 jT b2 0 0,
       satCompPref (satBaseOff pN (pFree + pN) (encCNF φ).length) (satL (encCNF φ).length)
         (satHLen (encCNF φ).length) (satB (encCNF φ).length) τ₀ js i ++
       satRawSuf (satBaseOff pN (pFree + pN) (encCNF φ).length) (pN.eval (encCNF φ).length)
         (satL (encCNF φ).length) τ₀ i ++ List.replicate i false, [])) :
    let s0 := satStride0 (encCNF φ).length
    let u0 := pack8 (satWBits cW (encCNF φ).length) 0 0 0 0 0 0 0 0
    let τIn := satR0Tape pN pFree φ τ₀ js i
    let stepFn := satR0StepFn pN pFree cW φ τ₀
    let blockRun := fun d => (List.range d).foldl (fun s r => stepFn s (i * s0 + r)) (u0, τIn, [])
    ((blockRun (s0 - 1)).1.length ≤ 32 * (cW + 1) * (Nat.size (encCNF φ).length + 1) ∧
      (blockRun (s0 - 1)).2.2 = []) ∧
    blockRun s0 =
      (if i + 1 = pN.eval (encCNF φ).length then [true] else u0,
       satR0Tape pN pFree φ τ₀ (Function.update js i jT) (i + 1), []) := by
  intro s0 u0 τIn stepFn blockRun
  let x := encCNF φ; let n := x.length; let w := satWBits cW n; let pCat := pFree + pN
  let base := satBaseOff pN pCat n; let N := pN.eval n
  let L := satL n; let hLen := satHLen n; let B := satB n
  change pCat.eval n = τ₀.length at hcat
  change N * L ≤ pFree.eval n at hL_le
  change i < N at hi
  change ∀ r < i, js r < satM n at hjs
  change N * s0 < 2 ^ w at hidxB
  change wMin ≤ satWMax n at hwMin_max
  change jT < satM n at hjT_lt
  change blockRun (s0 - 2) = (pack8 w 0 1 wMin 1 jT b2 0 0, τIn, []) at hpre2
  set uPre2 := pack8 w 0 1 wMin 1 jT b2 0 0
  obtain ⟨hs0_def, hs0_ge3, hs0_pos, hN_pos, h3_le, h0_lt, h1_lt, his0_lt, hdiv_r, hmod_r,
    hnot_last, hlast_iff⟩ := satR0_stride_bounds hi hidxB
  have hs0_eq : s0 = satStride0 n := rfl
  rw [← hs0_eq] at hs0_def hs0_ge3 hs0_pos h3_le his0_lt hdiv_r hmod_r hnot_last hlast_iff
  change s0 = (satWMax n + 1) * (2 * satM n + 1) + 2 at hs0_def
  have hbase_cat : base + N * L = τ₀.length := (satBaseOff_eqs pN pFree n hL_le).1.trans hcat
  have hwMax_lt : satWMax n < 2 ^ w := by
    have : satWMax n + 1 < s0 := by dsimp only [s0]; rw [satStride0_eq]; nlinarith [Nat.succ_pos n]
    have : s0 ≤ N * s0 := Nat.le_mul_of_pos_left s0 hN_pos
    omega
  have hwMin_lt : wMin < 2 ^ w := lt_of_le_of_lt hwMin_max hwMax_lt
  have hm_lt : satM n < 2 ^ w := by
    have : satM n ≤ satWMax n := by rw [satWMax_eq, satM_eq]; nlinarith
    omega
  have hjT_w : jT < 2 ^ w := lt_trans hjT_lt hm_lt
  have hb2_lt : b2 < 2 ^ w := by omega
  have hblk_len : (satBlk base L τ₀ i).length = L :=
    length_satBlk i (by have : (i + 1) * L ≤ N * L := Nat.mul_le_mul_right L hi; omega)
  have hblockRun_succ : ∀ k, blockRun (k + 1) = stepFn (blockRun k) (i * s0 + k) := fun k =>
    foldl_range_succ (fun s r => stepFn s (i * s0 + r)) (u0, τIn, []) k
  have hjB_le : (jT + 1) * B ≤ L := Nat.mul_le_mul_right B hjT_lt
  have hjs_B : ∀ r < i, (js r + 1) * B ≤ L := fun r hr => Nat.mul_le_mul_right B (hjs r hr)
  have hB_eq : B = hLen + 1 := rfl
  have hL_ge : 1 ≤ L := by have := satL_ge_two n; omega
  have hpref_len : (satCompPref base L hLen B τ₀ js i).length = base + i * satL' n :=
    length_satCompPref i hB_eq hL_ge
      (by have : i * L ≤ N * L := Nat.mul_le_mul_right L hi.le; omega) hjs_B
  have hsuf_len : (satRawSuf base N L τ₀ (i + 1)).length = (N - 1 - i) * L := by
    rw [length_satRawSuf (by omega) hi]; congr 1; omega
  have hτIn_eq : τIn = satCompPref base L hLen B τ₀ js i ++ satBlk base L τ₀ i ++
      satRawSuf base N L τ₀ (i + 1) ++ List.replicate i false := by
    dsimp only [τIn, satR0Tape]; rw [satRawSuf_cons hi]; simp only [List.append_assoc]; rfl
  have hcomp := compressSlice_spec
    (pref := satCompPref base L hLen B τ₀ js i) (blk := satBlk base L τ₀ i)
    (suf := satRawSuf base N L τ₀ (i + 1)) (trail := List.replicate i false)
    (hdr := encFixed hLen jT) (off := jT * B) (B := B) (hLen := hLen) (Δ := 1)
    (length_encFixed hLen jT) hB_eq
    (by
      rw [hblk_len]
      have : jT * B + B = (jT + 1) * B := by ring
      omega)
  have hτIn_len : τIn.length = τ₀.length := by
    rw [hτIn_eq]
    simp only [List.length_append, hpref_len, hblk_len, hsuf_len, List.length_replicate]
    have hL' : satL' n + 1 = L := satL'_add_one n
    have h1 : i * satL' n + i = i * L := by
      calc i * satL' n + i = i * (satL' n + 1) := by ring
        _ = i * L := by rw [hL']
    have h2 : i * L + L + (N - 1 - i) * L = N * L := by
      have hN1 : i + 1 + (N - 1 - i) = N := by omega
      calc i * L + L + (N - 1 - i) * L = (i + 1 + (N - 1 - i)) * L := by ring
        _ = N * L := by rw [hN1]
    omega
  set cmd1 := compressSliceCmd1 (base + i * satL' n) (jT * B) B
    ((L - (jT + 1) * B) + (N - 1 - i) * L)
  set τMid := applyBlockCmd cmd1 τIn
  have hsum_le : i * satL' n + L + (N - 1 - i) * L ≤ N * L := by
    have hL' : satL' n + 1 = L := satL'_add_one n
    have : i * satL' n ≤ i * L := Nat.mul_le_mul_left i (by omega)
    have hN1 : i + 1 + (N - 1 - i) = N := by omega
    calc i * satL' n + L + (N - 1 - i) * L
        ≤ i * L + L + (N - 1 - i) * L := by omega
      _ = (i + 1 + (N - 1 - i)) * L := by ring
      _ = N * L := by rw [hN1]
  have hcmd1_bound :
      (base + i * satL' n + jT * B) + ((L - (jT + 1) * B) + (N - 1 - i) * L) +
        (List.replicate B false).length ≤ τIn.length := by
    rw [hτIn_len, List.length_replicate]
    have : jT * B + B = (jT + 1) * B := by ring
    omega
  have hstep_m2 : blockRun (s0 - 1) = (uPre2, τMid, []) := by
    rw [show s0 - 1 = (s0 - 2) + 1 by omega, hblockRun_succ (s0 - 2), hpre2]
    dsimp only [stepFn, satR0StepFn]
    rw [satRound0_ansStep_apply pN pCat cW x uPre2 τIn [] (i * s0 + (s0 - 2)) _
      (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) (lt_trans (his0_lt (s0 - 2) (by omega)) hidxB)]
    have hcmd_eq : satR0Cmd pN pCat cW
        ((n, uPre2), (i * s0 + (s0 - 2), satR0Ans pN pCat φ τ₀ (i * s0 + (s0 - 2)))) =
        encBlockCmd cmd1 := by
      rw [satR0Cmd_eq]; dsimp only [uPre2, w, s0, N, base, L, hLen, B, cmd1]
      rw [hdiv_r (s0 - 2) (by omega), hmod_r (s0 - 2) (by omega), getReg_pack8_0 h0_lt,
        getReg_pack8_1 h1_lt, getReg_pack8_3 h1_lt, getReg_pack8_4 hjT_w,
        ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_left rfl]
    have hst_eq : satR0StateCore pN cW n uPre2 (i * s0 + (s0 - 2))
        (satR0Ans pN pCat φ τ₀ (i * s0 + (s0 - 2))) = uPre2 := by
      have hw_le : satWMax n + 1 ≤ s0 - 2 := by
        have : satWMax n + 1 ≤ (satWMax n + 1) * (2 * satM n + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [satR0StateCore_eq]; dsimp only [uPre2, w, s0, N]
      rw [ite_eq_right (hnot_last (s0 - 2) (by omega)), hmod_r (s0 - 2) (by omega),
        getReg_pack8_0 h0_lt, getReg_pack8_1 h1_lt, getReg_pack8_2 hwMin_lt,
        getReg_pack8_3 h1_lt, getReg_pack8_4 hjT_w, getReg_pack8_5 hb2_lt,
        getReg_pack8_6 h0_lt, getReg_pack8_7 h0_lt,
        ite_eq_right (not_not.mpr rfl), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hcmd_eq, hst_eq]
    dsimp only [τMid, cmd1]; rw [compressSliceCmd1_eq]
    rw [oneWayBlockOpFn_delWindow hcmd1_bound]
  set cmd2 := compressSliceCmd2 (base + i * satL' n) ((L - B) + (N - 1 - i) * L)
    (encFixed hLen jT)
  have hτMid_len : τMid.length = τIn.length := by
    dsimp only [τMid, cmd1]; rw [compressSliceCmd1_eq, applyBlockCmd_delWindow]
    rw [ite_eq_left hcmd1_bound]
    have hsub : (base + i * satL' n + jT * B) + ((L - (jT + 1) * B) + (N - 1 - i) * L) + B ≤
        τIn.length := by simpa [List.length_replicate] using hcmd1_bound
    simp only [List.length_append, List.length_take, List.length_drop, List.length_replicate]
    omega
  have hcmd2_bound :
      (base + i * satL' n) + ((L - B) + (N - 1 - i) * L) + (encFixed hLen jT).length ≤
        τMid.length := by
    rw [hτMid_len, hτIn_len, length_encFixed]
    have hB_le_L : B ≤ L := le_trans (Nat.le_mul_of_pos_left B (by omega : 0 < jT + 1)) hjB_le
    omega
  have hτOut_eq : applyBlockCmd cmd2 τMid =
      satCompPref base L hLen B τ₀ (Function.update js i jT) (i + 1) ++
        satRawSuf base N L τ₀ (i + 1) ++ List.replicate (i + 1) false := by
    have hcp_upd : satCompPref base L hLen B τ₀ (Function.update js i jT) i =
        satCompPref base L hLen B τ₀ js i := by
      rw [satCompPref_eq]; congr 1
      refine List.flatMap_congr fun r hr => ?_
      have hne : r ≠ i := by have := List.mem_range.mp hr; omega
      simp [Function.update, hne]
    have hcomp2 := hcomp.2
    rw [hpref_len, hblk_len, hsuf_len, ← hτIn_eq] at hcomp2
    have hrep : List.replicate 1 false ++ List.replicate i false =
        List.replicate (i + 1) false := by rw [← List.replicate_add, Nat.add_comm]
    rw [show (L - (jT * B + B)) = L - (jT + 1) * B by congr 1; ring] at hcomp2
    dsimp only [τMid, cmd1, cmd2]
    rw [hcomp2, hrep, satCompPref_succ, hcp_upd, Function.update_self,
      show jT * B + B = (jT + 1) * B by ring]
    rfl
  refine ⟨by rw [hstep_m2]; exact ⟨satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _, rfl⟩, ?_⟩
  rw [show s0 = (s0 - 1) + 1 by omega, hblockRun_succ (s0 - 1), hstep_m2]
  dsimp only [stepFn, satR0StepFn]
  rw [satRound0_ansStep_apply pN pCat cW x uPre2 τMid [] (i * s0 + (s0 - 1)) _
    (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) (lt_trans (his0_lt (s0 - 1) (by omega)) hidxB)]
  have hcmd_eq : satR0Cmd pN pCat cW
      ((n, uPre2), (i * s0 + (s0 - 1), satR0Ans pN pCat φ τ₀ (i * s0 + (s0 - 1)))) =
      encBlockCmd cmd2 := by
    rw [satR0Cmd_eq]; dsimp only [uPre2, w, s0, N, base, L, hLen, B, cmd2]
    rw [hdiv_r (s0 - 1) (by omega), hmod_r (s0 - 1) (by omega), getReg_pack8_0 h0_lt,
      getReg_pack8_1 h1_lt, getReg_pack8_3 h1_lt, getReg_pack8_4 hjT_w,
      ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_right (show s0 - 1 ≠ s0 - 2 by omega), ite_eq_left rfl]
  have hst_eq : satR0StateCore pN cW n uPre2 (i * s0 + (s0 - 1))
      (satR0Ans pN pCat φ τ₀ (i * s0 + (s0 - 1))) =
      if i + 1 = N then [true] else u0 := by
    have hm1_n1 : ¬ s0 - 1 < satWMax n + 1 := by
      have : satWMax n + 1 ≤ (satWMax n + 1) * (2 * satM n + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hm1_n2 : ¬ s0 - 1 < (satWMax n + 1) * (2 * satM n + 1) := by omega
    have hm1_n3 : s0 - 1 ≠ s0 - 2 := by omega
    rw [satR0StateCore_eq]; dsimp only [uPre2, u0, w, s0, N]
    rw [hdiv_r (s0 - 1) (by omega), hmod_r (s0 - 1) (by omega), getReg_pack8_0 h0_lt,
      getReg_pack8_1 h1_lt, getReg_pack8_2 hwMin_lt, getReg_pack8_3 h1_lt,
      getReg_pack8_4 hjT_w, getReg_pack8_5 hb2_lt, getReg_pack8_6 h0_lt, getReg_pack8_7 h0_lt,
      ite_eq_right (not_not.mpr rfl), ite_eq_right hm1_n1, ite_eq_right hm1_n2,
      ite_eq_right hm1_n3, getReg_pack8_0 h0_lt, ite_eq_left rfl,
      ite_congr (propext hlast_iff) (fun _ => rfl) (fun _ => rfl)]
  rw [hcmd_eq, hst_eq]
  dsimp only [cmd2]; rw [compressSliceCmd2_eq]
  rw [oneWayBlockOpFn_insWindow hcmd2_bound]
  exact Prod.ext rfl (Prod.ext hτOut_eq rfl)

/-- Single-block Round 0 trace starting from `u = pack8 w 0 0 0 0 0 0 0 0` on block `i < N`. -/
private theorem satR0_block_step (pN pFree : Polynomial ℕ) (cW : ℕ) (φ : CNF ℕ) (τ₀ : List Bool)
    (js : ℕ → ℕ) {i : ℕ}
    (hcat : (pFree + pN).eval (encCNF φ).length = τ₀.length)
    (hL_le : pN.eval (encCNF φ).length * satL (encCNF φ).length ≤ pFree.eval (encCNF φ).length)
    (hi : i < pN.eval (encCNF φ).length)
    (hjs : ∀ r < i, js r < satM (encCNF φ).length)
    (hidxB : pN.eval (encCNF φ).length * satStride0 (encCNF φ).length <
      2 ^ satWBits cW (encCNF φ).length) :
    let s0 := satStride0 (encCNF φ).length
    let u0 := pack8 (satWBits cW (encCNF φ).length) 0 0 0 0 0 0 0 0
    let τIn := satR0Tape pN pFree φ τ₀ js i
    let stepFn := satR0StepFn pN pFree cW φ τ₀
    let blockRun := fun d => (List.range d).foldl (fun s r => stepFn s (i * s0 + r)) (u0, τIn, [])
    (∀ d ≤ s0, (blockRun d).1.length ≤ 32 * (cW + 1) * (Nat.size (encCNF φ).length + 1) ∧
      (blockRun d).2.2 = []) ∧
    (¬ φ.Satisfiable →
      blockRun s0 =
        (if i + 1 = pN.eval (encCNF φ).length then
            false :: frame (pack8 (satWBits cW (encCNF φ).length) 1 0 0 0 0 0 0 0)
         else pack8 (satWBits cW (encCNF φ).length) 1 0 0 0 0 0 0 0, τIn, [])) ∧
    (φ.Satisfiable →
      (∃ wMin yStar, IsSatIso (satBaseOff pN (pFree + pN) (encCNF φ).length)
          (satL (encCNF φ).length) (satB (encCNF φ).length) φ τ₀ i wMin yStar ∧
        blockRun s0 =
          (if i + 1 = pN.eval (encCNF φ).length then
              false :: frame (pack8 (satWBits cW (encCNF φ).length) 2 i wMin 0 0 0 0 0)
           else pack8 (satWBits cW (encCNF φ).length) 2 1 wMin 0 0 0 i wMin, τIn, [])) ∨
      (∃ jT, IsSatThresh (satBaseOff pN (pFree + pN) (encCNF φ).length)
          (satL (encCNF φ).length) (satB (encCNF φ).length) φ τ₀ i jT ∧
        blockRun s0 =
          (if i + 1 = pN.eval (encCNF φ).length then [true] else u0,
           satR0Tape pN pFree φ τ₀ (Function.update js i jT) (i + 1), []))) := by
  intro s0 u0 τIn stepFn blockRun
  let x := encCNF φ; let n := x.length; let w := satWBits cW n; let pCat := pFree + pN
  let base := satBaseOff pN pCat n; let N := pN.eval n
  let L := satL n; let hLen := satHLen n; let B := satB n
  change pCat.eval n = τ₀.length at hcat
  change N * L ≤ pFree.eval n at hL_le
  change i < N at hi
  change ∀ r < i, js r < satM n at hjs
  change N * s0 < 2 ^ w at hidxB
  obtain ⟨hs0_def, hs0_ge3, hs0_pos, hN_pos, h3_le, h0_lt, h1_lt, his0_lt, hdiv_r, hmod_r,
    hnot_last, hlast_iff⟩ := satR0_stride_bounds hi hidxB
  have hs0_eq : s0 = satStride0 n := rfl
  rw [← hs0_eq] at hs0_def hs0_ge3 hs0_pos h3_le his0_lt hdiv_r hmod_r hnot_last hlast_iff
  change s0 = (satWMax n + 1) * (2 * satM n + 1) + 2 at hs0_def
  have h2_lt : 2 < 2 ^ w := by omega
  have hbase_eq := satBaseOff_eqs pN pFree n hL_le
  have hbase_cat : base + N * L = τ₀.length := hbase_eq.1.trans hcat
  have hwMax_lt : satWMax n < 2 ^ w := by
    have : satWMax n + 1 < s0 := by dsimp only [s0]; rw [satStride0_eq]; nlinarith [Nat.succ_pos n]
    have : s0 ≤ N * s0 := Nat.le_mul_of_pos_left s0 hN_pos
    omega
  have hm_lt : satM n < 2 ^ w := by
    have : satM n ≤ satWMax n := by rw [satWMax_eq, satM_eq]; nlinarith
    omega
  have hi_lt : i < 2 ^ w := by
    have : i < N * s0 := lt_of_lt_of_le hi (Nat.le_mul_of_pos_right N hs0_pos)
    omega
  have hd_not_last : ∀ d < satWMax n + 1, d < s0 - 1 := fun d hd => by
    have : satWMax n + 1 ≤ (satWMax n + 1) * (2 * satM n + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hblk_len : (satBlk base L τ₀ i).length = L :=
    length_satBlk i (by have : (i + 1) * L ≤ N * L := Nat.mul_le_mul_right L hi; omega)
  have hsatM_vars : φ.vars.length ≤ satM n :=
    (SAT.length_vars_le φ).trans (Nat.le_succ _)
  have hblockRun_succ : ∀ k, blockRun (k + 1) = stepFn (blockRun k) (i * s0 + k) := fun k =>
    foldl_range_succ (fun s r => stepFn s (i * s0 + r)) (u0, τIn, []) k
  by_cases hsat : φ.Satisfiable
  · have hne : ∃ y : List Bool, y.length = satM n ∧ satCanonical (satM n) φ y = true :=
      (satCanonical_iff_satisfiable φ hsatM_vars).mpr hsat
    obtain ⟨wMin, hwMin_ex, hwMin_le, hiso_fn, _⟩ :=
      minWeight_iso_or_threshold (m := satM n) (B := B) (W := satBlk base L τ₀ i)
        (P := fun y => satCanonical (satM n) φ y = true) (by rw [hblk_len]; rfl) hne
    have hwMin_le_max : wMin ≤ satWMax n := by
      obtain ⟨y, _, _, hwy⟩ := hwMin_ex
      rw [← hwy]; exact satWeightSum_le_satWMax n _ _
    have hwMin_lt : wMin < 2 ^ w := lt_of_le_of_lt hwMin_le_max hwMax_lt
    -- Phase 1 (`r = 0 .. wMax`): locates `wMin`
    have hph1 := satR0_block_phase1 pN pCat cW φ τ₀ τIn hi hidxB hwMin_ex hwMin_le hwMin_le_max
    have hst1 :
        (List.range (satWMax (encCNF φ).length + 1)).foldl
          (fun s r => (satRound0 pN pCat cW).ansStep.apply (encCNF φ)
            (i * satStride0 (encCNF φ).length + r)
            (satR0Ans pN pCat φ τ₀ (i * satStride0 (encCNF φ).length + r)) s.1 s.2.1 s.2.2)
          (pack8 (satWBits cW (encCNF φ).length) 0 0 0 0 0 0 0 0, τIn, []) =
        (pack8 (satWBits cW (encCNF φ).length) 0 1 wMin 0 0 0 0 0, τIn, []) := by
      have h := hph1 (satWMax n + 1) le_rfl
      rw [ite_eq_right (by omega : ¬ satWMax n + 1 ≤ wMin)] at h
      exact h
    -- Phase 2 (`r = wMax + 1 .. s0 - 3`): scans `q2`/`q3` at `wMin`
    have hph2_inv := satR0_block_phase2 pN pCat cW φ τ₀ τIn hi hidxB hwMin_le_max hst1
    change ∀ d ≤ satWMax n + 1,
      blockRun d = (if d ≤ wMin then u0 else pack8 w 0 1 wMin 0 0 0 0 0, τIn, []) at hph1
    obtain ⟨hasT, jT, b2, hT_le, hjT_lt, hb2_le, hpre2, hT_spec, hT_comp, _⟩ :=
      hph2_inv ((satWMax n + 1) * (2 * satM n)) le_rfl
    have hpre2_idx : (satWMax n + 1) + (satWMax n + 1) * (2 * satM n) = s0 - 2 := by
      have h1 : (satWMax n + 1) + (satWMax n + 1) * (2 * satM n) =
          (satWMax n + 1) * (2 * satM n + 1) := by ring
      rw [hs0_def]; omega
    change blockRun ((satWMax n + 1) + (satWMax n + 1) * (2 * satM n)) =
      (pack8 w 0 1 wMin hasT jT b2 0 0, τIn, []) at hpre2
    rw [hpre2_idx] at hpre2
    set uPre2 := pack8 w 0 1 wMin hasT jT b2 0 0
    have hjT_w : jT < 2 ^ w := lt_trans hjT_lt hm_lt
    have hb2_lt : b2 < 2 ^ w := by omega
    have hbd_pre : ∀ d ≤ s0 - 2,
        (blockRun d).1.length ≤ 32 * (cW + 1) * (Nat.size n + 1) ∧ (blockRun d).2.2 = [] := by
      intro d hd
      by_cases hd1 : d ≤ satWMax n + 1
      · rw [hph1 d hd1]; refine ⟨?_, rfl⟩
        split_ifs <;> exact satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _
      · obtain ⟨a, b, c, _, _, _, hr, _, _, _⟩ :=
          hph2_inv (d - (satWMax n + 1)) (by
            change d - (satWMax n + 1) ≤ (satWMax n + 1) * (2 * satM n)
            omega)
        change blockRun ((satWMax n + 1) + (d - (satWMax n + 1))) =
          (pack8 w 0 1 wMin a b c 0 0, τIn, []) at hr
        rw [show (satWMax n + 1) + (d - (satWMax n + 1)) = d by omega] at hr
        rw [hr]; exact ⟨satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _, rfl⟩
    by_cases hhasT0 : hasT = 0
    · subst hhasT0
      have hno_thresh : ∀ j < satM n,
          ¬ ((∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
              y.getD j false = true ∧ weightSum (satM n) B (satBlk base L τ₀ i) y = wMin) ∧
            (∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
              y.getD j false = false ∧ weightSum (satM n) B (satBlk base L τ₀ i) y = wMin)) := by
        intro j hj ⟨h2, h3⟩
        have hlt_d : wMin * (2 * satM n) + 2 * j + 1 < (satWMax n + 1) * (2 * satM n) := by
          have : (wMin + 1) * (2 * satM n) ≤ (satWMax n + 1) * (2 * satM n) :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith
        exact Nat.zero_ne_one (hT_comp j hj hlt_d h2 h3)
      obtain ⟨yStar, hyStar_len, hyStar_can, hyStar_wt, hyStar_bit, hyStar_uniq⟩ :=
        hiso_fn hno_thresh
      clear hph1 hph2_inv hiso_fn hno_thresh hT_comp hT_spec hst1 hne hwMin_ex hwMin_le
      have hstep_m2 : blockRun (s0 - 1) = (pack8 w 2 1 wMin 0 0 0 i wMin, τIn, []) := by
        rw [show s0 - 1 = (s0 - 2) + 1 by omega, hblockRun_succ (s0 - 2), hpre2]
        have hnop : satR0Cmd pN pCat cW
            ((n, uPre2), (i * s0 + (s0 - 2), satR0Ans pN pCat φ τ₀ (i * s0 + (s0 - 2)))) =
            encBlockCmd .nop := by
          rw [satR0Cmd_eq]; dsimp only [uPre2]
          rw [getReg_pack8_0 h0_lt, getReg_pack8_1 h1_lt, getReg_pack8_3 h0_lt]; simp
        dsimp only [stepFn, satR0StepFn]
        rw [satR0_nop_step pN pCat cW x uPre2 τIn [] (i * s0 + (s0 - 2)) _
          (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) (lt_trans (his0_lt (s0 - 2) (by omega)) hidxB)
          hnop]
        congr 1
        change satR0StateCore pN cW n uPre2 (i * s0 + (s0 - 2)) _ = _
        rw [satR0StateCore_eq]; dsimp only [uPre2, w, s0, N]
        rw [ite_eq_right (hnot_last (s0 - 2) (by omega)), hdiv_r (s0 - 2) (by omega),
          hmod_r (s0 - 2) (by omega), getReg_pack8_0 h0_lt, getReg_pack8_1 h1_lt,
          getReg_pack8_2 hwMin_lt, getReg_pack8_3 h0_lt, getReg_pack8_4 hjT_w,
          getReg_pack8_5 hb2_lt, getReg_pack8_6 h0_lt, getReg_pack8_7 h0_lt,
          ite_eq_right (not_not.mpr rfl), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
      have hstep_m1 : blockRun s0 =
          (if i + 1 = N then false :: frame (pack8 w 2 i wMin 0 0 0 0 0)
           else pack8 w 2 1 wMin 0 0 0 i wMin, τIn, []) := by
        rw [show s0 = (s0 - 1) + 1 by omega, hblockRun_succ (s0 - 1), hstep_m2]
        set uIso := pack8 w 2 1 wMin 0 0 0 i wMin
        have hnop : satR0Cmd pN pCat cW
            ((n, uIso), (i * s0 + (s0 - 1), satR0Ans pN pCat φ τ₀ (i * s0 + (s0 - 1)))) =
            encBlockCmd .nop := by
          rw [satR0Cmd_eq]; dsimp only [uIso]; rw [getReg_pack8_0 h2_lt]; simp
        dsimp only [stepFn, satR0StepFn]
        rw [satR0_nop_step pN pCat cW x uIso τIn [] (i * s0 + (s0 - 1)) _
          (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) (lt_trans (his0_lt (s0 - 1) (by omega)) hidxB)
          hnop]
        congr 1
        rw [satR0StateCore_eq]; dsimp only [uIso, w, s0, N]
        rw [getReg_pack8_0 h2_lt, getReg_pack8_1 h1_lt, getReg_pack8_2 hwMin_lt,
          getReg_pack8_3 h0_lt, getReg_pack8_4 h0_lt, getReg_pack8_5 h0_lt,
          getReg_pack8_6 hi_lt, getReg_pack8_7 hwMin_lt, ite_eq_left (by omega : (2 : ℕ) ≠ 0),
          getReg_pack8_0 h2_lt, getReg_pack8_6 hi_lt, getReg_pack8_7 hwMin_lt,
          ite_eq_right (by omega : ¬ (2 : ℕ) = 0),
          ite_congr (propext hlast_iff) (fun _ => rfl) (fun _ => rfl)]
      refine ⟨fun d hd => ?_, fun hns => absurd hsat hns, fun _ =>
        Or.inl ⟨wMin, yStar, ⟨hwMin_le_max, hyStar_len, hyStar_can, hyStar_wt, hyStar_uniq,
          hyStar_bit⟩, hstep_m1⟩⟩
      by_cases hd2 : d ≤ s0 - 2
      · exact hbd_pre d hd2
      · by_cases hd1 : d = s0 - 1
        · rw [hd1, hstep_m2]; exact ⟨satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _, rfl⟩
        · have : d = s0 := by omega
          rw [this, hstep_m1]; refine ⟨?_, rfl⟩
          split_ifs
          · exact length_frame_pack8_le cW n _ _ _ _ _ _ _ _
          · exact satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _
    · have hhasT1 : hasT = 1 := by omega
      subst hhasT1
      obtain ⟨h2j, h3j⟩ := hT_spec rfl
      obtain ⟨hbd_m1, hstep_m1⟩ := satR0_block_thresh_finish pN pFree cW φ τ₀ js hcat hL_le hi hjs
        hidxB hwMin_le_max hjT_lt hb2_le hpre2
      change blockRun s0 = (if i + 1 = N then [true] else u0,
        satCompPref base L hLen B τ₀ (Function.update js i jT) (i + 1) ++
          satRawSuf base N L τ₀ (i + 1) ++ List.replicate (i + 1) false, []) at hstep_m1
      refine ⟨fun d hd => ?_, fun hns => absurd hsat hns, fun _ =>
        Or.inr ⟨jT, ⟨hjT_lt, wMin, hwMin_le_max, h2j, h3j, hwMin_le⟩, hstep_m1⟩⟩
      by_cases hd2 : d ≤ s0 - 2
      · exact hbd_pre d hd2
      · by_cases hd1 : d = s0 - 1
        · rw [hd1]; exact hbd_m1
        · have : d = s0 := by omega
          rw [this, hstep_m1]; refine ⟨?_, rfl⟩
          split_ifs
          · rw [List.length_singleton]
            exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) (Nat.succ_pos cW))
              (Nat.succ_pos n.size)
          · exact satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _
  · obtain ⟨hbd_u, hfin_u⟩ := satR0_block_unsat pN pCat cW φ τ₀ τIn hi hidxB hsat
    exact ⟨hbd_u, fun _ => hfin_u, fun hs => absurd hs hsat⟩

/-- Complete Round 0 trace over all `N` blocks, yielding the exact 3-way outcome (UNSAT, ISO at
block `kComp < N`, or all `N` blocks compressed with `N` freed trailing zero bits) together with
the uniform intermediate handoff-length bound. -/
theorem satRound0_trace (pN pFree : Polynomial ℕ) (cW : ℕ) (φ : CNF ℕ) (τ₀ : List Bool)
    (hN_pos : 1 ≤ pN.eval (encCNF φ).length)
    (hcat : (pFree + pN).eval (encCNF φ).length = τ₀.length)
    (hL_le : pN.eval (encCNF φ).length * satL (encCNF φ).length ≤ pFree.eval (encCNF φ).length)
    (hidxB : pN.eval (encCNF φ).length * satStride0 (encCNF φ).length <
      2 ^ satWBits cW (encCNF φ).length) :
    let x := encCNF φ
    let n := x.length
    let w := satWBits cW n
    let pCat := pFree + pN
    let base := satBaseOff pN pCat n
    let N := pN.eval n
    let L := satL n
    let hLen := satHLen n
    let B := satB n
    let R := satRound0 pN pCat cW
    let qs := R.qGen ((x, []), τ₀)
    let ans := qs.map fun q => @decide (q ∈ satOracle) (Classical.propDecidable _)
    let init := R.initStep.apply x 0 false [] τ₀ []
    (∀ t ≤ ans.length,
      ((ans.zipIdx.take t).foldl
        (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2.1 st.2.2) init).1.length ≤
          32 * (cW + 1) * (Nat.size n + 1)) ∧
    ((¬ φ.Satisfiable ∧
      R.exec satOracle x [] τ₀ [] = (false :: frame (pack8 w 1 0 0 0 0 0 0 0), τ₀, [])) ∨
     (φ.Satisfiable ∧
      ∃ (kComp : ℕ) (js : ℕ → ℕ) (wMin : ℕ) (yStar : List Bool),
        kComp < N ∧ (∀ r < kComp, IsSatThresh base L B φ τ₀ r (js r)) ∧
        IsSatIso base L B φ τ₀ kComp wMin yStar ∧
        R.exec satOracle x [] τ₀ [] =
          (false :: frame (pack8 w 2 kComp wMin 0 0 0 0 0),
           satCompPref base L hLen B τ₀ js kComp ++ satRawSuf base N L τ₀ kComp ++
             List.replicate kComp false, [])) ∨
     (φ.Satisfiable ∧
      ∃ js : ℕ → ℕ, (∀ r < N, IsSatThresh base L B φ τ₀ r (js r)) ∧
        R.exec satOracle x [] τ₀ [] =
          ([true], satCompPref base L hLen B τ₀ js N ++ List.replicate N false, []))) := by
  intro x n w pCat base N L hLen B R qs ans init
  change 1 ≤ N at hN_pos
  change pCat.eval n = τ₀.length at hcat
  change N * L ≤ pFree.eval n at hL_le
  set s0 := satStride0 n
  change N * s0 < 2 ^ w at hidxB
  have hbase_cat : base + N * L = τ₀.length := (satBaseOff_eqs pN pFree n hL_le).1.trans hcat
  have hans_eq : ans = (List.range (N * s0)).map (satR0Ans pN pCat φ τ₀) :=
    satR0_ansList_eq pN pCat cW φ τ₀
  have hans_len : ans.length = N * s0 := by rw [hans_eq, List.length_map, List.length_range]
  have hinit_eq : init = (pack8 w 0 0 0 0 0 0 0 0, τ₀, []) := rfl
  set stepFn := fun (st : List Bool × List Bool × List Bool) (idx : ℕ) =>
    R.ansStep.apply x idx (satR0Ans pN pCat φ τ₀ idx) st.1 st.2.1 st.2.2
  have hpref_fold : ∀ t ≤ N * s0,
      (ans.zipIdx.take t).foldl (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2.1 st.2.2) init =
        (List.range t).foldl stepFn (pack8 w 0 0 0 0 0 0 0 0, τ₀, []) := by
    intro t ht
    rw [hans_eq, hinit_eq]
    exact foldl_zipIdx_take_range (fun st idx b => R.ansStep.apply x idx b st.1 st.2.1 st.2.2)
      (satR0Ans pN pCat φ τ₀) _ ht
  have hexec_eq : R.exec satOracle x [] τ₀ [] =
      (List.range (N * s0)).foldl stepFn (pack8 w 0 0 0 0 0 0 0 0, τ₀, []) := by
    change R.processAnswers x [] τ₀ [] ans = _
    rw [NonAdaptiveStreamRound.processAnswers_eq]
    have h1 := hpref_fold (N * s0) le_rfl
    rw [List.take_of_length_le (by simp [hans_len])] at h1
    exact h1
  have hs0_ge3 : 3 ≤ s0 := by dsimp only [s0]; rw [satStride0_eq]; nlinarith [Nat.succ_pos n]
  have h3_le : 3 ≤ N * s0 := by nlinarith
  have h0_lt : 0 < 2 ^ w := by omega
  have h1_lt : 1 < 2 ^ w := by omega
  have h2_lt : 2 < 2 ^ w := by omega
  have hτ0_split : satCompPref base L hLen B τ₀ (fun _ => 0) 0 ++ satRawSuf base N L τ₀ 0 ++
      List.replicate 0 false = τ₀ := by
    rw [satCompPref_zero, List.replicate_zero, List.append_nil]
    exact satUntouch_append_satRawSuf_zero hbase_cat
  have hind : ∀ k ≤ N,
      (∀ t ≤ k * s0, ((List.range t).foldl stepFn (pack8 w 0 0 0 0 0 0 0 0, τ₀, [])).1.length ≤
        32 * (cW + 1) * (Nat.size n + 1)) ∧
      ((¬ φ.Satisfiable ∧ 0 < k ∧
        (List.range (k * s0)).foldl stepFn (pack8 w 0 0 0 0 0 0 0 0, τ₀, []) =
          (if k = N then false :: frame (pack8 w 1 0 0 0 0 0 0 0)
           else pack8 w 1 0 0 0 0 0 0 0, τ₀, [])) ∨
       (φ.Satisfiable ∧
        ∃ (kComp : ℕ) (js : ℕ → ℕ) (wMin : ℕ) (yStar : List Bool),
          kComp < k ∧ (∀ r < kComp, IsSatThresh base L B φ τ₀ r (js r)) ∧
          IsSatIso base L B φ τ₀ kComp wMin yStar ∧
          (List.range (k * s0)).foldl stepFn (pack8 w 0 0 0 0 0 0 0 0, τ₀, []) =
            (if k = N then false :: frame (pack8 w 2 kComp wMin 0 0 0 0 0)
             else pack8 w 2 1 wMin 0 0 0 kComp wMin,
             satCompPref base L hLen B τ₀ js kComp ++ satRawSuf base N L τ₀ kComp ++
               List.replicate kComp false, [])) ∨
       ((k = 0 ∨ φ.Satisfiable) ∧
        ∃ js : ℕ → ℕ, (∀ r < k, IsSatThresh base L B φ τ₀ r (js r)) ∧
          (List.range (k * s0)).foldl stepFn (pack8 w 0 0 0 0 0 0 0 0, τ₀, []) =
            (if k = N then [true] else pack8 w 0 0 0 0 0 0 0 0,
             satCompPref base L hLen B τ₀ js k ++ satRawSuf base N L τ₀ k ++
               List.replicate k false, []))) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun t ht => by
        have : t = 0 := by omega
        subst this; exact satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _,
        Or.inr (Or.inr ⟨Or.inl rfl, fun _ => 0, fun r hr => by omega, ?_⟩)⟩
      simp only [zero_mul, List.range_zero, List.foldl_nil, show ¬ (0 = N) by omega, ↓reduceIte]
      rw [hτ0_split]
    | succ k ih =>
      obtain ⟨hbd_k, hcase_k⟩ := ih (by omega)
      have hk_ne_N : k ≠ N := by omega
      have hmul_succ : (k + 1) * s0 = k * s0 + s0 := by ring
      rcases hcase_k with ⟨hnsat, _, hst_k⟩ |
        ⟨hsat, kComp, js, wMin, yStar, hkC_lt, hjs, hiso, hst_k⟩ | ⟨h0sat, js, hjs, hst_k⟩
      · rw [ite_eq_right hk_ne_N] at hst_k
        have hfr := satR0_frozen_steps pN pCat cW φ τ₀ τ₀ (start := k * s0) (len := s0)
          (a0 := 1) (a1 := 0) (a2 := 0) (a3 := 0) (a4 := 0) (a5 := 0) (a6 := 0) (a7 := 0)
          (by omega) h1_lt h0_lt h0_lt h0_lt h0_lt h0_lt h0_lt h0_lt
          (by rw [← hmul_succ]; exact Nat.mul_le_mul_right s0 hk) hidxB
        refine ⟨fun t ht => ?_, Or.inl ⟨hnsat, Nat.succ_pos k, ?_⟩⟩
        · by_cases htk : t ≤ k * s0
          · exact hbd_k t htk
          · rw [show t = k * s0 + (t - k * s0) by omega, foldl_range_add, hst_k]
            exact (hfr (t - k * s0) (by omega)).1
        · rw [hmul_succ, foldl_range_add, hst_k]
          obtain ⟨_, hτ, hout, hu⟩ := hfr s0 le_rfl
          have hcond : (s0 ≠ 0 ∧ k * s0 + s0 = N * s0) ↔ k + 1 = N := by
            rw [← hmul_succ]
            exact ⟨fun h => Nat.eq_of_mul_eq_mul_right (by omega) h.2,
              fun h => ⟨by omega, by rw [h]⟩⟩
          exact Prod.ext (hu.trans (ite_congr (propext hcond) (fun _ => rfl) (fun _ => rfl)))
            (Prod.ext hτ hout)
      · rw [ite_eq_right hk_ne_N] at hst_k
        have hwMin_lt : wMin < 2 ^ w := by
          have : satWMax n < s0 := by
            dsimp only [s0]; rw [satStride0_eq]; nlinarith [Nat.succ_pos n]
          have : s0 ≤ N * s0 := Nat.le_mul_of_pos_left s0 hN_pos
          have hwM : wMin ≤ satWMax n := hiso.1
          omega
        have hkC_w : kComp < 2 ^ w := by
          have : kComp < N * s0 := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right N (by omega))
          omega
        set τIso := satCompPref base L hLen B τ₀ js kComp ++ satRawSuf base N L τ₀ kComp ++
          List.replicate kComp false
        have hfr := satR0_frozen_steps pN pCat cW φ τ₀ τIso (start := k * s0) (len := s0)
          (a0 := 2) (a1 := 1) (a2 := wMin) (a3 := 0) (a4 := 0) (a5 := 0) (a6 := kComp) (a7 := wMin)
          (by omega) h2_lt h1_lt hwMin_lt h0_lt h0_lt h0_lt hkC_w hwMin_lt
          (by rw [← hmul_succ]; exact Nat.mul_le_mul_right s0 hk) hidxB
        refine ⟨fun t ht => ?_,
          Or.inr (Or.inl ⟨hsat, kComp, js, wMin, yStar, by omega, hjs, hiso, ?_⟩)⟩
        · by_cases htk : t ≤ k * s0
          · exact hbd_k t htk
          · rw [show t = k * s0 + (t - k * s0) by omega, foldl_range_add, hst_k]
            exact (hfr (t - k * s0) (by omega)).1
        · rw [hmul_succ, foldl_range_add, hst_k]
          obtain ⟨_, hτ, hout, hu⟩ := hfr s0 le_rfl
          have hcond : (s0 ≠ 0 ∧ k * s0 + s0 = N * s0) ↔ k + 1 = N := by
            rw [← hmul_succ]
            exact ⟨fun h => Nat.eq_of_mul_eq_mul_right (by omega) h.2,
              fun h => ⟨by omega, by rw [h]⟩⟩
          exact Prod.ext (hu.trans (ite_congr (propext hcond) (fun _ => rfl) (fun _ => rfl)))
            (Prod.ext hτ hout)
      · rw [ite_eq_right hk_ne_N] at hst_k
        obtain ⟨hblk_bd, hblk_unsat, hblk_sat⟩ :=
          satR0_block_step pN pFree cW φ τ₀ js hcat hL_le (by omega : k < N)
            (fun r hr => (hjs r hr).1) hidxB
        have hbd_succ : ∀ t ≤ (k + 1) * s0,
            ((List.range t).foldl stepFn (pack8 w 0 0 0 0 0 0 0 0, τ₀, [])).1.length ≤
              32 * (cW + 1) * (Nat.size n + 1) := by
          intro t ht
          by_cases htk : t ≤ k * s0
          · exact hbd_k t htk
          · rw [show t = k * s0 + (t - k * s0) by omega, foldl_range_add, hst_k]
            exact (hblk_bd (t - k * s0) (by change t - k * s0 ≤ s0; omega)).1
        by_cases hsat : φ.Satisfiable
        · rcases hblk_sat hsat with ⟨wMin, yStar, hiso, hres⟩ | ⟨jT, hthr, hres⟩
          · refine ⟨hbd_succ, Or.inr (Or.inl ⟨hsat, k, js, wMin, yStar, Nat.lt_succ_self k, hjs,
              hiso, ?_⟩)⟩
            rw [hmul_succ, foldl_range_add, hst_k]
            exact hres
          · refine ⟨hbd_succ, Or.inr (Or.inr ⟨Or.inr hsat, Function.update js k jT, fun r hr => ?_,
              ?_⟩)⟩
            · by_cases hrk : r = k
              · subst hrk; simpa [Function.update_self] using hthr
              · simp only [Function.update_of_ne hrk]; exact hjs r (by omega)
            · rw [hmul_succ, foldl_range_add, hst_k]; exact hres
        · have hk0 : k = 0 := h0sat.resolve_right hsat
          subst hk0
          refine ⟨hbd_succ, Or.inl ⟨hsat, Nat.succ_pos 0, ?_⟩⟩
          rw [hmul_succ, foldl_range_add, hst_k]
          have hu := hblk_unsat hsat
          have hτ0' : satCompPref base L hLen B τ₀ js 0 ++ satRawSuf base N L τ₀ 0 = τ₀ := by
            rw [satCompPref_zero]; exact satUntouch_append_satRawSuf_zero hbase_cat
          change (List.range s0).foldl (fun s r => stepFn s (0 * s0 + r))
            (pack8 w 0 0 0 0 0 0 0 0, satCompPref base L hLen B τ₀ js 0 ++
              satRawSuf base N L τ₀ 0 ++ List.replicate 0 false, []) =
            (if 0 + 1 = N then false :: frame (pack8 w 1 0 0 0 0 0 0 0)
             else pack8 w 1 0 0 0 0 0 0 0, satCompPref base L hLen B τ₀ js 0 ++
              satRawSuf base N L τ₀ 0 ++ List.replicate 0 false, []) at hu
          simpa [hτ0'] using hu
  obtain ⟨hbdN, hcaseN⟩ := hind N le_rfl
  refine ⟨fun t ht => by rw [hpref_fold t (by omega)]; exact hbdN t (by omega), ?_⟩
  rw [hexec_eq]
  rcases hcaseN with ⟨hnsat, _, hres⟩ | ⟨hsat, kComp, js, wMin, yStar, hkC, hjs, hiso, hres⟩ |
      ⟨h0sat, js, hjs, hres⟩
  · simp only [↓reduceIte] at hres; exact Or.inl ⟨hnsat, hres⟩
  · simp only [↓reduceIte] at hres
    exact Or.inr (Or.inl ⟨hsat, kComp, js, wMin, yStar, hkC, hjs, hiso, hres⟩)
  · simp only [↓reduceIte, satRawSuf_N, List.append_nil] at hres
    exact Or.inr (Or.inr ⟨h0sat.resolve_left (by omega), js, hjs, hres⟩)

end Round0Trace

end Papers.arxiv_2512_09374
