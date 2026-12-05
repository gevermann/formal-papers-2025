module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Z. Sobel, "Congested Clique Counting
   for Local Gibbs Distributions", arXiv:2508.13083, https://arxiv.org/abs/2508.13083. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13083.HardcoreFast
public import Papers.arxiv_2508_13083.BatchCollect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.Coupling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fast Congested Clique Counting for the Hardcore Model (Corollary 3)

This module proves Corollary 3 (`hardcorecounting`, Section 1.1, line 91 & Section 3.2, line 275)
of Sobel (*Congested Clique Counting for Local Gibbs Distributions*, `arXiv:2508.13083`):
for every constant `0 ≤ α < 1`, fugacity `λ : ℝ≥0`, and multiplicative accuracy `0 < ε ≤ 1`,
there exists a randomized Congested Clique protocol over the `O(log n)`-bit message alphabet
`HardcoreCountMsg n` running in `Õ(1 / ε²)` rounds (specifically
`O((1 / hardcoreActivationProb α ^ 4) · (log (max n 2))⁴ / ε²)`, with no `n^{1/3}` factor and no
`log(1 / ε)` factor) that outputs an `ε`-multiplicative approximation of the hardcore partition
function `G.hardCorePartition λ` at machine `0` with probability at least `3 / 4` on every graph
`G` with maximum degree `Δ ≥ 2` and `λ ≤ α / (Δ - 1)`.

## Main definitions

* `Papers.arxiv_2508_13083.HardcoreCountMsg`: bounded `O(log n)`-bit message alphabet of
  cardinality `4 · n³ + n + 4` combining Valiant routing packets, adjacency/indicator bits, and
  chain Hamiltonian counts in `Fin (n + 1)`.

## Main results

* `Papers.arxiv_2508_13083.card_hardcoreCountMsg`: exact cardinality `4 * n ^ 3 + n + 4`.
* `Papers.arxiv_2508_13083.hardcorecounting`: Corollary 3 (Section 1.1, line 91 & Section 3.2,
  line 275).
-/

public section

open scoped BigOperators ENNReal NNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

namespace Papers.arxiv_2508_13083

/-! ### Bounded Message Alphabet and 2-Round Hardcore Hamiltonian Gather -/

/-- Bounded `O(log n)`-bit message alphabet for fast hardcore approximate counting: combines
two-hop Valiant routing packets, indicator/adjacency bits, and chain Hamiltonian counts in
`Fin (n + 1)`. -/
abbrev HardcoreCountMsg (n : ℕ) : Type :=
  HardcoreFastMsg n ⊕ Bool ⊕ Fin (n + 1)

/-- Cardinality of the bounded message alphabet for fast hardcore approximate counting. -/
theorem card_hardcoreCountMsg (n : ℕ) :
    Fintype.card (HardcoreCountMsg n) = 4 * n ^ 3 + n + 4 := by
  simp only [HardcoreCountMsg, Fintype.card_sum, card_hardcoreFastMsg, Fintype.card_bool,
    Fintype.card_fin]
  ring

section Helpers

private def hcDecFast {n : ℕ} : HardcoreCountMsg n → HardcoreFastMsg n
  | Sum.inl m => m
  | _ => none

private def hcDecBool {n : ℕ} : HardcoreCountMsg n → Bool
  | Sum.inr (Sum.inl b) => b
  | _ => false

private def hcDecFin {n : ℕ} : HardcoreCountMsg n → Fin (n + 1)
  | Sum.inr (Sum.inr x) => x
  | _ => 0

/-- 1-round Congested Clique protocol in which machine `v` sends `X_v ch : Bool` to machine `ch`,
and machine `ch` computes the independent-set cardinality `|{u | X_u ch = true}| : Fin (n + 1)`. -/
private def hcHamSumProt (n : ℕ) :
    CCProtocol.{0, 0, 0, 0} n (fun _ ↦ Fin n → Bool) Bool (fun _ ↦ Fin (n + 1)) where
  rounds := 1
  State _ := (Fin n → Bool) × Fin (n + 1)
  init _ x := (x, 0)
  send _ _ st ch := st.1 ch
  step _ _ st inbox :=
    (st.1, ⟨(Finset.univ.filter fun u : Fin n ↦ inbox u = true).card,
      Nat.lt_succ_of_le (by
        simpa using Finset.card_le_univ (s := Finset.univ.filter fun u : Fin n ↦ inbox u = true))⟩)
  out _ st := st.2

private theorem hcHamSumProt_rounds (n : ℕ) : (hcHamSumProt n).rounds = 1 := by
  rfl

private theorem hcHamSumProt_run (n : ℕ) (inp : Fin n → Fin n → Bool) (ch : Fin n) :
    ((hcHamSumProt n).run inp ch).1 =
      (Finset.univ.filter fun u : Fin n ↦ inp u ch = true).card := by
  rw [CCProtocol.run_eq]
  have h1 : 0 + 1 ≤ (hcHamSumProt n).rounds := le_rfl
  change ((hcHamSumProt n).runAt inp (0 + 1) h1 ch).2.1 = _
  rw [CCProtocol.runAt_succ]
  generalize hprev : (hcHamSumProt n).runAt inp 0 (Nat.zero_le _) = prev
  have hprev_eq : ∀ u, prev u = (inp u, 0) := fun u ↦ by
    rw [← hprev, CCProtocol.runAt_zero]; rfl
  dsimp only [hcHamSumProt]
  simp_rw [hprev_eq]

/-- 2-round deterministic Congested Clique protocol gathering the hardcore Hamiltonians
`H(X_ch) = |{u | X_u ch = true}|` of `n` distributed configurations at machine `0`. -/
private def hcGatherHamProt (n : ℕ) :
    CCProtocol.{0, 0, 0, 0} n (fun _ ↦ Fin n → Bool) (HardcoreCountMsg n)
      (fun _ ↦ Option (Fin n → ℕ)) :=
  (((hcHamSumProt n).mapMsg (fun b ↦ Sum.inr (Sum.inl b)) hcDecBool).seq
    ((gatherAtZero (n := n) (α := Fin (n + 1))).mapMsg
      (fun x ↦ Sum.inr (Sum.inr x)) hcDecFin)).mapOut
    fun _ opt ↦ opt.map fun f ch ↦ (f ch).1

private theorem hcGatherHamProt_rounds (n : ℕ) : (hcGatherHamProt n).rounds = 2 := by
  unfold hcGatherHamProt
  rw [CCProtocol.rounds_mapOut, CCProtocol.rounds_seq, CCProtocol.rounds_mapMsg,
    hcHamSumProt_rounds, CCProtocol.rounds_mapMsg, gatherAtZero_rounds]

private theorem hcGatherHamProt_correct {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (X : Fin n → Fin n → Bool) :
    (hcGatherHamProt n).run (fun u ch ↦ X ch u) ⟨0, hn⟩ =
      some (fun ch ↦ (hardcoreModel G).hamiltonian (X ch)) := by
  unfold hcGatherHamProt
  rw [CCProtocol.run_mapOut, CCProtocol.run_seq,
    CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl),
    CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl)]
  dsimp only
  rw [run_gatherAtZero hn]
  simp only [Option.map_some]
  congr 1
  funext ch
  rw [hcHamSumProt_run, hardcoreModel_hamiltonian]
  congr 1
  ext u
  simp [mem_boolToFinset]

/-- Reconstruct a `SimpleGraph (Fin n)` from its boolean adjacency matrix. -/
private def reconstructBoolGraph {n : ℕ} (mat : Fin n → Fin n → Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ mat u v = true ∧ mat v u = true
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private theorem reconstructBoolGraph_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    reconstructBoolGraph (fun u v ↦ decide (G.Adj u v)) = G := by
  ext u v
  simp only [reconstructBoolGraph, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨G.ne_of_adj h, h, h.symm⟩⟩

/-- Exact `n`-round Congested Clique fallback protocol for small `ε ≤ 1 / √n`: gathers the full
adjacency matrix at machine `0` and evaluates `G.hardCorePartition lam` exactly. -/
private noncomputable def hcExactGatherProt (n : ℕ) (lam : ℝ≥0) :
    RandCCProtocol.{0, 0, 0, 0, 0} n (fun _ ↦ Fin n → Bool) (HardcoreCountMsg n) (fun _ ↦ ℝ) :=
  RandCCProtocol.ofDet
    (((gatherMatrixAtZero (n := n) (α := Bool)).mapMsg
      (fun b ↦ Sum.inr (Sum.inl b)) hcDecBool).mapOut
      fun v mat ↦
        if v.1 = 0 then ((reconstructBoolGraph mat).hardCorePartition lam : ℝ) else 0)

private theorem hcExactGatherProt_rounds (n : ℕ) (lam : ℝ≥0) :
    (hcExactGatherProt n lam).rounds = n := by
  unfold hcExactGatherProt
  rw [RandCCProtocol.rounds_ofDet, CCProtocol.rounds_mapOut, CCProtocol.rounds_mapMsg,
    gatherMatrixAtZero_rounds]

private theorem hcExactGatherProt_correct {n : ℕ} (hn : 1 ≤ n) (lam : ℝ≥0)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ out : Fin n → ℝ,
      (hcExactGatherProt n lam).runPMF (fun v w ↦ decide (G.Adj v w)) = PMF.pure out ∧
      out ⟨0, hn⟩ = (G.hardCorePartition lam : ℝ) := by
  classical
  unfold hcExactGatherProt
  refine ⟨_, RandCCProtocol.runPMF_ofDet _ _, ?_⟩
  rw [CCProtocol.run_mapOut, CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl)]
  dsimp only
  simp only [ite_true]
  rw [run_gatherMatrixAtZero hn (fun u v ↦ decide (G.Adj u v)), reconstructBoolGraph_eq G]

private theorem hardCorePartition_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    (G.hardCorePartition 0 : ℝ) = 1 := by
  classical
  rw [← NNReal.coe_one]
  congr 1
  rw [← hardcoreMRF_partitionFunction_eq G 0, PairwiseMRF.partitionFunction_eq_sum]
  simp_rw [hardcoreMRF_configWeight]
  rw [Finset.sum_eq_single (fun _ : Fin n ↦ false)]
  · have hemp : boolToFinset (fun _ : Fin n ↦ false) = ∅ := by
      ext v; simp [mem_boolToFinset]
    simp [false_mem_indepLabelings, hemp]
  · intro σ _ hne
    by_cases hσ : σ ∈ indepLabelings G
    · rw [ite_eq_left hσ]
      have hex : ∃ v : Fin n, σ v = true := by
        by_contra hall
        push Not at hall
        apply hne
        funext v
        cases hv : σ v with
        | false => rfl
        | true => exact absurd hv (hall v)
      rcases hex with ⟨v, hv⟩
      have hpos : 0 < (boolToFinset σ).card :=
        Finset.card_pos.mpr ⟨v, mem_boolToFinset.mpr hv⟩
      exact zero_pow hpos.ne'
    · exact ite_eq_right hσ
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

end Helpers

/-! ### Batched Fast Hardcore Annealing Protocol -/

section BatchedHardcore

/-- Batched fast hardcore annealing protocol running `B = ⌈k / n⌉` sequential batches of
`hardcoreFastBatchProt` + 2-round `hcGatherHamProt` anchored at `Z(∞) = 1`, outputting
`1 / pairedProductRatio` at machine `0`. -/
private noncomputable def hcBatchedAnnealingProt {n : ℕ} (hn : 1 ≤ n)
    (β βinf ε : ℝ) (p : ℝ≥0) (T M_cap : ℕ) :
    RandCCProtocol.{0, 0, 0, 0, 0} n (fun _ ↦ Fin n → Bool) (HardcoreCountMsg n) (fun _ ↦ ℝ) :=
  let εeff := ε / 9
  let B := batchCount (annealingSampleCount n n 2 εeff) n
  let batchProt (b : Fin B) :
      RandCCProtocol.{0, 0, 0, 0, 0} n (fun _ ↦ Fin n → Bool) (HardcoreCountMsg n)
        (fun _ ↦ Option (Fin n → ℕ)) :=
    let lamVec : Fin n → ℝ≥0 := fun ch ↦
      Real.toNNReal (Real.exp (-(annealingBatchTemp n n 2 β βinf εeff b ch)))
    ((hardcoreFastBatchProt hn T M_cap lamVec p).mapMsg Sum.inl hcDecFast).seq
      (RandCCProtocol.ofDet (hcGatherHamProt n))
  let postMap (_ : Fin n) (hams : Fin B → Option (Fin n → ℕ)) : ℝ :=
    let hW (r : Fin (annealingTrials εeff)) (i : Fin (scheduleLen n n 2)) : ℕ :=
      (hams (annealingBatchIdx hn false r i)).getD (fun _ ↦ 0) (annealingChainIdx hn false r i)
    let hV (r : Fin (annealingTrials εeff)) (i : Fin (scheduleLen n n 2)) : ℕ :=
      (hams (annealingBatchIdx hn true r i)).getD (fun _ ↦ 0) (annealingChainIdx hn true r i)
    1 / pairedProductRatio n n 2 β βinf εeff hW hV
  (seqCollect B batchProt).mapOut postMap

private theorem hcBatchedAnnealingProt_rounds {n : ℕ} (hn : 1 ≤ n)
    (β βinf ε : ℝ) (p : ℝ≥0) (T M_cap : ℕ) :
    (hcBatchedAnnealingProt hn β βinf ε p T M_cap).rounds =
      batchCount (annealingSampleCount n n 2 (ε / 9)) n * (T * (2 * M_cap) + 2) := by
  unfold hcBatchedAnnealingProt
  dsimp only
  rw [RandCCProtocol.rounds_mapOut, seqCollect_rounds]
  have hbatch : ∀ b : Fin (batchCount (annealingSampleCount n n 2 (ε / 9)) n),
      (((hardcoreFastBatchProt hn T M_cap
          (fun ch ↦ Real.toNNReal (Real.exp (-(annealingBatchTemp n n 2 β βinf (ε / 9) b ch))))
          p).mapMsg Sum.inl hcDecFast).seq (RandCCProtocol.ofDet (hcGatherHamProt n))).rounds =
        T * (2 * M_cap) + 2 := by
    intro b
    rw [RandCCProtocol.rounds_seq, RandCCProtocol.rounds_mapMsg, hardcoreFastBatchProt_rounds,
      RandCCProtocol.rounds_ofDet, hcGatherHamProt_rounds]
  simp_rw [hbatch, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem hcBatchedAnnealingProt_correct {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hΔ : 2 ≤ G.maxDegree) {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {lam : ℝ≥0} (hlamPos : 0 < lam) (hlam1 : (lam : ℝ) < 1)
    (hlam : (lam : ℝ) ≤ α / ((G.maxDegree : ℝ) - 1)) :
    let β := -Real.log (lam : ℝ)
    let βinf := max (β + 1) (Real.log (12 * (2 : ℝ) ^ n / ε))
    let p := hardcoreActivationProb α
    let k := annealingSampleCount n n 2 (ε / 9)
    let B := batchCount k n
    let η : ℝ := 1 / (16 * (B : ℝ))
    let δ : ℝ := 1 / (16 * (k : ℝ))
    let T : ℕ := max 1 ⌈(Real.log (n : ℝ) - Real.log δ) / (p : ℝ) ^ 2⌉₊
    let M_cap : ℕ := ⌈8 * (T : ℝ) + 9 * Real.log (4 * (n : ℝ) ^ 2 / η)⌉₊
    (3 / 4 : ℝ) ≤
      (((hcBatchedAnnealingProt hn β βinf ε p T M_cap).runPMF
        (fun v w ↦ decide (G.Adj v w))).toOuterMeasure
        {out | let est := out ⟨0, hn⟩
               let Z := (G.hardCorePartition lam : ℝ)
               (1 - ε) * Z ≤ est ∧ est ≤ (1 + ε) * Z}).toReal := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro β βinf p k B η δ T M_cap
  have hlamR_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlamPos
  have hβ0 : 0 ≤ β := by
    dsimp only [β]
    linarith [Real.log_neg hlamR_pos hlam1]
  have hβlt : β < βinf := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hβinf0 : 0 ≤ βinf := hβ0.trans hβlt.le
  have hp1 : p ≤ 1 := hardcoreActivationProb_le_one hα0 hα1
  have hε9_pos : 0 < ε / 9 := by linarith
  have hε9_le : ε / 9 ≤ 1 := by linarith
  have hk_pos : 0 < k := annealingSampleCount_pos n n 2 hε9_pos
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hB_pos : 0 < B := by
    have hmul := le_batchCount_mul (total := k) hn
    by_contra h0
    have hB0 : batchCount k n = 0 := by omega
    rw [hB0, zero_mul] at hmul
    omega
  have hBR_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le : η ≤ 1 := by
    dsimp only [η]
    rw [div_le_one (by positivity)]
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
    linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let lamVec (b : Fin B) (ch : Fin n) : ℝ≥0 :=
    Real.toNNReal (Real.exp (-(annealingBatchTemp n n 2 β βinf (ε / 9) b ch)))
  have hlamVec_le : ∀ b ch, (lamVec b ch : ℝ) ≤ α / ((G.maxDegree : ℝ) - 1) := by
    intro b ch
    dsimp only [lamVec]
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    have hmem := annealingBatchTemp_mem_Icc n n 2 hβlt.le (ε / 9) b ch
    have hexp : Real.exp (-(annealingBatchTemp n n 2 β βinf (ε / 9) b ch)) ≤ Real.exp (-β) :=
      Real.exp_le_exp.mpr (neg_le_neg hmem.1)
    have hβexp : Real.exp (-β) = (lam : ℝ) := by
      dsimp only [β]; rw [neg_neg, Real.exp_log hlamR_pos]
    exact (hexp.trans_eq hβexp).trans hlam
  let M := hardcoreModel G
  -- Post-processing function from `B` batches of vertex-indexed configurations.
  let postCfg (cfg : Fin B → Fin n → Fin n → Bool) (v : Fin n) : ℝ :=
    let hams : Fin B → Option (Fin n → ℕ) := fun b ↦ (hcGatherHamProt n).run (cfg b) v
    let hW (r : Fin (annealingTrials (ε / 9))) (i : Fin (scheduleLen n n 2)) : ℕ :=
      (hams (annealingBatchIdx hn false r i)).getD (fun _ ↦ 0) (annealingChainIdx hn false r i)
    let hV (r : Fin (annealingTrials (ε / 9))) (i : Fin (scheduleLen n n 2)) : ℕ :=
      (hams (annealingBatchIdx hn true r i)).getD (fun _ ↦ 0) (annealingChainIdx hn true r i)
    1 / pairedProductRatio n n 2 β βinf (ε / 9) hW hV
  let μFast (b : Fin B) : PMF (Fin n → Fin n → Bool) :=
    (hardcoreFastBatchProt hn T M_cap (lamVec b) p).runPMF (fun v w ↦ decide (G.Adj v w))
  let μMH (b : Fin B) (ch : Fin n) : PMF (Fin n → Bool) :=
    ((hardcoreMH G (lamVec b ch) p) ^ T) (fun _ ↦ false)
  let μMHBatch (b : Fin B) : PMF (Fin n → Fin n → Bool) :=
    (pi (μMH b)).map (fun X v ch ↦ X ch v)
  -- Express protocol output distribution as `(pi μFast).map postCfg`.
  have hrunPMF :
      (hcBatchedAnnealingProt hn β βinf ε p T M_cap).runPMF (fun v w ↦ decide (G.Adj v w)) =
        (pi μFast).map postCfg := by
    unfold hcBatchedAnnealingProt
    dsimp only
    rw [RandCCProtocol.runPMF_mapOut]
    have hbatchPMF : ∀ b : Fin B,
        (((hardcoreFastBatchProt hn T M_cap (lamVec b) p).mapMsg Sum.inl hcDecFast).seq
          (RandCCProtocol.ofDet (hcGatherHamProt n))).runPMF (fun v w ↦ decide (G.Adj v w)) =
        (μFast b).map (hcGatherHamProt n).run := by
      intro b
      rw [RandCCProtocol.runPMF_seq, RandCCProtocol.runPMF_mapMsg _ _ _ (fun _ ↦ rfl)]
      have hdet : ∀ x : Fin n → Fin n → Bool,
          (RandCCProtocol.ofDet (hcGatherHamProt n)).runPMF x =
            PMF.pure ((hcGatherHamProt n).run x) :=
        fun x ↦ RandCCProtocol.runPMF_ofDet _ x
      change (μFast b).bind (RandCCProtocol.ofDet (hcGatherHamProt n)).runPMF = _
      have hfn : (RandCCProtocol.ofDet (hcGatherHamProt n)).runPMF =
          PMF.pure ∘ (hcGatherHamProt n).run := funext hdet
      rw [hfn]
      exact PMF.bind_pure_comp _ _
    rw [seqCollect_runPMF_of_map B _ (fun v w ↦ decide (G.Adj v w)) μFast
      (fun _ x ↦ (hcGatherHamProt n).run x) hbatchPMF, PMF.map_comp]
    rfl
  let goodOut : Set (Fin n → ℝ) :=
    {out | let est := out ⟨0, hn⟩
           let Z := (G.hardCorePartition lam : ℝ)
           (1 - ε) * Z ≤ est ∧ est ≤ (1 + ε) * Z}
  -- Step 1: Routing error across all `B` batches is `≤ B * η = 1 / 16`.
  have hdist_route : dist (pi μFast) (pi μMHBatch) ≤ 1 / 16 := by
    have hMge : 8 * (T : ℝ) + 9 * Real.log (4 * (n : ℝ) ^ 2 / η) ≤ (M_cap : ℝ) := Nat.le_ceil _
    calc
      dist (pi μFast) (pi μMHBatch)
        ≤ ∑ b : Fin B, dist (μFast b) (μMHBatch b) := dist_pi_le_sum _ _
      _ ≤ ∑ _b : Fin B, η := Finset.sum_le_sum fun b _ ↦
          hardcoreFastBatchProt_dist_le hn G hΔ hα0 hα1 hη_pos hη_le hp1 (hlamVec_le b) hMge
      _ = (B : ℝ) * η := by simp
      _ = 1 / 16 := by dsimp only [η]; field_simp
  have hroute_loss :
      (((pi μMHBatch).map postCfg).toOuterMeasure goodOut).toReal ≤
        (((pi μFast).map postCfg).toOuterMeasure goodOut).toReal + 1 / 16 := by
    have hc : CoupledWithin (pi μMHBatch) (pi μFast) (ENNReal.ofReal (1 / 16 : ℝ)) :=
      (Cslib.Probability.closeTo_of_dist_le_ofReal
        (dist_comm (pi μFast) _ ▸ hdist_route)).coupledWithin
    have hcMap : CoupledWithin ((pi μMHBatch).map postCfg) ((pi μFast).map postCfg)
        (ENNReal.ofReal (1 / 16 : ℝ)) := hc.map postCfg
    have hle := hcMap.toOuterMeasure_le goodOut
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hle
    rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)] at htr
    exact htr
  -- Step 2: Compare `Q_MH` against exact Gibbs samples on the `k` extracted chains (`≤ 1 / 16`).
  have hMH_mix : ∀ (b : Fin B) (ch : Fin n),
      dist (μMH b ch) (M.gibbsPMF (annealingBatchTemp n n 2 β βinf (ε / 9) b ch)) ≤ δ := by
    intro b ch
    dsimp only [μMH, lamVec, M]
    refine hardcoreMixing_gibbs G hΔ hα0 hα1 ?_ hδ_pos (false_mem_indepLabelings G) ?_
    · have hmem := annealingBatchTemp_mem_Icc n n 2 hβlt.le (ε / 9) b ch
      have hexp : Real.exp (-(annealingBatchTemp n n 2 β βinf (ε / 9) b ch)) ≤ Real.exp (-β) :=
        Real.exp_le_exp.mpr (neg_le_neg hmem.1)
      have hβexp : Real.exp (-β) = (lam : ℝ) := by
        dsimp only [β]; rw [neg_neg, Real.exp_log hlamR_pos]
      exact (hexp.trans_eq hβexp).trans hlam
    · simpa only [Fintype.card_fin] using (le_max_right 1 _ : _ ≤ T)
  let L := scheduleLen n n 2
  let K := annealingTrials (ε / 9)
  let μWExact : PMF (Fin K → Fin L → Fin n → Bool) :=
    pi fun _ : Fin K ↦ pi fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n n 2 β βinf i.castSucc)
  let μVExact : PMF (Fin K → Fin L → Fin n → Bool) :=
    pi fun _ : Fin K ↦ pi fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n n 2 β βinf i.succ)
  let jointExact := μWExact.bind fun xW ↦ μVExact.map (xW, ·)
  let νW := fun (r : Fin K) (i : Fin L) ↦
    μMH (annealingBatchIdx hn false r i) (annealingChainIdx hn false r i)
  let νV := fun (r : Fin K) (i : Fin L) ↦
    μMH (annealingBatchIdx hn true r i) (annealingChainIdx hn true r i)
  let jointMH := (pi fun r ↦ pi (νW r)).bind fun xW ↦ (pi fun r ↦ pi (νV r)).map (xW, ·)
  let goodRatio : Set ((Fin K → Fin L → Fin n → Bool) × (Fin K → Fin L → Fin n → Bool)) :=
    {q | let est := pairedProductRatio n n 2 β βinf (ε / 9)
           (fun r i ↦ M.hamiltonian (q.1 r i)) (fun r i ↦ M.hamiltonian (q.2 r i))
         (1 - ε / 9) * (M.partitionFunction βinf / M.partitionFunction β) ≤ est ∧
         est ≤ (1 + ε / 9) * (M.partitionFunction βinf / M.partitionFunction β)}
  have hexact_prob : (7 / 8 : ℝ) ≤ (jointExact.toOuterMeasure goodRatio).toReal := by
    let M' := tightenMaxEnergy M n (fun σ _ ↦ by
      rw [hardcoreModel_hamiltonian]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    have hcard : (M'.states.card : ℝ) ≤ (max (2 : ℝ) 2) ^ n := by
      rw [tightenMaxEnergy_states]
      have hle : M.states.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
      have hcard2 : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
      have hR : (M.states.card : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast (hcard2 ▸ hle)
      simpa using hR
    have hE : M'.maxEnergy ≤ n := by rw [tightenMaxEnergy_maxEnergy]
    have hsim := simulatedAnnealingTheorem M' hβ0 hβlt hε9_pos hε9_le hcard hE
    simpa only [M', tightenMaxEnergy_gibbsPMF, tightenMaxEnergy_hamiltonian,
      tightenMaxEnergy_partitionFunction] using hsim
  have hMH_prob : (13 / 16 : ℝ) ≤ (jointMH.toOuterMeasure goodRatio).toReal := by
    have hdistW : dist (pi fun r ↦ pi (νW r)) μWExact ≤ (K : ℝ) * (L : ℝ) * δ := by
      calc
        dist (pi fun r ↦ pi (νW r)) μWExact
          ≤ ∑ r : Fin K, dist (pi (νW r))
              (pi fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n n 2 β βinf i.castSucc)) :=
            dist_pi_le_sum _ _
        _ ≤ ∑ _r : Fin K, ((L : ℝ) * δ) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            calc
              dist (pi (νW r))
                  (pi fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n n 2 β βinf i.castSucc))
                ≤ ∑ i : Fin L, dist (νW r i) (M.gibbsPMF (scheduleTemp n n 2 β βinf i.castSucc)) :=
                  dist_pi_le_sum _ _
              _ ≤ ∑ _i : Fin L, δ := Finset.sum_le_sum fun i _ ↦ by
                  simpa only [νW, annealingBatchTemp_false] using
                    hMH_mix (annealingBatchIdx hn false r i) (annealingChainIdx hn false r i)
              _ = (L : ℝ) * δ := by simp
        _ = (K : ℝ) * (L : ℝ) * δ := by simp [mul_assoc]
    have hdistV : dist (pi fun r ↦ pi (νV r)) μVExact ≤ (K : ℝ) * (L : ℝ) * δ := by
      calc
        dist (pi fun r ↦ pi (νV r)) μVExact
          ≤ ∑ r : Fin K, dist (pi (νV r))
              (pi fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n n 2 β βinf i.succ)) :=
            dist_pi_le_sum _ _
        _ ≤ ∑ _r : Fin K, ((L : ℝ) * δ) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            calc
              dist (pi (νV r))
                  (pi fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n n 2 β βinf i.succ))
                ≤ ∑ i : Fin L, dist (νV r i) (M.gibbsPMF (scheduleTemp n n 2 β βinf i.succ)) :=
                  dist_pi_le_sum _ _
              _ ≤ ∑ _i : Fin L, δ := Finset.sum_le_sum fun i _ ↦ by
                  simpa only [νV, annealingBatchTemp_true] using
                    hMH_mix (annealingBatchIdx hn true r i) (annealingChainIdx hn true r i)
              _ = (L : ℝ) * δ := by simp
        _ = (K : ℝ) * (L : ℝ) * δ := by simp [mul_assoc]
    have hcW : CoupledWithin μWExact (pi fun r ↦ pi (νW r))
        (ENNReal.ofReal ((K : ℝ) * (L : ℝ) * δ)) :=
      (Cslib.Probability.closeTo_of_dist_le_ofReal (dist_comm _ μWExact ▸ hdistW)).coupledWithin
    have hcV : CoupledWithin μVExact (pi fun r ↦ pi (νV r))
        (ENNReal.ofReal ((K : ℝ) * (L : ℝ) * δ)) :=
      (Cslib.Probability.closeTo_of_dist_le_ofReal (dist_comm _ μVExact ▸ hdistV)).coupledWithin
    have hcJoint := hcW.map₂ hcV Prod.mk
    have hle := hcJoint.toOuterMeasure_le goodRatio
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _,
        ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩⟩) hle
    rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩),
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at htr
    have hcount : 2 * ((K : ℝ) * (L : ℝ) * δ) = 1 / 16 := by
      have hkEq : (k : ℝ) = 2 * (L : ℝ) * (K : ℝ) := by
        dsimp only [k, L, K]
        rw [annealingSampleCount_eq_mul]
        push_cast
        ring
      dsimp only [δ]
      rw [hkEq]
      have hKL : (K : ℝ) * (L : ℝ) ≠ 0 := by
        have : (0 : ℝ) < 2 * (L : ℝ) * (K : ℝ) := hkEq ▸ hkR_pos
        nlinarith
      field_simp
      exact div_self hKL
    linarith
  -- Step 3: Good ratio implies good hardcore partition function estimate via `Z(∞) = 1`.
  have hZβ_eq : M.partitionFunction β = (G.hardCorePartition lam : ℝ) :=
    hardcoreModel_partitionFunction_eq_hardCorePartition G hlamPos
  have hZβ_pos : 0 < M.partitionFunction β := M.partitionFunction_pos β
  have hZinf_lo : 1 ≤ M.partitionFunction βinf := by
    have h1 := M.partitionFunctionInfty_le_partitionFunction βinf
    rwa [hardcoreModel_partitionFunctionInfty G] at h1
  have hZinf_hi : M.partitionFunction βinf ≤ 1 + ε / 12 := by
    have hadd := M.partitionFunction_le_ground_add hβinf0
    rw [hardcoreModel_partitionFunctionInfty G] at hadd
    have hcard : (M.states.card : ℝ) ≤ (2 : ℝ) ^ n := by
      have hle : M.states.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
      have hcard2 : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
      have hR : (M.states.card : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast (hcard2 ▸ hle)
      simpa using hR
    have hexp_le : (2 : ℝ) ^ n * Real.exp (-βinf) ≤ ε / 12 := by
      have hlog_le : Real.log (12 * (2 : ℝ) ^ n / ε) ≤ βinf := le_max_right _ _
      have h1 : 12 * (2 : ℝ) ^ n / ε ≤ Real.exp βinf := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 12 * (2 : ℝ) ^ n / ε)]
        exact Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos βinf)]
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-βinf)).le
    linarith
  have hMH_to_good :
      (jointMH.toOuterMeasure goodRatio).toReal ≤
        (((pi μMHBatch).map postCfg).toOuterMeasure goodOut).toReal := by
    have hpiBatch : pi μMHBatch =
        (pi fun b : Fin B ↦ pi (μMH b)).map (fun xs b v ch ↦ xs b ch v) := by
      dsimp only [μMHBatch]
      exact Cslib.Probability.PMF.pi_map (fun b ↦ pi (μMH b)) (fun _ X v ch ↦ X ch v)
    rw [hpiBatch, PMF.map_comp, PMF.toOuterMeasure_map_apply]
    have hsub : extractWV hn (h := n) (A := 2) (ε := ε / 9) ⁻¹' goodRatio ⊆
        (postCfg ∘ fun xs b v ch ↦ xs b ch v) ⁻¹' goodOut := by
      intro xs ⟨hlo, hhi⟩
      have hW_eq :
          (fun r i ↦ ((hcGatherHamProt n).run (fun v ch ↦ xs (annealingBatchIdx hn false r i) ch v)
            ⟨0, hn⟩).getD (fun _ ↦ 0) (annealingChainIdx hn false r i)) =
          fun r i ↦ M.hamiltonian ((extractWV hn (h := n) (A := 2) (ε := ε / 9) xs).1 r i) := by
        funext r i
        rw [hcGatherHamProt_correct hn G, extractWV_fst]
        rfl
      have hV_eq :
          (fun r i ↦ ((hcGatherHamProt n).run (fun v ch ↦ xs (annealingBatchIdx hn true r i) ch v)
            ⟨0, hn⟩).getD (fun _ ↦ 0) (annealingChainIdx hn true r i)) =
          fun r i ↦ M.hamiltonian ((extractWV hn (h := n) (A := 2) (ε := ε / 9) xs).2 r i) := by
        funext r i
        rw [hcGatherHamProt_correct hn G, extractWV_snd]
        rfl
      change let est :=
          let hams : Fin B → Option (Fin n → ℕ) :=
            fun b ↦ (hcGatherHamProt n).run (fun v ch ↦ xs b ch v) ⟨0, hn⟩
          let hW (r : Fin K) (i : Fin L) : ℕ :=
            (hams (annealingBatchIdx hn false r i)).getD (fun _ ↦ 0)
              (annealingChainIdx hn false r i)
          let hV (r : Fin K) (i : Fin L) : ℕ :=
            (hams (annealingBatchIdx hn true r i)).getD (fun _ ↦ 0)
              (annealingChainIdx hn true r i)
          1 / pairedProductRatio n n 2 β βinf (ε / 9) hW hV
        let Z := (G.hardCorePartition lam : ℝ)
        (1 - ε) * Z ≤ est ∧ est ≤ (1 + ε) * Z
      dsimp only
      rw [hW_eq, hV_eq, ← hZβ_eq]
      set ratio := pairedProductRatio n n 2 β βinf (ε / 9)
        (fun r i ↦ M.hamiltonian ((extractWV hn (h := n) (A := 2) (ε := ε / 9) xs).1 r i))
        (fun r i ↦ M.hamiltonian ((extractWV hn (h := n) (A := 2) (ε := ε / 9) xs).2 r i))
      have hratio_pos : 0 < ratio := by
        have hpos1 : 0 < (1 - ε / 9) * (M.partitionFunction βinf / M.partitionFunction β) :=
          mul_pos (by linarith) (div_pos (by linarith) hZβ_pos)
        linarith
      constructor
      · rw [le_div_iff₀ hratio_pos]
        have h1a : (1 + ε / 9) * (1 + ε / 12) ≤ 1 + ε := by nlinarith
        have h1 : (1 - ε) * (1 + ε / 9) * (1 + ε / 12) ≤ 1 := by nlinarith
        have h2 : (1 - ε) * M.partitionFunction β * ratio ≤
            (1 - ε) * M.partitionFunction β *
              ((1 + ε / 9) * (M.partitionFunction βinf / M.partitionFunction β)) :=
          mul_le_mul_of_nonneg_left hhi (mul_nonneg (by linarith) hZβ_pos.le)
        have h3 : (1 - ε) * M.partitionFunction β *
            ((1 + ε / 9) * (M.partitionFunction βinf / M.partitionFunction β)) =
            ((1 - ε) * (1 + ε / 9)) * M.partitionFunction βinf := by field_simp
        have h4 : ((1 - ε) * (1 + ε / 9)) * M.partitionFunction βinf ≤
            ((1 - ε) * (1 + ε / 9)) * (1 + ε / 12) :=
          mul_le_mul_of_nonneg_left hZinf_hi (mul_nonneg (by linarith) (by linarith))
        linarith
      · rw [div_le_iff₀ hratio_pos]
        have h1 : 1 ≤ (1 + ε) * (1 - ε / 9) := by nlinarith
        have h2 : (1 + ε) * M.partitionFunction β *
            ((1 - ε / 9) * (M.partitionFunction βinf / M.partitionFunction β)) ≤
            (1 + ε) * M.partitionFunction β * ratio :=
          mul_le_mul_of_nonneg_left hlo (mul_nonneg (by linarith) hZβ_pos.le)
        have h3 : (1 + ε) * M.partitionFunction β *
            ((1 - ε / 9) * (M.partitionFunction βinf / M.partitionFunction β)) =
            ((1 + ε) * (1 - ε / 9)) * M.partitionFunction βinf := by field_simp
        have h4 : (1 + ε) * (1 - ε / 9) ≤ ((1 + ε) * (1 - ε / 9)) * M.partitionFunction βinf := by
          nlinarith
        linarith
    have hmono :
        ((pi fun b ↦ pi (μMH b)).toOuterMeasure
          (extractWV hn (h := n) (A := 2) (ε := ε / 9) ⁻¹' goodRatio)).toReal ≤
        ((pi fun b ↦ pi (μMH b)).toOuterMeasure
          ((postCfg ∘ fun xs b v ch ↦ xs b ch v) ⁻¹' goodOut)).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((pi fun b ↦ pi (μMH b)).toOuterMeasure.mono hsub)
    have hjointEq :
        (pi fun b ↦ pi (μMH b)).toOuterMeasure
          (extractWV hn (h := n) (A := 2) (ε := ε / 9) ⁻¹' goodRatio) =
        jointMH.toOuterMeasure goodRatio := by
      rw [← PMF.toOuterMeasure_map_apply, pi_map_extractWV hn μMH]
    rwa [hjointEq] at hmono
  rw [hrunPMF]
  linarith

/-- Pure real-arithmetic round bound for the main regime (`1 / √n < ε ≤ 1`) of
`hardcorecounting`. -/
private theorem hardcoreCounting_round_bound {n : ℕ} (hn : 1 ≤ n)
    {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hε_gt : 1 / Real.sqrt (n : ℝ) < ε) :
    let p := hardcoreActivationProb α
    let k := annealingSampleCount n n 2 (ε / 9)
    let B := batchCount k n
    let η : ℝ := 1 / (16 * (B : ℝ))
    let δ : ℝ := 1 / (16 * (k : ℝ))
    let T : ℕ := max 1 ⌈(Real.log (n : ℝ) - Real.log δ) / (p : ℝ) ^ 2⌉₊
    let M_cap : ℕ := ⌈8 * (T : ℝ) + 9 * Real.log (4 * (n : ℝ) ^ 2 / η)⌉₊
    ((B * (T * (2 * M_cap) + 2) : ℕ) : ℝ) ≤
      (2000000000000 / (p : ℝ) ^ 4) * (Real.log (max n 2 : ℝ)) ^ 4 / ε ^ 2 := by
  intro p k B η δ T M_cap
  have hp_pos : 0 < (p : ℝ) := hardcoreActivationProb_pos hα0 hα1
  have hp_half : (p : ℝ) ≤ 1 / 2 := hardcoreActivationProb_le_half hα0 hα1
  have hp2_le : (p : ℝ) ^ 2 ≤ 1 / 4 := by nlinarith only [hp_pos, hp_half]
  have hp4_le : (p : ℝ) ^ 4 ≤ 1 / 16 := by nlinarith only [hp_pos, hp2_le]
  have hp2_pos : 0 < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
  have hp4_pos : 0 < (p : ℝ) ^ 4 := by positivity
  set N : ℝ := (max n 2 : ℝ)
  set Llog : ℝ := Real.log N
  have hN2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast le_max_right n 2
  have hn_le_N : (n : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast le_max_left n 2
  have hNpos : 0 < N := by linarith only [hN2]
  have hlog2_le : Real.log 2 ≤ Llog := Real.log_le_log (by norm_num) hN2
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hLlog_half : (1 / 2 : ℝ) < Llog := by linarith only [hlog2_half, hlog2_le]
  have hLlog_pos : 0 < Llog := by linarith only [hLlog_half]
  have hLlog_le_N : Llog ≤ N := (Real.log_le_sub_one_of_pos hNpos).trans (by linarith only)
  have hε9_pos : 0 < ε / 9 := by linarith only [hε]
  have hε9_le : ε / 9 ≤ 1 := by linarith only [hε1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast annealingSampleCount_pos n n 2 hε9_pos
  have hB_pos : 0 < B := by
    have hmul := le_batchCount_mul (total := k) hn
    have hk1 : 0 < k := annealingSampleCount_pos n n 2 hε9_pos
    by_contra h0
    have hB0 : batchCount k n = 0 := by omega
    rw [hB0, zero_mul] at hmul
    omega
  have hBR_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  -- Bound `k ≤ 56761398 * n * Llog² / ε²`.
  have hlogM_le : Real.log ((max n 2 : ℝ) * (max n 1 : ℝ) * (max (2 : ℕ) 2 : ℝ)) ≤ 3 * Llog := by
    have harg_le : (max n 2 : ℝ) * (max n 1 : ℝ) * (max (2 : ℕ) 2 : ℝ) ≤ N ^ 3 := by
      have h1 : (max n 1 : ℝ) ≤ N := max_le hn_le_N (by linarith only [hN2])
      have h2 : (max (2 : ℕ) 2 : ℝ) = 2 := by norm_num
      have hN_eq : (max n 2 : ℝ) = N := rfl
      rw [h2, hN_eq]
      have hprod : N * (max n 1 : ℝ) ≤ N * N := mul_le_mul_of_nonneg_left h1 hNpos.le
      have hprod2 : N * (max n 1 : ℝ) * 2 ≤ N * N * N := by nlinarith only [hprod, hN2, hNpos]
      have hN3 : N * N * N = N ^ 3 := by ring
      linarith only [hprod2, hN3]
    have harg_pos : 0 < (max n 2 : ℝ) * (max n 1 : ℝ) * (max (2 : ℕ) 2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (max n 1 : ℝ) := by exact_mod_cast le_max_right n 1
      have h2 : (2 : ℝ) ≤ (max (2 : ℕ) 2 : ℝ) := by norm_num
      have hN_eq : (max n 2 : ℝ) = N := rfl
      rw [hN_eq]
      have h12 : (2 : ℝ) ≤ N * (max n 1 : ℝ) := by nlinarith only [hN2, h1]
      nlinarith only [h12, h2]
    calc
      Real.log ((max n 2 : ℝ) * (max n 1 : ℝ) * (max (2 : ℕ) 2 : ℝ))
        ≤ Real.log (N ^ 3) := Real.log_le_log harg_pos harg_le
      _ = 3 * Llog := by rw [Real.log_pow]; norm_num; rfl
  have hlogM_nonneg : 0 ≤ Real.log ((max n 2 : ℝ) * (max n 1 : ℝ) * (max (2 : ℕ) 2 : ℝ)) := by
    refine Real.log_nonneg ?_
    have h1 : (1 : ℝ) ≤ (max n 1 : ℝ) := by exact_mod_cast le_max_right n 1
    have h2 : (2 : ℝ) ≤ (max (2 : ℕ) 2 : ℝ) := by norm_num
    have hN_eq : (max n 2 : ℝ) = N := rfl
    rw [hN_eq]
    have h12 : (2 : ℝ) ≤ N * (max n 1 : ℝ) := by nlinarith only [hN2, h1]
    nlinarith only [h12, h2]
  have hk_le : (k : ℝ) ≤ 56761398 * (n : ℝ) * Llog ^ 2 / ε ^ 2 := by
    have hbase := annealingSampleCount_le hn n 2 hε9_pos hε9_le
    have hsq : (Real.log ((max n 2 : ℝ) * (max n 1 : ℝ) * (max (2 : ℕ) 2 : ℝ))) ^ 2 ≤
        9 * Llog ^ 2 := by
      have := pow_le_pow_left₀ hlogM_nonneg hlogM_le 2
      linarith only [this]
    have hdiv9 : (ε / 9) ^ 2 = ε ^ 2 / 81 := by ring
    rw [hdiv9] at hbase
    have hnum :
        77862 * (n : ℝ) * (Real.log ((max n 2 : ℝ) * (max n 1 : ℝ) * (max (2 : ℕ) 2 : ℝ))) ^ 2 ≤
          77862 * (n : ℝ) * (9 * Llog ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ ε ^ 2 / 81)
    have hring : 77862 * (n : ℝ) * (9 * Llog ^ 2) / (ε ^ 2 / 81) =
        56761398 * (n : ℝ) * Llog ^ 2 / ε ^ 2 := by ring
    linarith only [hbase, hdiv, hring]
  have hB_le : (B : ℝ) ≤ 56761402 * Llog ^ 2 / ε ^ 2 := by
    have h1 := batchCount_le_div_add_one k hn
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdiv_k : (k : ℝ) / (n : ℝ) ≤ 56761398 * Llog ^ 2 / ε ^ 2 := by
      rw [div_le_iff₀ hnPos]
      have hring : 56761398 * Llog ^ 2 / ε ^ 2 * (n : ℝ) =
          56761398 * (n : ℝ) * Llog ^ 2 / ε ^ 2 := by ring
      linarith only [hk_le, hring]
    have hone : (1 : ℝ) ≤ 4 * Llog ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε)]
      have hL2 : (1 / 4 : ℝ) ≤ Llog ^ 2 := by nlinarith only [hLlog_half]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε1]
      linarith only [hL2, hε2]
    have hring : 56761398 * Llog ^ 2 / ε ^ 2 + 4 * Llog ^ 2 / ε ^ 2 =
        56761402 * Llog ^ 2 / ε ^ 2 := by ring
    linarith only [h1, hdiv_k, hone, hring]
  have hinv_eps_lt : 1 / ε ^ 2 < (n : ℝ) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have h1 : 1 < ε * Real.sqrt (n : ℝ) := (div_lt_iff₀ hsqrtPos).mp hε_gt
    have h2 : 1 ^ 2 < (ε * Real.sqrt (n : ℝ)) ^ 2 := by nlinarith only [h1]
    have h3 : (ε * Real.sqrt (n : ℝ)) ^ 2 = ε ^ 2 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hnpos.le]
    rw [div_lt_iff₀ (sq_pos_of_pos hε)]
    nlinarith only [h2, h3]
  have hN5_aux : (n : ℝ) ^ 3 * Llog ^ 2 ≤ N ^ 5 := by
    have h1 : (n : ℝ) ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_N 3
    have h2 : Llog ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hLlog_pos.le hLlog_le_N 2
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : N ^ 3 * N ^ 2 = N ^ 5 := by ring
    linarith only [h3, h4]
  have hone_le_Llog_p2 : (1 : ℝ) ≤ Llog / (p : ℝ) ^ 2 := by
    rw [le_div_iff₀ hp2_pos]
    linarith only [hp2_le, hLlog_half]
  -- Bound `T ≤ 36 * Llog / p²`.
  have hT_le : (T : ℝ) ≤ 36 * Llog / (p : ℝ) ^ 2 := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_eq : Real.log (n : ℝ) - Real.log δ = Real.log (16 * (n : ℝ) * (k : ℝ)) := by
      dsimp only [δ]
      rw [one_div, Real.log_inv, sub_neg_eq_add, ← Real.log_mul hnpos.ne' (by positivity)]
      congr 1; ring
    have harg_le : 16 * (n : ℝ) * (k : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) * N ^ 5 := by
      have h1 : 16 * (n : ℝ) * (k : ℝ) ≤
          16 * (n : ℝ) * (56761398 * (n : ℝ) * Llog ^ 2 / ε ^ 2) :=
        mul_le_mul_of_nonneg_left hk_le (by positivity)
      have h2 : 56761398 * (n : ℝ) * Llog ^ 2 / ε ^ 2 ≤
          56761398 * (n : ℝ) * Llog ^ 2 * (n : ℝ) := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left hinv_eps_lt.le (by positivity)
      have h3 : 16 * (n : ℝ) * (56761398 * (n : ℝ) * Llog ^ 2 * (n : ℝ)) =
          908182368 * ((n : ℝ) ^ 3 * Llog ^ 2) := by ring
      have h4 : 16 * (n : ℝ) * (56761398 * (n : ℝ) * Llog ^ 2 / ε ^ 2) ≤
          908182368 * ((n : ℝ) ^ 3 * Llog ^ 2) := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ))
        linarith only [this, h3]
      have h5 : (908182368 : ℝ) * ((n : ℝ) ^ 3 * Llog ^ 2) ≤ (2 : ℝ) ^ (30 : ℕ) * N ^ 5 := by
        have ha : (908182368 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
        exact mul_le_mul ha hN5_aux (by positivity) (by positivity)
      linarith only [h1, h4, h5]
    have hlog_le : Real.log (n : ℝ) - Real.log δ ≤ 35 * Llog := by
      rw [hlog_eq]
      calc
        Real.log (16 * (n : ℝ) * (k : ℝ)) ≤ Real.log ((2 : ℝ) ^ (30 : ℕ) * N ^ 5) :=
          Real.log_le_log (by positivity) harg_le
        _ = Real.log ((2 : ℝ) ^ (30 : ℕ)) + Real.log (N ^ 5) :=
          Real.log_mul (by positivity) (by positivity)
        _ = 30 * Real.log 2 + 5 * Llog := by rw [Real.log_pow, Real.log_pow]; norm_num; rfl
        _ ≤ 35 * Llog := by linarith only [hlog2_le]
    have hceil_le : (⌈(Real.log (n : ℝ) - Real.log δ) / (p : ℝ) ^ 2⌉₊ : ℝ) ≤
        36 * Llog / (p : ℝ) ^ 2 := by
      by_cases hnn : 0 ≤ (Real.log (n : ℝ) - Real.log δ) / (p : ℝ) ^ 2
      · have h1 := (Nat.ceil_lt_add_one hnn).le
        have h2 := div_le_div_of_nonneg_right hlog_le hp2_pos.le
        have hring : 35 * Llog / (p : ℝ) ^ 2 + Llog / (p : ℝ) ^ 2 =
            36 * Llog / (p : ℝ) ^ 2 := by ring
        linarith only [h1, h2, hone_le_Llog_p2, hring]
      · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hnn), Nat.cast_zero]
        positivity
    dsimp only [T]
    push_cast
    have h35 : (0 : ℝ) ≤ 35 * Llog / (p : ℝ) ^ 2 := by positivity
    have h1_le_36 : (1 : ℝ) ≤ 36 * Llog / (p : ℝ) ^ 2 := by
      have hring : Llog / (p : ℝ) ^ 2 + 35 * Llog / (p : ℝ) ^ 2 =
          36 * Llog / (p : ℝ) ^ 2 := by ring
      linarith only [hone_le_Llog_p2, h35, hring]
    exact max_le h1_le_36 hceil_le
  -- Bound `M_cap ≤ 379 * Llog / p²`.
  have hM_le : (M_cap : ℝ) ≤ 379 * Llog / (p : ℝ) ^ 2 := by
    have harg_eq : 4 * (n : ℝ) ^ 2 / η = 64 * (n : ℝ) ^ 2 * (B : ℝ) := by
      dsimp only [η]; field_simp; ring
    have harg_le : 4 * (n : ℝ) ^ 2 / η ≤ (2 : ℝ) ^ (32 : ℕ) * N ^ 5 := by
      rw [harg_eq]
      have h1 : 64 * (n : ℝ) ^ 2 * (B : ℝ) ≤
          64 * (n : ℝ) ^ 2 * (56761402 * Llog ^ 2 / ε ^ 2) :=
        mul_le_mul_of_nonneg_left hB_le (by positivity)
      have h2 : 56761402 * Llog ^ 2 / ε ^ 2 ≤ 56761402 * Llog ^ 2 * (n : ℝ) := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left hinv_eps_lt.le (by positivity)
      have h3 : 64 * (n : ℝ) ^ 2 * (56761402 * Llog ^ 2 * (n : ℝ)) =
          3632729728 * ((n : ℝ) ^ 3 * Llog ^ 2) := by ring
      have h4 : 64 * (n : ℝ) ^ 2 * (56761402 * Llog ^ 2 / ε ^ 2) ≤
          3632729728 * ((n : ℝ) ^ 3 * Llog ^ 2) := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 64 * (n : ℝ) ^ 2)
        linarith only [this, h3]
      have h5 : (3632729728 : ℝ) * ((n : ℝ) ^ 3 * Llog ^ 2) ≤ (2 : ℝ) ^ (32 : ℕ) * N ^ 5 := by
        have ha : (3632729728 : ℝ) ≤ (2 : ℝ) ^ (32 : ℕ) := by norm_num
        exact mul_le_mul ha hN5_aux (by positivity) (by positivity)
      linarith only [h1, h4, h5]
    have hlog_le : Real.log (4 * (n : ℝ) ^ 2 / η) ≤ 37 * Llog := by
      have hpos : 0 < 4 * (n : ℝ) ^ 2 / η := by
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        positivity
      calc
        Real.log (4 * (n : ℝ) ^ 2 / η) ≤ Real.log ((2 : ℝ) ^ (32 : ℕ) * N ^ 5) :=
          Real.log_le_log hpos harg_le
        _ = Real.log ((2 : ℝ) ^ (32 : ℕ)) + Real.log (N ^ 5) :=
          Real.log_mul (by positivity) (by positivity)
        _ = 32 * Real.log 2 + 5 * Llog := by rw [Real.log_pow, Real.log_pow]; norm_num; rfl
        _ ≤ 37 * Llog := by linarith only [hlog2_le]
    have hlog_p2 : 9 * Real.log (4 * (n : ℝ) ^ 2 / η) ≤ 90 * Llog / (p : ℝ) ^ 2 := by
      have h1 : 9 * Real.log (4 * (n : ℝ) ^ 2 / η) ≤ 333 * Llog := by linarith only [hlog_le]
      have h2 : 333 * Llog ≤ 90 * Llog / (p : ℝ) ^ 2 := by
        rw [le_div_iff₀ hp2_pos]
        nlinarith only [hp2_le, hLlog_pos]
      linarith only [h1, h2]
    have hlog_nonneg : 0 ≤ Real.log (4 * (n : ℝ) ^ 2 / η) := by
      refine Real.log_nonneg ?_
      rw [harg_eq]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
      nlinarith only [hn1, hB1]
    have hceil := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ 8 * (T : ℝ) + 9 * Real.log (4 * (n : ℝ) ^ 2 / η))).le
    have h8T : 8 * (T : ℝ) ≤ 288 * Llog / (p : ℝ) ^ 2 := by
      have hring : 8 * (36 * Llog / (p : ℝ) ^ 2) = 288 * Llog / (p : ℝ) ^ 2 := by ring
      linarith only [hT_le, hring]
    have hring : 288 * Llog / (p : ℝ) ^ 2 + 90 * Llog / (p : ℝ) ^ 2 + Llog / (p : ℝ) ^ 2 =
        379 * Llog / (p : ℝ) ^ 2 := by ring
    linarith only [hceil, h8T, hlog_p2, hone_le_Llog_p2, hring]
  -- Combine `B * (T * (2 * M_cap) + 2)`.
  have hbatch_le : ((T * (2 * M_cap) + 2 : ℕ) : ℝ) ≤ 27290 * Llog ^ 2 / (p : ℝ) ^ 4 := by
    push_cast
    have hprod := mul_le_mul hT_le (mul_le_mul_of_nonneg_left hM_le (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity) (by positivity)
    have hring1 : (36 * Llog / (p : ℝ) ^ 2) * (2 * (379 * Llog / (p : ℝ) ^ 2)) =
        27288 * Llog ^ 2 / (p : ℝ) ^ 4 := by ring
    have h2le : (2 : ℝ) ≤ 2 * Llog ^ 2 / (p : ℝ) ^ 4 := by
      rw [le_div_iff₀ hp4_pos]
      have hL2 : (1 / 4 : ℝ) ≤ Llog ^ 2 := by nlinarith only [hLlog_half]
      nlinarith only [hp4_le, hL2]
    have hring2 : 27288 * Llog ^ 2 / (p : ℝ) ^ 4 + 2 * Llog ^ 2 / (p : ℝ) ^ 4 =
        27290 * Llog ^ 2 / (p : ℝ) ^ 4 := by ring
    linarith only [hprod, hring1, h2le, hring2]
  have hcast : ((B * (T * (2 * M_cap) + 2) : ℕ) : ℝ) =
      (B : ℝ) * ((T * (2 * M_cap) + 2 : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast]
  have htot := mul_le_mul hB_le hbatch_le (Nat.cast_nonneg _) (by positivity)
  have hring1 : (56761402 * Llog ^ 2 / ε ^ 2) * (27290 * Llog ^ 2 / (p : ℝ) ^ 4) =
      1549018660580 * (Llog ^ 4 / ((p : ℝ) ^ 4 * ε ^ 2)) := by ring
  have hring2 : (2000000000000 / (p : ℝ) ^ 4) * Llog ^ 4 / ε ^ 2 =
      2000000000000 * (Llog ^ 4 / ((p : ℝ) ^ 4 * ε ^ 2)) := by ring
  have hfac : 0 ≤ Llog ^ 4 / ((p : ℝ) ^ 4 * ε ^ 2) := by positivity
  linarith only [htot, hring1, hring2, hfac]

end BatchedHardcore

/-! ### Corollary 3: Fast Hardcore Partition Function Counting (`hardcorecounting`) -/

/-- **Corollary 3 (`hardcorecounting`, Section 1.1, line 91 & Section 3.2, line 275)**:
Fix vertex count `n ≥ 1`, constant `0 ≤ α < 1`, fugacity `lam : ℝ≥0`, and multiplicative error
`0 < ε ≤ 1`. There exists a randomized Congested Clique protocol `P` over the `O(log n)`-bit
message alphabet `HardcoreCountMsg n` running in
`O((1 / hardcoreActivationProb α ^ 4) · (log (max n 2))⁴ / ε²) = Õ(1 / ε²)` rounds that, on every
graph `G` on `Fin n` with maximum degree `Δ ≥ 2` and `lam ≤ α / (Δ - 1)`, outputs an
`ε`-multiplicative approximation of `G.hardCorePartition lam` at machine `0` with probability at
least `3 / 4`. -/
theorem hardcorecounting {n : ℕ} (hn : 1 ≤ n) {α ε : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (lam : ℝ≥0) :
    ∃ P : RandCCProtocol.{0, 0, 0, 0, 0} n (fun _ ↦ Fin n → Bool)
      (HardcoreCountMsg n) (fun _ ↦ ℝ),
      (P.rounds : ℝ) ≤
        (2000000000000 / (hardcoreActivationProb α : ℝ) ^ 4) *
          (Real.log (max n 2 : ℝ)) ^ 4 / ε ^ 2 ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        2 ≤ G.maxDegree →
        (lam : ℝ) ≤ α / ((G.maxDegree : ℝ) - 1) →
        (3 / 4 : ℝ) ≤
          ((P.runPMF (fun v w ↦ decide (G.Adj v w))).toOuterMeasure
            {out | let est := out ⟨0, hn⟩
                   let Z := (G.hardCorePartition lam : ℝ)
                   (1 - ε) * Z ≤ est ∧ est ≤ (1 + ε) * Z}).toReal := by
  classical
  set p := hardcoreActivationProb α
  have hp_pos : 0 < (p : ℝ) := hardcoreActivationProb_pos hα0 hα1
  have hp_half : (p : ℝ) ≤ 1 / 2 := hardcoreActivationProb_le_half hα0 hα1
  have hLlog_half : (1 / 2 : ℝ) < Real.log (max n 2 : ℝ) := by
    have h1 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log 2 ≤ Real.log (max n 2 : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast le_max_right n 2)
    linarith
  have hbound_nonneg :
      0 ≤ (2000000000000 / (p : ℝ) ^ 4) * (Real.log (max n 2 : ℝ)) ^ 4 / ε ^ 2 := by
    have : 0 ≤ Real.log (max n 2 : ℝ) := by linarith
    positivity
  by_cases hlam0 : lam = 0
  · subst hlam0
    let P0 : RandCCProtocol.{0, 0, 0, 0, 0} n (fun _ ↦ Fin n → Bool)
        (HardcoreCountMsg n) (fun _ ↦ ℝ) :=
      RandCCProtocol.ofDet
        ((CCProtocol.localComp (fun _ _ ↦ (1 : ℝ))).mapMsg
          (fun _ ↦ Sum.inl none) (fun _ ↦ PUnit.unit))
    refine ⟨P0, ?_, fun G _ _ _ ↦ ?_⟩
    · have hr : P0.rounds = 0 := by
        dsimp only [P0]
        rw [RandCCProtocol.rounds_ofDet, CCProtocol.rounds_mapMsg, CCProtocol.rounds_localComp]
      rw [hr, Nat.cast_zero]
      exact hbound_nonneg
    · have hrun : P0.runPMF (fun v w ↦ decide (G.Adj v w)) = PMF.pure (fun _ ↦ (1 : ℝ)) := by
        dsimp only [P0]
        rw [RandCCProtocol.runPMF_ofDet, CCProtocol.run_mapMsg _ _ _ (fun u ↦ by cases u; rfl),
          CCProtocol.run_localComp]
      rw [hrun, PMF.toOuterMeasure_pure_apply]
      have hmem : (fun _ : Fin n ↦ (1 : ℝ)) ∈
          {out : Fin n → ℝ |
            let est := out ⟨0, hn⟩
            let Z := (G.hardCorePartition 0 : ℝ)
            (1 - ε) * Z ≤ est ∧ est ≤ (1 + ε) * Z} := by
        change (1 - ε) * (G.hardCorePartition 0 : ℝ) ≤ 1 ∧
          1 ≤ (1 + ε) * (G.hardCorePartition 0 : ℝ)
        rw [hardCorePartition_zero G]
        constructor <;> linarith
      rw [ite_eq_left hmem]
      norm_num
  · have hlamPos : 0 < lam := pos_iff_ne_zero.mpr hlam0
    by_cases hlam1 : (lam : ℝ) < 1
    · by_cases hsmall : ε ≤ 1 / Real.sqrt (n : ℝ)
      · refine ⟨hcExactGatherProt n lam, ?_, fun G _ _ _ ↦ ?_⟩
        · rw [hcExactGatherProt_rounds]
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have hsqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
          have hsq : (n : ℝ) ≤ 1 / ε ^ 2 := by
            have h1 : ε * Real.sqrt (n : ℝ) ≤ 1 := (le_div_iff₀ hsqrtPos).mp hsmall
            have h2 : (ε * Real.sqrt (n : ℝ)) ^ 2 ≤ 1 ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
            have h3 : (ε * Real.sqrt (n : ℝ)) ^ 2 = ε ^ 2 * (n : ℝ) := by
              rw [mul_pow, Real.sq_sqrt hnpos.le]
            rw [le_div_iff₀ (sq_pos_of_pos hε)]
            nlinarith
          have hratio_ge : 1 ≤ (Real.log (max n 2 : ℝ)) ^ 4 / (p : ℝ) ^ 4 := by
            rw [one_le_div (by positivity)]
            exact pow_le_pow_left₀ hp_pos.le (hp_half.trans hLlog_half.le) 4
          have h1 : 1 / ε ^ 2 ≤
              (2000000000000 / (p : ℝ) ^ 4) * (Real.log (max n 2 : ℝ)) ^ 4 / ε ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
            have hring : (2000000000000 / (p : ℝ) ^ 4) * (Real.log (max n 2 : ℝ)) ^ 4 =
                2000000000000 * ((Real.log (max n 2 : ℝ)) ^ 4 / (p : ℝ) ^ 4) := by ring
            linarith
          exact hsq.trans h1
        · rcases hcExactGatherProt_correct hn lam G with ⟨out, hpmf, hval⟩
          rw [hpmf, PMF.toOuterMeasure_pure_apply]
          have hmem : out ∈
              {out : Fin n → ℝ |
                let est := out ⟨0, hn⟩
                let Z := (G.hardCorePartition lam : ℝ)
                (1 - ε) * Z ≤ est ∧ est ≤ (1 + ε) * Z} := by
            change (1 - ε) * (G.hardCorePartition lam : ℝ) ≤ out ⟨0, hn⟩ ∧
              out ⟨0, hn⟩ ≤ (1 + ε) * (G.hardCorePartition lam : ℝ)
            rw [hval]
            have hZnn : (0 : ℝ) ≤ (G.hardCorePartition lam : ℝ) := NNReal.coe_nonneg _
            constructor <;> nlinarith
          rw [ite_eq_left hmem]
          norm_num
      · have hε_gt : 1 / Real.sqrt (n : ℝ) < ε := lt_of_not_ge hsmall
        set β := -Real.log (lam : ℝ)
        set βinf := max (β + 1) (Real.log (12 * (2 : ℝ) ^ n / ε))
        set k := annealingSampleCount n n 2 (ε / 9)
        set B := batchCount k n
        set η : ℝ := 1 / (16 * (B : ℝ))
        set δ : ℝ := 1 / (16 * (k : ℝ))
        set T : ℕ := max 1 ⌈(Real.log (n : ℝ) - Real.log δ) / (p : ℝ) ^ 2⌉₊
        set M_cap : ℕ := ⌈8 * (T : ℝ) + 9 * Real.log (4 * (n : ℝ) ^ 2 / η)⌉₊
        refine ⟨hcBatchedAnnealingProt hn β βinf ε p T M_cap, ?_, fun G _ hΔ hlam ↦ ?_⟩
        · rw [hcBatchedAnnealingProt_rounds]
          exact hardcoreCounting_round_bound hn hα0 hα1 hε hε1 hε_gt
        · exact hcBatchedAnnealingProt_correct hn G hΔ hα0 hα1 hε hε1 hlamPos hlam1 hlam
    · -- Vacuous case: `1 ≤ lam`, impossible when `Δ ≥ 2` and `α < 1`.
      let Pvac : RandCCProtocol.{0, 0, 0, 0, 0} n (fun _ ↦ Fin n → Bool)
          (HardcoreCountMsg n) (fun _ ↦ ℝ) :=
        RandCCProtocol.ofDet
          ((CCProtocol.localComp (fun _ _ ↦ (0 : ℝ))).mapMsg
            (fun _ ↦ Sum.inl none) (fun _ ↦ PUnit.unit))
      refine ⟨Pvac, ?_, fun G _ hΔ hlam ↦ ?_⟩
      · have hr : Pvac.rounds = 0 := by
          dsimp only [Pvac]
          rw [RandCCProtocol.rounds_ofDet, CCProtocol.rounds_mapMsg, CCProtocol.rounds_localComp]
        rw [hr, Nat.cast_zero]
        exact hbound_nonneg
      · exfalso
        have hΔR : (2 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hΔ
        have hlt1 : α / ((G.maxDegree : ℝ) - 1) < 1 := by
          rw [div_lt_one (by linarith)]
          linarith
        linarith

end Papers.arxiv_2508_13083
