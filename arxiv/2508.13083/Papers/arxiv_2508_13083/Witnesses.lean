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

public import Papers.arxiv_2508_13083.CountingCorollaries
public import Papers.arxiv_2508_13083.HardcoreCounting
public import Papers.arxiv_2508_13083.LowerBound
import Mathlib.Tactic.NormNum

/-!
# Unconditional Non-Degenerate Witnesses for Main Results

This module provides concrete, unconditional, non-degenerate joint-hypothesis witnesses on
3-vertex graphs (`K_3 = (⊤ : SimpleGraph (Fin 3))` with maximum degree `Δ = 2` and the 2-edge
triangle-free path `P_3`) for every headline theorem and corollary in `Papers.arxiv_2508_13083`.

## Main results

* `Papers.arxiv_2508_13083.witness_simulatedAnnealingTheorem`
* `Papers.arxiv_2508_13083.witness_hardcoreMixing`
* `Papers.arxiv_2508_13083.witness_pottsMixing`
* `Papers.arxiv_2508_13083.witness_simulationTheorem`
* `Papers.arxiv_2508_13083.witness_localGibbsCounting`
* `Papers.arxiv_2508_13083.witness_colorcount`
* `Papers.arxiv_2508_13083.witness_hardcoreFastNSampling`
* `Papers.arxiv_2508_13083.witness_hardcorecounting`
* `Papers.arxiv_2508_13083.witness_lowerBound`
-/

public section

open scoped BigOperators ENNReal NNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

namespace Papers.arxiv_2508_13083

section GraphWitnesses

/-- The 2-edge path `0 — 1 — 2` on `Fin 3` (non-empty edges, triangle-free). -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun v h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

/-- Adjacency characterization of `path3Graph`. -/
theorem path3Graph_adj (u v : Fin 3) :
    path3Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) :=
  Iff.rfl

/-- Decidable adjacency instance for `path3Graph`. -/
instance instDecidableRelPath3Graph : DecidableRel path3Graph.Adj := fun u v ↦
  decidable_of_iff _ (path3Graph_adj u v).symm

/-- `K_3 = (⊤ : SimpleGraph (Fin 3))` has maximum degree `2`. -/
private theorem k3_maxDegree : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by
  decide

/-- `K_3` contains a triangle `(0, 1, 2)`. -/
theorem k3_hasTriangle : HasTriangle (⊤ : SimpleGraph (Fin 3)) :=
  ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- The 2-edge path `path3Graph` is triangle-free. -/
theorem path3_not_hasTriangle : ¬ HasTriangle path3Graph := by
  rintro ⟨a, b, c, hab, hbc, hac⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [path3Graph]

end GraphWitnesses

/-! ### Unconditional Non-Degenerate Witnesses for All 9 Headline Theorems -/

/-- Non-degenerate witness for Theorem 3 (`simulatedAnnealingTheorem`) on the 6-color Potts model
over `K_3` with `β₁ = 0 < β₂ = 1` and `ε = 1 / 2`. -/
theorem witness_simulatedAnnealingTheorem :
    let M := pottsModel (⊤ : SimpleGraph (Fin 3)) 6
    let L := scheduleLen 3 3 6
    let K := annealingTrials (1 / 2 : ℝ)
    let μW := pi (fun _ : Fin K ↦
      pi (fun i : Fin L ↦ M.gibbsPMF (scheduleTemp 3 3 6 0 1 i.castSucc)))
    let μV := pi (fun _ : Fin K ↦
      pi (fun i : Fin L ↦ M.gibbsPMF (scheduleTemp 3 3 6 0 1 i.succ)))
    let joint := μW.bind fun xW ↦ μV.map (xW, ·)
    (7 / 8 : ℝ) ≤ (joint.toOuterMeasure
      {p | let est := pairedProductRatio 3 3 6 0 1 (1 / 2 : ℝ)
            (fun r i ↦ M.hamiltonian (p.1 r i)) (fun r i ↦ M.hamiltonian (p.2 r i))
           (1 - 1 / 2 : ℝ) * (M.partitionFunction 1 / M.partitionFunction 0) ≤ est ∧
           est ≤ (1 + 1 / 2 : ℝ) * (M.partitionFunction 1 / M.partitionFunction 0)}).toReal := by
  let M := pottsModel (⊤ : SimpleGraph (Fin 3)) 6
  let M' := tightenMaxEnergy M 3 (fun σ _ ↦ by
    rw [pottsModel_hamiltonian]
    have hle := pottsHamiltonian_le_card_edgeFinset (⊤ : SimpleGraph (Fin 3)) σ
    have he : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
    omega)
  have hcard : (M'.states.card : ℝ) ≤ (max (6 : ℝ) 2) ^ 3 := by
    rw [tightenMaxEnergy_states, show M.states = Finset.univ from pottsModel_states _ _]
    simp
    norm_num
  have hE : M'.maxEnergy ≤ 3 := by rw [tightenMaxEnergy_maxEnergy]
  have hsim := simulatedAnnealingTheorem M' (n := 3) (h := 3) (A := 6)
    (β₁ := 0) (β₂ := 1) (ε := 1 / 2) le_rfl zero_lt_one (by norm_num) (by norm_num) hcard hE
  simpa only [M', tightenMaxEnergy_gibbsPMF, tightenMaxEnergy_hamiltonian,
    tightenMaxEnergy_partitionFunction] using hsim

/-- Non-degenerate witness for Hardcore Fast Mixing (`hardcoreMixing`) on `K_3` (`Δ = 2`) with
`α = 1 / 2`, `λ = 1 / 4`, `δ = 1 / 10`, starting from the non-empty singleton independent set
`{0}`. -/
theorem witness_hardcoreMixing :
    let X : Fin 3 → Bool := fun v ↦ decide (v = 0)
    let t : ℕ := ⌈(Real.log 3 - Real.log (1 / 10 : ℝ)) /
      (hardcoreActivationProb (1 / 2 : ℝ) : ℝ) ^ 2⌉₊
    dist ((hardcoreMH (⊤ : SimpleGraph (Fin 3)) (1 / 4 : ℝ≥0)
        (hardcoreActivationProb (1 / 2 : ℝ)) ^ t) X)
      ((hardcoreMRF (⊤ : SimpleGraph (Fin 3)) (1 / 4 : ℝ≥0)).pmf
        (hardcoreMRF_partitionFunction_pos _ _)) ≤ (1 / 10 : ℝ) := by
  intro X t
  have hX : X ∈ indepLabelings (⊤ : SimpleGraph (Fin 3)) := by
    rw [mem_indepLabelings_iff]
    intro u hu v hv huv
    rw [Finset.mem_coe, mem_boolToFinset] at hu hv
    dsimp only [X] at hu hv
    rw [decide_eq_true_eq] at hu hv
    exact absurd (hu.trans hv.symm) huv
  refine hardcoreMixing (⊤ : SimpleGraph (Fin 3)) (by rw [k3_maxDegree])
    (α := 1 / 2) (by norm_num) (by norm_num) (lam := 1 / 4)
    (by rw [k3_maxDegree]; norm_num) (δ := 1 / 10) (by norm_num) hX ?_
  simp only [t, Fintype.card_fin, Nat.cast_ofNat]
  exact le_rfl

/-- Non-degenerate witness for Potts Fast Mixing (`pottsMixing`) on `K_3` (`Δ = 2`) with
`q = 6`, `α = 5 / 2`, `λ = 1 / 2`, `δ = 1 / 10`. -/
theorem witness_pottsMixing :
    have hΔlt : (⊤ : SimpleGraph (Fin 3)).maxDegree < 6 := by rw [k3_maxDegree]; norm_num
    (pottsMH (⊤ : SimpleGraph (Fin 3)) 6 (1 / 2 : ℝ≥0) (pottsActivationProb (5 / 2 : ℝ))).mixingTime
      ((pottsMRF (⊤ : SimpleGraph (Fin 3)) 6 (1 / 2 : ℝ≥0)).pmf
        (pottsMRF_partitionFunction_pos_of_lt_q _ hΔlt _)) (1 / 10 : ℝ) ≤
      (⌈(Real.log 3 - Real.log (1 / 10 : ℝ)) / pottsContractionRate (5 / 2 : ℝ)⌉₊ : ℕ) := by
  intro _
  have hq : (5 / 2 : ℝ) * ((⊤ : SimpleGraph (Fin 3)).maxDegree : ℝ) < (6 : ℝ) := by
    rw [k3_maxDegree]; norm_num
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    pottsMixing (⊤ : SimpleGraph (Fin 3)) (q := 6) (α := 5 / 2) (lam := 1 / 2) (δ := 1 / 10)
      (by norm_num) hq (by norm_num) (by norm_num)

/-- Non-degenerate witness for Theorem 1 (`simulationTheorem`) simulating `3` independent 6-color
Potts chains on `K_3` starting from a non-constant coloring. -/
theorem witness_simulationTheorem :
    let spec := (pottsLocalGibbs 3 6).mrfSpec (fun _ ↦ (1 : ℝ))
      (fun _ ↦ pottsActivationProb (5 / 2 : ℝ))
    let X : Fin 3 → Fin 3 → Fin 6 := fun ch v ↦ ⟨(ch.1 + v.1) % 6, Nat.mod_lt _ (by norm_num)⟩
    ∃ P : RandCCProtocol.{0, 0, 0, 0, 0} 3 (fun _ ↦ SimInput 3 PUnit PUnit (Fin 6))
      (SimMsg PUnit (Fin 6)) (fun _ ↦ SimInput 3 PUnit PUnit (Fin 6)),
      (P.rounds : ℝ) ≤ 40 + 320 * (3 : ℝ) ^ ((1 : ℝ) / 3) ∧
      P.runPMF (fun v ↦ (plainEdgeInfo (⊤ : SimpleGraph (Fin 3)) v, PUnit.unit, fun ch ↦ X ch v)) =
        (pi fun ch : Fin 3 ↦
          (distributedMH
            (spec.toPairwiseMRF (plainEdgeInfo (⊤ : SimpleGraph (Fin 3)))
              (validEdgeInfo_plainEdgeInfo _) (fun _ ↦ PUnit.unit) ch)
            (spec.toPairwiseMRF_vertexWeight_pos (plainEdgeInfo (⊤ : SimpleGraph (Fin 3)))
              (validEdgeInfo_plainEdgeInfo _) (fun _ ↦ PUnit.unit) ch)
            (spec.actProb ch)).step (X ch)).map
          (fun X' v ↦
            (plainEdgeInfo (⊤ : SimpleGraph (Fin 3)) v, PUnit.unit, fun ch ↦ X' ch v)) := by
  intro spec X
  obtain ⟨P, hrounds, hrun⟩ := simulationTheorem (n := 3) (by omega) spec
  exact ⟨P, hrounds, hrun (⊤ : SimpleGraph (Fin 3)) (plainEdgeInfo _)
    (validEdgeInfo_plainEdgeInfo _) (fun _ ↦ PUnit.unit) X⟩

/-- Non-degenerate witness for Corollary 1 (`localGibbsCounting`) on `pottsLocalGibbs 3 6` over
`K_3` with `β = 1`, `β' = 0`, `ε = 1 / 2`, discharging the full mixing-time premise via
`pottsMixing_gibbs`. -/
theorem witness_localGibbsCounting :
    ∃ P : RandCCProtocol.{0, 0, 0, 0, 0} 3
      (fun _ ↦ ((Fin 3 → Option PUnit) × PUnit) × Option ℝ)
      (CountMsg 3 1 (pottsLocalGibbs 3 6).InitMsg PUnit PUnit (Fin 6)) (fun _ ↦ ℝ),
      (3 / 4 : ℝ) ≤
        ((P.runPMF (fun v ↦
            ((plainEdgeInfo (⊤ : SimpleGraph (Fin 3)) v, PUnit.unit),
              if v.1 = 0 then
                some (((pottsLocalGibbs 3 6).model (⊤ : SimpleGraph (Fin 3))
                  (plainEdgeInfo _) (validEdgeInfo_plainEdgeInfo _)
                  (fun _ ↦ PUnit.unit)).partitionFunction 0)
              else none))).toOuterMeasure
          {out | let est := out ⟨0, by omega⟩
                 let Z1 := ((pottsLocalGibbs 3 6).model (⊤ : SimpleGraph (Fin 3))
                   (plainEdgeInfo _) (validEdgeInfo_plainEdgeInfo _)
                   (fun _ ↦ PUnit.unit)).partitionFunction 1
                 (1 - 1 / 2 : ℝ) * Z1 ≤ est ∧ est ≤ (1 + 1 / 2 : ℝ) * Z1}).toReal := by
  let p := pottsActivationProb (5 / 2 : ℝ)
  let tMix := ⌈(Real.log 3 - Real.log (1 / 4 : ℝ)) / pottsContractionRate (5 / 2 : ℝ)⌉₊
  have hα : (2 : ℝ) < 5 / 2 := by norm_num
  have hp1 : p ≤ 1 := pottsActivationProb_le_one hα
  obtain ⟨P, _, hcorr⟩ := localGibbsCounting (n := 3) (by omega) (pottsLocalGibbs 3 6)
    (β := 1) (β' := 0) (ε := 1 / 2) zero_le_one le_rfl (by norm_num) (by norm_num) hp1 tMix
  refine ⟨P, hcorr (⊤ : SimpleGraph (Fin 3)) (plainEdgeInfo _)
    (validEdgeInfo_plainEdgeInfo _) (fun _ ↦ PUnit.unit) ?_⟩
  intro βvec hβvec ch
  dsimp only
  rw [pottsLocalGibbs_model]
  have hβc0 : 0 ≤ βvec ch := by
    have hmin : min (1 : ℝ) 0 = 0 := by norm_num
    linarith [(hβvec ch).1]
  have hchain :
      distributedMH
        (((pottsLocalGibbs 3 6).mrfSpec βvec (fun _ ↦ p)).toPairwiseMRF
          (plainEdgeInfo (⊤ : SimpleGraph (Fin 3))) (validEdgeInfo_plainEdgeInfo _)
          (fun _ ↦ PUnit.unit) ch)
        (((pottsLocalGibbs 3 6).mrfSpec βvec (fun _ ↦ p)).toPairwiseMRF_vertexWeight_pos
          (plainEdgeInfo (⊤ : SimpleGraph (Fin 3))) (validEdgeInfo_plainEdgeInfo _)
          (fun _ ↦ PUnit.unit) ch) p =
      pottsMH (⊤ : SimpleGraph (Fin 3)) 6 (Real.toNNReal (Real.exp (-(βvec ch)))) p := by
    rw [pottsMH_eq_distributedMH]
    refine distributedMH_congr _ _ _ _ hp1 ?_ ?_
    · intro v a
      rw [pottsLocalGibbs_mrfSpec_toPairwiseMRF_vertexWeight, pottsMRF_vertexWeight]
    · intro u w x y hadj
      rw [pottsLocalGibbs_mrfSpec_toPairwiseMRF_edgeWeight 3 6 (⊤ : SimpleGraph (Fin 3))
        (plainEdgeInfo _) (validEdgeInfo_plainEdgeInfo _) (fun _ ↦ PUnit.unit) βvec
        (fun _ ↦ p) ch u w hadj x y, pottsMRF_edgeWeight]
  rw [hchain]
  have hq : (5 / 2 : ℝ) * ((⊤ : SimpleGraph (Fin 3)).maxDegree : ℝ) < (6 : ℝ) := by
    rw [k3_maxDegree]; norm_num
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    pottsMixing_gibbs (⊤ : SimpleGraph (Fin 3)) hα hβc0 hq (by norm_num : (0 : ℝ) < 1 / 4)

/-- Non-degenerate witness for Corollary 2 (`colorcount`) approximating the `6`-colorings of `K_3`
(`|(⊤ : SimpleGraph (Fin 3)).properColorings 6| = 120`) within error `1 / 2`. -/
theorem witness_colorcount :
    ∃ P : RandCCProtocol.{0, 0, 0, 0, 0} 3 (fun _ ↦ Fin 3 → Bool)
      (ColorCountMsg 3 6) (fun _ ↦ ℝ),
      (P.rounds : ℝ) ≤
        (4050000000000 / pottsContractionRate (5 / 2 : ℝ)) *
          (Real.log ((max (3 : ℕ) 2 : ℝ) * (max (6 : ℕ) 2 : ℝ))) ^ 4 *
          (3 : ℝ) ^ ((1 : ℝ) / 3) / (1 / 2 : ℝ) ^ 2 ∧
      (3 / 4 : ℝ) ≤
        ((P.runPMF (fun v w ↦ decide ((⊤ : SimpleGraph (Fin 3)).Adj v w))).toOuterMeasure
          {out | let est := out ⟨0, by omega⟩
                 let C := (((⊤ : SimpleGraph (Fin 3)).properColorings 6).card : ℝ)
                 (1 - 1 / 2 : ℝ) * C ≤ est ∧ est ≤ (1 + 1 / 2 : ℝ) * C}).toReal := by
  obtain ⟨P, hrounds, hcorr⟩ := colorcount (n := 3) (q := 6) (α := 5 / 2) (ε := 1 / 2)
    (by omega) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨P, hrounds, hcorr (⊤ : SimpleGraph (Fin 3)) (by rw [k3_maxDegree]; norm_num)⟩

/-- Non-degenerate witness for Hardcore Fast `n`-Sampling (`hardcoreFastNSampling`) drawing `3`
hardcore samples on `K_3` (`Δ = 2`, `α = 1 / 2`, `λ = 1 / 4`, `δ = 1 / 10`). -/
theorem witness_hardcoreFastNSampling :
    ∃ P : RandCCProtocol.{0, 0, 0, 0, 0} 3 (fun _ ↦ Fin 3 → Bool)
      (HardcoreFastMsg 3) (fun _ ↦ Fin 3 → Bool),
      1 ≤ P.rounds ∧
      dist (P.runPMF (fun v w ↦ decide ((⊤ : SimpleGraph (Fin 3)).Adj v w)))
        ((pi fun _ : Fin 3 ↦
          (hardcoreMRF (⊤ : SimpleGraph (Fin 3)) (1 / 4 : ℝ≥0)).pmf
            (hardcoreMRF_partitionFunction_pos _ _)).map (fun X v ch ↦ X ch v)) ≤
        1 / (3 : ℝ) ^ 2 + (3 : ℝ) * (1 / 10 : ℝ) := by
  obtain ⟨P, h1, _, hcorr⟩ := hardcoreFastNSampling (n := 3) (by omega)
    (α := 1 / 2) (δ := 1 / 10) (by norm_num) (by norm_num) (by norm_num) (1 / 4 : ℝ≥0)
  exact ⟨P, h1, (hcorr (⊤ : SimpleGraph (Fin 3)) (by rw [k3_maxDegree])
    (by rw [k3_maxDegree]; norm_num)).2⟩

/-- Non-degenerate witness for Corollary 3 (`hardcorecounting`) approximating the hardcore partition
function of `K_3` at fugacity `λ = 1 / 4` (`Z(K_3, 1 / 4) = 7 / 4`) within error `1 / 2`. -/
theorem witness_hardcorecounting :
    ∃ P : RandCCProtocol.{0, 0, 0, 0, 0} 3 (fun _ ↦ Fin 3 → Bool)
      (HardcoreCountMsg 3) (fun _ ↦ ℝ),
      (P.rounds : ℝ) ≤
        (2000000000000 / (hardcoreActivationProb (1 / 2 : ℝ) : ℝ) ^ 4) *
          (Real.log (max (3 : ℕ) 2 : ℝ)) ^ 4 / (1 / 2 : ℝ) ^ 2 ∧
      (3 / 4 : ℝ) ≤
        ((P.runPMF (fun v w ↦ decide ((⊤ : SimpleGraph (Fin 3)).Adj v w))).toOuterMeasure
          {out | let est := out ⟨0, by omega⟩
                 let Z := ((⊤ : SimpleGraph (Fin 3)).hardCorePartition (1 / 4 : ℝ≥0) : ℝ)
                 (1 - 1 / 2 : ℝ) * Z ≤ est ∧ est ≤ (1 + 1 / 2 : ℝ) * Z}).toReal := by
  obtain ⟨P, hrounds, hcorr⟩ := hardcorecounting (n := 3) (by omega)
    (α := 1 / 2) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 4 : ℝ≥0)
  exact ⟨P, hrounds, hcorr (⊤ : SimpleGraph (Fin 3)) (by rw [k3_maxDegree])
    (by rw [k3_maxDegree]; norm_num)⟩

/-- Non-degenerate witness for Theorem `lowerBound` and `triangleMH_mixing` on `n = 3` vertices
with `ε = 1 / 288 = 1 / (32 * 3²)`, exhibiting a 4-round Congested Clique protocol that separates
`K_3` (`HasTriangle`) from `path3Graph` (`¬ HasTriangle`) with probability at least `3 / 4`. -/
theorem witness_lowerBound :
    let t : ℕ := ⌈288 * (Real.log 3 - Real.log (1 / 10 : ℝ))⌉₊
    (dist ((triangleMH (n := 3) (by omega) (⊤ : SimpleGraph (Fin 3)) (1 / 2 : ℝ≥0)
        ((1 : ℝ≥0) / 12) ^ t) (fun _ ↦ Sum.inr 0))
      ((triangleMRF (⊤ : SimpleGraph (Fin 3)) (1 / 2 : ℝ≥0)).pmf
        (triangleMRF_partitionFunction_pos (by omega) _ _)) ≤ (1 / 10 : ℝ)) ∧
    ∃ Q : RandCCProtocol.{0, 0, 0, 0, 0} 3 (fun _ ↦ Fin 3 → Bool) (ℕ ⊕ Bool) (fun _ ↦ Bool),
      Q.rounds = 4 ∧
      (3 / 4 : ℝ) ≤ ((Q.runPMF (graphInput (⊤ : SimpleGraph (Fin 3)))).toOuterMeasure
        {out | out ⟨0, by omega⟩ = true}).toReal ∧
      (3 / 4 : ℝ) ≤ ((Q.runPMF (graphInput path3Graph)).toOuterMeasure
        {out | out ⟨0, by omega⟩ = false}).toReal := by
  classical
  intro t
  have hmix : dist ((triangleMH (n := 3) (by omega) (⊤ : SimpleGraph (Fin 3)) (1 / 2 : ℝ≥0)
      ((1 : ℝ≥0) / 12) ^ t) (fun _ ↦ Sum.inr 0))
      ((triangleMRF (⊤ : SimpleGraph (Fin 3)) (1 / 2 : ℝ≥0)).pmf
        (triangleMRF_partitionFunction_pos (by omega) _ _)) ≤ (1 / 10 : ℝ) := by
    refine triangleMH_mixing (n := 3) (by omega) (⊤ : SimpleGraph (Fin 3))
      (lam := 1 / 2) (by norm_num) (δ := 1 / 10) (by norm_num) ?_ (by
        simp only [t, Nat.cast_ofNat]; exact le_rfl)
    rw [mem_triangleStates]
    intro v
    exact trivial
  let reconG (mat : Fin 3 → Fin 3 → Bool) : SimpleGraph (Fin 3) :=
    { Adj := fun u v ↦ u ≠ v ∧ mat u v = true ∧ mat v u = true
      symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let Pexact : RandCCProtocol.{0, 0, 0, 0, 0} 3 (fun _ ↦ Fin 3 → Bool) Bool (fun _ ↦ ℝ) :=
    RandCCProtocol.ofDet
      ((gatherMatrixAtZero (n := 3) (α := Bool)).mapOut fun v mat ↦
        if v.1 = 0 then
          let _ := Classical.decRel (reconG mat).Adj
          (triangleGibbsModel (by omega) (reconG mat)).partitionFunctionInfty
        else 0)
  have hProunds : Pexact.rounds = 3 := by
    dsimp only [Pexact]
    rw [RandCCProtocol.rounds_ofDet, CCProtocol.rounds_mapOut, gatherMatrixAtZero_rounds]
  have hPapprox : ∀ (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj],
      (3 / 4 : ℝ) ≤ ((Pexact.runPMF (graphInput G)).toOuterMeasure
        {out | let est : ℝ := out ⟨0, by omega⟩
               (1 - 1 / 288 : ℝ) * (triangleGibbsModel (by omega) G).partitionFunctionInfty ≤ est ∧
               est ≤ (1 + 1 / 288 : ℝ) *
                 (triangleGibbsModel (by omega) G).partitionFunctionInfty}).toReal := by
    intro G _
    dsimp only [Pexact]
    rw [RandCCProtocol.runPMF_ofDet, PMF.toOuterMeasure_pure_apply]
    have hval : ((gatherMatrixAtZero (n := 3) (α := Bool)).mapOut fun v mat ↦
        if v.1 = 0 then
          let _ := Classical.decRel (reconG mat).Adj
          (triangleGibbsModel (by omega) (reconG mat)).partitionFunctionInfty
        else 0).run (graphInput G) ⟨0, by omega⟩ =
        (triangleGibbsModel (by omega) G).partitionFunctionInfty := by
      rw [CCProtocol.run_mapOut]
      dsimp only
      simp only [ite_true]
      have hGeq : reconG (graphInput G) = G := by
        ext u v
        simp only [reconG, graphInput_eq_true_iff]
        exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨G.ne_of_adj h, h, h.symm⟩⟩
      have hfn : ∀ (mat : Fin 3 → Fin 3 → Bool), mat = graphInput G →
          let _ := Classical.decRel (reconG mat).Adj
          (triangleGibbsModel (by omega) (reconG mat)).partitionFunctionInfty =
            (triangleGibbsModel (by omega) G).partitionFunctionInfty := by
        intro mat hmat
        subst hmat
        have hInv : ∀ (H : SimpleGraph (Fin 3)) (d₁ d₂ : DecidableRel H.Adj),
            (@triangleGibbsModel 3 (by omega) H d₁).partitionFunctionInfty =
            (@triangleGibbsModel 3 (by omega) H d₂).partitionFunctionInfty := by
          intro H d₁ d₂
          cases Subsingleton.elim d₁ d₂
          rfl
        dsimp only
        rw [hGeq]
        exact hInv G _ _
      exact hfn _ (run_gatherMatrixAtZero (by omega) (graphInput G))
    have hmem :
        ((gatherMatrixAtZero (n := 3) (α := Bool)).mapOut fun v mat ↦
          if v.1 = 0 then
            let _ := Classical.decRel (reconG mat).Adj
            (triangleGibbsModel (by omega) (reconG mat)).partitionFunctionInfty
          else 0).run (graphInput G) ∈
        {out : Fin 3 → ℝ |
          let est : ℝ := out ⟨0, by omega⟩
          (1 - 1 / 288 : ℝ) * (triangleGibbsModel (by omega) G).partitionFunctionInfty ≤ est ∧
          est ≤ (1 + 1 / 288 : ℝ) *
            (triangleGibbsModel (by omega) G).partitionFunctionInfty} := by
      change (1 - 1 / 288 : ℝ) * (triangleGibbsModel (by omega) G).partitionFunctionInfty ≤ _ ∧
        _ ≤ (1 + 1 / 288 : ℝ) * (triangleGibbsModel (by omega) G).partitionFunctionInfty
      rw [hval]
      have hnn : 0 ≤ (triangleGibbsModel (by omega) G).partitionFunctionInfty :=
        ge_of_tendsto (triangleGibbsModel (by omega) G).tendsto_partitionFunction_atTop
          (Filter.Eventually.of_forall fun β ↦
            ((triangleGibbsModel (by omega) G).partitionFunction_pos β).le)
      constructor <;> nlinarith
    rw [ite_eq_left hmem]
    norm_num
  obtain ⟨Q, hQrounds, hQdec⟩ := lowerBound (n := 3) (by omega) (ε := 1 / 288) (p := 3 / 4)
    (by norm_num) (by norm_num) Pexact id hPapprox
  refine ⟨hmix, Q, by omega, ?_, ?_⟩
  · have hK3 := hQdec (⊤ : SimpleGraph (Fin 3))
    have hset : {out : Fin 3 → Bool | out ⟨0, by omega⟩ = true ↔
        HasTriangle (⊤ : SimpleGraph (Fin 3))} =
        {out : Fin 3 → Bool | out ⟨0, by omega⟩ = true} := by
      ext out; simp [k3_hasTriangle]
    rwa [hset] at hK3
  · have hP3 := hQdec path3Graph
    have hset : {out : Fin 3 → Bool | out ⟨0, by omega⟩ = true ↔ HasTriangle path3Graph} =
        {out : Fin 3 → Bool | out ⟨0, by omega⟩ = false} := by
      ext out; simp [path3_not_hasTriangle]
    rwa [hset] at hP3

end Papers.arxiv_2508_13083
