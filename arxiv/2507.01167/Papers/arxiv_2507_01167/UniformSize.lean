/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar Jordà, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01167.PerturbedScoreLimit
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Uniform Asymptotic Size of the Subset Anderson–Rubin Test (`thm:AsySz`, `eq:AsySz`)

Establishes the repaired full-rank Theorem 1 asymptotic size bounds for the subset Anderson–Rubin
test under `IsUniformSubsetARModel` (modeling fixed moment functions `g₀(\chi_{n,t}; \beta, \gamma)`
evaluated on double arrays `\chi_n : \Omega \to \mathbb{N} \to \mathbb{R}^{d_\chi}` satisfying
Assumption 1 `IsAsympTightSequence` and Assumptions 2–6) and subsequential full column rank
(`Function.Injective gGammaLim.mulVec`):

* `IsSubseqLimitPoint`: bundled subsequential limit tuple satisfying Assumptions 2–6
  (`assu:H0`–`assu:CLT`).
* `IsUniformSubsetARModel`: uniform regularity for a fixed moment function
  `g₀ : (Fin d_χ → ℝ) → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Fin d → ℝ` evaluated across a family
  of double arrays `\chi_n \in \mathscr{X}` (`assu:Asy_Tightness`–`assu:CLT`).
* `asymptoticSize_le_alpha_of_full_rank`: full-rank uniform asymptotic size upper bound
  `\mathrm{AsySz}_\alpha \le \alpha`.
* `subsetARStat_eq_orthProjected_score_of_identified`: exact asymptotic equivalence and
  `\chi^2_{d - d_\gamma}` weak limit under strong nuisance identification.
* `asymptoticSize_eq_alpha_of_full_rank`: repaired full-rank Theorem 1 (`thm:AsySz`, L689–697)
  establishing `\mathrm{AsySz}_\alpha = \alpha` under full column rank and existence of an
  identified point.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Section 3, `assu:Asy_Tightness`–`assu:CLT` (L429–661), `thm:AsySz` (L689–697), `eq:AsySz`
    (L680).
  * Appendix B.2 & B.4, `eq:Proof_Thm1_D1`–`eq:AR_conv` (L2026–2075).

-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

section UniformAsymptoticSize

variable {Ω : Type*} {d d_β d_γ d_χ : ℕ}

/-- Subsequential limit tuple `(βLim, γLim, ΩLim, gGammaLim, ΛVLim, SigmaSeq, SigmaLim)` along
`subseq` satisfying Assumptions 2–6 (`assu:H0`–`assu:CLT`) for a triangular array
`(P_d, g_d, gJac_d, β₀_d, γ₀_d)`. -/
def IsSubseqLimitPoint [NeZero d] [MeasurableSpace Ω] (P_d : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (P_d n)]
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ))) (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g_d : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac_d : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀_d : ℕ → Fin d_β → ℝ) (γ₀_d : ℕ → Fin d_γ → ℝ) (subseq : ℕ → ℕ)
    (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ)
    (ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (gGammaLim : Matrix (Fin d) (Fin d_γ) ℝ)
    (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
    (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ) : Prop :=
  HoldsNullMomentCond P_d Θ g_d gJac_d β₀_d γ₀_d subseq βLim γLim ∧
    HoldsOmegaConv P_d Θ k a g_d β₀_d γ₀_d subseq βLim γLim ΩLim ∧
    HoldsJacConv P_d gJac_d β₀_d γ₀_d subseq gGammaLim ∧
    HoldsLambdaConv P_d k a g_d gJac_d β₀_d γ₀_d subseq ΛVLim ∧
    HoldsJointCLT P_d g_d gJac_d β₀_d γ₀_d subseq SigmaSeq SigmaLim

/-- Uniform regularity conditions (`assu:Asy_Tightness`–`assu:CLT`) for a **single fixed** moment
function `g₀ : (Fin d_χ → ℝ) → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Fin d → ℝ` (with Jacobian
`gJac₀`) evaluated along double arrays `χ : ι → ℕ → ℕ → Ω → Fin d_χ → ℝ`: Assumption 1
(`IsAsympTightSequence` in `\mathbb{R}^\infty := ℕ → Fin d_χ → ℝ` with product topology along
every diagonal sequence `fun n ω t ↦ χ (seq n) n t ω`), per-sample measurability, `L^2` moment
bounds, CUE slice nonnegativity, and subsequential compactness along every sequence `seq : ℕ → ι`
and strictly increasing `ns : ℕ → ℕ`. -/
def IsUniformSubsetARModel [NeZero d] {ι : Type*} [MeasurableSpace Ω] (P : ι → ℕ → Measure Ω)
    [∀ χ n, IsProbabilityMeasure (P χ n)]
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ))) (k : ℝ → ℝ) (a : ℕ → ℝ)
    (χ : ι → ℕ → ℕ → Ω → Fin d_χ → ℝ)
    (g₀ : (Fin d_χ → ℝ) → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Fin d → ℝ)
    (gJac₀ : (Fin d_χ → ℝ) → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ι → ℕ → Fin d_β → ℝ) (γ₀ : ι → ℕ → Fin d_γ → ℝ) : Prop :=
  let g : ι → ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ :=
    fun id_ n t β γ ω ↦ g₀ (χ id_ n t ω) β γ
  let gJac : ι → ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ :=
    fun id_ n t β γ ω ↦ gJac₀ (χ id_ n t ω) β γ
  (∀ seq : ℕ → ι,
    IsAsympTightSequence (fun n ↦ P (seq n) n) (fun n ω (t : ℕ) ↦ χ (seq n) n t ω)) ∧
  (∀ id_ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
    (∀ γ : Fin d_γ → ℝ, Measurable (g id_ n t (β₀ id_ n) γ)) ∧
      Measurable (gJac id_ n t (β₀ id_ n) (γ₀ id_ n))) ∧
  (∀ id_ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
    (∀ i, MemLp (fun ω ↦ pseudoResidual (g id_) (β₀ id_) (γ₀ id_) n t ω i) 2 (P id_ n)) ∧
      (∀ i j, MemLp (fun ω ↦ jacResidual (P id_ n) (gJac id_) (β₀ id_) (γ₀ id_) n t ω i j) 2
        (P id_ n))) ∧
  (∀ id_ n γ' ω, 1 ≤ n → (β₀ id_ n, γ') ∈ Θ → 0 ≤ cueCriterion k a (g id_) n (β₀ id_ n) γ' ω) ∧
  (∀ (seq : ℕ → ι) (ns : ℕ → ℕ), StrictMono ns →
    ∃ (φ : ℕ → ℕ) (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ)
      (ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ)
      (gGammaLim : Matrix (Fin d) (Fin d_γ) ℝ)
      (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
      (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
      (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ),
      StrictMono φ ∧
        IsSubseqLimitPoint (fun n ↦ P (seq n) n) Θ k a (fun n ↦ g (seq n) n)
          (fun n ↦ gJac (seq n) n) (fun n ↦ β₀ (seq n) n) (fun n ↦ γ₀ (seq n) n)
          (fun m ↦ ns (φ m)) βLim γLim ΩLim gGammaLim ΛVLim SigmaSeq SigmaLim)

private lemma exists_subseq_tendsto_limsup {u : ℕ → ℝ} (hu : ∀ n : ℕ, u n ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ (∀ m : ℕ, 1 ≤ ns m) ∧
      Tendsto (fun m ↦ u (ns m)) atTop (𝓝 (limsup u atTop)) := by
  let L : ℝ := limsup u atTop
  have hu_bdd : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨1, Filter.eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦ (hu n).2)⟩
  have hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
    IsCoboundedUnder.of_frequently_ge (a := 0)
      ((Filter.Eventually.of_forall (f := atTop) fun n : ℕ ↦ (hu n).1)).frequently
  have hex : ∀ (k M : ℕ), ∃ n : ℕ, M ≤ n ∧ |u n - L| < 1 / ((k : ℝ) + 1) := by
    intro k M
    have hδ : 0 < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt (lt_add_of_pos_right L hδ) hu_bdd)
    obtain ⟨n, hn_ge, hn_gt⟩ := frequently_atTop.mp
      (frequently_lt_of_lt_limsup hu_cobdd (sub_lt_self L hδ)) (max M N₁)
    exact ⟨n, (le_max_left M N₁).trans hn_ge,
      abs_lt.mpr ⟨by linarith, by linarith [hN₁ n ((le_max_right M N₁).trans hn_ge)]⟩⟩
  let ns : ℕ → ℕ := Nat.rec (hex 0 1).choose fun k prev ↦ (hex (k + 1) (prev + 1)).choose
  have hns_ge : ∀ k : ℕ, 1 ≤ ns k := fun k ↦ by
    induction k with
    | zero => exact (hex 0 1).choose_spec.1
    | succ k ih =>
      exact ih.trans (le_trans (Nat.le_succ (ns k)) (hex (k + 1) (ns k + 1)).choose_spec.1)
  have hns_mono : StrictMono ns :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hex (k + 1) (ns k + 1)).choose_spec.1
  have hns_dist : ∀ k : ℕ, dist (u (ns k)) L ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
    rw [Real.dist_eq]
    cases k with
    | zero => exact (hex 0 1).choose_spec.2.le
    | succ k => exact (hex (k + 1) (ns k + 1)).choose_spec.2.le
  refine ⟨ns, hns_mono, hns_ge, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ ↦ dist_nonneg) hns_dist tendsto_one_div_add_atTop_nhds_zero_nat

private lemma asymptoticSize_le_alpha_of_remainder_o_p [NeZero d] {ι : Type*} [Nonempty ι]
    [MeasurableSpace Ω] (P : ι → ℕ → Measure Ω) [∀ χ n, IsProbabilityMeasure (P χ n)]
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ))) {k : ℝ → ℝ} (hk : IsStandardHACKernel k)
    (a : ℕ → ℝ) (g : ι → ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ι → ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ι → ℕ → Fin d_β → ℝ) (γ₀ : ι → ℕ → Fin d_γ → ℝ)
    (hd : d_γ < d) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hMeas : ∀ χ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ γ : Fin d_γ → ℝ, Measurable (g χ n t (β₀ χ n) γ)) ∧
        Measurable (gJac χ n t (β₀ χ n) (γ₀ χ n)))
    (hLp : ∀ χ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ i, MemLp (fun ω ↦ pseudoResidual (g χ) (β₀ χ) (γ₀ χ) n t ω i) 2 (P χ n)) ∧
        (∀ i j, MemLp (fun ω ↦ jacResidual (P χ n) (gJac χ) (β₀ χ) (γ₀ χ) n t ω i j) 2 (P χ n)))
    (hnonneg : ∀ χ n γ' ω, 1 ≤ n → (β₀ χ n, γ') ∈ Θ → 0 ≤ cueCriterion k a (g χ) n (β₀ χ n) γ' ω)
    (hrem : ∀ (χ : ℕ → ι) (ns : ℕ → ℕ), StrictMono ns →
      ∃ (φ : ℕ → ℕ) (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ)
        (ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ)
        (gGammaLim : Matrix (Fin d) (Fin d_γ) ℝ)
        (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
        (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
        (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
        (ε : ℝ),
        StrictMono φ ∧ 0 < ε ∧
          let subseq : ℕ → ℕ := fun m ↦ ns (φ m)
          let P_d : ℕ → Measure Ω := fun n ↦ P (χ n) n
          let g_d : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ := fun n ↦ g (χ n) n
          let gJac_d : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ :=
            fun n ↦ gJac (χ n) n
          let β₀_d : ℕ → Fin d_β → ℝ := fun n ↦ β₀ (χ n) n
          let γ₀_d : ℕ → Fin d_γ → ℝ := fun n ↦ γ₀ (χ n) n
          IsSubseqLimitPoint P_d Θ k a g_d gJac_d β₀_d γ₀_d subseq
            βLim γLim ΩLim gGammaLim ΛVLim SigmaSeq SigmaLim ∧
          IsLittleOInProb (fun m ↦ P_d (subseq m))
            (fun m ω ↦
              let Ahat := orthJacMatrix k a g_d gJac_d β₀_d γ₀_d (subseq m) ω
              let γTilde := perturbedGamma k a g_d gJac_d β₀_d γ₀_d ε (subseq m) ω
              let gTilde := empiricalMoment g_d (subseq m) (β₀_d (subseq m)) γTilde ω
              let omTildeHalfInv :=
                (CFC.sqrt (hacLongRunVar k a g_d (subseq m) (β₀_d (subseq m)) γTilde ω))⁻¹
              (subseq m : ℝ) *
                (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (colSpaceProj Ahat *ᵥ (omTildeHalfInv *ᵥ gTilde)))))
            1) :
    asymptoticSize P Θ k a g β₀ α ≤ α := by
  let c : ℝ :=
    (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))).quantile (1 - α)
  let p : ι → ℕ → ℝ := fun χ n ↦ (P χ n).real {ω | c < subsetARStat Θ k a (g χ) n (β₀ χ n) ω}
  let u : ℕ → ℝ := fun n ↦ ⨆ χ : ι, p χ n
  have hbdd_p : ∀ n : ℕ, BddAbove (Set.range fun χ : ι ↦ p χ n) := fun n ↦
    ⟨1, by rintro _ ⟨χ, rfl⟩; exact measureReal_le_one⟩
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    refine ⟨?_, ciSup_le fun _ ↦ measureReal_le_one⟩
    exact le_ciSup_of_le (hbdd_p n) (Classical.arbitrary ι) measureReal_nonneg
  obtain ⟨ns, hns_mono, hns_ge, hns_tend⟩ := exists_subseq_tendsto_limsup hu_mem
  have hχ_exists : ∀ n : ℕ, ∃ χ : ι, u n - 1 / ((n : ℝ) + 1) < p χ n := fun n ↦ by
    have hinv_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_lt_of_lt_ciSup (f := fun χ : ι ↦ p χ n) (sub_lt_self (u n) hinv_pos)
  let χ_seq : ℕ → ι := fun n ↦ (hχ_exists n).choose
  have hχ_spec : ∀ n : ℕ, u n - 1 / ((n : ℝ) + 1) < p (χ_seq n) n ∧ p (χ_seq n) n ≤ u n :=
    fun n ↦ ⟨(hχ_exists n).choose_spec, le_ciSup (hbdd_p n) (χ_seq n)⟩
  obtain ⟨φ, βLim, γLim, ΩLim, gGammaLim, ΛVLim, SigmaSeq, SigmaLim, ε, hφ_mono, hε,
    ⟨hH0, hOmega, hJ, hLambda, hCLT⟩, hrem_o⟩ := hrem χ_seq ns hns_mono
  let subseq : ℕ → ℕ := fun m ↦ ns (φ m)
  have hsub_mono : StrictMono subseq := hns_mono.comp hφ_mono
  let P_d : ℕ → Measure Ω := fun n ↦ P (χ_seq n) n
  let g_d : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ := fun n ↦ g (χ_seq n) n
  let gJac_d : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ :=
    fun n ↦ gJac (χ_seq n) n
  let β₀_d : ℕ → Fin d_β → ℝ := fun n ↦ β₀ (χ_seq n) n
  let γ₀_d : ℕ → Fin d_γ → ℝ := fun n ↦ γ₀ (χ_seq n) n
  have hMeas_d : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ γ : Fin d_γ → ℝ, Measurable (g_d n t (β₀_d n) γ)) ∧
        Measurable (gJac_d n t (β₀_d n) (γ₀_d n)) :=
    fun n t hn ht ↦ hMeas (χ_seq n) n t hn ht
  have hMeas0_d : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      Measurable (g_d n t (β₀_d n) (γ₀_d n)) ∧ Measurable (gJac_d n t (β₀_d n) (γ₀_d n)) :=
    fun n t hn ht ↦ ⟨(hMeas_d n t hn ht).1 (γ₀_d n), (hMeas_d n t hn ht).2⟩
  have hLp_d : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ i, MemLp (fun ω ↦ pseudoResidual g_d β₀_d γ₀_d n t ω i) 2 (P_d n)) ∧
        (∀ i j, MemLp (fun ω ↦ jacResidual (P_d n) gJac_d β₀_d γ₀_d n t ω i j) 2 (P_d n)) :=
    fun n t hn ht ↦ hLp (χ_seq n) n t hn ht
  have hg0 := empiricalMoment_bigO_of_holdsJointCLT hsub_mono hCLT
  let U : ℕ → Ω → ℝ := fun m ω ↦
    let Ahat := orthJacMatrix k a g_d gJac_d β₀_d γ₀_d (subseq m) ω
    let γTilde := perturbedGamma k a g_d gJac_d β₀_d γ₀_d ε (subseq m) ω
    let gTilde := empiricalMoment g_d (subseq m) (β₀_d (subseq m)) γTilde ω
    let omTildeHalfInv :=
      (CFC.sqrt (hacLongRunVar k a g_d (subseq m) (β₀_d (subseq m)) γTilde ω))⁻¹
    (subseq m : ℝ) *
      (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (omTildeHalfInv *ᵥ gTilde)))) +
    (subseq m : ℝ) *
      (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (colSpaceProj Ahat *ᵥ (omTildeHalfInv *ᵥ gTilde))))
  have hrem_aem : ∀ m : ℕ, AEMeasurable (fun ω ↦
      let Ahat := orthJacMatrix k a g_d gJac_d β₀_d γ₀_d (subseq m) ω
      let γTilde := perturbedGamma k a g_d gJac_d β₀_d γ₀_d ε (subseq m) ω
      let gTilde := empiricalMoment g_d (subseq m) (β₀_d (subseq m)) γTilde ω
      let omTildeHalfInv :=
        (CFC.sqrt (hacLongRunVar k a g_d (subseq m) (β₀_d (subseq m)) γTilde ω))⁻¹
      (subseq m : ℝ) *
        (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (colSpaceProj Ahat *ᵥ (omTildeHalfInv *ᵥ gTilde)))))
      (P_d (subseq m)) := fun m ↦ by
    have hn_pos : 1 ≤ subseq m := hns_ge (φ m)
    have hγT := measurable_perturbedGamma (k := k) (a := a) ε (subseq m)
      (measurable_empiricalMoment hMeas0_d (subseq m))
      (measurable_empiricalMomentJac hMeas0_d (subseq m))
      (measurable_hacLongRunVar (k := k) (a := a) hMeas0_d (subseq m))
      (measurable_orthJacMatrix (k := k) (a := a) hMeas0_d (subseq m))
    have hP := measurable_colSpaceProj_mat.comp
      (measurable_orthJacMatrix (k := k) (a := a) hMeas0_d (subseq m))
    exact (measurable_projQuadForm_at_gamma (k := k) (a := a)
      (fun t ht ↦ (hMeas_d (subseq m) t hn_pos ht).1)
      (fun t _ ω ↦ (hH0.2.1 (subseq m) t ω (β₀_d (subseq m))).continuous)
      hγT hP).aemeasurable
  have hd_pos : 0 < (d : ℝ) - (d_γ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hd)
  let μχ : Measure ℝ := TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))
  let _ : IsProbabilityMeasure μχ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hd_pos.le
  have hLawId : HasLaw (id : ℝ → ℝ) μχ μχ := ⟨aemeasurable_id, Measure.map_id⟩
  have hU_dist := orthProjected_perturbed_add_rem_tendstoInDistribution_chiSquared
    (W := id) P_d Θ hk a g_d gJac_d β₀_d γ₀_d subseq βLim γLim ΩLim gGammaLim ΛVLim
    SigmaSeq SigmaLim hd.le hε hMeas_d hLp_d hH0 hOmega hJ hLambda hCLT
    hLawId hrem_aem hrem_o
  have hU_tail : Tendsto (fun m ↦ (P_d (subseq m)).real {ω | c < U m ω}) atTop (𝓝 α) :=
    ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile hd_pos hα.1 hα.2 hU_dist
      hLawId
  have hmem_lim := interior_subset hH0.2.2.2.2.2.2.2
  have hnot_mem := perturbedGamma_not_mem_Θ_tendsto_zero hk.2.2.1 hε hsub_mono
    hH0.2.2.2.2.2.2.1 hH0.2.2.2.2.2.2.2 hOmega hJ hLambda hg0
  have hnot_pd := prob_not_posDef_tendsto_zero (omega_posDef_of_holdsOmegaConv hmem_lim hOmega)
    (fun m ω ↦ hacLongRunVar_isHermitian_of_even hk.2.2.1 a g_d (subseq m) (β₀_d (subseq m))
      (perturbedGamma k a g_d gJac_d β₀_d γ₀_d ε (subseq m) ω) ω)
    (hacLongRunVar_eval_sub_o_p hH0 hOmega
      (perturbedGamma_sub_O_p hk.2.2.1 hε hsub_mono hmem_lim hOmega hJ hLambda hg0))
  have hp_le_U : ∀ m : ℕ, p (χ_seq (subseq m)) (subseq m) ≤
      (P_d (subseq m)).real {ω | c < U m ω} +
      (P_d (subseq m)).real
        {ω | (β₀_d (subseq m), perturbedGamma k a g_d gJac_d β₀_d γ₀_d ε (subseq m) ω) ∉ Θ} +
      (P_d (subseq m)).real
        {ω | ¬ (hacLongRunVar k a g_d (subseq m) (β₀_d (subseq m))
          (perturbedGamma k a g_d gJac_d β₀_d γ₀_d ε (subseq m) ω) ω).PosDef} := fun m ↦ by
    have hn1 : 1 ≤ subseq m := hns_ge (φ m)
    have hcov : {ω : Ω | c < subsetARStat Θ k a g_d (subseq m) (β₀_d (subseq m)) ω} ⊆
        {ω | c < U m ω} ∪
        ({ω | (β₀_d (subseq m), perturbedGamma k a g_d gJac_d β₀_d γ₀_d ε (subseq m) ω) ∉ Θ} ∪
         {ω | ¬ (hacLongRunVar k a g_d (subseq m) (β₀_d (subseq m))
           (perturbedGamma k a g_d gJac_d β₀_d γ₀_d ε (subseq m) ω) ω).PosDef}) := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_cases h1 : (β₀_d (subseq m),
          perturbedGamma k a g_d gJac_d β₀_d γ₀_d ε (subseq m) ω) ∈ Θ
      · by_cases h2 : (hacLongRunVar k a g_d (subseq m) (β₀_d (subseq m))
            (perturbedGamma k a g_d gJac_d β₀_d γ₀_d ε (subseq m) ω) ω).PosDef
        · left
          have hle := subsetARStat_le_decomp
            (orthJacMatrix k a g_d gJac_d β₀_d γ₀_d (subseq m) ω) h1
            (fun γ' hγ' ↦ hnonneg (χ_seq (subseq m)) (subseq m) γ' ω hn1 hγ') h2
          exact hω.trans_le hle
        · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h1)
    have hm1 := (measureReal_mono hcov (measure_ne_top _ _)).trans
      (measureReal_union_le (μ := P_d (subseq m)) _ _)
    have hm2 := measureReal_union_le (μ := P_d (subseq m))
      {ω | (β₀_d (subseq m), perturbedGamma k a g_d gJac_d β₀_d γ₀_d ε (subseq m) ω) ∉ Θ}
      {ω | ¬ (hacLongRunVar k a g_d (subseq m) (β₀_d (subseq m))
        (perturbedGamma k a g_d gJac_d β₀_d γ₀_d ε (subseq m) ω) ω).PosDef}
    change (P_d (subseq m)).real
      {ω | c < subsetARStat Θ k a g_d (subseq m) (β₀_d (subseq m)) ω} ≤ _
    linarith
  have hu_sub_tend : Tendsto (fun m ↦ u (subseq m)) atTop (𝓝 (limsup u atTop)) :=
    hns_tend.comp hφ_mono.tendsto_atTop
  have h1_sub_tend : Tendsto (fun m : ℕ ↦ 1 / ((subseq m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hsub_mono.tendsto_atTop
  have hlim_rhs : Tendsto (fun m ↦
      (P_d (subseq m)).real {ω | c < U m ω} +
      (P_d (subseq m)).real
        {ω | (β₀_d (subseq m), perturbedGamma k a g_d gJac_d β₀_d γ₀_d ε (subseq m) ω) ∉ Θ} +
      (P_d (subseq m)).real
        {ω | ¬ (hacLongRunVar k a g_d (subseq m) (β₀_d (subseq m))
          (perturbedGamma k a g_d gJac_d β₀_d γ₀_d ε (subseq m) ω) ω).PosDef}) atTop (𝓝 α) := by
    simpa only [add_zero] using (hU_tail.add hnot_mem).add hnot_pd
  have hlim_lhs : Tendsto (fun m ↦ u (subseq m) - 1 / ((subseq m : ℝ) + 1)) atTop
      (𝓝 (limsup u atTop)) := by
    simpa only [sub_zero] using hu_sub_tend.sub h1_sub_tend
  change limsup u atTop ≤ α
  exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun m ↦
    (hχ_spec (subseq m)).1.le.trans (hp_le_U m)

/-- Repaired Theorem 1 upper bound (`thm:AsySz`, L689–697): under `IsUniformSubsetARModel`
(with double arrays `\chi_n`, Assumption 1 `IsAsympTightSequence`, and a single fixed moment
function `g₀`) and full column rank of every subsequential limit Jacobian
(`Function.Injective gGammaLim.mulVec`, ruling out the `r = 0` rank-deficiency failure constructed
in `Refutations.lean`), `\mathrm{AsySz}_\alpha \le \alpha` for every `\alpha \in (0, 1)`. -/
theorem asymptoticSize_le_alpha_of_full_rank [NeZero d] {ι : Type*} [Nonempty ι]
    [MeasurableSpace Ω] (P : ι → ℕ → Measure Ω) [∀ χ n, IsProbabilityMeasure (P χ n)]
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ))) {k : ℝ → ℝ} (hk : IsStandardHACKernel k)
    (a : ℕ → ℝ) (χ : ι → ℕ → ℕ → Ω → Fin d_χ → ℝ)
    (g₀ : (Fin d_χ → ℝ) → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Fin d → ℝ)
    (gJac₀ : (Fin d_χ → ℝ) → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ι → ℕ → Fin d_β → ℝ) (γ₀ : ι → ℕ → Fin d_γ → ℝ)
    (hd : d_γ < d) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hreg : IsUniformSubsetARModel P Θ k a χ g₀ gJac₀ β₀ γ₀)
    (hfull : ∀ (seq : ℕ → ι) (ns : ℕ → ℕ) (φ : ℕ → ℕ) (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ)
      (ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ)
      (gGammaLim : Matrix (Fin d) (Fin d_γ) ℝ)
      (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
      (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
      (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ),
      StrictMono ns → StrictMono φ →
        IsSubseqLimitPoint (fun n ↦ P (seq n) n) Θ k a
          (fun n t β γ ω ↦ g₀ (χ (seq n) n t ω) β γ)
          (fun n t β γ ω ↦ gJac₀ (χ (seq n) n t ω) β γ)
          (fun n ↦ β₀ (seq n) n) (fun n ↦ γ₀ (seq n) n)
          (fun m ↦ ns (φ m)) βLim γLim ΩLim gGammaLim ΛVLim SigmaSeq SigmaLim →
        Function.Injective gGammaLim.mulVec) :
    asymptoticSize P Θ k a (fun id_ n t β γ ω ↦ g₀ (χ id_ n t ω) β γ) β₀ α ≤ α := by
  let g : ι → ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ :=
    fun id_ n t β γ ω ↦ g₀ (χ id_ n t ω) β γ
  let gJac : ι → ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ :=
    fun id_ n t β γ ω ↦ gJac₀ (χ id_ n t ω) β γ
  obtain ⟨_, hMeas, hLp, hnonneg, hcomp⟩ := hreg
  refine asymptoticSize_le_alpha_of_remainder_o_p P Θ hk a g gJac β₀ γ₀ hd hα hMeas hLp hnonneg ?_
  intro seq ns hns
  obtain ⟨φ, βLim, γLim, ΩLim, gGammaLim, ΛVLim, SigmaSeq, SigmaLim, hφ, hlim⟩ :=
    hcomp seq ns hns
  have hinj := hfull seq ns φ βLim γLim ΩLim gGammaLim ΛVLim SigmaSeq SigmaLim hns hφ hlim
  obtain ⟨hH0, hOmega, hJ, hLambda, hCLT⟩ := hlim
  have hmem := interior_subset hH0.2.2.2.2.2.2.2
  obtain ⟨ε, hε, hspec⟩ := exists_pos_spectrum_subset_zero_union_Ici
    (omega_posDef_of_holdsOmegaConv hmem hOmega) hinj
  have hg0 := empiricalMoment_bigO_of_holdsJointCLT (hns.comp hφ) hCLT
  exact ⟨φ, βLim, γLim, ΩLim, gGammaLim, ΛVLim, SigmaSeq, SigmaLim, ε, hφ, hε,
    ⟨hH0, hOmega, hJ, hLambda, hCLT⟩,
    remainder_o_p_of_full_rank hk.2.2.1 hε hspec hinj hH0 hOmega hJ hLambda hg0⟩

/-- Asymptotic equivalence and `\chi^2_{d - d_\gamma}` weak limit under strong nuisance
identification (`L2061–2071`): when `g_\gamma` has full column rank and a `\sqrt{n}`-consistent
nuisance estimator `\hat{\gamma}_{n_k}` attains the slice infimum `subsetARStat` with probability
tending to `1`,
`\mathrm{AR}_C(\beta_{n_k,0}) = n_k \hat{g}_{n_k,0}' \hat{\Omega}_{n_k,0}^{-1/2} M_{\hat{A}_{n_k}}
\hat{\Omega}_{n_k,0}^{-1/2} \hat{g}_{n_k,0} + o_p(1) \to_d \chi^2_{d - d_\gamma}`. -/
theorem subsetARStat_eq_orthProjected_score_of_identified [NeZero d] [MeasurableSpace Ω]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ))) {k : ℝ → ℝ} (hk : IsStandardHACKernel k)
    (a : ℕ → ℝ) (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ)
    (ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (gGammaLim : Matrix (Fin d) (Fin d_γ) ℝ)
    (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
    (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (hd : d_γ ≤ d)
    (hMeas : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ γ : Fin d_γ → ℝ, Measurable (g n t (β₀ n) γ)) ∧ Measurable (gJac n t (β₀ n) (γ₀ n)))
    (hStat_aem : ∀ m : ℕ, AEMeasurable (subsetARStat Θ k a g (subseq m) (β₀ (subseq m)))
      (P (subseq m)))
    (hLp : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ i, MemLp (fun ω ↦ pseudoResidual g β₀ γ₀ n t ω i) 2 (P n)) ∧
      (∀ i j, MemLp (fun ω ↦ jacResidual (P n) gJac β₀ γ₀ n t ω i j) 2 (P n)))
    (hnonneg : ∀ n γ' ω, 1 ≤ n → (β₀ n, γ') ∈ Θ → 0 ≤ cueCriterion k a g n (β₀ n) γ' ω)
    (hlim : IsSubseqLimitPoint P Θ k a g gJac β₀ γ₀ subseq
      βLim γLim ΩLim gGammaLim ΛVLim SigmaSeq SigmaLim)
    (hfull : Function.Injective gGammaLim.mulVec)
    {γHat : ℕ → Ω → Fin d_γ → ℝ}
    (hmin_wpa : Tendsto (fun m ↦ (P (subseq m)).real {ω |
      ¬ ((β₀ (subseq m), γHat (subseq m) ω) ∈ Θ ∧
        ∀ γ' : Fin d_γ → ℝ, (β₀ (subseq m), γ') ∈ Θ →
          cueCriterion k a g (subseq m) (β₀ (subseq m)) (γHat (subseq m) ω) ω ≤
            cueCriterion k a g (subseq m) (β₀ (subseq m)) γ' ω)}) atTop (𝓝 0))
    (hγHat_O : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ γHat (subseq m) ω - γ₀ (subseq m))
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))))
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))) P') :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦
        let Ahat := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
        let g0 := empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω
        let om0HalfInv := (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
          (γ₀ (subseq m)) ω))⁻¹
        subsetARStat Θ k a g (subseq m) (β₀ (subseq m)) ω -
          (subseq m : ℝ) * (g0 ⬝ᵥ (om0HalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (om0HalfInv *ᵥ g0)))))
      1 ∧
    TendstoInDistribution (fun m ω ↦ subsetARStat Θ k a g (subseq m) (β₀ (subseq m)) ω)
      atTop W (fun m ↦ P (subseq m)) P' := by
  obtain ⟨hH0, hOmega, hJ, hLambda, hCLT⟩ := hlim
  have hsub := hH0.2.2.2.2.2.1
  have hmem := interior_subset hH0.2.2.2.2.2.2.2
  have hΩ_pd := omega_posDef_of_holdsOmegaConv hmem hOmega
  obtain ⟨ε, hε, hspec⟩ := exists_pos_spectrum_subset_zero_union_Ici hΩ_pd hfull
  have hg0 := empiricalMoment_bigO_of_holdsJointCLT hsub hCLT
  have hMeas0 : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      Measurable (g n t (β₀ n) (γ₀ n)) ∧ Measurable (gJac n t (β₀ n) (γ₀ n)) :=
    fun n t hn ht ↦ ⟨(hMeas n t hn ht).1 (γ₀ n), (hMeas n t hn ht).2⟩
  let Q0 : ℕ → Ω → ℝ := fun m ω ↦
    let Ahat := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
    let g0 := empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω
    let om0HalfInv := (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
      (γ₀ (subseq m)) ω))⁻¹
    (subseq m : ℝ) * (g0 ⬝ᵥ (om0HalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (om0HalfInv *ᵥ g0))))
  let QTildeM : ℕ → Ω → ℝ := fun m ω ↦
    let Ahat := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
    let γTilde := perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω
    let gTilde := empiricalMoment g (subseq m) (β₀ (subseq m)) γTilde ω
    let omTildeHalfInv :=
      (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) γTilde ω))⁻¹
    (subseq m : ℝ) *
      (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (omTildeHalfInv *ᵥ gTilde))))
  let remT : ℕ → Ω → ℝ := fun m ω ↦
    let Ahat := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
    let γTilde := perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω
    let gTilde := empiricalMoment g (subseq m) (β₀ (subseq m)) γTilde ω
    let omTildeHalfInv :=
      (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) γTilde ω))⁻¹
    (subseq m : ℝ) *
      (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (colSpaceProj Ahat *ᵥ (omTildeHalfInv *ᵥ gTilde))))
  let QHatM : ℕ → Ω → ℝ := fun m ω ↦
    let Ahat := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
    let γH := γHat (subseq m) ω
    let gH := empiricalMoment g (subseq m) (β₀ (subseq m)) γH ω
    let omHHalfInv := (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) γH ω))⁻¹
    (subseq m : ℝ) * (gH ⬝ᵥ (omHHalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (omHHalfInv *ᵥ gH))))
  have hup_o : IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ QTildeM m ω + remT m ω - Q0 m ω) 1 := by
    have h1 := orthProjected_tilde_eq_hat_o_p hk.2.2.1 hε hH0 hOmega hJ hLambda hg0
    have h2 := remainder_o_p_of_full_rank hk.2.2.1 hε hspec hfull hH0 hOmega hJ hLambda hg0
    exact (h1.add h2).congr_fun fun _ _ ↦ by dsimp [QTildeM, remT, Q0]; ring
  have hlo_o : IsLittleOInProb (fun m ↦ P (subseq m)) (fun m ω ↦ QHatM m ω - Q0 m ω) 1 :=
    orthProjected_eval_eq_hat_o_p hk.2.2.1 hH0 hOmega hJ hLambda hg0 hγHat_O
  have hnot_mem := perturbedGamma_not_mem_Θ_tendsto_zero hk.2.2.1 hε hsub
    hH0.2.2.2.2.2.2.1 hH0.2.2.2.2.2.2.2 hOmega hJ hLambda hg0
  have hnot_pdT := prob_not_posDef_tendsto_zero hΩ_pd
    (fun m ω ↦ hacLongRunVar_isHermitian_of_even hk.2.2.1 a g (subseq m) (β₀ (subseq m))
      (perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ω)
    (hacLongRunVar_eval_sub_o_p hH0 hOmega
      (perturbedGamma_sub_O_p hk.2.2.1 hε hsub hmem hOmega hJ hLambda hg0))
  have hnot_pdH := prob_not_posDef_tendsto_zero hΩ_pd
    (fun m ω ↦ hacLongRunVar_isHermitian_of_even hk.2.2.1 a g (subseq m) (β₀ (subseq m))
      (γHat (subseq m) ω) ω)
    (hacLongRunVar_eval_sub_o_p hH0 hOmega hγHat_O)
  have hdiff_o : IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ subsetARStat Θ k a g (subseq m) (β₀ (subseq m)) ω - Q0 m ω) 1 := by
    rw [isLittleOInProb_one_iff] at hup_o hlo_o ⊢
    intro δ hδ
    have hsub_ev : ∀ᶠ m in atTop,
        {ω : Ω | δ ≤ ‖subsetARStat Θ k a g (subseq m) (β₀ (subseq m)) ω - Q0 m ω‖} ⊆
          {ω | δ ≤ ‖QTildeM m ω + remT m ω - Q0 m ω‖} ∪
          {ω | δ ≤ ‖QHatM m ω - Q0 m ω‖} ∪
          {ω | (β₀ (subseq m), perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ∉ Θ} ∪
          {ω | ¬ (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
            (perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ω).PosDef} ∪
          {ω | ¬ ((β₀ (subseq m), γHat (subseq m) ω) ∈ Θ ∧
            ∀ γ' : Fin d_γ → ℝ, (β₀ (subseq m), γ') ∈ Θ →
              cueCriterion k a g (subseq m) (β₀ (subseq m)) (γHat (subseq m) ω) ω ≤
                cueCriterion k a g (subseq m) (β₀ (subseq m)) γ' ω)} ∪
          {ω | ¬ (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
            (γHat (subseq m) ω) ω).PosDef} := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm1 ω hω
      have hn1 : 1 ≤ subseq m := hm1.trans (hsub.id_le m)
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_cases h1 : (β₀ (subseq m), perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ∈ Θ
      · by_cases h2 : (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
            (perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ω).PosDef
        · by_cases h3 : (β₀ (subseq m), γHat (subseq m) ω) ∈ Θ ∧
              ∀ γ' : Fin d_γ → ℝ, (β₀ (subseq m), γ') ∈ Θ →
                cueCriterion k a g (subseq m) (β₀ (subseq m)) (γHat (subseq m) ω) ω ≤
                  cueCriterion k a g (subseq m) (β₀ (subseq m)) γ' ω
          · by_cases h4 : (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
                (γHat (subseq m) ω) ω).PosDef
            · have hub : subsetARStat Θ k a g (subseq m) (β₀ (subseq m)) ω ≤
                  QTildeM m ω + remT m ω :=
                subsetARStat_le_decomp (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω) h1
                  (fun γ' hγ' ↦ hnonneg (subseq m) γ' ω hn1 hγ') h2
              have hstat_eq : subsetARStat Θ k a g (subseq m) (β₀ (subseq m)) ω =
                  cueCriterion k a g (subseq m) (β₀ (subseq m)) (γHat (subseq m) ω) ω := by
                refine le_antisymm
                  (subsetARStat_le_cueCriterion h3.1
                    (fun γ' hγ' ↦ hnonneg (subseq m) γ' ω hn1 hγ'))
                  (le_csInf ⟨_, γHat (subseq m) ω, h3.1, rfl⟩ ?_)
                rintro _ ⟨γ', hγ', rfl⟩; exact h3.2 γ' hγ'
              have hlb : QHatM m ω ≤ subsetARStat Θ k a g (subseq m) (β₀ (subseq m)) ω := by
                rw [hstat_eq, cueCriterion_def]
                let Ahat := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
                let gH := empiricalMoment g (subseq m) (β₀ (subseq m)) (γHat (subseq m) ω) ω
                let omHHalfInv := (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
                  (γHat (subseq m) ω) ω))⁻¹
                have hsplit : (subseq m : ℝ) * (gH ⬝ᵥ
                    ((hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γHat (subseq m) ω) ω)⁻¹ *ᵥ
                      gH)) =
                    QHatM m ω + (subseq m : ℝ) * (gH ⬝ᵥ (omHHalfInv *ᵥ
                      (colSpaceProj Ahat *ᵥ (omHHalfInv *ᵥ gH)))) := by
                  dsimp only [QHatM]
                  rw [← mul_add, ← dotProduct_add, ← Matrix.mulVec_add, ← Matrix.add_mulVec,
                    add_comm (orthAnnihilator Ahat), colSpaceProj_add_orthAnnihilator,
                    Matrix.one_mulVec, Matrix.mulVec_mulVec, inv_cfc_sqrt_mul_self_real h4]
                rw [hsplit]
                have hP_nn : 0 ≤ (subseq m : ℝ) * (gH ⬝ᵥ (omHHalfInv *ᵥ
                    (colSpaceProj Ahat *ᵥ (omHHalfInv *ᵥ gH)))) := by
                  rw [quadForm_posDef_cfc_proj h4 (colSpaceProj_isHermitian Ahat)
                    (colSpaceProj_idempotent Ahat)]
                  exact mul_nonneg (Nat.cast_nonneg _) (dotProduct_self_star_nonneg _)
                linarith
              rw [Real.norm_eq_abs] at hω ⊢
              rcases le_abs.mp hω with hpos | hneg
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
                  (hpos.trans (by
                    exact le_trans (by linarith) (le_abs_self _)))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                  (hneg.trans (by
                    exact le_trans (by linarith) (neg_le_abs _)))))))
            · exact Or.inr h4
          · exact Or.inl (Or.inr h3)
        · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
    have hsum_zero : Tendsto (fun m ↦
        (P (subseq m)).real {ω | δ ≤ ‖QTildeM m ω + remT m ω - Q0 m ω‖} +
        (P (subseq m)).real {ω | δ ≤ ‖QHatM m ω - Q0 m ω‖} +
        (P (subseq m)).real
          {ω | (β₀ (subseq m), perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ∉ Θ} +
        (P (subseq m)).real
          {ω | ¬ (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
            (perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ω).PosDef} +
        (P (subseq m)).real {ω | ¬ ((β₀ (subseq m), γHat (subseq m) ω) ∈ Θ ∧
          ∀ γ' : Fin d_γ → ℝ, (β₀ (subseq m), γ') ∈ Θ →
            cueCriterion k a g (subseq m) (β₀ (subseq m)) (γHat (subseq m) ω) ω ≤
              cueCriterion k a g (subseq m) (β₀ (subseq m)) γ' ω)} +
        (P (subseq m)).real
          {ω | ¬ (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
            (γHat (subseq m) ω) ω).PosDef}) atTop (𝓝 0) := by
      simpa only [add_zero] using
        (((((hup_o δ hδ).add (hlo_o δ hδ)).add hnot_mem).add hnot_pdT).add hmin_wpa).add hnot_pdH
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (hsub_ev.mono fun m hm ↦ ?_) hsum_zero
    have u1 := (measureReal_mono hm (measure_ne_top _ _)).trans
      (measureReal_union_le (μ := P (subseq m)) _ _)
    have u2 := measureReal_union_le (μ := P (subseq m))
      ({ω | δ ≤ ‖QTildeM m ω + remT m ω - Q0 m ω‖} ∪ {ω | δ ≤ ‖QHatM m ω - Q0 m ω‖} ∪
       {ω | (β₀ (subseq m), perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ∉ Θ} ∪
       {ω | ¬ (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
         (perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ω).PosDef})
      {ω | ¬ ((β₀ (subseq m), γHat (subseq m) ω) ∈ Θ ∧
        ∀ γ' : Fin d_γ → ℝ, (β₀ (subseq m), γ') ∈ Θ →
          cueCriterion k a g (subseq m) (β₀ (subseq m)) (γHat (subseq m) ω) ω ≤
            cueCriterion k a g (subseq m) (β₀ (subseq m)) γ' ω)}
    have u3 := measureReal_union_le (μ := P (subseq m))
      ({ω | δ ≤ ‖QTildeM m ω + remT m ω - Q0 m ω‖} ∪ {ω | δ ≤ ‖QHatM m ω - Q0 m ω‖} ∪
       {ω | (β₀ (subseq m), perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ∉ Θ})
      {ω | ¬ (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
        (perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ω).PosDef}
    have u4 := measureReal_union_le (μ := P (subseq m))
      ({ω | δ ≤ ‖QTildeM m ω + remT m ω - Q0 m ω‖} ∪ {ω | δ ≤ ‖QHatM m ω - Q0 m ω‖})
      {ω | (β₀ (subseq m), perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ∉ Θ}
    have u5 := measureReal_union_le (μ := P (subseq m))
      {ω | δ ≤ ‖QTildeM m ω + remT m ω - Q0 m ω‖} {ω | δ ≤ ‖QHatM m ω - Q0 m ω‖}
    linarith
  have hQ0_dist := orthProjected_score_tendstoInDistribution_of_hasLaw_chiSquared P Θ hk a g gJac
    β₀ γ₀ subseq βLim γLim ΩLim ΛVLim SigmaSeq SigmaLim hd hsub hMeas0 hLp hOmega hLambda hCLT hW
  refine ⟨hdiff_o, MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hQ0_dist
    hStat_aem fun δ hδ ↦ ((isLittleOInProb_one_iff _ _).mp hdiff_o δ hδ).congr fun m ↦ ?_⟩
  simp only [Real.dist_eq, Real.norm_eq_abs, Q0]

/-- Repaired Theorem 1 (`thm:AsySz`, L689–697): under `IsUniformSubsetARModel` (fixed moment
function `g₀` evaluated on asymptotically tight double arrays `\chi_{n,t}`), full column rank
of subsequential limit Jacobians (`Function.Injective gGammaLim.mulVec`), and the existence of at
least one strongly identified sequence `\chi_{\mathrm{id}} \in \mathscr{X}` with a
`\sqrt{n}`-consistent CUE nuisance minimizer, the asymptotic size of the subset `AR_C` test equals
`\alpha`: `\mathrm{AsySz}_\alpha = \alpha`. -/
theorem asymptoticSize_eq_alpha_of_full_rank [NeZero d] {ι : Type*} [Nonempty ι]
    [MeasurableSpace Ω] (P : ι → ℕ → Measure Ω) [∀ χ n, IsProbabilityMeasure (P χ n)]
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ))) {k : ℝ → ℝ} (hk : IsStandardHACKernel k)
    (a : ℕ → ℝ) (χ : ι → ℕ → ℕ → Ω → Fin d_χ → ℝ)
    (g₀ : (Fin d_χ → ℝ) → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Fin d → ℝ)
    (gJac₀ : (Fin d_χ → ℝ) → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ι → ℕ → Fin d_β → ℝ) (γ₀ : ι → ℕ → Fin d_γ → ℝ)
    (hd : d_γ < d) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hreg : IsUniformSubsetARModel P Θ k a χ g₀ gJac₀ β₀ γ₀)
    (hfull : ∀ (seq : ℕ → ι) (ns : ℕ → ℕ) (φ : ℕ → ℕ) (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ)
      (ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ)
      (gGammaLim : Matrix (Fin d) (Fin d_γ) ℝ)
      (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
      (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
      (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ),
      StrictMono ns → StrictMono φ →
        IsSubseqLimitPoint (fun n ↦ P (seq n) n) Θ k a
          (fun n t β γ ω ↦ g₀ (χ (seq n) n t ω) β γ)
          (fun n t β γ ω ↦ gJac₀ (χ (seq n) n t ω) β γ)
          (fun n ↦ β₀ (seq n) n) (fun n ↦ γ₀ (seq n) n)
          (fun m ↦ ns (φ m)) βLim γLim ΩLim gGammaLim ΛVLim SigmaSeq SigmaLim →
        Function.Injective gGammaLim.mulVec)
    (hident : ∃ (χ_id : ι) (γHat : ℕ → Ω → Fin d_γ → ℝ),
      (∀ n : ℕ, 1 ≤ n → AEMeasurable
        (subsetARStat Θ k a (fun n t β γ ω ↦ g₀ (χ χ_id n t ω) β γ) n (β₀ χ_id n))
        (P χ_id n)) ∧
      Tendsto (fun n ↦ (P χ_id n).real {ω |
        ¬ ((β₀ χ_id n, γHat n ω) ∈ Θ ∧
          ∀ γ' : Fin d_γ → ℝ, (β₀ χ_id n, γ') ∈ Θ →
            cueCriterion k a (fun n t β γ ω ↦ g₀ (χ χ_id n t ω) β γ) n
              (β₀ χ_id n) (γHat n ω) ω ≤
            cueCriterion k a (fun n t β γ ω ↦ g₀ (χ χ_id n t ω) β γ) n
              (β₀ χ_id n) γ' ω)}) atTop (𝓝 0) ∧
      IsBigOInProb (P χ_id) (fun n ω ↦ γHat n ω - γ₀ χ_id n)
        (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))) :
    asymptoticSize P Θ k a (fun id_ n t β γ ω ↦ g₀ (χ id_ n t ω) β γ) β₀ α = α := by
  let g : ι → ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ :=
    fun id_ n t β γ ω ↦ g₀ (χ id_ n t ω) β γ
  let gJac : ι → ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ :=
    fun id_ n t β γ ω ↦ gJac₀ (χ id_ n t ω) β γ
  refine le_antisymm
    (asymptoticSize_le_alpha_of_full_rank P Θ hk a χ g₀ gJac₀ β₀ γ₀ hd hα hreg hfull) ?_
  obtain ⟨_, hMeas, hLp, hnonneg, hcomp⟩ := hreg
  obtain ⟨χ_id, γHat, hStat_aem, hmin_wpa, hγHat_O⟩ := hident
  have hsucc_mono : StrictMono Nat.succ := fun _ _ h ↦ Nat.succ_lt_succ h
  obtain ⟨φ, βLim, γLim, ΩLim, gGammaLim, ΛVLim, SigmaSeq, SigmaLim, hφ, hlim⟩ :=
    hcomp (fun _ ↦ χ_id) Nat.succ hsucc_mono
  let subseq : ℕ → ℕ := fun m ↦ Nat.succ (φ m)
  have hsub : StrictMono subseq := hsucc_mono.comp hφ
  have hinj := hfull (fun _ ↦ χ_id) Nat.succ φ βLim γLim ΩLim gGammaLim ΛVLim SigmaSeq SigmaLim
    hsucc_mono hφ hlim
  have hd_pos : 0 < (d : ℝ) - (d_γ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hd)
  let μχ : Measure ℝ := TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))
  let _ : IsProbabilityMeasure μχ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hd_pos.le
  have hLawId : HasLaw (id : ℝ → ℝ) μχ μχ := ⟨aemeasurable_id, Measure.map_id⟩
  have hγHat_sub : IsBigOInProb (fun m ↦ P χ_id (subseq m))
      (fun m ω ↦ γHat (subseq m) ω - γ₀ χ_id (subseq m))
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))) := fun η hη ↦ by
    obtain ⟨M, hM, hev⟩ := hγHat_O η hη
    exact ⟨M, hM, hsub.tendsto_atTop.eventually hev⟩
  have hdist := (subsetARStat_eq_orthProjected_score_of_identified (W := id)
    (P χ_id) Θ hk a (g χ_id) (gJac χ_id) (β₀ χ_id) (γ₀ χ_id) subseq βLim γLim ΩLim gGammaLim
    ΛVLim SigmaSeq SigmaLim hd.le (hMeas χ_id)
    (fun m ↦ hStat_aem (subseq m) (Nat.succ_pos _)) (hLp χ_id) (hnonneg χ_id) hlim hinj
    (hmin_wpa.comp hsub.tendsto_atTop) hγHat_sub hLawId).2
  have htail := ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile hd_pos hα.1 hα.2 hdist
    hLawId
  let c : ℝ :=
    (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))).quantile (1 - α)
  let u : ℕ → ℝ := fun n ↦
    ⨆ id_ : ι, (P id_ n).real {ω | c < subsetARStat Θ k a (g id_) n (β₀ id_ n) ω}
  have hbdd_u : ∀ n : ℕ, BddAbove (Set.range fun id_ : ι ↦
      (P id_ n).real {ω | c < subsetARStat Θ k a (g id_) n (β₀ id_ n) ω}) := fun n ↦
    ⟨1, by rintro _ ⟨id_, rfl⟩; exact measureReal_le_one⟩
  have hu_bdd : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨1, (Filter.Eventually.of_forall (f := atTop) fun n : ℕ ↦
      ciSup_le fun _ ↦ measureReal_le_one)⟩
  have hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
    IsCoboundedUnder.of_frequently_ge (a := 0)
      ((Filter.Eventually.of_forall (f := atTop) fun n : ℕ ↦
        le_ciSup_of_le (hbdd_u n) χ_id measureReal_nonneg)).frequently
  rw [asymptoticSize_def]
  change α ≤ limsup u atTop
  refine (le_limsup_iff hu_cobdd hu_bdd).mpr fun y hy ↦ ?_
  rw [frequently_atTop]; intro N
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.mp htail).1 y hy)
  refine ⟨subseq (max M₀ N), (le_max_right M₀ N).trans (Nat.le_succ_of_le (hφ.id_le _)), ?_⟩
  exact (hM₀ (max M₀ N) (le_max_left M₀ N)).trans_le (le_ciSup (hbdd_u _) χ_id)

end UniformAsymptoticSize

end Papers.arxiv_2507_01167
