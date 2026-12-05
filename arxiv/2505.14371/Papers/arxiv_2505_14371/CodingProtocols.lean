module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anh Duc Nguyen, Ilia Markov, Frank
   Zhengqing Wu, Ali Ramezani-Kebrya, Kimon Antonakopoulos, Dan Alistarh, Volkan Cevher,
   "Layer-wise Quantization for Quantized Optimistic Dual Averaging", arXiv:2505.14371 (v1),
   https://arxiv.org/abs/2505.14371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2505_14371.QuantizationBounds
import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.ProbabilityMassFunction.Finite
/-!
# Prefix-Free Coding Protocols, Expected Bit-Length Bounds, and Protocol Dominance

Layer-wise quantization coding framework, prefix-free protocols, non-asymptotic bit-length bounds,
protocol dominance, and genuine-carrier counterexamples (`arXiv:2505.14371v1`; `algorithm.tex`
`\label{sec:adative_quant}`;
`guarantees.tex` `\label{them:code_length_bound_2}`; `appendix.tex` `\label{sec:alt_protocol}`).
Main results: `sum_cdfSampleWeight`,
`QuantLevelSeq.levelOccurrenceProb_map_eq_integral_levelHitProb`,
`integral_expectedNonzeroQuantCoords_eq_sum_levelOccurrenceProb`,
`shannonEntropyBits_le_logb_card`, `full_level_entropy_eq_binary_add_cond`,
`exists_binary_isPrefixFreeCode_le_entropy_add_one`, `decodeMainProtocol_encodeMainProtocol`,
`decodeAltProtocol_encodeAltProtocol`, `protocol_roundTrip_witness`,
`mainProtocolUpperBound_le_altProtocolUpperBound`, `exists_encodeMainProtocol_bitLength_bounds`,
`exists_encodeAltProtocol_bitLength_bounds`, `mainProtocolExpectedBits_le_altProtocolExpectedBits`,
`errata_altProtocol_gt_truncated_bound`, `errata_mainProtocol_gt_truncated_bound`,
`errata_dropped_two_d_neg_at_viSolution`.
-/
public section
noncomputable section
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology
open MeasureTheory
namespace Papers.arxiv_2505_14371
/-! ### 1. Empirical CDF Weights, Bin Intervals, and Level Occurrence Probabilities -/
section EmpiricalCdfAndLevelProbabilities
private lemma measurable_normCoord_comp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (q : ℝ)
    {V : Ω → Fin d → ℝ} (hV : ∀ i : Fin d, Measurable fun ω ↦ V ω i) (i : Fin d) :
    Measurable fun ω ↦ normCoord q (V ω) i :=
  (continuous_abs.measurable.comp (hV i)).div ((Finset.measurable_sum Finset.univ fun j _ ↦
    (continuous_abs.measurable.comp (hV j)).pow_const q).pow_const (1 / q))
section CdfWeights
variable {Z d : ℕ} (q : ℝ) (g : Fin Z → Fin d → ℝ)
/-- Empirical CDF sample weight $\lambda_z = \|g_z\|_q^2 / \sum_{z'=1}^Z \|g_{z'}\|_q^2$. -/
def cdfSampleWeight (z : Fin Z) : ℝ := vecLpNorm q (g z) ^ 2 / ∑ z' : Fin Z, vecLpNorm q (g z') ^ 2
/-- Nonnegativity of `cdfSampleWeight`. -/
lemma cdfSampleWeight_nonneg (z : Fin Z) : 0 ≤ cdfSampleWeight q g z :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- The empirical CDF sample weights sum to $1$ whenever $\sum_{z=1}^Z \|g_z\|_q^2 > 0$. -/
theorem sum_cdfSampleWeight (hpos : 0 < ∑ z : Fin Z, vecLpNorm q (g z) ^ 2) :
    (∑ z : Fin Z, cdfSampleWeight q g z) = 1 := by
  dsimp only [cdfSampleWeight]; rw [← Finset.sum_div, div_self hpos.ne']
/-- Scaling identity between the $\lambda_z$-weighted and unnormalized CDF objectives. -/
theorem weightedCdfObjective_eq_div (I : Fin Z → ℝ) : (∑ z : Fin Z, cdfSampleWeight q g z * I z) =
    (∑ z : Fin Z, vecLpNorm q (g z) ^ 2 * I z) / (∑ z' : Fin Z, vecLpNorm q (g z') ^ 2) := by
  dsimp only [cdfSampleWeight]; simp only [div_mul_eq_mul_div, ← Finset.sum_div]
/-- Equivalence between minimizing the unnormalized and $\lambda_z$-weighted CDF objectives. -/
theorem unnormalizedCdfObjective_le_iff_weighted (hpos : 0 < ∑ z : Fin Z, vecLpNorm q (g z) ^ 2)
    (I₁ I₂ : Fin Z → ℝ) :
    (∑ z : Fin Z, vecLpNorm q (g z) ^ 2 * I₁ z) ≤ (∑ z : Fin Z, vecLpNorm q (g z) ^ 2 * I₂ z) ↔
    (∑ z : Fin Z, cdfSampleWeight q g z * I₁ z) ≤ (∑ z : Fin Z, cdfSampleWeight q g z * I₂ z) := by
  rw [weightedCdfObjective_eq_div, weightedCdfObjective_eq_div, div_le_div_iff_of_pos_right hpos]
end CdfWeights
namespace QuantLevelSeq
variable {α : ℕ} (L : QuantLevelSeq α)
/-- Selected quantization level index in $\mathrm{Fin}(\alpha + 2)$ for $(u, b)$. -/
def quantLevelIdx (u : ℝ) (b : Bool) : Fin (α + 2) :=
  if b then (L.binIndex u).succ else (L.binIndex u).castSucc
/-- Evaluating `L.level` at `L.quantLevelIdx u b` recovers `L.quantVal u b`. -/
@[simp, grind =] lemma level_quantLevelIdx (u : ℝ) (b : Bool) : L.level (L.quantLevelIdx u b) =
    L.quantVal u b := by cases b <;> rfl
/-- `L.quantLevelIdx u b = 0` holds if and only if `L.quantVal u b = 0`. -/
lemma quantLevelIdx_eq_zero_iff (u : ℝ) (b : Bool) : L.quantLevelIdx u b = 0 ↔
    L.quantVal u b = 0 := by
  rw [← L.level_quantLevelIdx, ← L.level_zero, L.strictMono.injective.eq_iff]
/-- Active nonzero quantization level index in $\mathrm{Fin}(\alpha + 1)$. -/
def activeLevelIdx (u : ℝ) (b : Bool) : Fin (α + 1) :=
  ⟨(L.quantLevelIdx u b).val - 1, by have := (L.quantLevelIdx u b).isLt; omega⟩
/-- When `L.quantVal u b ≠ 0`, `(L.activeLevelIdx u b).succ = L.quantLevelIdx u b`. -/
lemma succ_activeLevelIdx_of_ne_zero {u : ℝ} {b : Bool} (hne : L.quantVal u b ≠ 0) :
    (L.activeLevelIdx u b).succ = L.quantLevelIdx u b := by
  have : (L.quantLevelIdx u b).val ≠ 0 :=
    fun h ↦ hne ((L.quantLevelIdx_eq_zero_iff u b).mp (Fin.ext h))
  ext; simp only [activeLevelIdx, Fin.val_succ]; omega
/-- Bin interval $\mathcal{B}_k$: $[\ell_k, \ell_{k+1})$ ($k < \alpha$) or $[\ell_\alpha, 1]$. -/
def binInterval (k : Fin (α + 1)) : Set ℝ := if k.val < α then Set.Ico (L.level k.castSucc)
  (L.level k.succ) else Set.Icc (L.level k.castSucc) (L.level k.succ)
/-- Measurability of `binInterval`. -/
lemma measurableSet_binInterval (k : Fin (α + 1)) : MeasurableSet (L.binInterval k) := by
  rw [binInterval]; split_ifs; exacts [measurableSet_Ico, measurableSet_Icc]
/-- Every `binInterval k` is contained in $[\ell_k, \ell_{k+1}]$. -/
lemma binInterval_subset_Icc (k : Fin (α + 1)) :
    L.binInterval k ⊆ Set.Icc (L.level k.castSucc) (L.level k.succ) := by
  rw [binInterval]; split_ifs; exacts [Set.Ico_subset_Icc_self, Set.Subset.rfl]
/-- Every `binInterval k` is contained in $[0, 1]$. -/
lemma binInterval_subset_unit_Icc (k : Fin (α + 1)) : L.binInterval k ⊆ Set.Icc (0 : ℝ) 1 :=
  fun _ hu ↦ ⟨le_trans (L.level_nonneg _) (L.binInterval_subset_Icc k hu).1,
    le_trans (L.binInterval_subset_Icc k hu).2 (L.level_le_one _)⟩
/-- Pairwise disjointness of the bin intervals $\mathcal{B}_k$ across $\mathrm{Fin}(\alpha + 1)$. -/
theorem pairwiseDisjoint_binInterval :
    (↑(Finset.univ : Finset (Fin (α + 1))) : Set (Fin (α + 1))).PairwiseDisjoint L.binInterval := by
  have hlt : ∀ {a b : Fin (α + 1)}, a < b → Disjoint (L.binInterval a) (L.binInterval b) :=
    fun {a b} hab ↦ Set.disjoint_iff.mpr fun _ ⟨ha, hb⟩ ↦ by
      rw [binInterval, ite_eq_left (lt_of_lt_of_le (Fin.lt_def.mp hab)
        (Nat.le_of_lt_succ b.isLt))] at ha
      linarith [ha.2, (L.binInterval_subset_Icc b hb).1,
        L.monotone (Fin.le_iff_val_le_val.mpr hab : a.succ ≤ b.castSucc)]
  intro k₁ _ k₂ _ hk; rcases lt_or_gt_of_ne hk with h | h; exacts [hlt h, (hlt h).symm]
/-- On $[0, 1]$, every point belongs to `L.binInterval (L.binIndex u)`. -/
lemma mem_binInterval_binIndex {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ∈ L.binInterval (L.binIndex u) := by
  rw [binInterval]; split_ifs with hlt
  exacts [⟨L.level_binIndex_le hu0 hu1, L.lt_level_binIndex_succ_of_lt hu0 hu1 hlt⟩,
    ⟨L.level_binIndex_le hu0 hu1, L.le_level_binIndex_succ hu0 hu1⟩]
/-- Membership in `L.binInterval k` holds iff $u \in [0, 1]$ and `L.binIndex u = k`. -/
lemma mem_binInterval_iff {u : ℝ} (k : Fin (α + 1)) :
    u ∈ L.binInterval k ↔ (0 ≤ u ∧ u ≤ 1) ∧ L.binIndex u = k := by
  refine ⟨fun hk ↦ ⟨L.binInterval_subset_unit_Icc k hk, by_contra fun hne ↦ ?_⟩,
    fun ⟨⟨h0, h1⟩, h⟩ ↦ h ▸ L.mem_binInterval_binIndex h0 h1⟩
  have hu := L.binInterval_subset_unit_Icc k hk
  exact Set.disjoint_left.mp (L.pairwiseDisjoint_binInterval (Finset.mem_coe.mpr (by simp))
    (Finset.mem_coe.mpr (by simp)) hne) (L.mem_binInterval_binIndex hu.1 hu.2) hk
/-- The bin intervals $\mathcal{B}_0, \ldots, \mathcal{B}_\alpha$ partition $[0, 1]$. -/
theorem biUnion_binInterval :
    (⋃ k ∈ (Finset.univ : Finset (Fin (α + 1))), L.binInterval k) = Set.Icc (0 : ℝ) 1 := by
  ext u; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_Icc]
  exact ⟨fun ⟨k, hk⟩ ↦ L.binInterval_subset_unit_Icc k hk,
    fun ⟨h0, h1⟩ ↦ ⟨L.binIndex u, L.mem_binInterval_binIndex h0 h1⟩⟩
/-- Lower-endpoint probability integral on bin $k \in \mathrm{Fin}(\alpha + 1)$. -/
def binLowerProb (ν : Measure ℝ) (k : Fin (α + 1)) : ℝ :=
  ∫ u in L.binInterval k, (L.level k.succ - u) / (L.level k.succ - L.level k.castSucc) ∂ν
/-- Upper-endpoint probability integral on bin $k \in \mathrm{Fin}(\alpha + 1)$. -/
def binUpperProb (ν : Measure ℝ) (k : Fin (α + 1)) : ℝ :=
  ∫ u in L.binInterval k, (u - L.level k.castSucc) / (L.level k.succ - L.level k.castSucc) ∂ν
/-- On every bin $k$, the lower and upper level integrals sum to $\nu(\mathcal{B}_k)$. -/
lemma binUpperProb_add_binLowerProb (ν : Measure ℝ) [IsFiniteMeasure ν] (k : Fin (α + 1)) :
    L.binUpperProb ν k + L.binLowerProb ν k = ν.real (L.binInterval k) := by
  have hi : ∀ g : ℝ → ℝ, Continuous g → IntegrableOn g (L.binInterval k) ν := fun g hg ↦
    hg.integrableOn_Icc.mono_set (L.binInterval_subset_Icc k)
  rw [binUpperProb, binLowerProb, ← integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    show (fun u : ℝ ↦ (u - L.level k.castSucc) / (L.level k.succ - L.level k.castSucc) +
      (L.level k.succ - u) / (L.level k.succ - L.level k.castSucc)) = fun _ ↦ (1 : ℝ) by
      ext u; have h := (L.sub_level_pos k).ne'; field_simp [h]; ring,
    setIntegral_const, smul_eq_mul, mul_one]
/-- Level occurrence probability $p_j = \Pr(\ell_j)$ ($j \in \mathrm{Fin}(\alpha + 2)$). -/
def levelOccurrenceProb (ν : Measure ℝ) (j : Fin (α + 2)) : ℝ := (∑ k : Fin (α + 1), if
  k.succ = j then L.binUpperProb ν k else 0) + ∑ k : Fin (α + 1), if k.castSucc = j then
  L.binLowerProb ν k else 0
/-- Explicit integral formula for the zero-level probability $p_0$. -/
theorem levelOccurrenceProb_zero (ν : Measure ℝ) : L.levelOccurrenceProb ν 0 =
    ∫ u in L.binInterval 0, (L.firstLevel - u) / L.firstLevel ∂ν := by
  rw [levelOccurrenceProb, Finset.sum_eq_zero fun k _ ↦ by simp [Fin.succ_ne_zero k], zero_add,
    Finset.sum_eq_single 0 (fun _ _ hm ↦ ite_eq_right fun h ↦ hm (Fin.castSucc_injective _
    (h.trans Fin.castSucc_zero.symm))) (by simp), ite_eq_left (Fin.castSucc_zero : (0 : Fin
    (α + 1)).castSucc = 0), binLowerProb]; simp [L.level_zero, firstLevel_eq_level_zero_succ]
/-- Two-piece integral formula for interior level probabilities $p_{k+1}$. -/
theorem levelOccurrenceProb_interior (ν : Measure ℝ) (k : Fin α) : L.levelOccurrenceProb ν
    k.castSucc.succ = L.binUpperProb ν k.castSucc + L.binLowerProb ν k.succ := by
  have hcs : k.succ.castSucc = k.castSucc.succ := by ext; rfl
  rw [levelOccurrenceProb, Finset.sum_eq_single k.castSucc (fun _ _ hm ↦ ite_eq_right fun h ↦
    hm (Fin.succ_injective _ h)) (by simp), ite_eq_left rfl, Finset.sum_eq_single k.succ (fun _ _
    hm ↦ ite_eq_right fun h ↦ hm (Fin.castSucc_injective _ (h.trans hcs.symm))) (by simp),
    ite_eq_left hcs]
/-- Explicit integral formula for the top-level probability $p_{\alpha+1}$. -/
theorem levelOccurrenceProb_last (ν : Measure ℝ) : L.levelOccurrenceProb ν (Fin.last (α + 1)) =
    ∫ u in L.binInterval (Fin.last α), (u - L.level (Fin.last α).castSucc) / (1 - L.level
    (Fin.last α).castSucc) ∂ν := by
  have hlast : (Fin.last α).succ = Fin.last (α + 1) := by ext; rfl
  rw [levelOccurrenceProb, Finset.sum_eq_single (Fin.last α) (fun _ _ hm ↦ ite_eq_right fun h ↦
    hm (Fin.succ_injective _ (h.trans hlast.symm))) (by simp), ite_eq_left hlast,
    Finset.sum_eq_zero fun k _ ↦ by simp [(Fin.castSucc_lt_last k).ne], add_zero, binUpperProb,
    hlast, L.level_last]
/-- For any finite measure $\nu$ with $\nu([0, 1]) = 1$, $\sum_{j=0}^{\alpha+1} p_j(\nu) = 1$. -/
theorem sum_levelOccurrenceProb (ν : Measure ℝ) [IsFiniteMeasure ν] (hIcc :
    ν.real (Set.Icc (0 : ℝ) 1) = 1) : (∑ j : Fin (α + 2), L.levelOccurrenceProb ν j) = 1 := by
  simp only [levelOccurrenceProb, ← Finset.sum_add_distrib]; rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    L.binUpperProb_add_binLowerProb ν]
  rw [← measureReal_biUnion_finset L.pairwiseDisjoint_binInterval fun k _ ↦
    L.measurableSet_binInterval k, L.biUnion_binInterval, hIcc]
/-- For finite $\nu$ with $\nu([0, 1]) = 1$, $p_0(\nu) = 1 - \sum_{k=0}^\alpha p_{k+1}(\nu)$. -/
theorem levelOccurrenceProb_zero_eq_one_sub_expected_nonzero (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hIcc : ν.real (Set.Icc (0 : ℝ) 1) = 1) :
    L.levelOccurrenceProb ν 0 = 1 - ∑ k : Fin (α + 1), L.levelOccurrenceProb ν k.succ := by
  have h := L.sum_levelOccurrenceProb ν hIcc; rw [Fin.sum_univ_succ] at h; linarith
/-- Coordinatewise probability that random quantization $q_{\bm{\ell}}(u)$ hits level $\ell_j$. -/
def levelHitProb (j : Fin (α + 2)) (u : ℝ) : ℝ := ∑ b : Bool, if L.quantVal u b = L.level j then
  L.quantProb u b else 0
/-- Nonnegativity of `levelHitProb` for $u \in [0, 1]$. -/
lemma levelHitProb_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (j : Fin (α + 2)) :
    0 ≤ L.levelHitProb j u := Finset.sum_nonneg fun b _ ↦ by
  split_ifs; exacts [L.quantProb_nonneg hu0 hu1 b, le_rfl]
/-- At every $u \in \mathbb{R}$, $\sum_{j=0}^{\alpha+1} \Pr(q_{\bm{\ell}}(u) = \ell_j) = 1$. -/
theorem sum_levelHitProb (u : ℝ) : (∑ j : Fin (α + 2), L.levelHitProb j u) = 1 := by
  dsimp only [levelHitProb]; rw [Finset.sum_comm]; simp_rw [← L.level_quantLevelIdx,
    L.strictMono.injective.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sum_quantProb]
/-- Probability that $q_{\bm{\ell}}(u) \ne 0$ equals $1 - \mathrm{levelHitProb}\ 0\ u$. -/
theorem sum_quantProb_ne_zero_eq_one_sub_levelHitProb_zero (u : ℝ) : (∑ b : Bool, if L.quantVal u
    b ≠ 0 then L.quantProb u b else 0) = 1 - L.levelHitProb 0 u := by
  rw [← sum_quantProb L u, levelHitProb, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by by_cases hb : L.quantVal u b = 0 <;> simp [hb,
    L.level_zero]
/-- Probability of selecting full level index $j$ equals `L.levelHitProb j u`. -/
lemma sum_quantProb_quantLevelIdx_eq_levelHitProb (u : ℝ) (j : Fin (α + 2)) :
    (∑ b : Bool, if L.quantLevelIdx u b = j then L.quantProb u b else 0) = L.levelHitProb j u :=
  Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← L.level_quantLevelIdx, L.strictMono.injective.eq_iff]
/-- Probability of nonzero quantization with active index $k$ equals `L.levelHitProb k.succ u`. -/
lemma sum_quantProb_activeLevelIdx_eq_levelHitProb (u : ℝ) (k : Fin (α + 1)) :
    (∑ b : Bool, if L.quantVal u b ≠ 0 ∧ L.activeLevelIdx u b = k then L.quantProb u b else 0) =
      L.levelHitProb k.succ u := by
  rw [← L.sum_quantProb_quantLevelIdx_eq_levelHitProb u k.succ]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp_rw [show (L.quantVal u b ≠ 0 ∧ L.activeLevelIdx u b = k) ↔ L.quantLevelIdx u b = k.succ
    from ⟨fun ⟨hne, hact⟩ ↦ hact ▸ (L.succ_activeLevelIdx_of_ne_zero hne).symm, fun hidx ↦
      let hne := mt (L.quantLevelIdx_eq_zero_iff u b).mpr (hidx ▸ Fin.succ_ne_zero k)
      ⟨hne, Fin.succ_injective _ ((L.succ_activeLevelIdx_of_ne_zero hne).trans hidx)⟩⟩]
private lemma levelHitProb_eq_sum_binInterval_indicator {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (j : Fin (α + 2)) : L.levelHitProb j u =
      (∑ k : Fin (α + 1), if k.succ = j then (L.binInterval k).indicator
          (fun x ↦ (x - L.level k.castSucc) / (L.level k.succ - L.level k.castSucc)) u else 0) +
      (∑ k : Fin (α + 1), if k.castSucc = j then (L.binInterval k).indicator
          (fun x ↦ (L.level k.succ - x) / (L.level k.succ - L.level k.castSucc)) u else 0) := by
  let k₀ := L.binIndex u; have hk₀ := L.mem_binInterval_binIndex hu0 hu1
  have hind : ∀ k ≠ k₀, ∀ f : ℝ → ℝ, (L.binInterval k).indicator f u = 0 := fun k hk f ↦
    Set.indicator_of_notMem ((L.mem_binInterval_iff k).not.mpr fun ⟨_, heq⟩ ↦ hk heq.symm) f
  rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by split_ifs <;> [exact hind k hk _; rfl]) (by simp),
    Finset.sum_eq_single k₀ (fun k _ hk ↦ by split_ifs <;> [exact hind k hk _; rfl]) (by simp),
    levelHitProb, Fintype.sum_bool, quantVal_true, quantProb_true, quantVal_false, quantProb_false]
  simp only [L.strictMono.injective.eq_iff, Set.indicator_of_mem hk₀, relDist_def, k₀]
  congr 1; split_ifs; · have hp := (L.sub_level_pos (L.binIndex u)).ne'; field_simp [hp]; ring
  · rfl
private lemma sum_binInterval_map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {u : Ω → ℝ} (hu_meas : Measurable u) (p : Fin (α + 1) → Prop)
    [DecidablePred p] (g : Fin (α + 1) → ℝ → ℝ) (hg : ∀ k, Continuous (g k)) :
    Integrable (fun ω ↦ ∑ k : Fin (α + 1), if p k then (L.binInterval k).indicator (g k) (u ω)
      else 0) μ ∧ (∑ k : Fin (α + 1), if p k then ∫ x in L.binInterval k, g k x ∂μ.map u else 0)
      = ∫ ω, (∑ k : Fin (α + 1), if p k then (L.binInterval k).indicator (g k) (u ω) else 0) ∂μ :=
  by
  have : IsFiniteMeasure (μ.map u) := Measure.isFiniteMeasure_map μ u
  have hk : ∀ k, Integrable ((L.binInterval k).indicator (g k)) (μ.map u) := fun k ↦
    ((hg k).integrableOn_Icc.mono_set (L.binInterval_subset_Icc k)).integrable_indicator
      (L.measurableSet_binInterval k)
  have hi : ∀ k, Integrable (fun ω ↦ if p k then (L.binInterval k).indicator (g k) (u ω) else 0)
      μ := fun k ↦ by split_ifs; exacts [(hk k).comp_measurable hu_meas, integrable_zero _ _ _]
  refine ⟨integrable_finsetSum _ fun k _ ↦ hi k, ((integral_finsetSum _ fun k _ ↦ hi k).trans
    (Finset.sum_congr rfl fun k _ ↦ ?_)).symm⟩
  split_ifs
  · exact (integral_map hu_meas.aemeasurable (hk k).aestronglyMeasurable).symm.trans
      (integral_indicator (L.measurableSet_binInterval k))
  · simp
private lemma integrable_levelHitProb_comp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {u : Ω → ℝ} (hu_meas : Measurable u) (hu_mem : ∀ ω, u ω ∈ Set.Icc (0 : ℝ)
    1) (j : Fin (α + 2)) : Integrable (fun ω ↦ L.levelHitProb j (u ω)) μ := by
  rw [funext fun ω ↦ L.levelHitProb_eq_sum_binInterval_indicator (hu_mem ω).1 (hu_mem ω).2 j]
  exact (L.sum_binInterval_map μ hu_meas (·.succ = j) _ fun _ ↦ by fun_prop).1.add
    (L.sum_binInterval_map μ hu_meas (·.castSucc = j) _ fun _ ↦ by fun_prop).1
/-- Pushforward bridge equating `levelOccurrenceProb (μ.map u) j` and `∫ ω, levelHitProb`. -/
theorem levelOccurrenceProb_map_eq_integral_levelHitProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {u : Ω → ℝ} (hu_meas : Measurable u) (hu_mem : ∀ ω,
    u ω ∈ Set.Icc (0 : ℝ) 1) (j : Fin (α + 2)) :
    L.levelOccurrenceProb (μ.map u) j = ∫ ω, L.levelHitProb j (u ω) ∂μ := by
  have h1 := L.sum_binInterval_map μ hu_meas (·.succ = j) (fun k x ↦ (x - L.level k.castSucc) /
    (L.level k.succ - L.level k.castSucc)) fun _ ↦ by fun_prop
  have h2 := L.sum_binInterval_map μ hu_meas (·.castSucc = j) (fun k x ↦ (L.level k.succ - x) /
    (L.level k.succ - L.level k.castSucc)) fun _ ↦ by fun_prop
  rw [levelOccurrenceProb, show (∑ k, if k.succ = j then L.binUpperProb (μ.map u) k else 0) = _ from
      h1.2, show (∑ k, if k.castSucc = j then L.binLowerProb (μ.map u) k else 0) = _ from h2.2,
    ← integral_add h1.1 h2.1]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    (L.levelHitProb_eq_sum_binInterval_indicator (hu_mem ω).1 (hu_mem ω).2 j).symm)
/-- Sum of nonzero `levelOccurrenceProb` under `μ.map u` equals expected nonzero rounding prob. -/
theorem sum_nonzero_levelOccurrenceProb_map_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {u : Ω → ℝ} (hu_meas : Measurable u) (hu_mem : ∀ ω,
    u ω ∈ Set.Icc (0 : ℝ) 1) : (∑ k : Fin (α + 1), L.levelOccurrenceProb (μ.map u) k.succ) =
      ∫ ω, (∑ b : Bool, L.quantProb (u ω) b * (if L.quantVal (u ω) b ≠ 0 then (1 : ℝ) else 0))
      ∂μ := by
  simp_rw [L.levelOccurrenceProb_map_eq_integral_levelHitProb μ hu_meas hu_mem]
  rw [← integral_finsetSum _ fun k _ ↦ L.integrable_levelHitProb_comp μ hu_meas hu_mem k.succ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_); dsimp only
  have htot := L.sum_levelHitProb (u ω); rw [Fin.sum_univ_succ] at htot
  rw [show (∑ k : Fin (α + 1), L.levelHitProb k.succ (u ω)) = 1 - L.levelHitProb 0 (u ω) by
    linarith, ← L.sum_quantProb_ne_zero_eq_one_sub_levelHitProb_zero (u ω)]
  exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
end QuantLevelSeq
/-- Expected number of coordinates of $v \in \mathbb{R}^d$ with non-zero quantized level. -/
def expectedNonzeroQuantCoords {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (1 - (S.seq (S.layerOf i)).levelHitProb 0 (normCoord q v i))
/-- `expectedNonzeroQuantCoords` equals the `layerQuantProb` expectation of the nonzero count. -/
theorem expected_card_nonzero_quantVal_eq_expectedNonzeroQuantCoords {d M : ℕ}
    (S : LayerQuantScheme d M) (q : ℝ) (v : Fin d → ℝ) :
    (∑ ε : Fin d → Bool, layerQuantProb S q v ε * (∑ i : Fin d, if (S.seq (S.layerOf i)).quantVal
      (normCoord q v i) (ε i) ≠ 0 then (1 : ℝ) else 0)) = expectedNonzeroQuantCoords S q v := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, expectedNonzeroQuantCoords]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [sum_layerQuantProb_coord S q v i (fun b ↦ if
    (S.seq (S.layerOf i)).quantVal (normCoord q v i) b ≠ 0 then (1 : ℝ) else 0),
    ← (S.seq (S.layerOf i)).sum_quantProb_ne_zero_eq_one_sub_levelHitProb_zero]
  exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
/-- Integral of `expectedNonzeroQuantCoords` equals coordinatewise pushforward nonzero probs. -/
theorem integral_expectedNonzeroQuantCoords_eq_sum_levelOccurrenceProb {d M : ℕ}
    (S : LayerQuantScheme d M) {q : ℝ} (hq : 0 < q) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {V : Ω → Fin d → ℝ}
    (hV : ∀ i : Fin d, Measurable fun ω ↦ V ω i) : (∫ ω, expectedNonzeroQuantCoords S q (V ω) ∂μ)
      = ∑ i : Fin d, ∑ k : Fin (S.numLevels (S.layerOf i) + 1), (S.seq
        (S.layerOf i)).levelOccurrenceProb (μ.map (fun ω ↦ normCoord q (V ω) i)) k.succ := by
  have hu : ∀ i ω, normCoord q (V ω) i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ω ↦ ⟨normCoord_nonneg q (V ω) i, normCoord_le_one hq (V ω) i⟩
  simp_rw [expectedNonzeroQuantCoords]; rw [integral_finsetSum _ fun i _ ↦ show Integrable
    (fun ω ↦ 1 - (S.seq (S.layerOf i)).levelHitProb 0 (normCoord q (V ω) i)) μ from
    (integrable_const 1).sub ((S.seq (S.layerOf i)).integrable_levelHitProb_comp μ
      (measurable_normCoord_comp q hV i) (hu i) 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [(S.seq
    (S.layerOf i)).sum_nonzero_levelOccurrenceProb_map_eq_integral μ (measurable_normCoord_comp q hV
    i) (hu i)]; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_); dsimp only
  rw [← (S.seq (S.layerOf i)).sum_quantProb_ne_zero_eq_one_sub_levelHitProb_zero]
  exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
end EmpiricalCdfAndLevelProbabilities
/-! ### 2. Cover–Thomas Binary Prefix-Free Code Existence for Arbitrary `PMF X` -/
section BinaryPrefixFreeCoding
/-- Shannon entropy in bits $H_2(p) = -\sum_{x \in X} p(x) \log_2 p(x)$ on a finite type $X$. -/
def shannonEntropyBits {X : Type*} [Fintype X] (p : X → ℝ) : ℝ := -∑ x : X, p x * Real.logb 2 (p x)
private lemma shannonEntropyBits_nonneg {X : Type*} [Fintype X] {p : X → ℝ}
    (hp0 : ∀ x : X, 0 ≤ p x) (hp1 : ∀ x : X, p x ≤ 1) : 0 ≤ shannonEntropyBits p := by
  rw [shannonEntropyBits, neg_nonneg]; refine Finset.sum_nonpos fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hp0 x) with h0 | hpos; · simp [← h0]
  · exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.logb_nonpos one_lt_two hpos.le (hp1 x))
/-- Binary Shannon entropy in bits $h_2(p) = -p \log_2 p - (1 - p) \log_2 (1 - p)$. -/
def binaryEntropyBits (p : ℝ) : ℝ := -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)
/-- Maximum entropy bound $H_2(p) \le \log_2 |X|$ for any discrete probability distribution. -/
theorem shannonEntropyBits_le_logb_card {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : ∀ x : X, 0 ≤ p x) (hsum : (∑ x : X, p x) = 1) :
    shannonEntropyBits p ≤ Real.logb 2 (Fintype.card X : ℝ) := by
  have hc : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (by
    by_contra!; simp at hsum))
  have hlog : (∑ x : X, (-p x * Real.log (p x))) ≤ Real.log (Fintype.card X : ℝ) :=
    (Finset.sum_le_sum (g := fun x ↦ p x * Real.log (Fintype.card X : ℝ) + 1 /
        (Fintype.card X : ℝ) - p x) fun x _ ↦ by
      rcases eq_or_lt_of_le (hp x) with h0 | hpos; · simp [← h0, hc.le]
      have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (one_div_pos.mpr (mul_pos hc hpos))) hpos.le
      rw [one_div, Real.log_inv, Real.log_mul hc.ne' hpos.ne', ← one_div] at hmul
      linarith [show p x * (1 / ((Fintype.card X : ℝ) * p x) - 1) = 1 / (Fintype.card X : ℝ) - p x
        by field_simp [hc.ne', hpos.ne']]).trans_eq (by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hsum, one_mul, mul_one_div_cancel hc.ne',
        add_sub_cancel_right])
  have hdiv := div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
  rwa [show (∑ x : X, (-p x * Real.log (p x))) / Real.log 2 = shannonEntropyBits p by
    rw [shannonEntropyBits, ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.logb]; ring, ← Real.logb] at hdiv
/-- Linear lower bound $p \le h_2(p)$ on `binaryEntropyBits` for $p \in [0, 1 / 2]$. -/
lemma self_le_binaryEntropyBits_of_le_half {p : ℝ} (hp0 : 0 ≤ p) (hph : p ≤ 1 / 2) :
    p ≤ binaryEntropyBits p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos; · simp [binaryEntropyBits]
  have hlogp : Real.logb 2 p ≤ -1 := by
    have h1 := Real.log_le_log hp_pos hph; rw [one_div, Real.log_inv] at h1
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]; linarith
  have h2 : (1 - p) * Real.logb 2 (1 - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith)
    (Real.logb_nonpos one_lt_two (by linarith) (by linarith)); rw [binaryEntropyBits]; nlinarith
/-- Exact binary/conditional entropy chain rule $H_2(p) = h_2(\hat{p}) + \hat{p} H_2(q)$. -/
theorem full_level_entropy_eq_binary_add_cond {α : ℕ} {p : Fin (α + 2) → ℝ}
    (hp : ∀ j : Fin (α + 2), 0 ≤ p j) (hsum : (∑ j : Fin (α + 2), p j) = 1) :
    let pHat : ℝ := 1 - p 0
    shannonEntropyBits p = binaryEntropyBits pHat + pHat * shannonEntropyBits
      (fun k : Fin (α + 1) ↦ if pHat = 0 then 0 else p k.succ / pHat) := by
  dsimp only; have hsum_succ : (∑ k : Fin (α + 1), p k.succ) = 1 - p 0 := by
    rw [Fin.sum_univ_succ] at hsum; linarith
  by_cases hpHat : 1 - p 0 = 0
  · have hz : ∀ k : Fin (α + 1), p k.succ = 0 := fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      hp i.succ).mp (hsum_succ.trans hpHat) k (by simp)
    rw [shannonEntropyBits, Fin.sum_univ_succ, hpHat, show p 0 = 1 by linarith]
    simp [binaryEntropyBits, hz]
  · have hpHat_pos := lt_of_le_of_ne (hsum_succ ▸ Finset.sum_nonneg fun k _ ↦ hp k.succ)
      (Ne.symm hpHat)
    have hterm : ∀ k : Fin (α + 1), p k.succ * Real.logb 2 (p k.succ) = p k.succ * Real.logb 2
        (1 - p 0) + (1 - p 0) * ((p k.succ / (1 - p 0)) * Real.logb 2 (p k.succ / (1 - p 0))) :=
      fun k ↦ by
        rcases eq_or_lt_of_le (hp k.succ) with hk0 | hk_pos; · simp [← hk0]
        have hlog : Real.logb 2 (p k.succ) =
            Real.logb 2 (1 - p 0) + Real.logb 2 (p k.succ / (1 - p 0)) := by
          conv_lhs => rw [← mul_div_cancel₀ (p k.succ) hpHat]
          rw [Real.logb, Real.log_mul hpHat (div_pos hk_pos hpHat_pos).ne', add_div, ← Real.logb,
            ← Real.logb]
        rw [hlog, mul_add]; congr 1; field_simp [hpHat]
    simp_rw [ite_eq_right_iff.mpr fun h : 1 - p 0 = 0 ↦ (hpHat h).elim]
    rw [shannonEntropyBits, Fin.sum_univ_succ, Finset.sum_congr rfl fun k _ ↦ hterm k,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_succ, shannonEntropyBits,
      binaryEntropyBits, show 1 - (1 - p 0) = p 0 by ring]; ring
/-- Bridge between `InformationTheory.pmfEntropyBase 2 p` and `shannonEntropyBits`. -/
theorem pmfEntropyBase_two_eq_shannonEntropyBits {X : Type*} [Fintype X] (p : PMF X) :
    InformationTheory.pmfEntropyBase 2 p = shannonEntropyBits (fun x ↦ (p x).toReal) := by
  rw [InformationTheory.pmfEntropyBase_def, shannonEntropyBits, ← Finset.sum_neg_distrib,
    Finset.sum_div]; exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Real.negMulLog_def, Nat.cast_ofNat, Real.logb]; ring
/-- Cover–Thomas binary prefix-free code existence for any `PMF X`: $L(p, |c|) \le H_2(p) + 1$. -/
theorem exists_binary_isPrefixFreeCode_le_entropy_add_one {X : Type*} [Fintype X] (p : PMF X) :
    ∃ c : X → List Bool, InformationTheory.IsPrefixFreeCode c ∧
      InformationTheory.expectedCodeLength p (fun x ↦ (c x).length) ≤
        InformationTheory.pmfEntropyBase 2 p + 1 := by
  classical
  let S : Finset X := Finset.univ.filter fun x : X ↦ p x ≠ 0
  obtain ⟨x_supp, hx_supp⟩ := p.support_nonempty; by_cases hfull : S = Finset.univ
  · obtain ⟨c, hpf, _, _, hlt⟩ := InformationTheory.exists_isPrefixFreeCode_shannon_bounds
      (A := Bool) (by simp) fun x ↦ (Finset.mem_filter.mp (show x ∈ S by simp [hfull])).2
    exact ⟨c, hpf, (Fintype.card_bool ▸ hlt).le⟩
  · let T : Finset X := Finset.univ \ S; have hT_pos : 0 < (T.card : ℝ) := Nat.cast_pos.mpr
      (Finset.sdiff_nonempty.mpr fun hs ↦ hfull (Finset.Subset.antisymm (Finset.subset_univ S)
      hs)).card_pos
    let ℓ₀ : X → ℕ := InformationTheory.shannonCodeLength 2 p; have hlog2 := Real.log_pos one_lt_two
    have hℓ₀ : ∀ x ∈ S, ℓ₀ x = ⌈-Real.log (p x).toReal / Real.log 2⌉₊ := fun x hxS ↦ by
      simpa [ℓ₀, Nat.cast_ofNat] using
        InformationTheory.shannonCodeLength_of_ne_zero 2 (Finset.mem_filter.mp hxS).2
    have hpow : ∀ x ∈ S, (1 / 2 : ℝ) ^ ℓ₀ x ≤ (p x).toReal := fun x hxS ↦ by
      rw [hℓ₀ x hxS]; set k := ⌈-Real.log (p x).toReal / Real.log 2⌉₊
      have hexp := Real.exp_le_exp.mpr (show -(k : ℝ) * Real.log 2 ≤ Real.log (p x).toReal by
        linarith [(div_le_iff₀ hlog2).mp (Nat.le_ceil (-Real.log (p x).toReal / Real.log 2))])
      rwa [Real.exp_log (ENNReal.toReal_pos (Finset.mem_filter.mp hxS).2 (p.apply_ne_top x)),
        show Real.exp (-(k : ℝ) * Real.log 2) = (1 / 2 : ℝ) ^ k by rw [← Real.exp_log (pow_pos
          (by norm_num : (0 : ℝ) < 1 / 2) k), Real.log_pow, one_div, Real.log_inv]; congr 1; ring]
        at hexp
    have hsum_eq_S : ∀ f : X → ℝ, (∀ x ∉ S, f x = 0) → (∑ x : X, f x) = ∑ x ∈ S, f x :=
      fun f hf ↦ (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hf x hx).symm
    have hsum_S : (∑ x ∈ S, (p x).toReal) = 1 := (hsum_eq_S _ fun x hx ↦ by
      simp [show p x = 0 by simpa [S] using hx]).symm.trans p.sum_toReal_eq_one
    have hcode_of_lt : ∀ ℓS : X → ℕ, (∑ x ∈ S, (1 / 2 : ℝ) ^ ℓS x) < 1 → ∃ c : X → List Bool,
        InformationTheory.IsPrefixFreeCode c ∧ InformationTheory.expectedCodeLength p
          (fun x ↦ (c x).length) = ∑ x ∈ S, (p x).toReal * (ℓS x : ℝ) := fun ℓS hltS ↦ by
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hltS) hT_pos) (by norm_num :
        (1 / 2 : ℝ) < 1); let ℓ : X → ℕ := fun x ↦ if x ∈ S then ℓS x else N
      obtain ⟨c, hpf, hlen⟩ := InformationTheory.exists_isPrefixFreeCode_of_sum_le_one ℓ (by
        rw [Fintype.card_bool, Nat.cast_ofNat, ← Finset.sum_sdiff (Finset.subset_univ S)]
        have h1 : (∑ x ∈ S, (1 / 2 : ℝ) ^ ℓ x) = ∑ x ∈ S, (1 / 2 : ℝ) ^ ℓS x := Finset.sum_congr
          rfl fun x hx ↦ by simp [ℓ, hx]
        have h2 : (∑ x ∈ T, (1 / 2 : ℝ) ^ ℓ x) = (T.card : ℝ) * (1 / 2 : ℝ) ^ N := by
          rw [Finset.sum_congr (g := fun _ ↦ (1 / 2 : ℝ) ^ N) rfl fun x hx ↦ by
            simp [ℓ, (Finset.mem_sdiff.mp hx).2], Finset.sum_const, nsmul_eq_mul]
        linarith [(lt_div_iff₀ hT_pos).mp hN])
      refine ⟨c, hpf, ?_⟩; rw [funext hlen, InformationTheory.expectedCodeLength_def, hsum_eq_S _
        fun x hx ↦ by simp [show p x = 0 by simpa [S] using hx]]
      exact Finset.sum_congr rfl fun x hx ↦ by simp [ℓ, hx]
    have hent_S : InformationTheory.pmfEntropyBase 2 p = (∑ x ∈ S, Real.negMulLog (p x).toReal) /
        Real.log 2 := by rw [InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat, hsum_eq_S _ fun x
        hx ↦ by simp [show p x = 0 by simpa [S] using hx]]
    rcases lt_or_eq_of_le ((Finset.sum_le_sum hpow).trans_eq hsum_S) with hlt | heq
    · obtain ⟨c, hpf, hexp⟩ := hcode_of_lt ℓ₀ hlt; refine ⟨c, hpf, hexp.trans_le (hent_S ▸
        (Finset.sum_le_sum (g := fun x ↦ (p x).toReal * (-Real.log (p x).toReal / Real.log 2 + 1))
        fun x hxS ↦ ?_).trans_eq ?_)⟩
      · have hpx := ENNReal.toReal_pos (Finset.mem_filter.mp hxS).2 (p.apply_ne_top x)
        rw [hℓ₀ x hxS]; exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_nonneg
          (neg_nonneg.mpr (Real.log_nonpos hpx.le (ENNReal.toReal_mono ENNReal.one_ne_top
            (p.coe_le_one x)))) hlog2.le)).le hpx.le
      · rw [Finset.sum_congr rfl (fun x _ ↦ show (p x).toReal * (-Real.log (p x).toReal /
          Real.log 2 + 1) = Real.negMulLog (p x).toReal / Real.log 2 + (p x).toReal by
            rw [Real.negMulLog_def]; dsimp only; ring), Finset.sum_add_distrib, ← Finset.sum_div,
          hsum_S]
    · have hdy : ∀ x ∈ S, (1 / 2 : ℝ) ^ ℓ₀ x = (p x).toReal :=
        (Finset.sum_eq_sum_iff_of_le hpow).mp (heq.trans hsum_S.symm)
      have hent_dy : (∑ x ∈ S, (p x).toReal * (ℓ₀ x : ℝ)) = InformationTheory.pmfEntropyBase 2 p :=
        by
          rw [hent_S, Finset.sum_div]; refine Finset.sum_congr rfl fun x hxS ↦ ?_
          rw [← hdy x hxS, Real.negMulLog_def]; dsimp only; rw [Real.log_pow, one_div, Real.log_inv]
          field_simp [hlog2.ne']
      have hx₀S : x_supp ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_supp⟩
      have hK₁ : (∑ x ∈ S, (1 / 2 : ℝ) ^ (if x = x_supp then ℓ₀ x_supp + 1 else ℓ₀ x)) < 1 := by
        rw [← Finset.add_sum_erase _ _ hx₀S, ite_eq_left rfl, pow_succ, Finset.sum_congr rfl fun x
          hx ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hx)]]
        linarith [heq, Finset.add_sum_erase S (fun x ↦ (1 / 2 : ℝ) ^ ℓ₀ x) hx₀S,
          pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (ℓ₀ x_supp)]
      obtain ⟨c, hpf, hexp⟩ := hcode_of_lt _ hK₁
      have hsplit : (∑ x ∈ S, (p x).toReal * ((if x = x_supp then ℓ₀ x_supp + 1 else ℓ₀ x : ℕ) :
          ℝ)) = (∑ x ∈ S, (p x).toReal * (ℓ₀ x : ℝ)) + (p x_supp).toReal := by
        rw [← Finset.add_sum_erase _ _ hx₀S, ite_eq_left rfl, Nat.cast_add, Nat.cast_one,
          Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hx)],
          ← Finset.add_sum_erase S (fun x ↦ (p x).toReal * (ℓ₀ x : ℝ)) hx₀S]; ring
      have hp1 : (p x_supp).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x_supp)
      exact ⟨c, hpf, by linarith⟩
end BinaryPrefixFreeCoding
/-! ### 3. Concrete `List Bool` Encoders and Lossless Decoders for Main and Alternative Protocols -/
section ConcreteProtocols
/-- Prefix-free stream symbol decoder: finds the unique symbol whose codeword prefixes `bits`. -/
def decodePrefixFree {X : Type*} [Fintype X] [Nonempty X] (c : X → List Bool)
    (bits : List Bool) : X × List Bool := by
  classical exact if h : (Finset.univ.filter fun x : X ↦ c x <+: bits).Nonempty then
    (h.choose, bits.drop (c h.choose).length) else (Classical.arbitrary X, bits)
/-- Exact stream-decoding theorem for any `InformationTheory.IsPrefixFreeCode`. -/
theorem decodePrefixFree_append {X : Type*} [Fintype X] [Nonempty X] {c : X → List Bool}
    (hc : InformationTheory.IsPrefixFreeCode c) (x : X) (rest : List Bool) :
    decodePrefixFree c (c x ++ rest) = (x, rest) := by
  classical
  have hne : (Finset.univ.filter fun y : X ↦ c y <+: c x ++ rest).Nonempty := ⟨x,
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨rest, rfl⟩⟩⟩
  rw [decodePrefixFree, dite_eq_left hne]
  rcases (Finset.mem_filter.mp hne.choose_spec).2 with ⟨_, ht⟩
  have hy : hne.choose = x := (List.append_eq_append_iff.mp ht).elim (fun ⟨s, h1, _⟩ ↦
    InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hc _ x ⟨s, h1.symm⟩) fun ⟨s, h1, _⟩ ↦
    (InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hc x _ ⟨s, h1.symm⟩).symm
  simp [hy]
/-- Concatenates per-coordinate bit lists across `Fin n` in index order. -/
def encodeSeq : ∀ {n : ℕ}, (Fin n → List Bool) → List Bool
  | 0, _ => [] | _ + 1, f => f 0 ++ encodeSeq (fun i ↦ f i.succ)
private lemma length_encodeSeq : ∀ {n : ℕ} (f : Fin n → List Bool),
    (encodeSeq f).length = ∑ i : Fin n, (f i).length
  | 0, _ => by simp [encodeSeq]
  | _ + 1, f => by rw [encodeSeq, List.length_append, length_encodeSeq, Fin.sum_univ_succ]
/-- Sequentially decodes `n` real coordinates from a bit stream using coordinate stream decoders. -/
def decodeSeq : ∀ n, (Fin n → List Bool → ℝ × List Bool) → List Bool → (Fin n → ℝ) × List Bool
  | 0, _, bits => (Fin.elim0, bits)
  | n + 1, dec, bits => let s0 := dec 0 bits; let sR := decodeSeq n (fun i ↦ dec i.succ) s0.2
      (Fin.cons s0.1 sR.1, sR.2)
private lemma decodeSeq_encodeSeq : ∀ {n : ℕ} {enc : Fin n → List Bool} {dec : Fin n → List Bool →
    ℝ × List Bool} (target : Fin n → ℝ) (_h : ∀ i rest, dec i (enc i ++ rest) = (target i, rest))
    (rest : List Bool), decodeSeq n dec (encodeSeq enc ++ rest) = (target, rest)
  | 0, _, _, _, _, _ => Prod.ext (funext fun x ↦ x.elim0) rfl
  | _ + 1, enc, dec, target, h, rest => by
      rw [encodeSeq, List.append_assoc, decodeSeq, h 0 (encodeSeq (fun i ↦ enc i.succ) ++ rest),
        decodeSeq_encodeSeq (fun i ↦ target i.succ) (fun i r ↦ h i.succ r) rest]
      exact Prod.ext (Fin.cons_self_tail target) rfl
private lemma sign_bit_reconstruct {x : ℝ} (hne : x ≠ 0) :
    (if decide (0 ≤ x) then (1 : ℝ) else -1) = signReal x := by
  rcases lt_trichotomy 0 x with h | h | h; exacts [by simp [signReal_def, h, h.le],
    (hne h.symm).elim, by simp [signReal_def, not_lt.mpr h.le, not_le.mpr h, h]]
section ProtocolDefs
variable {d M : ℕ} (S : LayerQuantScheme d M)
/-- Any rounding with `layerQuantProb ≠ 0` sets `ε i = false` whenever `v i = 0`. -/
lemma valid_rounding_of_layerQuantProb_ne_zero (q : ℝ) (v : Fin d → ℝ) {ε : Fin d → Bool}
    (hprob : layerQuantProb S q v ε ≠ 0) : ∀ i : Fin d, v i = 0 → ε i = false :=
  fun i hvi ↦ by_contra fun htrue ↦ by
    have hεi : ε i = true := by cases h : ε i <;> simp_all
    have hqp0 : (S.seq (S.layerOf i)).quantProb (normCoord q v i) (ε i) = 0 := by
      rw [hεi, QuantLevelSeq.quantProb_true, show normCoord q v i = 0 by simp [hvi],
        QuantLevelSeq.relDist_def, (S.seq (S.layerOf i)).binIndex_eq_zero_of_lt_level_one le_rfl
        ((S.seq (S.layerOf i)).level_succ_pos 0), Fin.castSucc_zero,
        (S.seq (S.layerOf i)).level_zero, sub_self, zero_div]
    exact hprob (layerQuantProb_def S q v ε ▸ Finset.prod_eq_zero (Finset.mem_univ i) hqp0)
private lemma coord_ne_zero_of_quantVal_ne_zero (q : ℝ) {v : Fin d → ℝ} {ε : Fin d → Bool}
    (hε : ∀ i : Fin d, v i = 0 → ε i = false) {i : Fin d}
    (hqv : (S.seq (S.layerOf i)).quantVal (normCoord q v i) (ε i) ≠ 0) : v i ≠ 0 := fun hv ↦
  hqv (by rw [hε i hv, QuantLevelSeq.quantVal_false, show normCoord q v i = 0 by simp [hv], (S.seq
    (S.layerOf i)).binIndex_eq_zero_of_lt_level_one le_rfl ((S.seq (S.layerOf i)).level_succ_pos 0),
    Fin.castSucc_zero, (S.seq (S.layerOf i)).level_zero])
/-- Main Protocol encoder: `Cq`-bit norm, per-coord nonzero bit, sign, and $\Psi^{m(i)}$ code. -/
def encodeMainProtocol (q : ℝ) (encNorm : ℝ → List Bool)
    (Ψ : ∀ m : Fin M, Fin (S.numLevels m + 1) → List Bool) (v : Fin d → ℝ)
    (ε : Fin d → Bool) : List Bool := encNorm (vecLpNorm q v) ++ encodeSeq fun i : Fin d ↦
  let L := S.seq (S.layerOf i); let u := normCoord q v i; if L.quantVal u (ε i) = 0 then [false]
  else [true, decide (0 ≤ v i)] ++ Ψ (S.layerOf i) (L.activeLevelIdx u (ε i))
/-- Main Protocol decoder: reads the `Cq`-bit norm and decodes coordinate flags, signs, levels. -/
def decodeMainProtocol (Cq : ℕ) (decNorm : List Bool → ℝ) (Ψ : ∀ m : Fin M, Fin (S.numLevels m + 1)
    → List Bool) (bits : List Bool) : Fin d → ℝ := (decodeSeq d (fun i stream ↦ match stream with
  | false :: rest => (0, rest)
  | true :: sgn :: rest => let dI := decodePrefixFree (Ψ (S.layerOf i)) rest
      (decNorm (bits.take Cq) * (if sgn then 1 else -1) * (S.seq (S.layerOf i)).level dI.1.succ,
        dI.2)
  | _ => (0, [])) (bits.drop Cq)).1
/-- Exact bit-length formula for `encodeMainProtocol`. -/
theorem length_encodeMainProtocol (q : ℝ) {Cq : ℕ} {encNorm : ℝ → List Bool} (hlen : ∀ r,
    (encNorm r).length = Cq) (Ψ : ∀ m : Fin M, Fin (S.numLevels m + 1) → List Bool) (v : Fin d → ℝ)
    (ε : Fin d → Bool) : (encodeMainProtocol S q encNorm Ψ v ε).length = Cq + ∑ i : Fin d, (1 +
      if (S.seq (S.layerOf i)).quantVal (normCoord q v i) (ε i) ≠ 0 then 1 + (Ψ (S.layerOf i)
        ((S.seq (S.layerOf i)).activeLevelIdx (normCoord q v i) (ε i))).length else 0) := by
  rw [encodeMainProtocol, List.length_append, hlen, length_encodeSeq]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only
  by_cases h0 : (S.seq (S.layerOf i)).quantVal (normCoord q v i) (ε i) = 0
  · simp only [h0, ite_true, ne_eq, not_true_eq_false, ite_false, List.length_singleton, add_zero]
  · simp only [h0, ite_false, ne_eq, not_false_eq_true, ite_true, List.cons_append,
      List.nil_append, List.length_cons]; omega
/-- Lossless round-trip theorem for `encodeMainProtocol` / `decodeMainProtocol`. -/
theorem decodeMainProtocol_encodeMainProtocol (q : ℝ) {Cq : ℕ} {encNorm : ℝ → List Bool}
    {decNorm : List Bool → ℝ} (v : Fin d → ℝ) (hdec : decNorm (encNorm (vecLpNorm q v)) =
      vecLpNorm q v) (hlen : ∀ r : ℝ, (encNorm r).length = Cq) {Ψ : ∀ m : Fin M, Fin
      (S.numLevels m + 1) → List Bool} (hΨ : ∀ m, InformationTheory.IsPrefixFreeCode (Ψ m))
    {ε : Fin d → Bool} (hε : ∀ i : Fin d, v i = 0 → ε i = false) : decodeMainProtocol S Cq decNorm
      Ψ (encodeMainProtocol S q encNorm Ψ v ε) = layerQuantVec S q v ε := by
  rw [decodeMainProtocol, encodeMainProtocol]
  simp only [← hlen (vecLpNorm q v), List.take_left, List.drop_left, hdec]
  rw [← List.append_nil (encodeSeq _), decodeSeq_encodeSeq (layerQuantVec S q v ε)]; intro i rest
  by_cases h0 : (S.seq (S.layerOf i)).quantVal (normCoord q v i) (ε i) = 0
  · simp only [h0, ite_true, List.cons_append, List.nil_append, layerQuantVec_apply, mul_zero]
  · simp only [h0, ite_false, List.cons_append, List.nil_append, decodePrefixFree_append
      (hΨ (S.layerOf i)), sign_bit_reconstruct (coord_ne_zero_of_quantVal_ne_zero S q hε h0),
      (S.seq (S.layerOf i)).level_quantLevelIdx,
      (S.seq (S.layerOf i)).succ_activeLevelIdx_of_ne_zero h0, layerQuantVec_apply]
/-- Alternative Protocol encoder: `Cq`-bit norm and global `(m, j)` prefix-free codebook. -/
def encodeAltProtocol (q : ℝ) (encNorm : ℝ → List Bool)
    (Ψfull : (Σ m : Fin M, Fin (S.numLevels m + 2)) → List Bool) (v : Fin d → ℝ)
    (ε : Fin d → Bool) : List Bool := encNorm (vecLpNorm q v) ++ encodeSeq fun i : Fin d ↦
  let m := S.layerOf i; let j := (S.seq m).quantLevelIdx (normCoord q v i) (ε i)
  Ψfull ⟨m, j⟩ ++ if j = 0 then [] else [decide (0 ≤ v i)]
/-- Alternative Protocol decoder: decodes `(m, j)` globally without knowing `S.layerOf i`. -/
def decodeAltProtocol (Cq : ℕ) (decNorm : List Bool → ℝ)
    (Ψfull : (Σ m : Fin M, Fin (S.numLevels m + 2)) → List Bool) (bits : List Bool) : Fin d → ℝ :=
  if hd : 0 < d then
    let _ : Nonempty (Σ m : Fin M, Fin (S.numLevels m + 2)) := ⟨⟨S.layerOf ⟨0, hd⟩, 0⟩⟩
    let r := decNorm (bits.take Cq)
    (decodeSeq d (fun _ stream ↦ let decJ := decodePrefixFree Ψfull stream
      if decJ.1.2 = 0 then (0, decJ.2) else match decJ.2 with
        | sgn :: r' => (r * (if sgn then 1 else -1) * (S.seq decJ.1.1).level decJ.1.2, r')
        | [] => (0, [])) (bits.drop Cq)).1
  else fun i ↦ (hd (Fin.pos i)).elim
/-- Exact bit-length formula for `encodeAltProtocol`. -/
theorem length_encodeAltProtocol (q : ℝ) {Cq : ℕ} {encNorm : ℝ → List Bool} (hlen : ∀ r,
    (encNorm r).length = Cq) (Ψfull : (Σ m : Fin M, Fin (S.numLevels m + 2)) → List Bool)
    (v : Fin d → ℝ) (ε : Fin d → Bool) : (encodeAltProtocol S q encNorm Ψfull v ε).length = Cq +
      ∑ i : Fin d, ((Ψfull ⟨S.layerOf i, (S.seq (S.layerOf i)).quantLevelIdx (normCoord q v i)
        (ε i)⟩).length + if (S.seq (S.layerOf i)).quantVal (normCoord q v i) (ε i) ≠ 0 then 1
        else 0) := by
  rw [encodeAltProtocol, List.length_append, hlen, length_encodeSeq]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only; rw [List.length_append]; congr 1
  by_cases h0 : (S.seq (S.layerOf i)).quantVal (normCoord q v i) (ε i) = 0
  · simp only [((S.seq (S.layerOf i)).quantLevelIdx_eq_zero_iff _ _).mpr h0, h0, ite_true, ne_eq,
      not_true_eq_false, ite_false, List.length_nil]
  · simp only [mt ((S.seq (S.layerOf i)).quantLevelIdx_eq_zero_iff _ _).mp h0, h0, ite_false, ne_eq,
      not_false_eq_true, ite_true, List.length_singleton]
/-- Lossless round-trip theorem for `encodeAltProtocol` / `decodeAltProtocol`. -/
theorem decodeAltProtocol_encodeAltProtocol (q : ℝ) {Cq : ℕ} {encNorm : ℝ → List Bool}
    {decNorm : List Bool → ℝ} (v : Fin d → ℝ) (hdec : decNorm (encNorm (vecLpNorm q v)) =
      vecLpNorm q v) (hlen : ∀ r : ℝ, (encNorm r).length = Cq) {Ψfull : (Σ m : Fin M, Fin
      (S.numLevels m + 2)) → List Bool} (hΨ : InformationTheory.IsPrefixFreeCode Ψfull)
    {ε : Fin d → Bool} (hε : ∀ i : Fin d, v i = 0 → ε i = false) : decodeAltProtocol S Cq decNorm
      Ψfull (encodeAltProtocol S q encNorm Ψfull v ε) = layerQuantVec S q v ε := by
  by_cases hd : 0 < d
  · let _ : Nonempty (Σ m : Fin M, Fin (S.numLevels m + 2)) := ⟨⟨S.layerOf ⟨0, hd⟩, 0⟩⟩
    rw [decodeAltProtocol, dite_eq_left hd, encodeAltProtocol]
    simp only [← hlen (vecLpNorm q v), List.take_left, List.drop_left, hdec]
    rw [← List.append_nil (encodeSeq _), decodeSeq_encodeSeq (layerQuantVec S q v ε)]
    intro i rest; rw [List.append_assoc]
    have hdec' := decodePrefixFree_append hΨ ⟨S.layerOf i, (S.seq (S.layerOf i)).quantLevelIdx
      (normCoord q v i) (ε i)⟩ ((if (S.seq (S.layerOf i)).quantLevelIdx (normCoord q v i)
      (ε i) = 0 then [] else [decide (0 ≤ v i)]) ++ rest)
    change (fun p : (Σ m : Fin M, Fin (S.numLevels m + 2)) × List Bool ↦ if p.1.2 = 0 then
      (0, p.2) else match p.2 with | sgn :: r' => (vecLpNorm q v * (if sgn then 1 else -1) *
      (S.seq p.1.1).level p.1.2, r') | [] => (0, [])) (decodePrefixFree Ψfull _) = _
    rw [hdec']; dsimp only
    by_cases hj0 : (S.seq (S.layerOf i)).quantLevelIdx (normCoord q v i) (ε i) = 0
    · simp only [hj0, ite_true, List.nil_append, layerQuantVec_apply,
        ((S.seq (S.layerOf i)).quantLevelIdx_eq_zero_iff _ _).mp hj0, mul_zero]
    · have hqv := mt ((S.seq (S.layerOf i)).quantLevelIdx_eq_zero_iff _ _).mpr hj0
      simp only [hj0, ite_false, List.cons_append, List.nil_append, sign_bit_reconstruct
          (coord_ne_zero_of_quantVal_ne_zero S q hε hqv), (S.seq (S.layerOf i)).level_quantLevelIdx,
        layerQuantVec_apply]
  · ext i; exact (hd (Fin.pos i)).elim
/-- Non-vacuity witness for `decodeMainProtocol_encodeMainProtocol` and
`decodeAltProtocol_encodeAltProtocol` at $C_q = 32$ and $v = (1, 0) \ne 0$. -/
theorem protocol_roundTrip_witness :
    let S : LayerQuantScheme 2 1 := ⟨fun _ ↦ 1, fun _ ↦ ⟨![0, 1 / 2, 1], rfl, rfl,
      by intro i j h; fin_cases i <;> fin_cases j <;> simp_all; norm_num⟩, fun _ ↦ 0⟩
    let encNorm : ℝ → List Bool := fun r ↦ List.replicate 32 (decide (r = 1))
    let decNorm : List Bool → ℝ := fun bs ↦ if bs = List.replicate 32 true then 1 else 0
    let Ψ : ∀ m : Fin 1, Fin (S.numLevels m + 1) → List Bool := fun _ k ↦
      if k = 0 then [false] else [true]
    let Ψfull : (Σ m : Fin 1, Fin (S.numLevels m + 2)) → List Bool := fun mj ↦
      [decide (mj.2.val / 2 = 1), decide (mj.2.val % 2 = 1)]
    let v : Fin 2 → ℝ := ![1, 0]; let ε : Fin 2 → Bool := ![true, false]
    v ≠ 0 ∧ (∀ r : ℝ, (encNorm r).length = 32) ∧ decNorm (encNorm (vecLpNorm 2 v)) = vecLpNorm 2 v ∧
      (∀ m : Fin 1, InformationTheory.IsPrefixFreeCode (Ψ m)) ∧ InformationTheory.IsPrefixFreeCode
      Ψfull ∧ (∀ i : Fin 2, v i = 0 → ε i = false) ∧
      decodeMainProtocol S 32 decNorm Ψ (encodeMainProtocol S 2 encNorm Ψ v ε) = v ∧
      decodeAltProtocol S 32 decNorm Ψfull (encodeAltProtocol S 2 encNorm Ψfull v ε) = v := by
  intro S encNorm decNorm Ψ Ψfull v ε
  have hv_norm : vecLpNorm 2 v = 1 := by
    nlinarith [vecLpNorm_nonneg 2 v, show vecLpNorm 2 v ^ 2 = 1 by
      rw [vecLpNorm_two_sq, Fin.sum_univ_two]; simp [v]]
  have hlen : ∀ r, (encNorm r).length = 32 := fun r ↦ by simp [encNorm]
  have hdec : decNorm (encNorm (vecLpNorm 2 v)) = vecLpNorm 2 v := by
    rw [hv_norm]; simp [encNorm, decNorm]
  have hΨ : ∀ m, InformationTheory.IsPrefixFreeCode (Ψ m) := fun _ ↦
    InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun k₁ k₂ h ↦ by
      dsimp [S, Ψ] at k₁ k₂ h; fin_cases k₁ <;> fin_cases k₂ <;> simp_all
  have hΨf : InformationTheory.IsPrefixFreeCode Ψfull :=
    InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ h ↦ by
      dsimp [S, Ψfull] at j₁ j₂ h; rw [Subsingleton.elim m₁ m₂] at h ⊢
      fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  have hε : ∀ i, v i = 0 → ε i = false := fun i hi ↦ by fin_cases i <;> simp_all [v, ε]
  have hq : layerQuantVec S 2 v ε = v := by
    ext i; fin_cases i
    · change layerQuantVec S 2 v ε 0 = v 0
      have hbin : (S.seq 0).binIndex 1 = 1 := (((S.seq 0).mem_binInterval_iff 1).mp (by
        rw [QuantLevelSeq.binInterval, ite_eq_right (by decide)]; dsimp [S]; norm_num)).2
      rw [layerQuantVec_apply, hv_norm, show normCoord 2 v 0 = 1 by
        rw [normCoord_apply, hv_norm]; simp [v], show S.layerOf 0 = 0 from rfl,
        show ε 0 = true from rfl, QuantLevelSeq.quantVal_true, hbin]; simp [v, S, signReal_def]
    · simp [layerQuantVec_apply, v, signReal_def]
  exact ⟨fun h ↦ by simpa [v] using congr_fun h 0, hlen, hdec, hΨ, hΨf, hε,
    (decodeMainProtocol_encodeMainProtocol S 2 v hdec hlen hΨ hε).trans hq,
    (decodeAltProtocol_encodeAltProtocol S 2 v hdec hlen hΨf hε).trans hq⟩
end ProtocolDefs
end ConcreteProtocols
/-! ### 4. Non-Asymptotic Expected Bit-Length Bounds and Protocol Dominance -/
section ExpectedBitLengthBounds
private lemma length_encodeMain_eq_levelIdx {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) {Cq : ℕ}
    {encNorm : ℝ → List Bool} (hlen : ∀ r : ℝ, (encNorm r).length = Cq)
    (Ψ : ∀ m : Fin M, Fin (S.numLevels m + 1) → List Bool) (v : Fin d → ℝ) (ε : Fin d → Bool) :
    ((encodeMainProtocol S q encNorm Ψ v ε).length : ℝ) = (Cq : ℝ) + ∑ i : Fin d,
      Fin.cases (motive := fun _ ↦ ℝ) (1 : ℝ) (fun k ↦ 2 + ((Ψ (S.layerOf i) k).length : ℝ))
        ((S.seq (S.layerOf i)).quantLevelIdx (normCoord q v i) (ε i)) := by
  rw [length_encodeMainProtocol S q hlen, Nat.cast_add, Nat.cast_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  set L := S.seq (S.layerOf i); set u := normCoord q v i; by_cases h0 : L.quantVal u (ε i) = 0
  · rw [(L.quantLevelIdx_eq_zero_iff u (ε i)).mpr h0]; simp [h0]
  · rw [← L.succ_activeLevelIdx_of_ne_zero h0]; simp [h0]; ring
private lemma length_encodeAlt_eq_levelIdx {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) {Cq : ℕ}
    {encNorm : ℝ → List Bool} (hlen : ∀ r : ℝ, (encNorm r).length = Cq)
    (Ψfull : (Σ m : Fin M, Fin (S.numLevels m + 2)) → List Bool) (v : Fin d → ℝ)
    (ε : Fin d → Bool) : ((encodeAltProtocol S q encNorm Ψfull v ε).length : ℝ) = (Cq : ℝ) +
      ∑ i : Fin d, (((Ψfull ⟨S.layerOf i, (S.seq (S.layerOf i)).quantLevelIdx (normCoord q v i)
        (ε i)⟩).length : ℝ) + if (S.seq (S.layerOf i)).quantLevelIdx (normCoord q v i) (ε i) = 0
        then 0 else 1) := by
  rw [length_encodeAltProtocol S q hlen, Nat.cast_add, Nat.cast_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h0 : (S.seq (S.layerOf i)).quantVal (normCoord q v i) (ε i) = 0
  · simp only [((S.seq (S.layerOf i)).quantLevelIdx_eq_zero_iff _ _).mpr h0, h0, ne_eq,
      not_true_eq_false, ite_false, ite_true, add_zero]
  · simp only [mt ((S.seq (S.layerOf i)).quantLevelIdx_eq_zero_iff _ _).mp h0, h0, ne_eq,
      not_false_eq_true, ite_true, ite_false, Nat.cast_add, Nat.cast_one]
private lemma exists_prefixFree_weighted_sum_le {X : Type*} [Fintype X] [DecidableEq X]
    {w : X → ℝ} (hw : ∀ x : X, 0 ≤ w x) (x₀ : X) :
    let W : ℝ := ∑ x : X, w x
    let q : X → ℝ := fun x ↦ if W = 0 then (if x = x₀ then 1 else 0) else w x / W
    ∃ c : X → List Bool, InformationTheory.IsPrefixFreeCode c ∧
      (∑ x : X, w x * ((c x).length : ℝ)) ≤ W * (shannonEntropyBits q + 1) := by
  intro W q; have hW : 0 ≤ W := Finset.sum_nonneg fun x _ ↦ hw x
  have hq : ∀ x, 0 ≤ q x := fun x ↦ by
    dsimp [q]; split_ifs; exacts [zero_le_one, le_rfl, div_nonneg (hw x) hW]
  have hq_sum : (∑ x, q x) = 1 := by
    dsimp [q]; by_cases h0 : W = 0; · simp [h0]
    · simp only [h0, ite_false, ← Finset.sum_div]; exact div_self h0
  have hw_eq : ∀ x, w x = W * q x := fun x ↦ by
    dsimp [q]; by_cases h0 : W = 0
    · simp [h0, (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hw y).mp h0 x (Finset.mem_univ x)]
    · simp only [h0, ite_false]; exact (mul_div_cancel₀ (w x) h0).symm
  let p : PMF X := ⟨fun x ↦ ENNReal.ofReal (q x), by rw [CompleteLattice.summable.hasSum_iff,
    tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hq x, hq_sum, ENNReal.ofReal_one]⟩
  obtain ⟨c, hpf, hle⟩ := exists_binary_isPrefixFreeCode_le_entropy_add_one p
  rw [InformationTheory.expectedCodeLength_def, pmfEntropyBase_two_eq_shannonEntropyBits] at hle
  simp_rw [show ∀ x, (p x).toReal = q x from fun x ↦ ENNReal.toReal_ofReal (hq x)] at hle
  exact ⟨c, hpf, by have hmul := mul_le_mul_of_nonneg_left hle hW; rwa [Finset.mul_sum,
    Finset.sum_congr rfl fun x _ ↦ by rw [← mul_assoc, ← hw_eq x]] at hmul⟩
private lemma measurable_binIndex_local {α : ℕ} (L : QuantLevelSeq α) : Measurable L.binIndex := by
  classical
  intro s _; rw [show L.binIndex ⁻¹' s = ⋃ k ∈ (Finset.univ.filter fun k : Fin (α + 1) ↦ k ∈ s),
    {u : ℝ | L.binIndex u = k} by ext u; simp]
  refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_; by_cases hk0 : k = 0
  · subst hk0; rw [show {u : ℝ | L.binIndex u = 0} = L.binInterval 0 ∪ (Set.Icc (0 : ℝ) 1)ᶜ by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_Icc,
        L.mem_binInterval_iff 0]; by_cases hu : 0 ≤ u ∧ u ≤ 1 <;> simp [QuantLevelSeq.binIndex_def,
        hu]]; exact (L.measurableSet_binInterval 0).union measurableSet_Icc.compl
  · rw [show {u : ℝ | L.binIndex u = k} = L.binInterval k by
      ext u; simp only [Set.mem_ofPred_eq, L.mem_binInterval_iff k]
      exact ⟨fun h ↦ ⟨by_contra fun hu ↦ hk0 (by simpa [QuantLevelSeq.binIndex_def, hu] using
        h.symm), h⟩, fun h ↦ h.2⟩]; exact L.measurableSet_binInterval k
private lemma measurable_coinBits_local : ∀ {d : ℕ} {X : Type*} [MeasurableSpace X]
    {p : X → Fin d → ℝ} (_hp : ∀ i : Fin d, Measurable fun x ↦ p x i),
    Measurable (fun xθ : X × CoinSpace d ↦ coinBits (p xθ.1) xθ.2)
  | 0, _, _, _, _ => measurable_of_subsingleton_codomain _
  | d + 1, X, _, p, hp => by
      have h1 : Measurable fun xθ : X × (CoinSpace d × ℝ) ↦ coinBits (Fin.init (p xθ.1)) xθ.2.1 :=
        (measurable_coinBits_local (fun i ↦ hp i.castSucc)).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have hlast : Measurable fun xθ : X × (CoinSpace d × ℝ) ↦ decide (xθ.2.2 ≤ p xθ.1
          (Fin.last d)) := by
        rw [show (fun xθ : X × (CoinSpace d × ℝ) ↦ decide (xθ.2.2 ≤ p xθ.1 (Fin.last d))) =
          fun xθ ↦ if xθ.2.2 ≤ p xθ.1 (Fin.last d) then true else false by
            ext xθ; by_cases h : xθ.2.2 ≤ p xθ.1 (Fin.last d) <;> simp [h]]
        exact Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd)
          ((hp (Fin.last d)).comp measurable_fst)) measurable_const measurable_const
      exact (measurable_of_countable fun qb : (Fin d → Bool) × Bool ↦
        Fin.snoc (α := fun _ : Fin (d + 1) ↦ Bool) qb.1 qb.2).comp (h1.prodMk hlast)
private lemma integral_coinMeasure_coinBits_real : ∀ {d : ℕ} {p : Fin d → ℝ}
    (_hp0 : ∀ i : Fin d, 0 ≤ p i) (_hp1 : ∀ i : Fin d, p i ≤ 1) (f : (Fin d → Bool) → ℝ),
    (∫ θ, f (coinBits p θ) ∂coinMeasure d) =
      ∑ ε : Fin d → Bool, (∏ i : Fin d, if ε i then p i else 1 - p i) * f ε
  | 0, _, _, _, f => by
      change (∫ _ : PUnit, f Fin.elim0 ∂Measure.dirac PUnit.unit) = _
      rw [integral_dirac, show (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} by ext ε; exact
        ⟨fun _ ↦ by simp [Subsingleton.elim ε Fin.elim0], fun _ ↦ Finset.mem_univ _⟩,
        Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  | d + 1, p, hp0, hp1, f => by
      have hint : Integrable (fun θ : CoinSpace d × ℝ ↦ f (coinBits p θ)) ((coinMeasure d).prod
          unitIocMeasure) := Integrable.of_bound ((measurable_of_countable f).comp
          ((measurable_coinBits_local (d := d + 1) (X := PUnit.{1}) (p := fun _ ↦ p)
          (fun _ ↦ measurable_const)).comp ((measurable_const : Measurable fun _ : CoinSpace
          (d + 1) ↦ PUnit.unit).prodMk measurable_id))).aestronglyMeasurable
          (∑ ε : Fin (d + 1) → Bool, |f ε|) (Filter.Eventually.of_forall fun θ ↦
          Finset.single_le_sum (f := fun ε ↦ |f ε|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _))
      have hunit : ∀ (r : ℝ) (_ : 0 ≤ r) (_ : r ≤ 1) (g : Bool → ℝ), (∫ u, g (decide (u ≤ r))
          ∂unitIocMeasure) = r * g true + (1 - r) * g false := fun r hr0 hr1 g ↦ by
        have hu : unitIocMeasure = Measure.restrict volume (Set.Ioc (0 : ℝ) 1) := rfl
        have hs : ∀ s, MeasurableSet s → unitIocMeasure.real s = (volume (s ∩ Set.Ioc 0 1)).toReal
          := fun s hms ↦ by rw [Measure.real, hu, Measure.restrict_apply hms]
        rw [show (fun u : ℝ ↦ g (decide (u ≤ r))) = fun u ↦ (Set.Iic r).indicator (fun _ ↦ g true)
            u + (Set.Ioi r).indicator (fun _ ↦ g false) u by ext u; by_cases hu' : u ≤ r <;> simp
            [hu', not_lt.mpr, not_le.mp], integral_add ((integrable_const _).indicator
            measurableSet_Iic) ((integrable_const _).indicator measurableSet_Ioi),
          integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
          setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hs _ measurableSet_Iic,
          hs _ measurableSet_Ioi, show Set.Iic r ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 r by ext u; exact
            ⟨fun ⟨a, b, _⟩ ↦ ⟨b, a⟩, fun ⟨a, b⟩ ↦ ⟨b, a, b.trans hr1⟩⟩, show Set.Ioi r ∩
            Set.Ioc (0 : ℝ) 1 = Set.Ioc r 1 by ext u; exact ⟨fun ⟨a, _, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦
            ⟨a, hr0.trans_lt a, b⟩⟩, Real.volume_Ioc, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hr0, ENNReal.toReal_ofReal (sub_nonneg.mpr hr1)]
      change (∫ θ : CoinSpace d × ℝ, f (coinBits p θ) ∂(coinMeasure d).prod unitIocMeasure) = _
      rw [integral_prod _ hint]; change (∫ θ₁ : CoinSpace d, ∫ u : ℝ, f (Fin.snoc (α := fun _ :
        Fin (d + 1) ↦ Bool) (coinBits (Fin.init p) θ₁) (decide (u ≤ p (Fin.last d))))
        ∂unitIocMeasure ∂coinMeasure d) = _
      simp_rw [fun θ₁ : CoinSpace d ↦ hunit (p (Fin.last d)) (hp0 (Fin.last d)) (hp1 (Fin.last d))
        (fun b ↦ f (Fin.snoc (α := fun _ : Fin (d + 1) ↦ Bool) (coinBits (Fin.init p) θ₁) b))]
      rw [integral_coinMeasure_coinBits_real (d := d) (p := Fin.init p) (fun i ↦ hp0 i.castSucc)
        (fun i ↦ hp1 i.castSucc) (fun ε₀ ↦ p (Fin.last d) * f (Fin.snoc (α := fun _ ↦ Bool) ε₀
          true) + (1 - p (Fin.last d)) * f (Fin.snoc (α := fun _ ↦ Bool) ε₀ false)),
        ← (Fin.snocEquiv (fun _ : Fin (d + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]; refine Finset.sum_congr rfl fun ε₀ _ ↦ ?_
      rw [Fintype.sum_bool, mul_add, ← mul_assoc, ← mul_assoc]
      congr 1 <;> · congr 1; simp [Fin.snocEquiv, Fin.prod_univ_castSucc, Fin.init]
/-- Threshold rounding bits on `CoinSpace d` for vector $v \in \mathbb{R}^d$. -/
def quantRoundingBits {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) (v : Fin d → ℝ)
    (θ : CoinSpace d) : Fin d → Bool :=
  coinBits (fun i : Fin d ↦ (S.seq (S.layerOf i)).relDist (normCoord q v i)) θ
private lemma integral_prod_of_levelIdx_len {d M : ℕ} (S : LayerQuantScheme d M) {q : ℝ}
    (hq : 0 < q) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {V : Ω → Fin d → ℝ} (hV : ∀ i : Fin d, Measurable fun ω ↦ V ω i) (Φ : Ω → (Fin d → Bool) → ℝ)
    (c : ℝ) (g : ∀ i : Fin d, Fin (S.numLevels (S.layerOf i) + 2) → ℝ)
    (hrew : ∀ ω ε, Φ ω ε = c + ∑ i : Fin d, g i ((S.seq (S.layerOf i)).quantLevelIdx
      (normCoord q (V ω) i) (ε i))) : (∫ ωθ, Φ ωθ.1 (quantRoundingBits S q (V ωθ.1) ωθ.2)
      ∂(μ.prod (coinMeasure d))) =
      ∫ ω, (∑ ε : Fin d → Bool, layerQuantProb S q (V ω) ε * Φ ω ε) ∂μ := by
  have hbits : Measurable (fun ωθ : Ω × CoinSpace d ↦ quantRoundingBits S q (V ωθ.1) ωθ.2) :=
    measurable_coinBits_local fun i ↦
      let L := S.seq (S.layerOf i)
      let fc := (measurable_of_countable fun j : Fin _ ↦ L.level j.castSucc).comp
        (measurable_binIndex_local L)
      ((measurable_id.sub fc).div (((measurable_of_countable fun j : Fin _ ↦ L.level j.succ).comp
        (measurable_binIndex_local L)).sub fc)).comp (measurable_normCoord_comp q hV i)
  have hΦ_meas : Measurable (fun ωθ : Ω × CoinSpace d ↦ Φ ωθ.1 (quantRoundingBits S q (V ωθ.1)
      ωθ.2)) := by
    rw [show (fun ωθ : Ω × CoinSpace d ↦ Φ ωθ.1 (quantRoundingBits S q (V ωθ.1) ωθ.2)) = fun ωθ ↦
        c + ∑ i : Fin d, g i (if quantRoundingBits S q (V ωθ.1) ωθ.2 i then ((S.seq
        (S.layerOf i)).binIndex (normCoord q (V ωθ.1) i)).succ else ((S.seq (S.layerOf i)).binIndex
        (normCoord q (V ωθ.1) i)).castSucc) by ext ωθ; exact hrew ωθ.1 _]
    exact measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_of_countable
      fun kb : Fin (S.numLevels (S.layerOf i) + 1) × Bool ↦ g i (if kb.2 then kb.1.succ else
      kb.1.castSucc)).comp ((((measurable_binIndex_local _).comp (measurable_normCoord_comp q hV
      i)).comp measurable_fst).prodMk ((measurable_pi_apply i).comp hbits)))
  rw [integral_prod _ (Integrable.of_bound hΦ_meas.aestronglyMeasurable (|c| + ∑ i : Fin d,
    ∑ j : Fin (S.numLevels (S.layerOf i) + 2), |g i j|) (Filter.Eventually.of_forall fun ωθ ↦ by
      rw [Real.norm_eq_abs, hrew ωθ.1 _]; exact (abs_add_le _ _).trans (add_le_add_right
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          Finset.single_le_sum (f := fun j ↦ |g i j|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ _))) _)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_); dsimp only [quantRoundingBits]
  rw [integral_coinMeasure_coinBits_real (fun i ↦ (S.seq (S.layerOf i)).relDist_nonneg
      (normCoord_nonneg q (V ω) i) (normCoord_le_one hq (V ω) i)) (fun i ↦ (S.seq
      (S.layerOf i)).relDist_le_one (normCoord_nonneg q (V ω) i) (normCoord_le_one hq (V ω) i))]
  exact Finset.sum_congr rfl fun ε _ ↦ by
    rw [show (∏ i : Fin d, if ε i then (S.seq (S.layerOf i)).relDist (normCoord q (V ω) i) else
      1 - (S.seq (S.layerOf i)).relDist (normCoord q (V ω) i)) = layerQuantProb S q (V ω) ε by
      rw [layerQuantProb_def]; exact Finset.prod_congr rfl fun i _ ↦ by cases ε i <;> simp]
section LayerStatsDefs
variable {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) {Ω : Type*} [MeasurableSpace Ω]
  (μ : Measure Ω) (V : Ω → Fin d → ℝ)
/-- Expected probability that coordinate $i$ quantizes to level $j$ under `V` on `(Ω, μ)`. -/
def coordLevelProb (i : Fin d) (j : Fin (S.numLevels (S.layerOf i) + 2)) : ℝ :=
  ∫ ω, (S.seq (S.layerOf i)).levelHitProb j (normCoord q (V ω) i) ∂μ
/-- Expected probability $\hat{p}_i = 1 - p_{i, 0}$ that coordinate $i$ is nonzero under `V`. -/
def coordNonzeroProb (i : Fin d) : ℝ := 1 - coordLevelProb S q μ V i 0
/-- Expected count of layer-$m$ coordinates hitting level $j \in \mathrm{Fin}(\alpha_m + 2)$. -/
def layerExpectedLevelCount (m : Fin M) (j : Fin (S.numLevels m + 2)) : ℝ :=
  ∑ i ∈ S.typeCoordFinset m, ∫ ω, (S.seq m).levelHitProb j (normCoord q (V ω) i) ∂μ
/-- Expected number of nonzero quantized coordinates in layer $m \in \mathrm{Fin}\ M$. -/
def layerExpectedNonzero (m : Fin M) : ℝ :=
  ∑ k : Fin (S.numLevels m + 1), layerExpectedLevelCount S q μ V m k.succ
/-- Layer-averaged level occurrence distribution $\hat{p}_j^m$ on $\mathrm{Fin}(\alpha_m + 2)$. -/
def layerLevelProb (m : Fin M) (j : Fin (S.numLevels m + 2)) : ℝ :=
  if (S.typeCoordFinset m).card = 0 then (if j = 0 then 1 else 0)
  else layerExpectedLevelCount S q μ V m j / ((S.typeCoordFinset m).card : ℝ)
/-- Layer-averaged nonzero quantization probability $1 - \hat{p}_0^m$. -/
def layerNonzeroProb (m : Fin M) : ℝ := 1 - layerLevelProb S q μ V m 0
/-- Conditional nonzero-level distribution $q_k^m$ on $\mathrm{Fin}(\alpha_m + 1)$ in layer $m$. -/
def condActiveLevelProb (m : Fin M) (k : Fin (S.numLevels m + 1)) : ℝ :=
  if layerExpectedNonzero S q μ V m = 0 then (if k = 0 then 1 else 0)
  else layerExpectedLevelCount S q μ V m k.succ / layerExpectedNonzero S q μ V m
/-- Shannon entropy in bits of the conditional nonzero-level distribution in layer $m$. -/
def condLevelEntropyBits (m : Fin M) : ℝ := shannonEntropyBits (condActiveLevelProb S q μ V m)
/-- Shannon entropy in bits of the full $(\alpha_m + 2)$-level distribution in layer $m$. -/
def fullLevelEntropyBits (m : Fin M) : ℝ := shannonEntropyBits (layerLevelProb S q μ V m)
/-- Layer-type proportion $\mu^m = |\mathbb{S}^m| / d$ ($1$ at $m = 0$ when $d = 0$). -/
def layerTypeProb (m : Fin M) : ℝ := if d = 0 then (if m.val = 0 then 1 else 0) else
  ((S.typeCoordFinset m).card : ℝ) / (d : ℝ)
/-- Joint level probability $p_j^m = \mathbb{E}[N_j^m] / d$ across all $(m, j)$ symbols. -/
def layerJointLevelProb (mj : Σ m : Fin M, Fin (S.numLevels m + 2)) : ℝ :=
  if d = 0 then (if mj.1.val = 0 ∧ mj.2 = 0 then 1 else 0)
  else layerExpectedLevelCount S q μ V mj.1 mj.2 / (d : ℝ)
/-- Joint Shannon entropy in bits $H_2(\{p_j^m\})$ across layer types and levels. -/
def jointLevelEntropyBits : ℝ := shannonEntropyBits (layerJointLevelProb S q μ V)
end LayerStatsDefs
/-- Non-asymptotic upper bound on the expected bit length of `encodeMainProtocol`. -/
def mainProtocolUpperBound {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) (Cq : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (V : Ω → Fin d → ℝ) : ℝ := (Cq : ℝ) + (d : ℝ) +
  ∑ m : Fin M, layerExpectedNonzero S q μ V m * (2 + condLevelEntropyBits S q μ V m)
/-- Non-asymptotic upper bound on the expected bit length of `encodeAltProtocol`. -/
def altProtocolUpperBound {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) (Cq : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (V : Ω → Fin d → ℝ) : ℝ := (Cq : ℝ) +
  (∑ m : Fin M, layerExpectedNonzero S q μ V m) + (d : ℝ) * (jointLevelEntropyBits S q μ V + 1)
private lemma sum_card_real {d M : ℕ} (S : LayerQuantScheme d M) :
    (d : ℝ) = ∑ m : Fin M, ((S.typeCoordFinset m).card : ℝ) := by
  exact_mod_cast S.sum_card_typeCoordFinset.symm
private lemma sum_fiberwise_layer {d M : ℕ} (S : LayerQuantScheme d M) (f : Fin M → Fin d → ℝ) :
    (∑ i : Fin d, f (S.layerOf i) i) = ∑ m : Fin M, ∑ i ∈ S.typeCoordFinset m, f m i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := S.layerOf) fun _ _ ↦ Finset.mem_univ _]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hi ↦ by
    rw [(Finset.mem_filter.mp hi).2]
private lemma layerTypeProb_props {d M : ℕ} (S : LayerQuantScheme d M) (hd : 0 < d) :
    (∀ m : Fin M, 0 ≤ layerTypeProb S m) ∧ (∑ m : Fin M, layerTypeProb S m) = 1 := by
  refine ⟨fun m ↦ ?_, ?_⟩
  · rw [layerTypeProb, ite_eq_right hd.ne']
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · simp only [layerTypeProb, hd.ne', ite_false, ← Finset.sum_div, ← sum_card_real S,
      div_self (Nat.cast_ne_zero.mpr hd.ne' : (d : ℝ) ≠ 0)]
section LayerBitLengthTheorems
variable {d M : ℕ} (S : LayerQuantScheme d M) {q : ℝ} (hq : 0 < q) {Ω : Type*} [MeasurableSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {V : Ω → Fin d → ℝ}
  (hV : ∀ i : Fin d, Measurable fun ω ↦ V ω i)
include hq hV
private lemma layerExpectedLevelCount_props (m : Fin M) :
    (∀ j : Fin (S.numLevels m + 2), 0 ≤ layerExpectedLevelCount S q μ V m j) ∧
      (∑ j : Fin (S.numLevels m + 2), layerExpectedLevelCount S q μ V m j) =
        ((S.typeCoordFinset m).card : ℝ) ∧
      layerExpectedNonzero S q μ V m = ∑ i ∈ S.typeCoordFinset m, coordNonzeroProb S q μ V i := by
  have hu : ∀ i ω, normCoord q (V ω) i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ω ↦ ⟨normCoord_nonneg q (V ω) i, normCoord_le_one hq (V ω) i⟩
  have hsum : (∑ j, layerExpectedLevelCount S q μ V m j) = ((S.typeCoordFinset m).card : ℝ) := by
    simp only [layerExpectedLevelCount]; rw [Finset.sum_comm, Finset.sum_congr (g := fun _ ↦
      (1 : ℝ)) rfl fun i _ ↦ (by
        rw [← integral_finsetSum _ fun j _ ↦ (S.seq m).integrable_levelHitProb_comp μ
          (measurable_normCoord_comp q hV i) (hu i) j]
        simp_rw [(S.seq m).sum_levelHitProb]; simp), Finset.sum_const, nsmul_eq_mul, mul_one]
  refine ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦
    (S.seq m).levelHitProb_nonneg (hu i ω).1 (hu i ω).2 j, hsum, ?_⟩
  rw [show layerExpectedNonzero S q μ V m = ((S.typeCoordFinset m).card : ℝ) -
      layerExpectedLevelCount S q μ V m 0 by
      rw [Fin.sum_univ_succ] at hsum; rw [layerExpectedNonzero]; linarith,
    layerExpectedLevelCount, show ((S.typeCoordFinset m).card : ℝ) = ∑ _ ∈ S.typeCoordFinset m,
      (1 : ℝ) by rw [Finset.sum_const, nsmul_eq_mul, mul_one], ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ by
    have hm := (S.mem_typeCoordFinset_iff m i).mp hi; rw [coordNonzeroProb, coordLevelProb]
    subst hm; rfl
private lemma layerLevelProb_props (m : Fin M) :
    (∀ j : Fin (S.numLevels m + 2), 0 ≤ layerLevelProb S q μ V m j) ∧
      (∑ j : Fin (S.numLevels m + 2), layerLevelProb S q μ V m j) = 1 ∧
      (∀ j : Fin (S.numLevels m + 2), layerExpectedLevelCount S q μ V m j =
        ((S.typeCoordFinset m).card : ℝ) * layerLevelProb S q μ V m j) ∧
      layerExpectedNonzero S q μ V m =
        ((S.typeCoordFinset m).card : ℝ) * layerNonzeroProb S q μ V m := by
  obtain ⟨hnn, hsum, _⟩ := layerExpectedLevelCount_props S hq μ hV m
  by_cases hc : (S.typeCoordFinset m).card = 0
  · have hemp := Finset.card_eq_zero.mp hc
    exact ⟨fun j ↦ by rw [layerLevelProb, ite_eq_left hc]; split_ifs <;> linarith,
      by simp [layerLevelProb, hc], fun j ↦ by simp [layerExpectedLevelCount, hemp],
      by simp [layerExpectedNonzero, layerExpectedLevelCount, hemp]⟩
  · have hp : 0 < ((S.typeCoordFinset m).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    have hmul : ∀ j, layerExpectedLevelCount S q μ V m j = ((S.typeCoordFinset m).card : ℝ) *
        layerLevelProb S q μ V m j := fun j ↦ by
      simp only [layerLevelProb, hc, ite_false]; exact (mul_div_cancel₀ _ hp.ne').symm
    refine ⟨fun j ↦ by simp only [layerLevelProb, hc, ite_false]; exact div_nonneg (hnn j) hp.le,
      by simp only [layerLevelProb, hc, ite_false, ← Finset.sum_div, hsum, div_self hp.ne'],
      hmul, ?_⟩; rw [Fin.sum_univ_succ] at hsum; rw [layerExpectedNonzero, layerNonzeroProb]
    linarith [hmul 0]
private lemma condActiveLevelProb_props (m : Fin M) :
    (∀ k : Fin (S.numLevels m + 1), 0 ≤ condActiveLevelProb S q μ V m k) ∧
      (∑ k : Fin (S.numLevels m + 1), condActiveLevelProb S q μ V m k) = 1 := by
  obtain ⟨hnn, _, _⟩ := layerExpectedLevelCount_props S hq μ hV m
  have hN_nn : 0 ≤ layerExpectedNonzero S q μ V m := Finset.sum_nonneg fun k _ ↦ hnn k.succ
  by_cases hN : layerExpectedNonzero S q μ V m = 0
  · exact ⟨fun k ↦ by rw [condActiveLevelProb, ite_eq_left hN]; split_ifs <;> linarith,
      by simp [condActiveLevelProb, hN]⟩
  · exact ⟨fun k ↦ by
        simp only [condActiveLevelProb, hN, ite_false]; exact div_nonneg (hnn k.succ) hN_nn,
      by simp only [condActiveLevelProb, hN, ite_false, ← Finset.sum_div]; exact div_self hN⟩
private lemma expected_levelIdx_length (c : ℝ) (w : ∀ m : Fin M, Fin (S.numLevels m + 2) → ℝ)
    (f : (Fin d → ℝ) → (Fin d → Bool) → ℝ) (hpt : ∀ v ε, f v ε = c + ∑ i : Fin d,
      w (S.layerOf i) ((S.seq (S.layerOf i)).quantLevelIdx (normCoord q v i) (ε i))) :
    (∫ ω, (∑ ε : Fin d → Bool, layerQuantProb S q (V ω) ε * f (V ω) ε) ∂μ) = c +
      ∑ m : Fin M, ∑ j : Fin (S.numLevels m + 2), layerExpectedLevelCount S q μ V m j * w m j := by
  have hsum_pt : ∀ v : Fin d → ℝ, (∑ ε : Fin d → Bool, layerQuantProb S q v ε * f v ε) = c +
      ∑ m : Fin M, ∑ i ∈ S.typeCoordFinset m, ∑ j : Fin (S.numLevels m + 2),
        (S.seq m).levelHitProb j (normCoord q v i) * w m j := fun v ↦ by
    simp_rw [hpt, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_layerQuantProb S q v,
      one_mul, Finset.mul_sum]; rw [Finset.sum_comm]; congr 1
    rw [← sum_fiberwise_layer S (fun m i ↦ ∑ j : Fin (S.numLevels m + 2),
      (S.seq m).levelHitProb j (normCoord q v i) * w m j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; set m := S.layerOf i; set L := S.seq m
    set u := normCoord q v i
    rw [sum_layerQuantProb_coord S q v i (fun b ↦ w m (L.quantLevelIdx u b))]
    have hb : ∀ b : Bool, L.quantProb u b * w m (L.quantLevelIdx u b) = ∑ j : Fin
        (S.numLevels m + 2), (if L.quantLevelIdx u b = j then L.quantProb u b else 0) * w m j :=
      fun b ↦ ((Finset.sum_eq_single (L.quantLevelIdx u b) (fun _ _ hj ↦ by simp [hj.symm])
        (by simp)).trans (by simp)).symm
    rw [Finset.sum_congr rfl fun b _ ↦ hb b, Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦
      by rw [← Finset.sum_mul, L.sum_quantProb_quantLevelIdx_eq_levelHitProb u j]
  have hint : ∀ (m : Fin M) (i : Fin d) (j : Fin (S.numLevels m + 2)), Integrable (fun ω ↦
      (S.seq m).levelHitProb j (normCoord q (V ω) i) * w m j) μ := fun m i j ↦
    ((S.seq m).integrable_levelHitProb_comp μ (measurable_normCoord_comp q hV i)
      (fun ω ↦ ⟨normCoord_nonneg q (V ω) i, normCoord_le_one hq (V ω) i⟩) j).mul_const _
  have hi2 : ∀ m : Fin M, Integrable (fun ω ↦ ∑ i ∈ S.typeCoordFinset m, ∑ j : Fin
      (S.numLevels m + 2), (S.seq m).levelHitProb j (normCoord q (V ω) i) * w m j) μ := fun m ↦
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint m i j
  simp_rw [hsum_pt]; rw [integral_add (integrable_const _) (integrable_finsetSum _ fun m _ ↦
    hi2 m), integral_const, probReal_univ, one_smul, integral_finsetSum _ fun m _ ↦ hi2 m]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint m i j,
    Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint m i j, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp_rw [integral_mul_const]; rw [← Finset.sum_mul, layerExpectedLevelCount]
/-- Exact expected bit length of `encodeMainProtocol` over `(Ω, μ)` and `layerQuantProb`. -/
theorem expected_length_encodeMainProtocol {Cq : ℕ} {encNorm : ℝ → List Bool}
    (hlen : ∀ r : ℝ, (encNorm r).length = Cq)
    (Ψ : ∀ m : Fin M, Fin (S.numLevels m + 1) → List Bool) :
    (∫ ω, (∑ ε : Fin d → Bool, layerQuantProb S q (V ω) ε * ((encodeMainProtocol S q encNorm Ψ
      (V ω) ε).length : ℝ)) ∂μ) = (Cq : ℝ) + (d : ℝ) + ∑ m : Fin M, (layerExpectedNonzero S q μ V m
        + ∑ k : Fin (S.numLevels m + 1), layerExpectedLevelCount S q μ V m k.succ *
          ((Ψ m k).length : ℝ)) := by
  let w : ∀ m : Fin M, Fin (S.numLevels m + 2) → ℝ := fun m ↦ Fin.cases (motive := fun _ ↦ ℝ) 1
    fun k ↦ 2 + ((Ψ m k).length : ℝ)
  rw [expected_levelIdx_length S hq μ hV (Cq : ℝ) w _ (length_encodeMain_eq_levelIdx S q hlen Ψ),
    sum_card_real S, add_assoc (Cq : ℝ), ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsum := (layerExpectedLevelCount_props S hq μ hV m).2.1; rw [Fin.sum_univ_succ] at hsum ⊢
  simp only [w, Fin.cases_zero, Fin.cases_succ, mul_one, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, layerExpectedNonzero]; linarith
/-- Exact expected bit length of `encodeAltProtocol` over `(Ω, μ)` and `layerQuantProb`. -/
theorem expected_length_encodeAltProtocol {Cq : ℕ} {encNorm : ℝ → List Bool} (hlen : ∀ r,
    (encNorm r).length = Cq) (Ψfull : (Σ m : Fin M, Fin (S.numLevels m + 2)) → List Bool) :
    (∫ ω, (∑ ε : Fin d → Bool, layerQuantProb S q (V ω) ε * ((encodeAltProtocol S q encNorm Ψfull
      (V ω) ε).length : ℝ)) ∂μ) = (Cq : ℝ) + (∑ m : Fin M, layerExpectedNonzero S q μ V m) +
        ∑ m : Fin M, ∑ j : Fin (S.numLevels m + 2), layerExpectedLevelCount S q μ V m j *
          ((Ψfull ⟨m, j⟩).length : ℝ) := by
  let w : ∀ m : Fin M, Fin (S.numLevels m + 2) → ℝ := fun m j ↦ ((Ψfull ⟨m, j⟩).length : ℝ) +
    if j = 0 then 0 else 1
  rw [expected_levelIdx_length S hq μ hV (Cq : ℝ) w _ (length_encodeAlt_eq_levelIdx S q hlen Ψfull),
    add_assoc (Cq : ℝ), ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Fin.sum_univ_succ, Fin.sum_univ_succ
    (f := fun j : Fin (S.numLevels m + 2) ↦ layerExpectedLevelCount S q μ V m j * ((Ψfull ⟨m,
    j⟩).length : ℝ))]; simp only [w, ite_true, add_zero, Fin.succ_ne_zero, ite_false, mul_add,
    mul_one, Finset.sum_add_distrib, layerExpectedNonzero]; ring
/-- Chain-rule decomposition of `fullLevelEntropyBits` into binary and conditional entropy. -/
theorem fullLevelEntropyBits_eq_binary_add_cond (m : Fin M) :
    fullLevelEntropyBits S q μ V m = binaryEntropyBits (layerNonzeroProb S q μ V m) +
      layerNonzeroProb S q μ V m * condLevelEntropyBits S q μ V m := by
  obtain ⟨hlp_nn, hlp_sum, hlp_mul, hN_mul⟩ := layerLevelProb_props S hq μ hV m
  rw [fullLevelEntropyBits, full_level_entropy_eq_binary_add_cond hlp_nn hlp_sum]
  change binaryEntropyBits (layerNonzeroProb S q μ V m) + layerNonzeroProb S q μ V m *
    shannonEntropyBits (fun k : Fin (S.numLevels m + 1) ↦ if layerNonzeroProb S q μ V m = 0 then 0
      else layerLevelProb S q μ V m k.succ / layerNonzeroProb S q μ V m) = _
  by_cases hp : layerNonzeroProb S q μ V m = 0; · simp [hp]
  have hN_ne : layerExpectedNonzero S q μ V m ≠ 0 := fun h0 ↦ (mul_eq_zero.mp (hN_mul ▸ h0)).elim
    (fun hc ↦ hp (by simp [layerNonzeroProb, layerLevelProb, Nat.cast_eq_zero.mp hc])) hp
  have hc_ne : ((S.typeCoordFinset m).card : ℝ) ≠ 0 := fun hc ↦ hN_ne (by rw [hN_mul, hc]; ring)
  congr 2; rw [condLevelEntropyBits]; congr 1; ext k; rw [condActiveLevelProb, ite_eq_right hp,
    ite_eq_right hN_ne, hlp_mul k.succ, hN_mul, mul_div_mul_left _ _ hc_ne]
/-- Chain-rule decomposition of `jointLevelEntropyBits` into type entropy and conditional
layer-level entropy when $0 < d$. -/
theorem jointLevelEntropyBits_eq_type_add_full (hd : 0 < d) :
    jointLevelEntropyBits S q μ V = shannonEntropyBits (layerTypeProb S) +
      ∑ m : Fin M, layerTypeProb S m * fullLevelEntropyBits S q μ V m := by
  have hjoint : ∀ m j, layerJointLevelProb S q μ V ⟨m, j⟩ = layerTypeProb S m * layerLevelProb S q μ
      V m j := fun m j ↦ by rw [layerJointLevelProb, ite_eq_right hd.ne', layerTypeProb,
    ite_eq_right hd.ne', (layerLevelProb_props S hq μ hV m).2.2.1 j]; ring
  rw [jointLevelEntropyBits, shannonEntropyBits, Fintype.sum_sigma, ← Finset.sum_neg_distrib,
    shannonEntropyBits, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  obtain ⟨hlp_nn, hlp_sum, _, _⟩ := layerLevelProb_props S hq μ hV m
  rcases eq_or_lt_of_le ((layerTypeProb_props S hd).1 m) with hμ0 | hμ_pos
  · simp [hjoint, ← hμ0, fullLevelEntropyBits]
  · have hterm : ∀ j : Fin (S.numLevels m + 2), (layerTypeProb S m * layerLevelProb S q μ V m j) *
        Real.logb 2 (layerTypeProb S m * layerLevelProb S q μ V m j) = (layerTypeProb S m *
        Real.logb 2 (layerTypeProb S m)) * layerLevelProb S q μ V m j + layerTypeProb S m *
        (layerLevelProb S q μ V m j * Real.logb 2 (layerLevelProb S q μ V m j)) := fun j ↦ by
      rcases eq_or_lt_of_le (hlp_nn j) with hp0 | hp_pos; · simp [← hp0]
      rw [Real.logb, Real.log_mul hμ_pos.ne' hp_pos.ne', add_div, ← Real.logb, ← Real.logb]; ring
    simp_rw [hjoint, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hlp_sum, mul_one,
      fullLevelEntropyBits, shannonEntropyBits]; ring
private lemma dim_mul_jointLevelEntropyBits_add_one (hd : 0 < d) :
    (d : ℝ) * (jointLevelEntropyBits S q μ V + 1) = (d : ℝ) * shannonEntropyBits (layerTypeProb S) +
      ∑ m : Fin M, ((S.typeCoordFinset m).card : ℝ) * (fullLevelEntropyBits S q μ V m + 1) := by
  rw [jointLevelEntropyBits_eq_type_add_full S hq μ hV hd, mul_add, mul_add, mul_one,
    Finset.mul_sum, Finset.sum_congr rfl fun m _ ↦ show (d : ℝ) * (layerTypeProb S m *
    fullLevelEntropyBits S q μ V m) = ((S.typeCoordFinset m).card : ℝ) * fullLevelEntropyBits S q μ
    V m by rw [layerTypeProb, ite_eq_right hd.ne']; field_simp [Nat.cast_ne_zero.mpr hd.ne'],
    sum_card_real S]; simp_rw [mul_add, mul_one, Finset.sum_add_distrib]; ring
private lemma layer_condEntropy_le (m : Fin M) :
    condLevelEntropyBits S q μ V m ≤ Real.logb 2 (S.numLevels m + 1 : ℝ) :=
  let ⟨hc_nn, hc_sum⟩ := condActiveLevelProb_props S hq μ hV m
  (shannonEntropyBits_le_logb_card hc_nn hc_sum).trans_eq (by simp)
private lemma layerExpectedNonzero_le_card (m : Fin M) : layerExpectedNonzero S q μ V m ≤
    ((S.typeCoordFinset m).card : ℝ) := by
  obtain ⟨hlp_nn, _, _, hN_mul⟩ := layerLevelProb_props S hq μ hV m
  exact hN_mul ▸ mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by rw [layerNonzeroProb]; linarith [hlp_nn 0])
omit hq [IsProbabilityMeasure μ] in
private lemma layerExpectedLevelCount_zero_of_dim_zero (hd : ¬0 < d) : ∀ m j,
    layerExpectedLevelCount S q μ V m j = 0 := by
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd; subst hd0
  intro m j; simp [layerExpectedLevelCount, Finset.eq_empty_of_forall_notMem fun i _ ↦ Fin.elim0 i]
/-- Protocol dominance in the sparse regime (`layerNonzeroProb ≤ 1 / 2`). -/
theorem mainProtocolUpperBound_le_altProtocolUpperBound (Cq : ℕ)
    (hsparse : ∀ m : Fin M, layerNonzeroProb S q μ V m ≤ 1 / 2) :
    mainProtocolUpperBound S q Cq μ V ≤ altProtocolUpperBound S q Cq μ V := by
  by_cases hd : 0 < d
  · obtain ⟨hμ_nn, hμ_sum⟩ := layerTypeProb_props S hd
    have hH : 0 ≤ (d : ℝ) * shannonEntropyBits (layerTypeProb S) := mul_nonneg (Nat.cast_nonneg d)
      (shannonEntropyBits_nonneg hμ_nn fun m ↦ hμ_sum ▸ Finset.single_le_sum (fun k _ ↦ hμ_nn k)
        (Finset.mem_univ m))
    have hlayer : ∀ m : Fin M, layerExpectedNonzero S q μ V m * (2 + condLevelEntropyBits S q μ V m)
        + ((S.typeCoordFinset m).card : ℝ) ≤ ((S.typeCoordFinset m).card : ℝ) *
        (fullLevelEntropyBits S q μ V m + 1) + layerExpectedNonzero S q μ V m := fun m ↦ by
      obtain ⟨hlp_nn, hlp_sum, _, hN_mul⟩ := layerLevelProb_props S hq μ hV m
      have hp0 : layerLevelProb S q μ V m 0 ≤ 1 := hlp_sum ▸ Finset.single_le_sum (fun j _ ↦
        hlp_nn j) (Finset.mem_univ 0)
      rw [fullLevelEntropyBits_eq_binary_add_cond S hq μ hV m, hN_mul]
      nlinarith [self_le_binaryEntropyBits_of_le_half (by rw [layerNonzeroProb]; linarith)
        (hsparse m), show (0 : ℝ) ≤ ((S.typeCoordFinset m).card : ℝ) from Nat.cast_nonneg _]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun m _ ↦ hlayer m
    simp_rw [Finset.sum_add_distrib] at hsum; rw [sum_card_real S] at hH
    rw [altProtocolUpperBound, dim_mul_jointLevelEntropyBits_add_one S hq μ hV hd,
      mainProtocolUpperBound, sum_card_real S]; linarith
  · have hz := layerExpectedLevelCount_zero_of_dim_zero (q := q) S μ hV hd
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd; subst hd0
    simp [mainProtocolUpperBound, altProtocolUpperBound, layerExpectedNonzero, hz]
/-- Closed-form binary-entropy and $\log_2(\alpha_m + 1)$ upper bound on `altProtocolUpperBound`. -/
theorem altProtocolUpperBound_le_binaryEntropy (Cq : ℕ) :
    altProtocolUpperBound S q Cq μ V ≤ (Cq : ℝ) + 2 * (d : ℝ) +
      (∑ i : Fin d, coordNonzeroProb S q μ V i * Real.logb 2 (S.numLevels (S.layerOf i) + 1 : ℝ)) +
      (∑ i : Fin d, binaryEntropyBits (layerNonzeroProb S q μ V (S.layerOf i))) +
      (d : ℝ) * shannonEntropyBits (layerTypeProb S) := by
  by_cases hd : 0 < d
  · rw [altProtocolUpperBound, dim_mul_jointLevelEntropyBits_add_one S hq μ hV hd,
      sum_fiberwise_layer S (fun m i ↦ coordNonzeroProb S q μ V i * Real.logb 2 (S.numLevels m +
        1 : ℝ)), sum_fiberwise_layer S (fun m _ ↦ binaryEntropyBits (layerNonzeroProb S q μ V m)),
      sum_card_real S, Finset.mul_sum]
    have hcore : ∀ m : Fin M, layerExpectedNonzero S q μ V m + ((S.typeCoordFinset m).card : ℝ) *
        (fullLevelEntropyBits S q μ V m + 1) ≤ 2 * ((S.typeCoordFinset m).card : ℝ) + (∑ i ∈
          S.typeCoordFinset m, coordNonzeroProb S q μ V i * Real.logb 2 (S.numLevels m + 1 : ℝ)) +
        ∑ _ ∈ S.typeCoordFinset m, binaryEntropyBits (layerNonzeroProb S q μ V m) := fun m ↦ by
      have hN_mul := (layerLevelProb_props S hq μ hV m).2.2.2
      have hN_nn : 0 ≤ layerExpectedNonzero S q μ V m := Finset.sum_nonneg fun k _ ↦
        (layerExpectedLevelCount_props S hq μ hV m).1 k.succ
      rw [← Finset.sum_mul, ← (layerExpectedLevelCount_props S hq μ hV m).2.2, Finset.sum_const,
        nsmul_eq_mul, fullLevelEntropyBits_eq_binary_add_cond S hq μ hV m]
      linarith [layerExpectedNonzero_le_card S hq μ hV m, mul_le_mul_of_nonneg_left
        (layer_condEntropy_le S hq μ hV m) hN_nn, show ((S.typeCoordFinset m).card : ℝ) *
        (layerNonzeroProb S q μ V m * condLevelEntropyBits S q μ V m) = layerExpectedNonzero S q μ
        V m * condLevelEntropyBits S q μ V m by rw [hN_mul]; ring]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun m _ ↦ hcore m
    simp_rw [Finset.sum_add_distrib] at hsum; linarith
  · have hz := layerExpectedLevelCount_zero_of_dim_zero (q := q) S μ hV hd
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd; subst hd0
    simp [altProtocolUpperBound, layerExpectedNonzero, hz]
/-- Closed-form binary-entropy / $\log_2(\alpha_m + 1)$ bound on `mainProtocolUpperBound`. -/
theorem mainProtocolUpperBound_le_binaryEntropy_of_le_half (Cq : ℕ)
    (hsparse : ∀ m : Fin M, layerNonzeroProb S q μ V m ≤ 1 / 2) :
    mainProtocolUpperBound S q Cq μ V ≤ (Cq : ℝ) + 2 * (d : ℝ) +
      (∑ i : Fin d, coordNonzeroProb S q μ V i * Real.logb 2 (S.numLevels (S.layerOf i) + 1 : ℝ)) +
      ∑ i : Fin d, binaryEntropyBits (layerNonzeroProb S q μ V (S.layerOf i)) := by
  rw [mainProtocolUpperBound, sum_fiberwise_layer S (fun m i ↦ coordNonzeroProb S q μ V i *
      Real.logb 2 (S.numLevels m + 1 : ℝ)), sum_fiberwise_layer S (fun m _ ↦
      binaryEntropyBits (layerNonzeroProb S q μ V m)), sum_card_real S, Finset.mul_sum,
    add_assoc (Cq : ℝ), add_assoc (Cq : ℝ), add_assoc (Cq : ℝ), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, add_le_add_iff_left]
  refine Finset.sum_le_sum fun m _ ↦ ?_; obtain ⟨hlp_nn, hlp_sum, _, _⟩ :=
    layerLevelProb_props S hq μ hV m
  have hp0 : layerLevelProb S q μ V m 0 ≤ 1 := hlp_sum ▸ Finset.single_le_sum (fun j _ ↦ hlp_nn j)
    (Finset.mem_univ 0)
  have h1 := self_le_binaryEntropyBits_of_le_half (by rw [layerNonzeroProb]; linarith) (hsparse m)
  have hN_nn : 0 ≤ layerExpectedNonzero S q μ V m := Finset.sum_nonneg fun k _ ↦
    (layerExpectedLevelCount_props S hq μ hV m).1 k.succ
  rw [← Finset.sum_mul, ← (layerExpectedLevelCount_props S hq μ hV m).2.2, Finset.sum_const,
    nsmul_eq_mul]; nlinarith [layerExpectedNonzero_le_card S hq μ hV m, mul_le_mul_of_nonneg_left
    (layer_condEntropy_le S hq μ hV m) hN_nn, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg
    ((S.typeCoordFinset m).card) : (0 : ℝ) ≤ _)]
/-- Non-asymptotic bit-length bounds for `encodeMainProtocol` via optimal prefix-free codes `Ψ`. -/
theorem exists_encodeMainProtocol_bitLength_bounds {Cq : ℕ} {encNorm : ℝ → List Bool}
    (hlen : ∀ r : ℝ, (encNorm r).length = Cq) :
    ∃ Ψ : ∀ m : Fin M, Fin (S.numLevels m + 1) → List Bool,
      let E : ℝ := ∫ ω, (∑ ε : Fin d → Bool, layerQuantProb S q (V ω) ε *
        ((encodeMainProtocol S q encNorm Ψ (V ω) ε).length : ℝ)) ∂μ
      (∀ m : Fin M, InformationTheory.IsPrefixFreeCode (Ψ m)) ∧ (∫ ωθ, ((encodeMainProtocol S q
        encNorm Ψ (V ωθ.1) (quantRoundingBits S q (V ωθ.1) ωθ.2)).length : ℝ)
        ∂(μ.prod (coinMeasure d))) = E ∧ E ≤ mainProtocolUpperBound S q Cq μ V ∧
      E ≤ (Cq : ℝ) + (d : ℝ) + ∑ i : Fin d, coordNonzeroProb S q μ V i * (2 + Real.logb 2
        (S.numLevels (S.layerOf i) + 1 : ℝ)) := by
  have hex : ∀ m : Fin M, ∃ c : Fin (S.numLevels m + 1) → List Bool,
      InformationTheory.IsPrefixFreeCode c ∧ (∑ k : Fin (S.numLevels m + 1),
        layerExpectedLevelCount S q μ V m k.succ * ((c k).length : ℝ)) ≤
      layerExpectedNonzero S q μ V m * (condLevelEntropyBits S q μ V m + 1) := fun m ↦
    exists_prefixFree_weighted_sum_le (fun k : Fin (S.numLevels m + 1) ↦
      (layerExpectedLevelCount_props S hq μ hV m).1 k.succ) 0
  choose Ψ hΨ_pf hΨ_le using hex
  have hbound : (∫ ω, (∑ ε : Fin d → Bool, layerQuantProb S q (V ω) ε * ((encodeMainProtocol S q
      encNorm Ψ (V ω) ε).length : ℝ)) ∂μ) ≤ mainProtocolUpperBound S q Cq μ V := by
    rw [expected_length_encodeMainProtocol S hq μ hV hlen Ψ, mainProtocolUpperBound,
      add_le_add_iff_left]; exact Finset.sum_le_sum fun m _ ↦ by linarith [hΨ_le m]
  refine ⟨Ψ, hΨ_pf, integral_prod_of_levelIdx_len S hq μ hV _ (Cq : ℝ) (fun i ↦ Fin.cases
    (motive := fun _ ↦ ℝ) 1 fun k ↦ 2 + ((Ψ (S.layerOf i) k).length : ℝ))
    (fun ω ε ↦ length_encodeMain_eq_levelIdx S q hlen Ψ (V ω) ε), hbound, hbound.trans ?_⟩
  rw [mainProtocolUpperBound, add_le_add_iff_left, sum_fiberwise_layer S (fun m i ↦
    coordNonzeroProb S q μ V i * (2 + Real.logb 2 (S.numLevels m + 1 : ℝ)))]
  refine Finset.sum_le_sum fun m _ ↦ ?_; rw [← Finset.sum_mul,
    ← (layerExpectedLevelCount_props S hq μ hV m).2.2]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (layer_condEntropy_le S hq μ hV m) 2)
    (Finset.sum_nonneg fun k _ ↦ (layerExpectedLevelCount_props S hq μ hV m).1 k.succ)
/-- Non-asymptotic bit-length bounds for `encodeAltProtocol` via a global prefix-free code. -/
theorem exists_encodeAltProtocol_bitLength_bounds {Cq : ℕ} {encNorm : ℝ → List Bool}
    (hlen : ∀ r : ℝ, (encNorm r).length = Cq) :
    ∃ Ψfull : (Σ m : Fin M, Fin (S.numLevels m + 2)) → List Bool,
      let E : ℝ := ∫ ω, (∑ ε : Fin d → Bool, layerQuantProb S q (V ω) ε *
        ((encodeAltProtocol S q encNorm Ψfull (V ω) ε).length : ℝ)) ∂μ
      InformationTheory.IsPrefixFreeCode Ψfull ∧ (∫ ωθ, ((encodeAltProtocol S q encNorm Ψfull
        (V ωθ.1) (quantRoundingBits S q (V ωθ.1) ωθ.2)).length : ℝ)
        ∂(μ.prod (coinMeasure d))) = E ∧ E ≤ altProtocolUpperBound S q Cq μ V ∧
      E ≤ (Cq : ℝ) + 2 * (d : ℝ) + (∑ i : Fin d, coordNonzeroProb S q μ V i * Real.logb 2
        (S.numLevels (S.layerOf i) + 1 : ℝ)) + (∑ i : Fin d, binaryEntropyBits (layerNonzeroProb
        S q μ V (S.layerOf i))) + (d : ℝ) * shannonEntropyBits (layerTypeProb S) := by
  classical
  have hex : ∃ c : (Σ m : Fin M, Fin (S.numLevels m + 2)) → List Bool,
      InformationTheory.IsPrefixFreeCode c ∧ (∑ mj : (Σ m : Fin M, Fin (S.numLevels m + 2)),
        layerExpectedLevelCount S q μ V mj.1 mj.2 * ((c mj).length : ℝ)) ≤
      (d : ℝ) * (jointLevelEntropyBits S q μ V + 1) := by
    by_cases hd : 0 < d
    · let x₀ : Σ m : Fin M, Fin (S.numLevels m + 2) := ⟨S.layerOf ⟨0, hd⟩, 0⟩
      obtain ⟨c, hpf, hle⟩ := exists_prefixFree_weighted_sum_le (fun mj : Σ m : Fin M,
        Fin (S.numLevels m + 2) ↦ (layerExpectedLevelCount_props S hq μ hV mj.1).1 mj.2) x₀
      have hW : (∑ mj : Σ m : Fin M, Fin (S.numLevels m + 2), layerExpectedLevelCount S q μ V mj.1
          mj.2) = (d : ℝ) := by rw [Fintype.sum_sigma]; simp_rw [(layerExpectedLevelCount_props S hq
          μ hV _).2.1, ← sum_card_real S]
      have hq_eq : (fun mj : Σ m : Fin M, Fin (S.numLevels m + 2) ↦ if (∑ (y : Σ m : Fin M,
          Fin (S.numLevels m + 2)), layerExpectedLevelCount S q μ V y.1 y.2) = 0 then (if mj = x₀
          then 1 else 0) else layerExpectedLevelCount S q μ V mj.1 mj.2 / ∑ (y : Σ m : Fin M,
          Fin (S.numLevels m + 2)), layerExpectedLevelCount S q μ V y.1 y.2) =
          layerJointLevelProb S q μ V := by ext mj; rw [hW, layerJointLevelProb]; simp [hd.ne']
      rw [hq_eq, hW] at hle; exact ⟨c, hpf, hle⟩
    · have hz := layerExpectedLevelCount_zero_of_dim_zero (q := q) S μ hV hd
      have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd; subst hd0; by_cases hM : 0 < M
      · obtain ⟨c, hpf, _⟩ := exists_prefixFree_weighted_sum_le (w := fun _ : Σ m : Fin M, Fin
          (S.numLevels m + 2) ↦ (0 : ℝ)) (fun _ ↦ le_rfl) ⟨⟨0, hM⟩, 0⟩; exact ⟨c, hpf, by simp [hz]⟩
      · have hM0 : M = 0 := Nat.eq_zero_of_not_pos hM; subst hM0; exact ⟨fun x ↦ Fin.elim0 x.1,
          InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun x ↦ Fin.elim0 x.1, by simp⟩
  obtain ⟨Ψfull, hΨ_pf, hΨ_le⟩ := hex
  have hbound : (∫ ω, (∑ ε : Fin d → Bool, layerQuantProb S q (V ω) ε * ((encodeAltProtocol S q
      encNorm Ψfull (V ω) ε).length : ℝ)) ∂μ) ≤ altProtocolUpperBound S q Cq μ V := by
    rw [expected_length_encodeAltProtocol S hq μ hV hlen Ψfull, altProtocolUpperBound,
      add_le_add_iff_left]; rwa [← Fintype.sum_sigma (f := fun mj : Σ m : Fin M, Fin (S.numLevels
      m + 2) ↦ layerExpectedLevelCount S q μ V mj.1 mj.2 * ((Ψfull mj).length : ℝ))]
  exact ⟨Ψfull, hΨ_pf, integral_prod_of_levelIdx_len S hq μ hV _ (Cq : ℝ) (fun i j ↦
    ((Ψfull ⟨S.layerOf i, j⟩).length : ℝ) + if j = 0 then 0 else 1) (fun ω ε ↦
    length_encodeAlt_eq_levelIdx S q hlen Ψfull (V ω) ε), hbound, hbound.trans
    (altProtocolUpperBound_le_binaryEntropy S hq μ hV Cq)⟩
end LayerBitLengthTheorems
/-- Repaired per-type expected bit-length expression summing over $\alpha_m + 1$ nonzero levels. -/
def mainProtocolExpectedBits {M : ℕ} {α : Fin M → ℕ} (Cq : ℝ) (d : ℕ) (μ : Fin M → ℝ) (pHat :
    ∀ m : Fin M, Fin (α m + 2) → ℝ) : ℝ := Cq + ∑ m : Fin M, (1 - pHat m 0) * μ m * (d : ℝ) +
  ∑ m : Fin M, (-∑ j : Fin (α m + 1), pHat m j.succ * Real.logb 2 (pHat m j.succ) + 1) * μ m *
    (d : ℝ)
/-- Repaired global-alphabet expected bit-length summing over $\alpha_m + 1$ nonzero levels. -/
def altProtocolExpectedBits {M : ℕ} {α : Fin M → ℕ} (Cq : ℝ) (d : ℕ) (p : ∀ m : Fin M, Fin
    (α m + 2) → ℝ) : ℝ := Cq + (1 - ∑ m : Fin M, p m 0) * (d : ℝ) + (∑ m : Fin M, (-∑ j :
  Fin (α m + 1), p m j.succ * Real.logb 2 (p m j.succ)) + 1) * (d : ℝ)
/-- Dominance of per-type codeword sharing over global codes when $p_j^m = \mu^m \hat{p}_j^m$. -/
theorem mainProtocolExpectedBits_le_altProtocolExpectedBits {M : ℕ} {α : Fin M → ℕ} (Cq : ℝ)
    (d : ℕ) (μ : Fin M → ℝ) (hμ0 : ∀ m : Fin M, 0 ≤ μ m) (hμ_sum : (∑ m : Fin M, μ m) = 1)
    (pHat : ∀ m : Fin M, Fin (α m + 2) → ℝ)
    (hpHat : ∀ (m : Fin M) (j : Fin (α m + 1)), 0 ≤ pHat m j.succ) :
    mainProtocolExpectedBits Cq d μ pHat ≤
      altProtocolExpectedBits Cq d (fun m j ↦ μ m * pHat m j) := by
  have hμ1 : ∀ m, μ m ≤ 1 := fun m ↦ hμ_sum ▸ Finset.single_le_sum (fun k _ ↦ hμ0 k) (by simp)
  have h1 : mainProtocolExpectedBits Cq d μ pHat = Cq + 2 * (d : ℝ) + (∑ m : Fin M,
      (-(μ m * pHat m 0) - ∑ j : Fin (α m + 1), (μ m * pHat m j.succ) *
        Real.logb 2 (pHat m j.succ))) * (d : ℝ) := by
    rw [mainProtocolExpectedBits, add_assoc, ← Finset.sum_add_distrib, Finset.sum_mul,
      add_assoc Cq, show 2 * (d : ℝ) = ∑ m : Fin M, 2 * μ m * (d : ℝ) by rw [← Finset.sum_mul,
        ← Finset.mul_sum, hμ_sum, mul_one], ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (∑ j : Fin (α m + 1), (μ m * pHat m j.succ) * Real.logb 2 (pHat m j.succ)) =
      μ m * ∑ j : Fin (α m + 1), pHat m j.succ * Real.logb 2 (pHat m j.succ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  rw [h1, show altProtocolExpectedBits Cq d (fun m j ↦ μ m * pHat m j) = Cq + 2 * (d : ℝ) +
    (∑ m : Fin M, (-(μ m * pHat m 0) - ∑ j : Fin (α m + 1), (μ m * pHat m j.succ) *
      Real.logb 2 (μ m * pHat m j.succ))) * (d : ℝ) by rw [altProtocolExpectedBits,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib]; ring]
  refine add_le_add_right (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun m _ ↦
    sub_le_sub_left (Finset.sum_le_sum fun j _ ↦ ?_) _) (Nat.cast_nonneg d : (0 : ℝ) ≤ _)) _
  rcases eq_or_lt_of_le (hμ0 m) with hμz | hμp; · simp [← hμz]
  rcases eq_or_lt_of_le (hpHat m j) with hpz | hpp; · simp [← hpz]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hμp hpp)
    (mul_le_of_le_one_left hpp.le (hμ1 m))) (Real.log_pos one_lt_two).le) (mul_pos hμp hpp).le
end ExpectedBitLengthBounds
/-! ### 5. Compiling Errata Counterexamples on Genuine Carriers -/
section ErrataCounterexamples
/-- Monotone $1$-cocoercive $1$-Lipschitz operator $A(x) = x - x^\star$ on $\mathbb{R}^2$. -/
def errataOperator (xStar x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := x - xStar
/-- Zero stochastic noise oracle $U(x; \omega) = 0$ on `EuclideanSpace ℝ (Fin 2)`. -/
def errataZeroNoise : EuclideanSpace ℝ (Fin 2) → PUnit.{1} → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
/-- Single-layer quantization scheme on $\mathbb{R}^2$ with $\alpha_0 = 1$, $\ell = (0, 1/2, 1)$. -/
def errataScheme : LayerQuantScheme 2 1 where
  layerOf _ := 0; numLevels _ := 1; seq _ := ⟨![0, 1 / 2, 1], rfl, rfl, by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all; norm_num⟩
/-- `errataOperator xStar` and `errataZeroNoise` satisfy all standing VI and noise assumptions. -/
theorem errataCarrier_assumptions (xStar : EuclideanSpace ℝ (Fin 2)) :
    IsMonotoneOperator (errataOperator xStar) ∧ IsCocoerciveOperator 1 (errataOperator xStar) ∧
      IsLipschitzOperator 1 (errataOperator xStar) ∧ IsVISolution (errataOperator xStar) xStar ∧
      HasVISolution (errataOperator xStar) ∧ IsAbsoluteNoise (Measure.dirac PUnit.unit)
      errataZeroNoise 0 ∧ IsRelativeNoise (Measure.dirac PUnit.unit) (errataOperator xStar)
      errataZeroNoise 0 := by
  have hcoco : IsCocoerciveOperator 1 (errataOperator xStar) := ⟨zero_lt_one, fun _ _ ↦ by
    simp only [errataOperator, sub_sub_sub_cancel_right, one_mul, real_inner_self_eq_norm_sq,
      le_rfl]⟩
  have hsol := (isVISolution_iff_eq_zero (errataOperator xStar) xStar).mpr (sub_self xStar)
  have hsq : ∀ x, Integrable (fun ω : PUnit.{1} ↦ ‖errataZeroNoise x ω‖ ^ 2)
      (Measure.dirac PUnit.unit) := fun _ ↦ by simp [errataZeroNoise]
  exact ⟨hcoco.isMonotoneOperator, hcoco, by simpa using hcoco.isLipschitzOperator, hsol, ⟨xStar,
    hsol⟩, ⟨fun _ ↦ integrable_zero _ _ _, hsq, fun _ ↦ by simp [errataZeroNoise], fun _ ↦ by simp
      [errataZeroNoise]⟩, ⟨le_rfl, fun _ ↦ integrable_zero _ _ _, hsq, fun _ ↦ by simp
      [errataZeroNoise], fun _ ↦ by simp [errataZeroNoise]⟩⟩
private lemma errataScheme_hit_ge_half {u : ℝ} (hu0 : 1 / 2 ≤ u) (hu1 : u ≤ 1) :
    (errataScheme.seq 0).levelHitProb 0 u = 0 ∧ (errataScheme.seq 0).levelHitProb 1 u = 2 - 2 * u ∧
      (errataScheme.seq 0).levelHitProb 2 u = 2 * u - 1 := by
  have hbin : (errataScheme.seq 0).binIndex u = 1 := (((errataScheme.seq 0).mem_binInterval_iff
    1).mp (by rw [QuantLevelSeq.binInterval, ite_eq_right (by decide)]; exact ⟨by simpa
      [errataScheme] using hu0, by simpa [errataScheme] using hu1⟩)).2
  have hrel : (errataScheme.seq 0).relDist u = 2 * u - 1 := by
    rw [QuantLevelSeq.relDist_def, hbin]; simp [errataScheme]; ring
  have hev : ∀ j, (errataScheme.seq 0).levelHitProb j u = (if (1 : ℝ) = (errataScheme.seq 0).level
      j then 2 * u - 1 else 0) + (if (1 / 2 : ℝ) = (errataScheme.seq 0).level j then 2 - 2 * u
      else 0) := fun j ↦ by
    rw [QuantLevelSeq.levelHitProb, Fintype.sum_bool, QuantLevelSeq.quantVal_true,
      QuantLevelSeq.quantVal_false, QuantLevelSeq.quantProb_true, QuantLevelSeq.quantProb_false,
      hbin, hrel]; simp [errataScheme]; ring_nf
  exact ⟨by simpa [errataScheme] using hev 0, by simpa [errataScheme] using hev 1, by
    simpa [errataScheme] using hev 2⟩
private lemma errataScheme_hit_zero : (errataScheme.seq 0).levelHitProb 0 0 = 1 ∧
    (errataScheme.seq 0).levelHitProb 1 0 = 0 ∧ (errataScheme.seq 0).levelHitProb 2 0 = 0 := by
  have hbin : (errataScheme.seq 0).binIndex 0 = 0 :=
    (errataScheme.seq 0).binIndex_eq_zero_of_lt_level_one le_rfl (by simp [errataScheme])
  have hrel : (errataScheme.seq 0).relDist 0 = 0 := by
    rw [QuantLevelSeq.relDist_def, hbin]; simp [errataScheme]
  refine ⟨?_, ?_, ?_⟩ <;> (rw [QuantLevelSeq.levelHitProb, Fintype.sum_bool,
    QuantLevelSeq.quantVal_true, QuantLevelSeq.quantVal_false, QuantLevelSeq.quantProb_true,
    QuantLevelSeq.quantProb_false, hbin, hrel]; simp [errataScheme])
private lemma errataScheme_eval {V : PUnit.{1} → Fin 2 → ℝ} {u0 u1 : ℝ}
    (hu0 : normCoord 2 (V PUnit.unit) 0 = u0) (hu1 : normCoord 2 (V PUnit.unit) 1 = u1) :
    (∀ j, layerExpectedLevelCount errataScheme 2 (Measure.dirac PUnit.unit) V 0 j =
      (errataScheme.seq 0).levelHitProb j u0 + (errataScheme.seq 0).levelHitProb j u1) ∧
    (∀ j, layerLevelProb errataScheme 2 (Measure.dirac PUnit.unit) V 0 j =
      layerExpectedLevelCount errataScheme 2 (Measure.dirac PUnit.unit) V 0 j / 2) := by
  have hset : errataScheme.typeCoordFinset 0 = Finset.univ := by ext i; simp [errataScheme]
  exact ⟨fun j ↦ by rw [layerExpectedLevelCount, hset, Fin.sum_univ_two, integral_dirac,
    integral_dirac, hu0, hu1], fun j ↦ by
    rw [layerLevelProb, hset, Finset.card_univ, Fintype.card_fin]; norm_num⟩
private lemma errata_normCoord_unit {V : PUnit.{1} → Fin 2 → ℝ} {a b : ℝ}
    (hV : V PUnit.unit = ![a, b]) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a ^ 2 + b ^ 2 = 1) :
    normCoord 2 (V PUnit.unit) 0 = a ∧ normCoord 2 (V PUnit.unit) 1 = b := by
  have hn : vecLpNorm 2 (V PUnit.unit) = 1 := by
    nlinarith [vecLpNorm_nonneg 2 (V PUnit.unit), show vecLpNorm 2 (V PUnit.unit) ^ 2 = 1 by
      rw [vecLpNorm_two_sq, hV, Fin.sum_univ_two]; simpa]
  exact ⟨by rw [normCoord_apply, hn, hV]; simp [abs_of_nonneg ha],
    by rw [normCoord_apply, hn, hV]; simp [abs_of_nonneg hb]⟩
private lemma errata_expected_main_alt (V : PUnit.{1} → Fin 2 → ℝ) {Cq : ℕ}
    {encNorm : ℝ → List Bool} (hlen : ∀ r : ℝ, (encNorm r).length = Cq)
    (Ψ : ∀ m : Fin 1, Fin (errataScheme.numLevels m + 1) → List Bool)
    (Ψfull : (Σ m : Fin 1, Fin (errataScheme.numLevels m + 2)) → List Bool) :
    let C := layerExpectedLevelCount errataScheme 2 (Measure.dirac PUnit.unit) V 0
    (∫ ω, (∑ ε : Fin 2 → Bool, layerQuantProb errataScheme 2 (V ω) ε * ((encodeMainProtocol
      errataScheme 2 encNorm Ψ (V ω) ε).length : ℝ)) ∂(Measure.dirac PUnit.unit)) = (Cq : ℝ) +
      2 + C 1 * (1 + ((Ψ 0 0).length : ℝ)) + C 2 * (1 + ((Ψ 0 1).length : ℝ)) ∧ (∫ ω, (∑ ε :
      Fin 2 → Bool, layerQuantProb errataScheme 2 (V ω) ε * ((encodeAltProtocol errataScheme 2
      encNorm Ψfull (V ω) ε).length : ℝ)) ∂(Measure.dirac PUnit.unit)) = (Cq : ℝ) + C 0 *
      ((Ψfull ⟨0, 0⟩).length : ℝ) + C 1 * (1 + ((Ψfull ⟨0, 1⟩).length : ℝ)) + C 2 * (1 +
      ((Ψfull ⟨0, 2⟩).length : ℝ)) := by
  intro C; have hs1 : layerExpectedNonzero errataScheme 2 (Measure.dirac PUnit.unit) V 0 =
      C 1 + C 2 := Fin.sum_univ_two (f := fun k : Fin 2 ↦ C k.succ)
  refine ⟨?_, ?_⟩
  · have h := expected_length_encodeMainProtocol errataScheme zero_lt_two (Measure.dirac PUnit.unit)
      (V := V) (fun _ ↦ measurable_of_countable _) hlen Ψ
    have hs2 : (∑ k : Fin (errataScheme.numLevels 0 + 1), C k.succ * ((Ψ 0 k).length : ℝ)) =
        C 1 * ((Ψ 0 0).length : ℝ) + C 2 * ((Ψ 0 1).length : ℝ) :=
      Fin.sum_univ_two (f := fun k : Fin 2 ↦ C k.succ * ((Ψ 0 k).length : ℝ))
    rw [Fin.sum_univ_one, hs1] at h; rw [h, hs2]; norm_num; ring
  · have h := expected_length_encodeAltProtocol errataScheme zero_lt_two (Measure.dirac PUnit.unit)
      (V := V) (fun _ ↦ measurable_of_countable _) hlen Ψfull
    have hs2 : (∑ j : Fin (errataScheme.numLevels 0 + 2), C j * ((Ψfull ⟨0, j⟩).length : ℝ)) =
        C 0 * ((Ψfull ⟨0, 0⟩).length : ℝ) + C 1 * ((Ψfull ⟨0, 1⟩).length : ℝ) +
          C 2 * ((Ψfull ⟨0, 2⟩).length : ℝ) :=
      Fin.sum_univ_three (f := fun j : Fin 3 ↦ C j * ((Ψfull ⟨0, j⟩).length : ℝ))
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hs1] at h; rw [h, hs2]; ring
private lemma errata_kraft_len_ge_one {X : Type*} {c : X → List Bool}
    (hc : InformationTheory.IsPrefixFreeCode c) {x y : X} (hne : y ≠ x) :
    (1 : ℝ) ≤ ((c x).length : ℝ) := by
  by_contra hlt; have h0 := List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp (by
    exact_mod_cast not_le.mp hlt)); exact hne
    ((InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hc x y (h0 ▸ List.nil_prefix)).symm)
/-- Counterexample to the truncated $j = 1 \ldots \alpha_m$ Alternative-Protocol bound. -/
theorem errata_altProtocol_gt_truncated_bound (xStar : EuclideanSpace ℝ (Fin 2)) {Cq : ℕ}
    {encNorm : ℝ → List Bool} (hlen : ∀ r : ℝ, (encNorm r).length = Cq)
    (Ψfull : (Σ m : Fin 1, Fin (errataScheme.numLevels m + 2)) → List Bool)
    (hΨ : InformationTheory.IsPrefixFreeCode Ψfull) : let x := xStar + EuclideanSpace.single 0 1
    let V : PUnit.{1} → Fin 2 → ℝ := fun ω ↦ (stochasticDualVector (errataOperator xStar)
      errataZeroNoise x ω).ofLp
    let p0 := layerLevelProb errataScheme 2 (Measure.dirac PUnit.unit) V 0 0
    let p1 := layerLevelProb errataScheme 2 (Measure.dirac PUnit.unit) V 0 1
    (Cq : ℝ) + (1 - p0) * 2 + (-p1 * Real.logb 2 p1 + 1) * 2 < ∫ ω, (∑ ε : Fin 2 → Bool,
      layerQuantProb errataScheme 2 (V ω) ε * ((encodeAltProtocol errataScheme 2 encNorm Ψfull
        (V ω) ε).length : ℝ)) ∂(Measure.dirac PUnit.unit) := by
  intro x V p0 p1; obtain ⟨hu0, hu1⟩ := errata_normCoord_unit (V := V) (a := 1) (b := 0)
    (by ext i; fin_cases i <;> simp [V, x, errataOperator, errataZeroNoise, EuclideanSpace.single])
    zero_le_one le_rfl (by norm_num)
  obtain ⟨hcnt, hlp⟩ := errataScheme_eval hu0 hu1; have h0 := errataScheme_hit_zero
  have h1 := errataScheme_hit_ge_half (u := 1) (by norm_num) le_rfl
  have hK : (1 / 2 : ℝ) ^ (Ψfull ⟨0, 0⟩).length + (1 / 2 : ℝ) ^ (Ψfull ⟨0, 1⟩).length +
      (1 / 2 : ℝ) ^ (Ψfull ⟨0, 2⟩).length ≤ 1 := by
    have h := hΨ.sum_one_div_card_pow_length_le_one
    rw [Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_sigma, Fin.sum_univ_one] at h; exact
      (Fin.sum_univ_three (f := fun j : Fin 3 ↦ (1 / 2 : ℝ) ^
        (Ψfull ⟨0, j⟩).length)).symm.trans_le h
  have hl0 : 1 ≤ (Ψfull ⟨0, 0⟩).length := by
    exact_mod_cast errata_kraft_len_ge_one hΨ (by decide : (⟨0, 1⟩ : Σ m : Fin 1, Fin 3) ≠ ⟨0, 0⟩)
  have hl2 : 1 ≤ (Ψfull ⟨0, 2⟩).length := by
    exact_mod_cast errata_kraft_len_ge_one hΨ (by decide : (⟨0, 1⟩ : Σ m : Fin 1, Fin 3) ≠ ⟨0, 2⟩)
  have hlen_sum : (3 : ℝ) ≤ ((Ψfull ⟨0, 0⟩).length : ℝ) + ((Ψfull ⟨0, 2⟩).length : ℝ) := by
    suffices 3 ≤ (Ψfull ⟨0, 0⟩).length + (Ψfull ⟨0, 2⟩).length by exact_mod_cast this
    by_contra hlt; obtain ⟨hA, hB⟩ : (Ψfull ⟨0, 0⟩).length = 1 ∧ (Ψfull ⟨0, 2⟩).length = 1 := by
      omega
    rw [hA, hB] at hK; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (Ψfull ⟨0, 1⟩).length]
  rw [(errata_expected_main_alt V hlen (fun _ _ ↦ []) Ψfull).2, show p0 = _ from hlp 0,
    show p1 = _ from hlp 1, hcnt 0, hcnt 1, hcnt 2, h1.1, h1.2.1, h1.2.2, h0.1, h0.2.1, h0.2.2]
  norm_num; linarith
/-- Counterexample to the truncated $j = 1 \ldots \alpha_m$ Main-Protocol bound. -/
theorem errata_mainProtocol_gt_truncated_bound (xStar : EuclideanSpace ℝ (Fin 2)) {Cq : ℕ}
    {encNorm : ℝ → List Bool} (hlen : ∀ r : ℝ, (encNorm r).length = Cq)
    (Ψ : ∀ m : Fin 1, Fin (errataScheme.numLevels m + 1) → List Bool)
    (hΨ : ∀ m : Fin 1, InformationTheory.IsPrefixFreeCode (Ψ m)) :
    let x := xStar + WithLp.toLp 2 ![4 / 5, 3 / 5]
    let V : PUnit.{1} → Fin 2 → ℝ := fun ω ↦ (stochasticDualVector (errataOperator xStar)
      errataZeroNoise x ω).ofLp
    let pHat0 := layerLevelProb errataScheme 2 (Measure.dirac PUnit.unit) V 0 0
    let pHat1 := layerLevelProb errataScheme 2 (Measure.dirac PUnit.unit) V 0 1
    (Cq : ℝ) + (1 - pHat0) * 2 + (-pHat1 * Real.logb 2 pHat1 + 1) * 2 < ∫ ω, (∑ ε : Fin 2 → Bool,
      layerQuantProb errataScheme 2 (V ω) ε * ((encodeMainProtocol errataScheme 2 encNorm Ψ
        (V ω) ε).length : ℝ)) ∂(Measure.dirac PUnit.unit) := by
  intro x V pHat0 pHat1; obtain ⟨hu0, hu1⟩ := errata_normCoord_unit (V := V) (a := 4 / 5)
    (b := 3 / 5) (by ext i; fin_cases i <;> simp [V, x, errataOperator, errataZeroNoise])
    (by norm_num) (by norm_num) (by norm_num); obtain ⟨hcnt, hlp⟩ := errataScheme_eval hu0 hu1
  have h45 := errataScheme_hit_ge_half (u := 4 / 5) (by norm_num) (by norm_num)
  have h35 := errataScheme_hit_ge_half (u := 3 / 5) (by norm_num) (by norm_num)
  have hl0 : (1 : ℝ) ≤ ((Ψ 0 0).length : ℝ) := errata_kraft_len_ge_one (hΨ 0) (by decide :
    (1 : Fin 2) ≠ 0)
  have hl1 : (1 : ℝ) ≤ ((Ψ 0 1).length : ℝ) := errata_kraft_len_ge_one (hΨ 0) (by decide :
    (0 : Fin 2) ≠ 1)
  have hlog : -1 < Real.logb 2 (3 / 5 : ℝ) := by
    have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3 / 5)
    rw [one_div, Real.log_inv] at hlt; rw [Real.logb, lt_div_iff₀ (Real.log_pos one_lt_two)]
    linarith
  rw [(errata_expected_main_alt V hlen Ψ (fun _ ↦ [])).1, show pHat0 = _ from hlp 0,
    show pHat1 = _ from hlp 1, hcnt 0, hcnt 1, hcnt 2, h45.1, h45.2.1, h45.2.2, h35.1, h35.2.1,
    h35.2.2]; norm_num; linarith
/-- Counterexample to the dropped $+ 2 d$ term at a VI solution $x = x^\star$ ($A(x^\star) = 0$). -/
theorem errata_dropped_two_d_neg_at_viSolution (xStar : EuclideanSpace ℝ (Fin 2)) {Cq : ℕ}
    {encNorm : ℝ → List Bool} (hlen : ∀ r : ℝ, (encNorm r).length = Cq)
    (Ψ : ∀ m : Fin 1, Fin (errataScheme.numLevels m + 1) → List Bool)
    (Ψfull : (Σ m : Fin 1, Fin (errataScheme.numLevels m + 2)) → List Bool)
    (hΨfull : InformationTheory.IsPrefixFreeCode Ψfull) : let V : PUnit.{1} → Fin 2 → ℝ := fun ω ↦
      (stochasticDualVector (errataOperator xStar) errataZeroNoise xStar ω).ofLp
    let p0 := layerLevelProb errataScheme 2 (Measure.dirac PUnit.unit) V 0 0
    let p1 := layerLevelProb errataScheme 2 (Measure.dirac PUnit.unit) V 0 1
    let printedInner : ℝ := (-p0 - p1 * Real.logb 2 p1) * 2
    printedInner = -2 ∧ printedInner < 0 ∧ (Cq : ℝ) + 2 ≤ ∫ ω, (∑ ε : Fin 2 → Bool,
      layerQuantProb errataScheme 2 (V ω) ε * ((encodeMainProtocol errataScheme 2 encNorm Ψ
        (V ω) ε).length : ℝ)) ∂(Measure.dirac PUnit.unit) ∧ (Cq : ℝ) + 2 ≤ ∫ ω,
      (∑ ε : Fin 2 → Bool, layerQuantProb errataScheme 2 (V ω) ε * ((encodeAltProtocol errataScheme
        2 encNorm Ψfull (V ω) ε).length : ℝ)) ∂(Measure.dirac PUnit.unit) := by
  intro V p0 p1 printedInner
  have hV : V PUnit.unit = 0 := by ext i; simp [V, errataOperator, errataZeroNoise]
  obtain ⟨hcnt, hlp⟩ := errataScheme_eval (V := V) (u0 := 0) (u1 := 0) (by simp [hV]) (by simp [hV])
  have h0 := errataScheme_hit_zero; obtain ⟨hM, hA⟩ := errata_expected_main_alt V hlen Ψ Ψfull
  have hl0 := errata_kraft_len_ge_one hΨfull (by decide : (⟨0, 1⟩ : Σ m : Fin 1, Fin 3) ≠ ⟨0, 0⟩)
  have hpi : printedInner = -2 := by rw [show printedInner = (-p0 - p1 * Real.logb 2 p1) * 2 from
    rfl, show p0 = _ from hlp 0, show p1 = _ from hlp 1, hcnt 0, hcnt 1, h0.1, h0.2.1]; norm_num
  exact ⟨hpi, by linarith, by rw [hM, hcnt 1, hcnt 2, h0.2.1, h0.2.2]; norm_num,
    by rw [hA, hcnt 0, hcnt 1, hcnt 2, h0.1, h0.2.1, h0.2.2]; norm_num; exact_mod_cast hl0⟩
end ErrataCounterexamples
end Papers.arxiv_2505_14371
