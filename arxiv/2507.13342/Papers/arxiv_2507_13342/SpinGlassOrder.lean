module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Placke, Grace M. Sommers, Nikolas
   P. Breuckmann, Tibor Rakovszky, Vedika Khemani, "Expansion creates spin-glass order in
   finite-connectivity models: a rigorous and intuitive approach from the theory of LDPC codes",
   arXiv:2507.13342 (v1), https://arxiv.org/abs/2507.13342. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13342.Defs
public import Papers.arxiv_2507_13342.DeletingChecks
public import Papers.arxiv_2507_13342.EnergyLandscape

import PaperLib.InformationTheory.Coding.GallagerExpansion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2507_13342.GibbsConcentration

/-!
# Spin Glass Order from Expansion and Unconditional Gallager Instantiations

Formalization of Section 4.2 (`sec:gibbs_shattering`), Section 4.3.2, Appendix D.1,
Appendix D.2.3 (`lem:gibbs_decomposition_exp`, `eq:thm:pmax_upper_bound`, and Spin Glass Order
from Expansion), and Appendix E.2 of Placke et al., "Expansion creates spin-glass order in
finite-connectivity models: a rigorous and intuitive approach from the theory of LDPC codes"
(`arXiv:2507.13342v1`), proved under standard Lean axioms.

## Main declarations

- **Expander Gibbs partition and decomposition lemma**: `expanderGibbsPartition`,
  `mem_expanderGibbsPartition_components_iff`, `expanderGibbsPartition_components_typical`,
  `expanderGibbsPartition_junk_eq`, `expanderGibbsPartition_inter_shell_diam_le`,
  `expanderGibbsPartition_bottleneck_le`, `expanderGibbsPartition_junk_le`,
  `expanderGibbsPartition_junk_le_of_fullRank`, `lem_gibbs_decomposition_exp`.
- **Quantitative min-entropy lower bound and thermodynamic identity**:
  `gibbs_minEntropy_lower_bound`, `logb_one_add_exp_neg_add_beta_mul_eq_qaryEntropyBase`,
  `gibbs_minEntropy_mainTerm_eq_qaryEntropyBase`.
- **Main theorem (spin glass order from expansion)**: `thm_spin_glass_order_from_expansion`.
- **Unconditional Gallager LDPC instantiations**: `exists_gallager_codeFamily`,
  `exists_gallager_spinGlassOrder`, `exists_gallager_5_6_spinGlassOrder`,
  `exists_energy_barrier_along_path_witness`, `exists_cluster_diameter_witness`,
  `exists_tendsto_gibbs_bottleneck_witness`.

## Source correspondence

Corresponds to `main_classical_ldpc_arXiv.tex`
(`arXiv:2507.13342v1`):
- `\label{lem:gibbs_decomposition_exp}`: `expanderGibbsPartition`,
  `expanderGibbsPartition_inter_shell_diam_le`, `expanderGibbsPartition_bottleneck_le`,
  `expanderGibbsPartition_junk_le`, `lem_gibbs_decomposition_exp`.
- `\label{eq:thm:pmax_upper_bound}` and `\label{eq:pmax_temperature}`:
  `gibbs_minEntropy_lower_bound`, `logb_one_add_exp_neg_add_beta_mul_eq_qaryEntropyBase`,
  `gibbs_minEntropy_mainTerm_eq_qaryEntropyBase`.
- `\label{thm:sg_expanders}` and Appendix D.2.3 (Spin Glass Order from Expansion):
  `thm_spin_glass_order_from_expansion`.
- Section 4.3.2, Appendix D.1, Appendix D.2.3, and Appendix E.2 (Gallager LDPC instantiations):
  `exists_gallager_codeFamily`, `exists_gallager_spinGlassOrder`,
  `exists_gallager_5_6_spinGlassOrder`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_13342

open Finset Filter Function
open scoped Matrix Topology

/-! ### 1. Expander Gibbs Partition and Decomposition Lemma -/

section ExpanderGibbsPartition

variable {m n : ℕ}

/-- Partition of `Fin n → ZMod 2` obtained from the `ξ`-cluster decomposition of
`lowEnergySet H ε` by retaining only the `(β, ω)`-typical clusters as components and collecting
high-energy states together with all atypical clusters into the junk subset. -/
noncomputable def expanderGibbsPartition (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (β ε ξ ω : ℝ) : ConfigPartition n := by
  classical
  refine
    { components := (clusterPartition (lowEnergySet H ε) ξ).filter (IsTypicalSubset H β ω)
      junk := (Finset.univ \ lowEnergySet H ε) ∪
        ((clusterPartition (lowEnergySet H ε) ξ).filter (IsAtypicalSubset H β ω)).biUnion id
      components_disjoint :=
        (clusterPartition_pairwiseDisjoint (lowEnergySet H ε) ξ).subset
          (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      disjoint_junk := ?_
      components_nonempty := fun Ω hΩ ↦
        clusterPartition_nonempty_mem (Finset.mem_filter.mp hΩ).1
      cover := ?_ }
  · intro Ω hΩ
    obtain ⟨hΩ_cl, hΩ_typ⟩ := Finset.mem_filter.mp hΩ
    refine Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_left.mpr fun x hxΩ hxhi ↦
          (Finset.mem_sdiff.mp hxhi).2 (clusterPartition_subset_mem hΩ_cl hxΩ), ?_⟩
    rw [disjoint_comm, Finset.disjoint_biUnion_left]
    intro Ω' hΩ'
    obtain ⟨hΩ'_cl, hΩ'_atyp⟩ := Finset.mem_filter.mp hΩ'
    exact clusterPartition_pairwiseDisjoint (lowEnergySet H ε) ξ hΩ'_cl hΩ_cl
      fun heq ↦ (isAtypicalSubset_iff H β ω Ω').mp hΩ'_atyp (heq ▸ hΩ_typ)
  · ext x
    simp only [Finset.mem_univ, iff_true]
    by_cases hx : x ∈ lowEnergySet H ε
    · set C := xiCluster (lowEnergySet H ε) ξ x
      have hC_cl : C ∈ clusterPartition (lowEnergySet H ε) ξ :=
        (mem_clusterPartition_iff (lowEnergySet H ε) ξ C).mpr ⟨x, hx, rfl⟩
      have hxC : x ∈ C := mem_xiCluster_self hx
      by_cases htyp : IsTypicalSubset H β ω C
      · exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hC_cl, htyp⟩, hxC⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr
            ⟨C, Finset.mem_filter.mpr ⟨hC_cl, (isAtypicalSubset_iff H β ω C).mpr htyp⟩, hxC⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩))

/-- Membership characterization for the components of `expanderGibbsPartition`. -/
@[simp]
theorem mem_expanderGibbsPartition_components_iff (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (β ε ξ ω : ℝ) (Ω : Finset (Fin n → ZMod 2)) :
    Ω ∈ (expanderGibbsPartition H β ε ξ ω).components ↔
      Ω ∈ clusterPartition (lowEnergySet H ε) ξ ∧ IsTypicalSubset H β ω Ω := by
  classical
  simp [expanderGibbsPartition]

/-- Every component of `expanderGibbsPartition H β ε ξ ω` is a typical subset at `(β, ω)`. -/
theorem expanderGibbsPartition_components_typical (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (β ε ξ ω : ℝ) {Ω : Finset (Fin n → ZMod 2)}
    (hΩ : Ω ∈ (expanderGibbsPartition H β ε ξ ω).components) :
    IsTypicalSubset H β ω Ω :=
  ((mem_expanderGibbsPartition_components_iff H β ε ξ ω Ω).mp hΩ).2

/-- Explicit union characterization of the junk subset of `expanderGibbsPartition`. -/
theorem expanderGibbsPartition_junk_eq (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ε ξ ω : ℝ)
    [DecidablePred (IsAtypicalSubset H β ω)] :
    (expanderGibbsPartition H β ε ξ ω).junk =
      (Finset.univ \ lowEnergySet H ε) ∪
        ((clusterPartition (lowEnergySet H ε) ξ).filter (IsAtypicalSubset H β ω)).biUnion id := by
  classical
  ext x; simp [expanderGibbsPartition]

private theorem gibbsMeanEnergy_eq_density_mul (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (hn : 0 < n) :
    gibbsMeanEnergy H β = gibbsMeanEnergyDensity H β * (n : ℝ) := by
  rw [gibbsMeanEnergyDensity_def]
  exact (div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne').symm

private theorem gibbsSetProb_eq_sum_weight_div (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (S : Finset (Fin n → ZMod 2)) :
    gibbsSetProb H β S = (∑ x ∈ S, gibbsWeight H β x) / gibbsPartition H β := by
  simp only [gibbsSetProb_def, gibbsProb_def, div_eq_mul_inv, ← Finset.sum_mul]

/-- Diameter bound inside the microcanonical energy shell for any component of
`expanderGibbsPartition`: for a `(δ, γ)`-expanding parity-check matrix `H` with `0 < n`,
`0 ≤ ε < δ * γ / 2`, and `ξ ≤ δ - 2 * ε / γ`, any two configurations in `Ω ∩ Ξ_ω(β)` are at
Hamming distance at most `2 * n * (⟨ε⟩_β + ω) / γ`. -/
theorem expanderGibbsPartition_inter_shell_diam_le {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ β ε ξ ω : ℝ} (hexp : H.IsCodeExpanding δ γ) (hε0 : 0 ≤ ε) (hεδγ : ε < δ * γ / 2)
    (hξ : ξ ≤ δ - 2 * ε / γ) (hn : 0 < n) {Ω : Finset (Fin n → ZMod 2)}
    (hΩ : Ω ∈ (expanderGibbsPartition H β ε ξ ω).components) {x y : Fin n → ZMod 2}
    (hx : x ∈ Ω ∩ microcanonicalShell H β ω) (hy : y ∈ Ω ∩ microcanonicalShell H β ω) :
    (hammingDist x y : ℝ) ≤ 2 * (n : ℝ) * (gibbsMeanEnergyDensity H β + ω) / γ := by
  have hγ : 0 < γ := hexp.pos_gamma
  have hΩ_cl : Ω ∈ clusterPartition (lowEnergySet H ε) ξ :=
    ((mem_expanderGibbsPartition_components_iff H β ε ξ ω Ω).mp hΩ).1
  obtain ⟨hxΩ, hxsh⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyΩ, hysh⟩ := Finset.mem_inter.mp hy
  have hdiam := cluster_diameter_le hexp hε0 hξ (xiConnected_of_mem_cluster hΩ_cl hxΩ hyΩ)
  have hd_le_δ : (hammingDist x y : ℝ) ≤ δ * (n : ℝ) :=
    hdiam.trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mpr (by linarith)) (Nat.cast_nonneg n))
  have hbar := energy_barrier_lower_bound hexp hd_le_δ
  have hmean := gibbsMeanEnergy_eq_density_mul H β hn
  have hxE : (syndromeEnergy H x : ℝ) ≤ (gibbsMeanEnergyDensity H β + ω) * (n : ℝ) := by
    rw [syndromeEnergy_def]
    linarith [(abs_le.mp ((mem_microcanonicalShell_iff H β ω x).mp hxsh)).1, hmean]
  have hyE : (syndromeEnergy H y : ℝ) ≤ (gibbsMeanEnergyDensity H β + ω) * (n : ℝ) := by
    rw [syndromeEnergy_def]
    linarith [(abs_le.mp ((mem_microcanonicalShell_iff H β ω y).mp hysh)).1, hmean]
  rw [le_div_iff₀ hγ]; linarith

/-- Free-energy bottleneck bound for every component of `expanderGibbsPartition`: for `0 ≤ β`,
`η < ξ`, and `0 < n`, the relative Gibbs weight of `hammingBoundary η Ω` is bounded above by
`exp (-n * (β * (ε - ⟨ε⟩_β - ω) - log 2))`. -/
theorem expanderGibbsPartition_bottleneck_le {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {β ε ξ ω η : ℝ} (hβ : 0 ≤ β) (hηξ : η < ξ) (hn : 0 < n) {Ω : Finset (Fin n → ZMod 2)}
    (hΩ : Ω ∈ (expanderGibbsPartition H β ε ξ ω).components) :
    gibbsSetProb H β (hammingBoundary η Ω) / gibbsSetProb H β Ω ≤
      Real.exp (-(n : ℝ) * (β * (ε - gibbsMeanEnergyDensity H β - ω) - Real.log 2)) := by
  obtain ⟨hΩ_cl, hΩ_typ⟩ := (mem_expanderGibbsPartition_components_iff H β ε ξ ω Ω).mp hΩ
  obtain ⟨y, hy⟩ := hΩ_typ.nonempty_inter
  obtain ⟨hyΩ, hysh⟩ := Finset.mem_inter.mp hy
  have hmean := gibbsMeanEnergy_eq_density_mul H β hn
  have hyE : (hammingNorm (H *ᵥ y) : ℝ) ≤ (gibbsMeanEnergyDensity H β + ω) * (n : ℝ) := by
    linarith [(abs_le.mp ((mem_microcanonicalShell_iff H β ω y).mp hysh)).1, hmean]
  have hratio_eq : gibbsSetProb H β (hammingBoundary η Ω) / gibbsSetProb H β Ω =
      (∑ x ∈ hammingBoundary η Ω, gibbsWeight H β x) / ∑ z ∈ Ω, gibbsWeight H β z := by
    rw [gibbsSetProb_eq_sum_weight_div, gibbsSetProb_eq_sum_weight_div,
      div_div_div_cancel_right₀ (gibbsPartition_pos H β).ne']
  have hden_lb : Real.exp (-β * ((gibbsMeanEnergyDensity H β + ω) * (n : ℝ))) ≤
      ∑ z ∈ Ω, gibbsWeight H β z := by
    have hwy : Real.exp (-β * ((gibbsMeanEnergyDensity H β + ω) * (n : ℝ))) ≤
        gibbsWeight H β y := by
      rw [gibbsWeight_def]; exact Real.exp_le_exp.mpr (by nlinarith)
    exact hwy.trans (Finset.single_le_sum (fun z _ ↦ (gibbsWeight_pos H β z).le) hyΩ)
  have hnum_ub : ∑ x ∈ hammingBoundary η Ω, gibbsWeight H β x ≤
      (2 : ℝ) ^ n * Real.exp (-β * (ε * (n : ℝ))) := by
    have hterm : ∀ x ∈ hammingBoundary η Ω,
        gibbsWeight H β x ≤ Real.exp (-β * (ε * (n : ℝ))) := fun x hx ↦ by
      have hEx := lt_syndromeEnergy_of_mem_hammingBoundary_cluster hΩ_cl hηξ hx
      rw [syndromeEnergy_def] at hEx
      rw [gibbsWeight_def]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hcard : (#(hammingBoundary η Ω) : ℝ) ≤ (2 : ℝ) ^ n := by
      have hnat : #(hammingBoundary η Ω) ≤ 2 ^ n :=
        (Finset.card_le_univ _).trans_eq (by simp [ZMod.card])
      exact_mod_cast hnat
    calc
      ∑ x ∈ hammingBoundary η Ω, gibbsWeight H β x
          ≤ ∑ _x ∈ hammingBoundary η Ω, Real.exp (-β * (ε * (n : ℝ))) := Finset.sum_le_sum hterm
      _ = (#(hammingBoundary η Ω) : ℝ) * Real.exp (-β * (ε * (n : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ n * Real.exp (-β * (ε * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  have hpow_exp : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  calc
    gibbsSetProb H β (hammingBoundary η Ω) / gibbsSetProb H β Ω
        = (∑ x ∈ hammingBoundary η Ω, gibbsWeight H β x) / ∑ z ∈ Ω, gibbsWeight H β z := hratio_eq
    _ ≤ ((2 : ℝ) ^ n * Real.exp (-β * (ε * (n : ℝ)))) /
          Real.exp (-β * ((gibbsMeanEnergyDensity H β + ω) * (n : ℝ))) :=
          div_le_div₀ (by positivity) hnum_ub (Real.exp_pos _) hden_lb
    _ = Real.exp (-(n : ℝ) * (β * (ε - gibbsMeanEnergyDensity H β - ω) - Real.log 2)) := by
          rw [hpow_exp, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring

private theorem gibbsSetProb_expanderGibbsPartition_junk_eq_sum_filter
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ε ξ ω : ℝ) (hn : 0 < n)
    (hε : gibbsMeanEnergyDensity H β + ω ≤ ε) [DecidablePred (IsAtypicalSubset H β ω)] :
    let U : Finset (Fin n → ZMod 2) := Finset.univ \ lowEnergySet H ε
    let ℱ : Finset (Finset (Fin n → ZMod 2)) := insert U (clusterPartition (lowEnergySet H ε) ξ)
    (ℱ : Set (Finset (Fin n → ZMod 2))).PairwiseDisjoint id ∧
      gibbsSetProb H β (expanderGibbsPartition H β ε ξ ω).junk =
        ∑ Ω ∈ ℱ.filter (IsAtypicalSubset H β ω), gibbsSetProb H β Ω := by
  intro U ℱ
  have hU_disj : ∀ C ∈ clusterPartition (lowEnergySet H ε) ξ, Disjoint U C := fun C hC ↦
    Finset.disjoint_left.mpr fun x hxU hxC ↦
      (Finset.mem_sdiff.mp hxU).2 (clusterPartition_subset_mem hC hxC)
  have hU_notMem : U ∉ clusterPartition (lowEnergySet H ε) ξ := fun hU ↦ by
    obtain ⟨x, hx⟩ := clusterPartition_nonempty_mem hU
    exact (Finset.mem_sdiff.mp hx).2 (clusterPartition_subset_mem hU hx)
  have hℱ_disj : (ℱ : Set (Finset (Fin n → ZMod 2))).PairwiseDisjoint id := by
    intro A hA B hB hne
    have hA' : A = U ∨ A ∈ clusterPartition (lowEnergySet H ε) ξ := by simpa [ℱ] using hA
    have hB' : B = U ∨ B ∈ clusterPartition (lowEnergySet H ε) ξ := by simpa [ℱ] using hB
    rcases hA' with rfl | hA_cl <;> rcases hB' with rfl | hB_cl
    · exact (hne rfl).elim
    · exact hU_disj B hB_cl
    · exact (hU_disj A hA_cl).symm
    · exact clusterPartition_pairwiseDisjoint (lowEnergySet H ε) ξ hA_cl hB_cl hne
  have hU_atyp : IsAtypicalSubset H β ω U := by
    rw [isAtypicalSubset_iff]
    intro htyp
    obtain ⟨x, hx⟩ := htyp.nonempty_inter
    obtain ⟨hxU, hxsh⟩ := Finset.mem_inter.mp hx
    have hxE : (hammingNorm (H *ᵥ x) : ℝ) ≤ (gibbsMeanEnergyDensity H β + ω) * (n : ℝ) := by
      linarith [(abs_le.mp ((mem_microcanonicalShell_iff H β ω x).mp hxsh)).1,
        gibbsMeanEnergy_eq_density_mul H β hn]
    exact (Finset.mem_sdiff.mp hxU).2 <| (mem_lowEnergySet_iff H ε x).mpr
      (hxE.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n)))
  have hfilt : ℱ.filter (IsAtypicalSubset H β ω) =
      insert U ((clusterPartition (lowEnergySet H ε) ξ).filter (IsAtypicalSubset H β ω)) := by
    simp [ℱ, Finset.filter_insert, hU_atyp]
  have hdisj_bi : Disjoint U (((clusterPartition (lowEnergySet H ε) ξ).filter
      (IsAtypicalSubset H β ω)).biUnion id) := by
    rw [Finset.disjoint_biUnion_right]
    exact fun C hC ↦ hU_disj C (Finset.mem_filter.mp hC).1
  refine ⟨hℱ_disj, ?_⟩
  rw [expanderGibbsPartition_junk_eq, gibbsSetProb_union_of_disjoint H β hdisj_bi,
    gibbsSetProb_biUnion H β ((clusterPartition_pairwiseDisjoint (lowEnergySet H ε) ξ).subset
      (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
    hfilt, Finset.sum_insert (fun h ↦ hU_notMem (Finset.mem_filter.mp h).1)]
  rfl

private theorem sum_atypical_lt_of_compl_le {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {β ω B : ℝ} (hB_pos : 0 < B)
    (hcompl : 2 * gibbsSetProb H β (Finset.univ \ microcanonicalShell H β ω) ≤ B)
    [DecidablePred (IsAtypicalSubset H β ω)]
    {ℱ : Finset (Finset (Fin n → ZMod 2))}
    (hdisj : (ℱ : Set (Finset (Fin n → ZMod 2))).PairwiseDisjoint id) :
    ∑ Ω ∈ ℱ.filter (IsAtypicalSubset H β ω), gibbsSetProb H β Ω < B := by
  let S := ℱ.filter (IsAtypicalSubset H β ω)
  by_cases hpos : ∃ Ω ∈ S, 0 < gibbsSetProb H β Ω
  · obtain ⟨Ω₀, hΩ₀, hΩ₀_pos⟩ := hpos
    have hatyp₀ : IsAtypicalSubset H β ω Ω₀ := (Finset.mem_filter.mp hΩ₀).2
    have hlt_inter : 2 * gibbsSetProb H β (Ω₀ ∩ microcanonicalShell H β ω) <
        gibbsSetProb H β Ω₀ := by
      by_contra hle; exact hatyp₀ ⟨hΩ₀_pos, not_lt.mp hle⟩
    have hlt₀ : gibbsSetProb H β Ω₀ <
        2 * gibbsSetProb H β (Ω₀ \ microcanonicalShell H β ω) := by
      linarith [gibbsSetProb_inter_add_sdiff H β Ω₀ (microcanonicalShell H β ω)]
    have hsum_lt : ∑ Ω ∈ S, gibbsSetProb H β Ω <
        ∑ Ω ∈ S, 2 * gibbsSetProb H β (Ω \ microcanonicalShell H β ω) :=
      Finset.sum_lt_sum (fun Ω hΩ ↦ ((Finset.mem_filter.mp hΩ).2).prob_le_two_mul_sdiff)
        ⟨Ω₀, hΩ₀, hlt₀⟩
    have hS_disj : (S : Set (Finset (Fin n → ZMod 2))).PairwiseDisjoint
        (fun Ω ↦ Ω \ microcanonicalShell H β ω) := fun Ω₁ hΩ₁ Ω₂ hΩ₂ hne ↦
      (hdisj (Finset.mem_filter.mp hΩ₁).1 (Finset.mem_filter.mp hΩ₂).1 hne).mono
        Finset.sdiff_subset Finset.sdiff_subset
    have hsum_le : ∑ Ω ∈ S, 2 * gibbsSetProb H β (Ω \ microcanonicalShell H β ω) ≤
        2 * gibbsSetProb H β (Finset.univ \ microcanonicalShell H β ω) := by
      rw [← Finset.mul_sum, ← gibbsSetProb_biUnion H β hS_disj]
      refine mul_le_mul_of_nonneg_left (gibbsSetProb_mono H β fun x hx ↦ ?_) (by norm_num)
      obtain ⟨Ω, _, hxΩ⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hxΩ).2⟩
    exact (hsum_lt.trans_le hsum_le).trans_le hcompl
  · push Not at hpos
    have hzero : ∑ Ω ∈ S, gibbsSetProb H β Ω = 0 :=
      Finset.sum_eq_zero fun Ω hΩ ↦ le_antisymm (hpos Ω hΩ) (gibbsSetProb_nonneg H β Ω)
    rwa [hzero]

/-- Strict exponential upper bound on the Gibbs weight of the junk subset of
`expanderGibbsPartition` for a full-rank `m × n` parity-check matrix with `0 < m`, `0 < n`,
`0 ≤ ω`, and `⟨ε⟩_β + ω ≤ ε`. -/
theorem expanderGibbsPartition_junk_lt {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {β ε ξ ω : ℝ} (hfull : IsFullRank H) (hm : 0 < m) (hn : 0 < n) (hω : 0 ≤ ω)
    (hε : gibbsMeanEnergyDensity H β + ω ≤ ε) :
    gibbsSetProb H β (expanderGibbsPartition H β ε ξ ω).junk <
      4 * Real.exp (-((ω * (n : ℝ)) ^ 2 / (2 * (m : ℝ)))) := by
  classical
  obtain ⟨hdisj, heq⟩ := gibbsSetProb_expanderGibbsPartition_junk_eq_sum_filter H β ε ξ ω hn hε
  rw [heq]
  exact sum_atypical_lt_of_compl_le (by positivity)
    (by linarith [hfull.gibbsSetProb_compl_microcanonicalShell_le hm hω β]) hdisj

/-- Exponential upper bound on the Gibbs weight of the junk subset of `expanderGibbsPartition`
for a full-rank `m × n` parity-check matrix with `0 < m`, `0 < n`, `0 ≤ ω`, and
`⟨ε⟩_β + ω ≤ ε`. -/
theorem expanderGibbsPartition_junk_le {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {β ε ξ ω : ℝ} (hfull : IsFullRank H) (hm : 0 < m) (hn : 0 < n) (hω : 0 ≤ ω)
    (hε : gibbsMeanEnergyDensity H β + ω ≤ ε) :
    gibbsSetProb H β (expanderGibbsPartition H β ε ξ ω).junk ≤
      4 * Real.exp (-((ω * (n : ℝ)) ^ 2 / (2 * (m : ℝ)))) :=
  (expanderGibbsPartition_junk_lt hfull hm hn hω hε).le

/-- Strict rate-independent upper bound `4 * exp (-(ω ^ 2 * n / 2))` on the Gibbs weight of the
junk subset of `expanderGibbsPartition` for any full-rank `m × n` parity-check matrix with
`0 < n`, `0 ≤ ω`, and `⟨ε⟩_β + ω ≤ ε`. -/
theorem expanderGibbsPartition_junk_lt_of_fullRank {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {β ε ξ ω : ℝ} (hfull : IsFullRank H) (hn : 0 < n) (hω : 0 ≤ ω)
    (hε : gibbsMeanEnergyDensity H β + ω ≤ ε) :
    gibbsSetProb H β (expanderGibbsPartition H β ε ξ ω).junk <
      4 * Real.exp (-(ω ^ 2 * (n : ℝ) / 2)) := by
  classical
  obtain ⟨hdisj, heq⟩ := gibbsSetProb_expanderGibbsPartition_junk_eq_sum_filter H β ε ξ ω hn hε
  rw [heq]
  exact sum_atypical_lt_of_compl_le (by positivity)
    (by linarith [hfull.gibbsSetProb_compl_microcanonicalShell_le_of_fullRank hω β]) hdisj

/-- Rate-independent upper bound `4 * exp (-(ω ^ 2 * n / 2))` on the Gibbs weight of the junk
subset of `expanderGibbsPartition` for any full-rank `m × n` parity-check matrix with `0 < n`,
`0 ≤ ω`, and `⟨ε⟩_β + ω ≤ ε`. -/
theorem expanderGibbsPartition_junk_le_of_fullRank {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {β ε ξ ω : ℝ} (hfull : IsFullRank H) (hn : 0 < n) (hω : 0 ≤ ω)
    (hε : gibbsMeanEnergyDensity H β + ω ≤ ε) :
    gibbsSetProb H β (expanderGibbsPartition H β ε ξ ω).junk ≤
      4 * Real.exp (-(ω ^ 2 * (n : ℝ) / 2)) :=
  (expanderGibbsPartition_junk_lt_of_fullRank hfull hn hω hε).le

private theorem checkCount_pos_of_isCodeExpanding {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ : ℝ} (hexp : H.IsCodeExpanding δ γ) (hn_pos : 0 < n) (hn_δ : 1 / δ ≤ (n : ℝ)) :
    0 < m := by
  let x : Fin n → ZMod 2 := Pi.single ⟨0, hn_pos⟩ (1 : ZMod 2)
  have hx_norm : hammingNorm x = 1 := by
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0) = {⟨0, hn_pos⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x]
      by_cases hj : j = ⟨0, hn_pos⟩
      · subst hj; simp
      · simp [hj]
    change #(Finset.univ.filter fun j : Fin n ↦ x j ≠ 0) = 1
    rw [hfilt, Finset.card_singleton]
  have hx_le : (hammingNorm x : ℝ) ≤ δ * (Fintype.card (Fin n) : ℝ) := by
    rw [hx_norm, Nat.cast_one, Fintype.card_fin]
    linarith [(div_le_iff₀ hexp.pos_delta).mp hn_δ]
  have hbd := hexp.bound hx_le
  rw [hx_norm, Nat.cast_one, mul_one] at hbd
  have hsyn_le : (hammingNorm (H *ᵥ x) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (by simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := H *ᵥ x))
  exact_mod_cast lt_of_lt_of_le hexp.pos_gamma (hbd.trans hsyn_le)

private theorem tendsto_exp_neg_mul_atTop {f : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto f atTop atTop) :
    Tendsto (fun k ↦ Real.exp (-(f k : ℝ) * c)) atTop (nhds 0) := by
  have hscale := Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop.comp hf)
  have hneg : Tendsto (fun k ↦ -(f k : ℝ) * c) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp hscale).congr fun k ↦ by dsimp [Function.comp]; ring
  exact Real.tendsto_exp_atBot.comp hneg

private theorem isGibbsDecomposition_expanderGibbsPartition_explicit {F : CodeFamily} {δ γ β ω : ℝ}
    (hfull : ∀ k, IsFullRank (F.matrix k)) (hexp : ∀ k, (F.matrix k).IsCodeExpanding δ γ)
    (hn : Tendsto F.blockLen atTop atTop) (hω0 : 0 < ω) (hω_lt : ω < δ * γ / 16)
    (hβ1 : Real.log (8 / (δ * γ) + 1) < β) (hβ2 : 16 * Real.log 2 / (δ * γ) < β) :
    let P : ∀ k, ConfigPartition (F.blockLen k) :=
      fun k ↦ expanderGibbsPartition (F.matrix k) β (δ * γ / 4) (δ / 8) ω
    (∀ k, ∀ Ω ∈ (P k).components, IsTypicalSubset (F.matrix k) β ω Ω) ∧
    (∀ k, 0 < F.blockLen k → ∀ Ω ∈ (P k).components,
      ∀ x ∈ Ω ∩ microcanonicalShell (F.matrix k) β ω,
      ∀ y ∈ Ω ∩ microcanonicalShell (F.matrix k) β ω,
        (hammingDist x y : ℝ) ≤
          2 * (F.blockLen k : ℝ) * (gibbsMeanEnergyDensity (F.matrix k) β + ω) / γ) ∧
    IsGibbsDecomposition F β P ∧
    (∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < F.checkCount k ∧
      gibbsSetProb (F.matrix k) β (P k).junk <
        4 * Real.exp (-((ω * (F.blockLen k : ℝ)) ^ 2 / (2 * (F.checkCount k : ℝ))))) := by
  intro P
  have hδ : 0 < δ := (hexp 0).pos_delta
  have hγ : 0 < γ := (hexp 0).pos_gamma
  have hδγ : 0 < δ * γ := mul_pos hδ hγ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ2
  have hmean_lt : ∀ k, gibbsMeanEnergyDensity (F.matrix k) β < δ * γ / 8 := fun k ↦ by
    have hle : gibbsMeanEnergyDensity (F.matrix k) β ≤ 1 / (1 + Real.exp β) := by
      rw [(hfull k).gibbsMeanEnergyDensity_eq β]
      exact div_le_div_of_nonneg_right (by linarith [(hfull k).codeRate_nonneg]) (by positivity)
    refine hle.trans_lt ?_
    have hexp_gt : 8 / (δ * γ) + 1 < Real.exp β := by
      simpa [Real.exp_log (by positivity : (0 : ℝ) < 8 / (δ * γ) + 1)] using Real.exp_lt_exp.mpr hβ1
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left (by linarith : 8 / (δ * γ) < 1 + Real.exp β)
      (by positivity : 0 < δ * γ / 8)
    have hsimp : δ * γ / 8 * (8 / (δ * γ)) = 1 := by field_simp [hδγ.ne']
    linarith
  have hε_le : ∀ k, gibbsMeanEnergyDensity (F.matrix k) β + ω ≤ δ * γ / 4 :=
    fun k ↦ by linarith [hmean_lt k]
  have hξ_le : δ / 8 ≤ δ - 2 * (δ * γ / 4) / γ := by
    have hsimp : 2 * (δ * γ / 4) / γ = δ / 2 := by field_simp [hγ.ne']; ring
    linarith
  refine ⟨fun k Ω hΩ ↦ expanderGibbsPartition_components_typical _ _ _ _ _ hΩ,
    fun k hk Ω hΩ x hx y hy ↦ expanderGibbsPartition_inter_shell_diam_le (hexp k) (by positivity)
      (by linarith) hξ_le hk hΩ hx hy, ?_, ?_⟩
  · rw [isGibbsDecomposition_iff]
    set c : ℝ := β * (δ * γ / 16) - Real.log 2
    have hc_pos : 0 < c := by dsimp [c]; linarith [(div_lt_iff₀ hδγ).mp hβ2]
    refine ⟨⟨δ / 16, by positivity, fun k ↦ Real.exp (-(F.blockLen k : ℝ) * c),
      tendsto_exp_neg_mul_atTop hc_pos hn, ?_⟩, ?_⟩
    · intro k Ω hΩ
      rcases Nat.eq_zero_or_pos (F.blockLen k) with hk0 | hk_pos
      · have hsub : Subsingleton (Fin (F.blockLen k) → ZMod 2) := by rw [hk0]; infer_instance
        obtain ⟨y, hyΩ⟩ := (P k).components_nonempty Ω hΩ
        have hbd_empty : hammingBoundary (δ / 16) Ω = ∅ := by
          ext x
          simp only [mem_hammingBoundary_iff, Finset.notMem_empty, iff_false, not_and]
          exact fun hxnot ↦ (hxnot (Subsingleton.elim x y ▸ hyΩ)).elim
        rw [hbd_empty, gibbsSetProb_empty, zero_div]
        exact (Real.exp_pos _).le
      · refine (expanderGibbsPartition_bottleneck_le hβ_pos.le (by linarith) hk_pos hΩ).trans
          (Real.exp_le_exp.mpr ?_)
        have hgap : δ * γ / 16 < δ * γ / 4 - gibbsMeanEnergyDensity (F.matrix k) β - ω := by
          linarith [hmean_lt k]
        have hbr : c ≤ β * (δ * γ / 4 - gibbsMeanEnergyDensity (F.matrix k) β - ω) -
            Real.log 2 := by dsimp [c]; linarith [mul_lt_mul_of_pos_left hgap hβ_pos]
        have hmul := mul_le_mul_of_nonneg_left hbr (Nat.cast_nonneg (α := ℝ) (F.blockLen k))
        linarith
    · have hjunk_ub : Tendsto (fun k ↦ 4 * Real.exp (-(ω ^ 2 * (F.blockLen k : ℝ) / 2)))
          atTop (nhds 0) := by
        have h : Tendsto (fun k ↦ 4 * Real.exp (-(F.blockLen k : ℝ) * (ω ^ 2 / 2)))
            atTop (nhds 0) := by
          simpa using (tendsto_exp_neg_mul_atTop (by positivity : 0 < ω ^ 2 / 2) hn).const_mul 4
        exact h.congr fun k ↦ by congr 2; ring
      refine squeeze_zero' (Eventually.of_forall fun k ↦ gibbsSetProb_nonneg ..) ?_ hjunk_ub
      filter_upwards [hn.eventually_ge_atTop 1] with k hk
      exact expanderGibbsPartition_junk_le_of_fullRank (hfull k) hk hω0.le (hε_le k)
  · obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hn.eventually_ge_atTop (max 1 ⌈1 / δ⌉₊))
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have hk_pos : 0 < F.blockLen k := (le_max_left 1 _).trans (hk₀ k hk)
    have hk_δ : 1 / δ ≤ (F.blockLen k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans (hk₀ k hk)))
    have hm_pos : 0 < F.checkCount k := checkCount_pos_of_isCodeExpanding (hexp k) hk_pos hk_δ
    exact ⟨hm_pos, expanderGibbsPartition_junk_lt (hfull k) hm_pos hk_pos hω0.le (hε_le k)⟩

/-- **Decomposition of the Gibbs State from Expansion** (`lem:gibbs_decomposition_exp`):
for every full-rank `(δ, γ)`-expanding code family `F` with diverging block length, there exist
constants `ω_star > 0` and `β_star > 0` such that for all `0 < ω < ω_star` and `β > β_star`,
the typical low-energy cluster partition `expanderGibbsPartition (F.matrix k) β (δ * γ / 4)
(δ / 8) ω` has only typical components, satisfies the microcanonical-shell diameter bound
`2 * n_k * (⟨ε⟩_β + ω) / γ`, defines a valid Gibbs state decomposition, and has exponentially
decaying junk weight strictly below `4 * exp (-((ω * n_k)^2 / (2 * m_k)))`. -/
theorem lem_gibbs_decomposition_exp {F : CodeFamily} {δ γ : ℝ}
    (hfull : ∀ k, IsFullRank (F.matrix k)) (hexp : ∀ k, (F.matrix k).IsCodeExpanding δ γ)
    (hn : Tendsto F.blockLen atTop atTop) :
    ∃ ω_star > 0, ∃ β_star > 0, ∀ ω, 0 < ω → ω < ω_star → ∀ β, β_star < β →
      let P : ∀ k, ConfigPartition (F.blockLen k) :=
        fun k ↦ expanderGibbsPartition (F.matrix k) β (δ * γ / 4) (δ / 8) ω
      (∀ k, ∀ Ω ∈ (P k).components, IsTypicalSubset (F.matrix k) β ω Ω) ∧
      (∀ k, 0 < F.blockLen k → ∀ Ω ∈ (P k).components,
        ∀ x ∈ Ω ∩ microcanonicalShell (F.matrix k) β ω,
        ∀ y ∈ Ω ∩ microcanonicalShell (F.matrix k) β ω,
          (hammingDist x y : ℝ) ≤
            2 * (F.blockLen k : ℝ) * (gibbsMeanEnergyDensity (F.matrix k) β + ω) / γ) ∧
      IsGibbsDecomposition F β P ∧
      (∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < F.checkCount k ∧
        gibbsSetProb (F.matrix k) β (P k).junk <
          4 * Real.exp (-((ω * (F.blockLen k : ℝ)) ^ 2 / (2 * (F.checkCount k : ℝ))))) := by
  have hδ : 0 < δ := (hexp 0).pos_delta
  have hγ : 0 < γ := (hexp 0).pos_gamma
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨δ * γ / 16, by positivity,
    max (Real.log (8 / (δ * γ) + 1)) (16 * Real.log 2 / (δ * γ)),
    lt_of_lt_of_le (by positivity) (le_max_right ..), fun ω hω0 hω_lt β hβ_gt ↦ ?_⟩
  exact isGibbsDecomposition_expanderGibbsPartition_explicit hfull hexp hn hω0 hω_lt
    (lt_of_le_of_lt (le_max_left ..) hβ_gt) (lt_of_le_of_lt (le_max_right ..) hβ_gt)

end ExpanderGibbsPartition

/-! ### 2. Quantitative Min-Entropy Lower Bound and Thermodynamic Identity -/

section MinEntropyBound

variable {m n : ℕ}

private theorem logb_two_exp (a : ℝ) :
    Real.logb 2 (Real.exp a) = a * Real.logb 2 (Real.exp 1) := by
  rw [Real.logb, Real.logb, Real.log_exp, Real.log_exp]; ring

/-- Quantitative non-asymptotic lower bound on the configurational min-entropy density of
`expanderGibbsPartition` (`eq:thm:pmax_upper_bound`) for a full-rank `(δ, γ)`-expanding
parity-check matrix `H`. -/
theorem gibbs_minEntropy_lower_bound {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ β ε ξ ω : ℝ} (hfull : IsFullRank H) (hexp : H.IsCodeExpanding δ γ)
    (hn : 0 < n) (hβ : 0 ≤ β) (hε0 : 0 ≤ ε) (hεδγ : ε < δ * γ / 2)
    (hξ : ξ ≤ δ - 2 * ε / γ) (hω : 0 ≤ ω)
    (hq : 2 * (gibbsMeanEnergyDensity H β + ω) / γ ≤ 1 / 2)
    (hP : (expanderGibbsPartition H β ε ξ ω).components.Nonempty) :
    codeRate m n + (1 - codeRate m n) * Real.logb 2 (1 + Real.exp (-β)) +
        β * (gibbsMeanEnergyDensity H β - ω) * Real.logb 2 (Real.exp 1) -
        Real.qaryEntropyBase 2 (2 * (gibbsMeanEnergyDensity H β + ω) / γ) - 1 / (n : ℝ) ≤
      gibbsDecompConfigMinEntropyDensity H β (expanderGibbsPartition H β ε ξ ω) := by
  set P := expanderGibbsPartition H β ε ξ ω
  set q : ℝ := 2 * (gibbsMeanEnergyDensity H β + ω) / γ
  have hγ : 0 < γ := hexp.pos_gamma
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmean_nn : 0 ≤ gibbsMeanEnergyDensity H β := by
    rw [hfull.gibbsMeanEnergyDensity_eq β, codeRate_def]
    rw [show 1 - (1 - (m : ℝ) / (n : ℝ)) = (m : ℝ) / (n : ℝ) by ring]; positivity
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hZ_pos : 0 < gibbsPartition H β := gibbsPartition_pos H β
  set M : ℝ := 2 * (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 q) *
    Real.exp (-β * ((gibbsMeanEnergyDensity H β - ω) * (n : ℝ))) / gibbsPartition H β
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hmax_le : gibbsDecompMaxWeight H β P ≤ M := by
    refine gibbsDecompMaxWeight_le H β hP fun Ω hΩ ↦ ?_
    have htyp := expanderGibbsPartition_components_typical H β ε ξ ω hΩ
    obtain ⟨x₀, hx₀⟩ := htyp.nonempty_inter
    have hsub : Ω ∩ microcanonicalShell H β ω ⊆ TauCeti.hammingBall x₀ ⌊q * (n : ℝ)⌋₊ := by
      intro y hy
      rw [TauCeti.mem_hammingBall]
      have hd := expanderGibbsPartition_inter_shell_diam_le hexp hε0 hεδγ hξ hn hΩ hx₀ hy
      rw [show 2 * (n : ℝ) * (gibbsMeanEnergyDensity H β + ω) / γ = q * (n : ℝ) by
        dsimp [q]; ring] at hd
      exact (Nat.le_floor_iff (by positivity)).mpr hd
    have hcard_le : (#(Ω ∩ microcanonicalShell H β ω) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 q) := by
      have hnat : #(Ω ∩ microcanonicalShell H β ω) ≤
          TauCeti.hammingBallVolume 2 n ⌊q * (n : ℝ)⌋₊ :=
        (Finset.card_le_card hsub).trans_eq
          (by rw [TauCeti.card_hammingBall, ZMod.card, Fintype.card_fin])
      exact (Nat.cast_le.mpr hnat).trans (TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase
        (q := 2) (n := n) (ρ := q) (by decide) hn ⟨hq0, by norm_num; exact hq⟩)
    have hmean := gibbsMeanEnergy_eq_density_mul H β hn
    have hinter_le : gibbsSetProb H β (Ω ∩ microcanonicalShell H β ω) ≤
        (#(Ω ∩ microcanonicalShell H β ω) : ℝ) *
          Real.exp (-β * ((gibbsMeanEnergyDensity H β - ω) * (n : ℝ))) /
            gibbsPartition H β := by
      rw [gibbsSetProb_eq_sum_weight_div]
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      calc
        ∑ x ∈ Ω ∩ microcanonicalShell H β ω, gibbsWeight H β x
            ≤ ∑ _x ∈ Ω ∩ microcanonicalShell H β ω,
                Real.exp (-β * ((gibbsMeanEnergyDensity H β - ω) * (n : ℝ))) := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              have hxE : (gibbsMeanEnergyDensity H β - ω) * (n : ℝ) ≤
                  (hammingNorm (H *ᵥ x) : ℝ) := by
                linarith [(abs_le.mp ((mem_microcanonicalShell_iff H β ω x).mp
                  (Finset.mem_inter.mp hx).2)).2, hmean]
              rw [gibbsWeight_def]; exact Real.exp_le_exp.mpr (by nlinarith)
        _ = (#(Ω ∩ microcanonicalShell H β ω) : ℝ) *
              Real.exp (-β * ((gibbsMeanEnergyDensity H β - ω) * (n : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    refine htyp.2.trans ?_
    dsimp [M]
    calc
      2 * gibbsSetProb H β (Ω ∩ microcanonicalShell H β ω)
          ≤ 2 * ((#(Ω ∩ microcanonicalShell H β ω) : ℝ) *
              Real.exp (-β * ((gibbsMeanEnergyDensity H β - ω) * (n : ℝ))) /
                gibbsPartition H β) := mul_le_mul_of_nonneg_left hinter_le (by norm_num)
      _ = 2 * (#(Ω ∩ microcanonicalShell H β ω) : ℝ) *
            Real.exp (-β * ((gibbsMeanEnergyDensity H β - ω) * (n : ℝ))) /
              gibbsPartition H β := by ring
      _ ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 q) *
            Real.exp (-β * ((gibbsMeanEnergyDensity H β - ω) * (n : ℝ))) /
              gibbsPartition H β := by gcongr
  have hinv_le : 1 / M ≤ 1 / gibbsDecompMaxWeight H β P :=
    one_div_le_one_div_of_le (gibbsDecompMaxWeight_pos H β hP) hmax_le
  have hlog : Real.logb 2 (1 / M) ≤ gibbsDecompConfigMinEntropy H β P := by
    rw [gibbsDecompConfigMinEntropy_def]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hinv_le
  have hlog_eq : Real.logb 2 (1 / M) =
      ((n : ℝ) - (m : ℝ)) + (m : ℝ) * Real.logb 2 (1 + Real.exp (-β)) +
        (n : ℝ) * (β * (gibbsMeanEnergyDensity H β - ω) * Real.logb 2 (Real.exp 1)) -
        (n : ℝ) * Real.qaryEntropyBase 2 q - 1 := by
    dsimp [M]
    rw [one_div_div, hfull.gibbsPartition_eq β,
      Real.logb_div (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num), mul_one, logb_two_exp,
      Nat.cast_sub hfull.le_card]
    ring
  rw [gibbsDecompConfigMinEntropyDensity_def]
  have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
  rw [hlog_eq] at hdiv
  refine (le_of_eq ?_).trans hdiv
  rw [codeRate_def]; field_simp [hn_pos.ne']; ring

/-- Thermodynamic identity connecting the free-energy and mean-energy terms in
`eq:thm:pmax_upper_bound` to the binary entropy `Real.qaryEntropyBase 2 p` at
`p = 1 / (1 + exp β)`:
`log₂ (1 + exp (-β)) + β * p * log₂ e = H₂(p)`. -/
theorem logb_one_add_exp_neg_add_beta_mul_eq_qaryEntropyBase (β : ℝ) :
    let p : ℝ := 1 / (1 + Real.exp β)
    Real.logb 2 (1 + Real.exp (-β)) + β * p * Real.logb 2 (Real.exp 1) =
      Real.qaryEntropyBase 2 p := by
  intro p
  have hdenβ : 0 < 1 + Real.exp β := by positivity
  have hden_neg : 0 < 1 + Real.exp (-β) := by positivity
  have h1mp : 1 - p = 1 / (1 + Real.exp (-β)) := by
    dsimp [p]
    rw [one_sub_div hdenβ.ne', div_eq_div_iff hdenβ.ne' hden_neg.ne']
    calc
      (1 + Real.exp β - 1) * (1 + Real.exp (-β))
          = Real.exp β + Real.exp β * Real.exp (-β) := by ring
      _ = Real.exp β + 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ = 1 * (1 + Real.exp β) := by ring
  have hp_eq : p = Real.exp (-β) / (1 + Real.exp (-β)) := by
    dsimp [p]
    rw [div_eq_div_iff hdenβ.ne' hden_neg.ne']
    calc
      1 * (1 + Real.exp (-β)) = 1 + Real.exp (-β) := one_mul _
      _ = Real.exp (-β) * Real.exp β + Real.exp (-β) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = Real.exp (-β) * (1 + Real.exp β) := by ring
  have hlog_p : Real.logb 2 p =
      -β * Real.logb 2 (Real.exp 1) - Real.logb 2 (1 + Real.exp (-β)) := by
    rw [hp_eq, Real.logb_div (Real.exp_pos _).ne' hden_neg.ne', logb_two_exp]
  have hlog_1mp : Real.logb 2 (1 - p) = -Real.logb 2 (1 + Real.exp (-β)) := by
    rw [h1mp, one_div, Real.logb_inv]
  rw [Real.qaryEntropyBase_eq_logb, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.logb_one, mul_zero, zero_sub, hlog_p, hlog_1mp]
  ring

/-- For a full-rank parity-check matrix `H`, the `ω = 0` thermal free-energy and mean-energy terms
of `gibbs_minEntropy_lower_bound` match the landscape entropy term
`(1 - codeRate m n) * H₂(1 / (1 + exp β))` identically (`eq:pmax_temperature`). -/
theorem gibbs_minEntropy_mainTerm_eq_qaryEntropyBase {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hfull : IsFullRank H) (β : ℝ) :
    (1 - codeRate m n) * Real.logb 2 (1 + Real.exp (-β)) +
        β * gibbsMeanEnergyDensity H β * Real.logb 2 (Real.exp 1) =
      (1 - codeRate m n) * Real.qaryEntropyBase 2 (1 / (1 + Real.exp β)) := by
  rw [hfull.gibbsMeanEnergyDensity_eq β,
    ← logb_one_add_exp_neg_add_beta_mul_eq_qaryEntropyBase β]
  ring

end MinEntropyBound

/-! ### 3. Main Theorem: Spin Glass Order from Expansion -/

section SpinGlassOrder

private theorem qaryEntropyBase_two_le_mul_logb_exp_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Real.qaryEntropyBase 2 q ≤ q * Real.logb 2 (Real.exp 1 / q) := by
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : (1 - q) * Real.log (1 - q)⁻¹ ≤ (1 - q) * ((1 - q)⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr h1mq)) h1mq.le
  have hlin : -(1 - q) * Real.log (1 - q) ≤ q := by
    rw [Real.log_inv] at hmul
    have hrhs : (1 - q) * ((1 - q)⁻¹ - 1) = q := by field_simp [h1mq.ne']; ring
    linarith
  have hdiv : -(1 - q) * Real.logb 2 (1 - q) ≤ q / Real.log 2 := by
    rw [Real.logb, show -(1 - q) * (Real.log (1 - q) / Real.log 2) =
      (-(1 - q) * Real.log (1 - q)) / Real.log 2 by ring]
    exact div_le_div_of_nonneg_right hlin hlog2.le
  rw [Real.qaryEntropyBase_eq_logb, Nat.cast_ofNat]
  have hlogb_exp : Real.logb 2 (Real.exp 1 / q) = 1 / Real.log 2 - Real.logb 2 q := by
    rw [Real.logb_div (Real.exp_pos 1).ne' hq0.ne', Real.logb, Real.log_exp]
  rw [show Real.logb 2 ((2 : ℝ) - 1) = 0 by norm_num, mul_zero, zero_sub, hlogb_exp]
  linarith [show q * (1 / Real.log 2 - Real.logb 2 q) =
    q / Real.log 2 - q * Real.logb 2 q by ring]

private theorem thermal_entropy_excess_ge {γ s_min c₀ r_γ C₁ β ω s : ℝ}
    (hγ : 2 < γ) (hs_min : 0 < s_min) (hs_ge : s_min ≤ s) (hs_le1 : s ≤ 1)
    (hβ_pos : 0 < β) (hω_pos : 0 < ω) (hc₀_pos : 0 < c₀) (hr_γ_lt1 : r_γ < 1)
    (hr_γ_def : r_γ = (2 / γ) * (1 + c₀)) (hgap : (1 - c₀) - r_γ = (1 - 2 / γ) / 2)
    (hC₁ : C₁ = r_γ * Real.logb 2 (2 * Real.exp 1 / (r_γ * s_min)))
    (hbracket : 1 ≤ ((1 - 2 / γ) / 2) * β * Real.logb 2 (Real.exp 1) - C₁)
    (hω_le : ω ≤ c₀ * s_min * (1 / (1 + Real.exp β))) :
    let p : ℝ := 1 / (1 + Real.exp β)
    2 * (s * p + ω) / γ ≤ 1 / 2 ∧
      s_min * p ≤ β * (s * p - ω) * Real.logb 2 (Real.exp 1) -
        Real.qaryEntropyBase 2 (2 * (s * p + ω) / γ) := by
  intro p
  have hγ0 : 0 < γ := by linarith
  have hs_pos : 0 < s := lt_of_lt_of_le hs_min hs_ge
  have hr_γ_pos : 0 < r_γ := by rw [hr_γ_def]; positivity
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_lt_half : p < 1 / 2 := by
    dsimp [p]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.one_lt_exp_iff.mpr hβ_pos])
  have hω_le_mean : ω ≤ c₀ * (s * p) :=
    hω_le.trans (by
      have h1 := mul_le_mul_of_nonneg_left hs_ge hc₀_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 hp_pos.le
      linarith)
  set q : ℝ := 2 * (s * p + ω) / γ
  have hq_le_max : q ≤ r_γ * (s * p) := by
    dsimp [q]; rw [hr_γ_def, div_le_iff₀ hγ0]
    have h1 : (2 / γ) * (1 + c₀) * (s * p) * γ = 2 * (1 + c₀) * (s * p) := by
      field_simp [hγ0.ne']
    linarith
  have hq_max_pos : 0 < r_γ * (s * p) := by positivity
  have hsp_le_half : s * p ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hs_le1 hp_pos.le).trans (by linarith)
  have hq_max_le_half : r_γ * (s * p) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hr_γ_lt1.le (mul_nonneg hs_pos.le hp_pos.le)).trans
      (by linarith)
  have hq_le_half : q ≤ 1 / 2 := hq_le_max.trans hq_max_le_half
  refine ⟨hq_le_half, ?_⟩
  have hH_mono : Real.qaryEntropyBase 2 q ≤ Real.qaryEntropyBase 2 (r_γ * (s * p)) := by
    refine (Real.qaryEntropyBase_strictMonoOn (by decide)).monotoneOn ?_ ?_ hq_le_max
    · exact ⟨by dsimp [q]; positivity, by norm_num; exact hq_le_half⟩
    · exact ⟨hq_max_pos.le, by norm_num; exact hq_max_le_half⟩
  have hH_ub : Real.qaryEntropyBase 2 (r_γ * (s * p)) ≤
      s * p * (r_γ * β * Real.logb 2 (Real.exp 1) + C₁) := by
    have h1 := qaryEntropyBase_two_le_mul_logb_exp_div hq_max_pos (by linarith)
    have harg_eq : Real.exp 1 / (r_γ * (s * p)) =
        Real.exp β * (Real.exp 1 * (1 + Real.exp (-β)) / (r_γ * s)) := by
      have hexp_split : 1 + Real.exp β = Real.exp β * (1 + Real.exp (-β)) := by
        rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
      dsimp [p]; rw [hexp_split]
      field_simp [hr_γ_pos.ne', hs_pos.ne', (Real.exp_pos β).ne']
    have hfac_le : Real.exp 1 * (1 + Real.exp (-β)) / (r_γ * s) ≤
        2 * Real.exp 1 / (r_γ * s_min) := by
      have hexp_neg_lt : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hnum : Real.exp 1 * (1 + Real.exp (-β)) ≤ 2 * Real.exp 1 := by
        have := mul_le_mul_of_nonneg_left (by linarith : 1 + Real.exp (-β) ≤ 2) (Real.exp_pos 1).le
        linarith
      exact div_le_div₀ (by positivity) hnum (by positivity)
        (mul_le_mul_of_nonneg_left hs_ge hr_γ_pos.le)
    have hlog_ub : Real.logb 2 (Real.exp 1 / (r_γ * (s * p))) ≤
        β * Real.logb 2 (Real.exp 1) + Real.logb 2 (2 * Real.exp 1 / (r_γ * s_min)) := by
      rw [harg_eq, Real.logb_mul (Real.exp_pos β).ne' (by positivity), logb_two_exp]
      exact add_le_add le_rfl (Real.logb_le_logb_of_le (by norm_num) (by positivity) hfac_le)
    calc
      Real.qaryEntropyBase 2 (r_γ * (s * p))
          ≤ r_γ * (s * p) * Real.logb 2 (Real.exp 1 / (r_γ * (s * p))) := h1
      _ ≤ r_γ * (s * p) * (β * Real.logb 2 (Real.exp 1) +
            Real.logb 2 (2 * Real.exp 1 / (r_γ * s_min))) :=
            mul_le_mul_of_nonneg_left hlog_ub hq_max_pos.le
      _ = s * p * (r_γ * β * Real.logb 2 (Real.exp 1) + C₁) := by rw [hC₁]; ring
  have hlog2e_pos : 0 < Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp]; exact div_pos one_pos (Real.log_pos (by norm_num))
  have hlb1 : (1 - c₀) * (s * p) * (β * Real.logb 2 (Real.exp 1)) ≤
      β * (s * p - ω) * Real.logb 2 (Real.exp 1) := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith : (1 - c₀) * (s * p) ≤ s * p - ω)
      (mul_pos hβ_pos hlog2e_pos).le
    linarith
  have hlb2 : s * p ≤ (1 - c₀) * (s * p) * (β * Real.logb 2 (Real.exp 1)) -
      s * p * (r_γ * β * Real.logb 2 (Real.exp 1) + C₁) := by
    have hid : (1 - c₀) * (s * p) * (β * Real.logb 2 (Real.exp 1)) -
          s * p * (r_γ * β * Real.logb 2 (Real.exp 1) + C₁) =
        s * p * (((1 - c₀) - r_γ) * β * Real.logb 2 (Real.exp 1) - C₁) := by ring
    rw [hid, hgap]
    simpa [mul_one] using mul_le_mul_of_nonneg_left hbracket (mul_pos hs_pos hp_pos).le
  have he₀_le : s_min * p ≤ s * p := mul_le_mul_of_nonneg_right hs_ge hp_pos.le
  linarith [hH_mono.trans hH_ub]

/-- **Spin Glass Order from Expansion** (`thm:sg_expanders` and Appendix D.2.3): for every
`δ > 0` and `γ > 2`, there exists a uniform critical temperature `T_star > 0` depending only on
`δ` and `γ` such that for every `0 < T < T_star`, every full-rank `(δ, γ)`-expanding code family
`F` with diverging block length realizes spin glass order (`HasSpinGlassOrder F (1 / T)`). -/
theorem thm_spin_glass_order_from_expansion {δ γ : ℝ} (hδ : 0 < δ) (hγ : 2 < γ) :
    ∃ T_star > 0, ∀ T, 0 < T → T < T_star →
      ∀ F : CodeFamily,
        (∀ k, IsFullRank (F.matrix k)) →
        (∀ k, (F.matrix k).IsCodeExpanding δ γ) →
        Tendsto F.blockLen atTop atTop →
        HasSpinGlassOrder F (1 / T) := by
  have hγ0 : 0 < γ := by linarith
  have h1m2γ : 0 < 1 - 2 / γ := sub_pos.mpr ((div_lt_one hγ0).mpr hγ)
  have h1p2γ : 0 < 1 + 2 / γ := by positivity
  set s_min : ℝ := γ * δ / 2
  have hs_min : 0 < s_min := by positivity
  set c₀ : ℝ := (1 - 2 / γ) / (2 * (1 + 2 / γ))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  set r_γ : ℝ := (2 / γ) * (1 + c₀)
  have hgap_eq : (1 - c₀) - r_γ = (1 - 2 / γ) / 2 := by
    dsimp [r_γ, c₀]; field_simp [h1p2γ.ne', hγ0.ne']; ring
  have hr_γ_lt1 : r_γ < 1 := by linarith
  have hlog2e_pos : 0 < Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp]; exact div_pos one_pos (Real.log_pos (by norm_num))
  set C₁ : ℝ := r_γ * Real.logb 2 (2 * Real.exp 1 / (r_γ * s_min))
  set β₁ : ℝ := max (Real.log (8 / (δ * γ) + 1)) (16 * Real.log 2 / (δ * γ))
  set β₂ : ℝ := (max C₁ 0 + 1) / (((1 - 2 / γ) / 2) * Real.logb 2 (Real.exp 1))
  set β_star : ℝ := max β₁ β₂
  have hβ_star_pos : 0 < β_star := lt_of_lt_of_le
    (lt_of_lt_of_le (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
      (le_max_right ..)) (le_max_left ..)
  refine ⟨1 / β_star, by positivity, fun T hT0 hTlt F hfull hexp hn ↦ ?_⟩
  set β : ℝ := 1 / T
  have hβ_gt : β_star < β :=
    (lt_div_iff₀ hT0).mpr (by linarith [(lt_div_iff₀ hβ_star_pos).mp hTlt])
  have hβ_pos : 0 < β := hβ_star_pos.trans hβ_gt
  have hβ_gt_β₁ : β₁ < β := lt_of_le_of_lt (le_max_left ..) hβ_gt
  have hβ_gt_β₂ : β₂ < β := lt_of_le_of_lt (le_max_right ..) hβ_gt
  set p : ℝ := 1 / (1 + Real.exp β)
  have hp_pos : 0 < p := by dsimp [p]; positivity
  set ω : ℝ := min (δ * γ / 32) (c₀ * s_min * p)
  have hω_pos : 0 < ω := lt_min (by positivity) (by positivity)
  have hω_lt : ω < δ * γ / 16 := lt_of_le_of_lt (min_le_left ..) (by linarith [mul_pos hδ hγ0])
  set P : ∀ k, ConfigPartition (F.blockLen k) :=
    fun k ↦ expanderGibbsPartition (F.matrix k) β (δ * γ / 4) (δ / 8) ω
  have hdecomp : IsGibbsDecomposition F β P :=
    (isGibbsDecomposition_expanderGibbsPartition_explicit hfull hexp hn hω_pos hω_lt
      (lt_of_le_of_lt (le_max_left ..) hβ_gt_β₁)
      (lt_of_le_of_lt (le_max_right ..) hβ_gt_β₁)).2.2.1
  have hjunk_tendsto : Tendsto (fun k ↦ gibbsSetProb (F.matrix k) β (P k).junk) atTop (nhds 0) :=
    ((isGibbsDecomposition_iff F β P).mp hdecomp).2
  set e₀ : ℝ := s_min * p
  have he₀_pos : 0 < e₀ := by dsimp [e₀]; positivity
  set δ_j : ℝ := min 1 ((e₀ / 4) / (1 + e₀ / 2))
  have hev_junk : ∀ᶠ k in atTop, gibbsSetProb (F.matrix k) β (P k).junk < δ_j :=
    hjunk_tendsto.eventually (gt_mem_nhds (lt_min one_pos (by positivity)))
  set N₀ : ℕ := max 1 (max ⌈2 / δ⌉₊ ⌈2 / e₀⌉₊)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((hn.eventually_ge_atTop N₀).and hev_junk)
  have hbracket : 1 ≤ ((1 - 2 / γ) / 2) * β * Real.logb 2 (Real.exp 1) - C₁ := by
    have hmul := (div_lt_iff₀ (mul_pos (by linarith : 0 < (1 - 2 / γ) / 2) hlog2e_pos)).mp hβ_gt_β₂
    linarith [le_max_left C₁ 0]
  have hξ_le : δ / 8 ≤ δ - 2 * (δ * γ / 4) / γ := by
    have hsimp : 2 * (δ * γ / 4) / γ = δ / 2 := by field_simp [hγ0.ne']; ring
    linarith
  rw [hasSpinGlassOrder_iff]
  refine ⟨P, hdecomp, e₀ / 2, by positivity, e₀ / 4, by positivity, k₀, fun k hk ↦ ?_⟩
  obtain ⟨hk_len, hk_junk⟩ := hk₀ k hk
  have hk_pos : 0 < F.blockLen k := (le_max_left 1 _).trans hk_len
  have hk_rpos : (0 : ℝ) < (F.blockLen k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_δ : 2 / δ ≤ (F.blockLen k : ℝ) :=
    (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (((le_max_left ..).trans (le_max_right ..)).trans hk_len))
  have hk_inv : 1 / (F.blockLen k : ℝ) ≤ e₀ / 2 := by
    have hk_e₀ : 2 / e₀ ≤ (F.blockLen k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        (((le_max_right ..).trans (le_max_right ..)).trans hk_len))
    rw [div_le_iff₀ hk_rpos]; linarith [(div_le_iff₀ he₀_pos).mp hk_e₀]
  have hjunk_lt1 : gibbsSetProb (F.matrix k) β (P k).junk < 1 :=
    lt_of_lt_of_le hk_junk (min_le_left ..)
  have hjunk_small : gibbsSetProb (F.matrix k) β (P k).junk ≤ (e₀ / 4) / (1 + e₀ / 2) :=
    (lt_of_lt_of_le hk_junk (min_le_right ..)).le
  have hPk_ne : (P k).components.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum := (P k).sum_gibbsSetProb_add_junk (F.matrix k) β
    rw [hemp, Finset.sum_empty, zero_add] at hsum; linarith
  set s_k : ℝ := (F.checkCount k : ℝ) / (F.blockLen k : ℝ)
  have hs_k_ge : s_min ≤ s_k :=
    (IsCodeExpanding.checkDensity_ge (hfull k) (hexp k) (by linarith) hk_δ).2
  have hs_k_le1 : s_k ≤ 1 := (div_le_one hk_rpos).mpr (Nat.cast_le.mpr (hfull k).le_card)
  have h1mr : 1 - codeRate (F.checkCount k) (F.blockLen k) = s_k := by
    rw [codeRate_def]; dsimp [s_k]; ring
  have hmean_eq : gibbsMeanEnergyDensity (F.matrix k) β = s_k * p := by
    rw [(hfull k).gibbsMeanEnergyDensity_eq β, h1mr]; dsimp [p]; ring
  obtain ⟨hq_le_half, hdiff_ge⟩ := thermal_entropy_excess_ge hγ hs_min hs_k_ge hs_k_le1 hβ_pos
    hω_pos hc₀_pos hr_γ_lt1 rfl hgap_eq rfl hbracket (min_le_right ..)
  rw [← hmean_eq] at hq_le_half hdiff_ge
  have hlog_pos : 0 ≤ (1 - codeRate (F.checkCount k) (F.blockLen k)) *
      Real.logb 2 (1 + Real.exp (-β)) := by
    rw [h1mr]
    exact mul_nonneg (lt_of_lt_of_le hs_min hs_k_ge).le
      (Real.logb_nonneg (by norm_num) (by linarith [Real.exp_pos (-β)]))
  have hmin_lb := gibbs_minEntropy_lower_bound (hfull k) (hexp k) hk_pos hβ_pos.le
    (by positivity) (by linarith) hξ_le hω_pos.le hq_le_half hPk_ne
  have hmin_ge : codeRate (F.checkCount k) (F.blockLen k) + e₀ / 2 ≤
      gibbsDecompConfigMinEntropyDensity (F.matrix k) β (P k) := by
    have : e₀ = s_min * p := rfl
    linarith
  have hrate_nn : 0 ≤ codeRate (F.checkCount k) (F.blockLen k) := (hfull k).codeRate_nonneg
  have hrate_le1 : codeRate (F.checkCount k) (F.blockLen k) ≤ 1 := by
    rw [codeRate_def]; linarith [lt_of_lt_of_le hs_min hs_k_ge]
  have hent_lb : (1 - gibbsSetProb (F.matrix k) β (P k).junk) *
      gibbsDecompConfigMinEntropyDensity (F.matrix k) β (P k) ≤
      gibbsDecompConfigEntropyDensity (F.matrix k) β (P k) := by
    rw [gibbsDecompConfigMinEntropyDensity_def, gibbsDecompConfigEntropyDensity_def,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (one_sub_junk_mul_gibbsDecompConfigMinEntropy_le (F.matrix k) β (P k)) hk_rpos.le
  have hjunk_err : gibbsSetProb (F.matrix k) β (P k).junk *
      (codeRate (F.checkCount k) (F.blockLen k) + e₀ / 2) ≤ e₀ / 4 := by
    have hmul : gibbsSetProb (F.matrix k) β (P k).junk * (1 + e₀ / 2) ≤ e₀ / 4 :=
      (le_div_iff₀ (by positivity)).mp hjunk_small
    exact (mul_le_mul_of_nonneg_left (by linarith :
      codeRate (F.checkCount k) (F.blockLen k) + e₀ / 2 ≤ 1 + e₀ / 2)
      (gibbsSetProb_nonneg ..)).trans hmul
  have hprod_ge := mul_le_mul_of_nonneg_left hmin_ge
    (by linarith : 0 ≤ 1 - gibbsSetProb (F.matrix k) β (P k).junk)
  refine ⟨by linarith, ?_⟩
  rw [(hfull k).groundStateEntropyDensity_eq_codeRate hk_pos]
  linarith [show (1 - gibbsSetProb (F.matrix k) β (P k).junk) *
      (codeRate (F.checkCount k) (F.blockLen k) + e₀ / 2) =
    codeRate (F.checkCount k) (F.blockLen k) + e₀ / 2 -
      gibbsSetProb (F.matrix k) β (P k).junk *
        (codeRate (F.checkCount k) (F.blockLen k) + e₀ / 2) by ring]

end SpinGlassOrder

/-! ### 4. Unconditional Gallager LDPC Instantiations and Intended-Domain Non-Vacuity -/

section GallagerInstantiations

/-- Existence of a deterministic full-rank `(r, ℓ)`-sparse `(δ, ℓ / 2)`-code-expanding Gallager
LDPC code family of constant rate `1 - ℓ / r` with diverging block length for every odd `ℓ ≥ 5`
and `r > ℓ`. -/
theorem exists_gallager_codeFamily {ℓ r : ℕ} (hℓ_odd : Odd ℓ) (hℓ : 5 ≤ ℓ) (hℓr : ℓ < r) :
    ∃ δ > 0, ∃ F : CodeFamily,
      Tendsto F.blockLen atTop atTop ∧
      (∀ k, 0 < F.blockLen k) ∧
      (∀ k, IsFullRank (F.matrix k)) ∧
      (∀ k, IsSparseMatrix (F.matrix k) r ℓ) ∧
      (∀ k, (F.matrix k).IsCodeExpanding δ ((ℓ : ℝ) / 2)) ∧
      (∀ k, codeRate (F.checkCount k) (F.blockLen k) = 1 - (ℓ : ℝ) / (r : ℝ)) := by
  have hℓ_r : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hη1 : (1 / 2 : ℝ) < 1 - 2 / (ℓ : ℝ) := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hℓ_r
    linarith
  obtain ⟨δ, hδ0, _, N₀, hExist⟩ :=
    InformationTheory.GallagerEnsemble.exists_fullRank_sparse_expanding_gallager
      hℓ_odd (by omega) hℓr (by norm_num : (0 : ℝ) < 1 / 2) hη1
  have hr_pos : 0 < r := by omega
  have hmat_exists : ∀ k : ℕ, ∃ H : Matrix (Fin (ℓ * (N₀ + k + 1))) (Fin (r * (N₀ + k + 1)))
      (ZMod 2),
      H.rank = ℓ * (N₀ + k + 1) ∧ (∀ c, hammingNorm (H c) ≤ r) ∧
      (∀ v, hammingNorm (fun c ↦ H c v) ≤ ℓ) ∧ H.IsCodeExpanding δ ((1 / 2 : ℝ) * (ℓ : ℝ)) :=
    fun k ↦ hExist (by ring) ((by omega : N₀ ≤ N₀ + k + 1).trans (Nat.le_mul_of_pos_left _ hr_pos))
  let F : CodeFamily :=
    { blockLen := fun k ↦ r * (N₀ + k + 1)
      checkCount := fun k ↦ ℓ * (N₀ + k + 1)
      matrix := fun k ↦ Classical.choose (hmat_exists k) }
  have hspec := fun k ↦ Classical.choose_spec (hmat_exists k)
  refine ⟨δ, hδ0, F,
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦
      (by omega : b ≤ N₀ + k + 1).trans (Nat.le_mul_of_pos_left _ hr_pos)⟩,
    fun k ↦ Nat.mul_pos hr_pos (by omega),
    fun k ↦ (isFullRank_iff (F.matrix k)).mpr (hspec k).1,
    fun k ↦ (isSparseMatrix_iff (F.matrix k) r ℓ).mpr ⟨(hspec k).2.1, (hspec k).2.2.1⟩,
    fun k ↦ by
      have hγeq : (1 / 2 : ℝ) * (ℓ : ℝ) = (ℓ : ℝ) / 2 := by ring
      dsimp [F]
      simpa only [hγeq] using (hspec k).2.2.2,
    fun k ↦ by
      rw [codeRate_def]; dsimp [F]; push_cast
      have hden : (0 : ℝ) < (N₀ : ℝ) + (k : ℝ) + 1 := by positivity
      have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
      field_simp [hden.ne', hr_rpos.ne']⟩

/-- **Unconditional Gallager LDPC instantiation** (Section 4.3.2, Appendix D.1, Appendix D.2.3,
and Appendix E.2): for every odd `ℓ ≥ 5` and `r > ℓ`, there exist a full-rank `(r, ℓ)`-sparse
`(δ, ℓ / 2)`-expanding code family `F` of rate `1 - ℓ / r` and `T_star > 0` simultaneously
realizing (i) spin glass order `HasSpinGlassOrder F (1 / T)` for all `0 < T < T_star`,
(ii) energy-landscape shattering and incongruence (`thm_energy_landscape_shattering`), and
(iii) exponentially many pairwise `(> δ * n_k)`-separated positive-energy bottoms of
`(δ, ℓ / 2 - 2)`-linear energy wells and ground-state-free clusters (`thm_low_energy_separated`,
`thm_energy_landscape_linear`). -/
theorem exists_gallager_spinGlassOrder {ℓ r : ℕ} (hℓ_odd : Odd ℓ) (hℓ : 5 ≤ ℓ) (hℓr : ℓ < r) :
    ∃ F : CodeFamily, ∃ δ > 0, ∃ γ > 2, ∃ T_star > 0,
      γ = (ℓ : ℝ) / 2 ∧
      Tendsto F.blockLen atTop atTop ∧
      (∀ k, 0 < F.blockLen k) ∧
      (∀ k, IsFullRank (F.matrix k)) ∧
      (∀ k, IsSparseMatrix (F.matrix k) r ℓ) ∧
      (∀ k, (F.matrix k).IsCodeExpanding δ γ) ∧
      (∀ k, codeRate (F.checkCount k) (F.blockLen k) = 1 - (ℓ : ℝ) / (r : ℝ)) ∧
      (∀ T, 0 < T → T < T_star → HasSpinGlassOrder F (1 / T)) ∧
      (∃ ε_star > 0, ε_star < δ * γ / 2 ∧
        ∀ ε, 0 < ε → ε < ε_star →
          ∃ c₁ > 0, ∃ c₂ > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ξ, ξ ≤ δ - 2 * ε / γ →
            c₁ ≤ landscapeConfigMinEntropyDensity (F.matrix k) ε ξ ∧
            c₂ + landscapeConfigEntropyDensity (F.matrix k) 0 ξ ≤
              landscapeConfigEntropyDensity (F.matrix k) ε ξ ∧
            landscapeConfigEntropyDensity (F.matrix k) 0 ξ = 1 - (ℓ : ℝ) / (r : ℝ)) ∧
      (∀ k, ∃ C : Finset (Fin (F.checkCount k)),
        ∃ xState : Finset (Fin (F.checkCount k)) → (Fin (F.blockLen k) → ZMod 2),
          HasDisjointCheckSupports (F.matrix k) C ∧
          ((ℓ : ℝ) / (r : ℝ) / (1 + (ℓ : ℝ) * (r : ℝ))) * (F.blockLen k : ℝ) ≤ (#C : ℝ) ∧
          (∀ S ⊆ C, ∀ z ∈ (F.matrix k).checkedBy,
            syndromeEnergy (F.matrix k) (xState S + z) = #S ∧
            IsBottomOfLinearEnergyWell (F.matrix k) δ (γ - 2) (xState S + z)) ∧
          (∀ S₁ ⊆ C, ∀ S₂ ⊆ C, S₁ ≠ S₂ →
            ∀ z₁ ∈ (F.matrix k).checkedBy, ∀ z₂ ∈ (F.matrix k).checkedBy,
              δ * (F.blockLen k : ℝ) <
                (hammingDist (xState S₁ + z₁) (xState S₂ + z₂) : ℝ)) ∧
          (∀ S ⊆ C, S.Nonempty →
            ∀ z₁ ∈ (F.matrix k).checkedBy, ∀ z₂ ∈ (F.matrix k).checkedBy,
              δ * (F.blockLen k : ℝ) < (hammingDist (xState S + z₁) z₂ : ℝ)) ∧
          (∀ ε ξ : ℝ, 0 < ε → ε < δ * γ / 2 →
            ε < (ℓ : ℝ) / (r : ℝ) / (1 + (ℓ : ℝ) * (r : ℝ)) →
            ξ ≤ δ - 2 * ε / γ → 1 ≤ ⌊ε * (F.blockLen k : ℝ)⌋₊ →
            1 < ((ℓ : ℝ) / (r : ℝ) / (1 + (ℓ : ℝ) * (r : ℝ))) / ε ∧
            ((2 : ℝ) ^ (F.blockLen k - F.checkCount k)) *
                (((ℓ : ℝ) / (r : ℝ) / (1 + (ℓ : ℝ) * (r : ℝ))) / ε) ^
                  ⌊ε * (F.blockLen k : ℝ)⌋₊ ≤
              (#(nonGroundClusters (F.matrix k) ε ξ) : ℝ))) := by
  obtain ⟨δ, hδ0, F, hn, hn_pos, hfull, hsparse, hexp, hrate⟩ :=
    exists_gallager_codeFamily hℓ_odd hℓ hℓr
  set γ : ℝ := (ℓ : ℝ) / 2
  have hγ_gt2 : 2 < γ := by
    have hℓ_r : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    dsimp [γ]; linarith
  obtain ⟨T_star, hT_star_pos, hSGO⟩ := thm_spin_glass_order_from_expansion hδ0 hγ_gt2
  obtain ⟨ε_star, hε_star_pos, hε_star_lt, hLand⟩ := thm_energy_landscape_shattering hδ0 hγ_gt2
  refine ⟨F, δ, hδ0, γ, hγ_gt2, T_star, hT_star_pos, rfl, hn, hn_pos, hfull, hsparse, hexp, hrate,
    fun T hT0 hTlt ↦ hSGO T hT0 hTlt F hfull hexp hn, ?_, ?_⟩
  · refine ⟨ε_star, hε_star_pos, hε_star_lt, fun ε hε0 hεlt ↦ ?_⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀⟩ := hLand ε hε0 hεlt
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hn.eventually_ge_atTop N₀)
    refine ⟨c₁, hc₁, c₂, hc₂, k₀, fun k hk ξ hξ ↦ ?_⟩
    obtain ⟨h1, h2, h3, _⟩ := hN₀ _ _ (F.matrix k) (hk₀ k hk) (hfull k) (hexp k) ξ hξ
    exact ⟨h1, h2, h3.trans (hrate k)⟩
  · intro k
    have h1mr : 1 - codeRate (F.checkCount k) (F.blockLen k) = (ℓ : ℝ) / (r : ℝ) := by
      rw [hrate k]; ring
    obtain ⟨C, xState, hCdisj, hCrate, hWells, hSep, hGnd, _, _, _⟩ :=
      thm_energy_landscape_linear (hfull k) (hsparse k) (hexp k) hγ_gt2 (hn_pos k)
    rw [h1mr] at hCrate
    refine ⟨C, xState, hCdisj, hCrate, hWells, hSep, hGnd, fun ε ξ hε0 hεδγ hεr hξ hfl ↦ ?_⟩
    have hclust := exp_lower_bound_choose_nonGroundClusters (hfull k) (hsparse k) (hexp k)
      (by linarith) (hn_pos k) hε0 hεδγ (by rwa [h1mr]) hξ hfl
    rwa [h1mr] at hclust

/-- Concrete unconditional instantiation for the `(5, 6)`-LDPC Gallager ensemble (rate `1 / 6`,
`(6, 5)`-sparse, full-rank, expansion slope `γ = 5 / 2 > 2`), realizing spin glass order
`HasSpinGlassOrder F (1 / T)` for all `0 < T < T_star`. -/
theorem exists_gallager_5_6_spinGlassOrder :
    ∃ F : CodeFamily, ∃ δ > 0, ∃ T_star > 0,
      Tendsto F.blockLen atTop atTop ∧
      (∀ k, 0 < F.blockLen k) ∧
      (∀ k, IsFullRank (F.matrix k)) ∧
      (∀ k, IsSparseMatrix (F.matrix k) 6 5) ∧
      (∀ k, (F.matrix k).IsCodeExpanding δ (5 / 2)) ∧
      (∀ k, codeRate (F.checkCount k) (F.blockLen k) = 1 / 6) ∧
      (∀ T, 0 < T → T < T_star → HasSpinGlassOrder F (1 / T)) := by
  obtain ⟨F, δ, hδ0, γ, _, T_star, hT_star_pos, hγeq, hn, hn_pos, hfull, hsparse, hexp, hrate,
    hSGO, _, _⟩ :=
    exists_gallager_spinGlassOrder (ℓ := 5) (r := 6) ⟨2, by norm_num⟩ (by decide) (by decide)
  have hγ52 : γ = 5 / 2 := by rw [hγeq]; norm_num
  have hr16 : (1 : ℝ) - (5 : ℕ) / (6 : ℕ) = 1 / 6 := by norm_num
  refine ⟨F, δ, hδ0, T_star, hT_star_pos, hn, hn_pos, hfull, hsparse,
    fun k ↦ by rw [← hγ52]; exact hexp k,
    fun k ↦ by rw [hrate k]; exact hr16, hSGO⟩

/-- Unconditional non-degenerate witness for `energy_barrier_along_path`: there exists a
`(δ, γ)`-expanding parity-check matrix with `0 < ε < δ * γ / 2`, `0 < ξ ≤ δ - 2 * ε / γ`,
a low-energy starting configuration `x`, a configuration `y` at Hamming distance strictly greater
than `δ * n`, and a `ξ`-step path from `x` to `y` that crosses a state with syndrome energy
strictly exceeding `ε * n`. -/
theorem exists_energy_barrier_along_path_witness :
    ∃ (m n : ℕ) (H : Matrix (Fin m) (Fin n) (ZMod 2)) (δ γ ε ξ : ℝ)
      (x y : Fin n → ZMod 2) (v : List (Fin n → ZMod 2)),
      H.IsCodeExpanding δ γ ∧ 0 < ε ∧ ε < δ * γ / 2 ∧ 0 < ξ ∧ ξ ≤ δ - 2 * ε / γ ∧
      δ * (n : ℝ) < (hammingDist x y : ℝ) ∧
      (syndromeEnergy H x : ℝ) ≤ ε * (n : ℝ) ∧
      IsXiStepPath Finset.univ ξ v ∧ v.head? = some x ∧ v.getLast? = some y ∧
      ∃ z ∈ v, ε * (n : ℝ) < (syndromeEnergy H z : ℝ) := by
  obtain ⟨F, δ, hδ0, _, _, hn, hn_pos, hfull, _, hexp, _, _⟩ :=
    exists_gallager_5_6_spinGlassOrder
  set γ : ℝ := 5 / 2
  set ε : ℝ := δ / 2
  set ξ : ℝ := 3 * δ / 5
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hεδγ : ε < δ * γ / 2 := by dsimp [ε, γ]; linarith
  have hξ0 : 0 < ξ := by dsimp [ξ]; positivity
  have hξ : ξ ≤ δ - 2 * ε / γ := by dsimp [ξ, ε, γ]; linarith
  have hlen_real : Tendsto (fun k ↦ (F.blockLen k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  obtain ⟨k, hk⟩ := (hlen_real.eventually_gt_atTop (max (2 / δ) (1 / ξ))).exists
  set n : ℕ := F.blockLen k
  set m : ℕ := F.checkCount k
  set H : Matrix (Fin m) (Fin n) (ZMod 2) := F.matrix k
  have hn_gt_2δ : 2 / δ ≤ (n : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hk)
  have h1_lt_ξn : (1 : ℝ) < ξ * (n : ℝ) := by
    have hgt : 1 / ξ < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have hmul := (div_lt_iff₀ hξ0).mp hgt
    linarith
  have hδ_lt_one : δ < 1 :=
    (IsCodeExpanding.checkDensity_ge (hfull k) (hexp k) (by norm_num) hn_gt_2δ).1
  let x : Fin n → ZMod 2 := 0
  let y : Fin n → ZMod 2 := fun _ ↦ 1
  have hdist_xy : hammingDist x y = n := by
    simp [x, y, hammingDist]
  have hxy : δ * (n : ℝ) < (hammingDist x y : ℝ) := by
    rw [hdist_xy]
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hn_pos k)
    nlinarith
  have hx : (syndromeEnergy H x : ℝ) ≤ ε * (n : ℝ) := by
    simp only [x, syndromeEnergy_zero, Nat.cast_zero]
    positivity
  let f : Fin (n + 1) → (Fin n → ZMod 2) := fun i j ↦ if (j : ℕ) < (i : ℕ) then 1 else 0
  let v : List (Fin n → ZMod 2) := List.ofFn f
  have hv_ne : v ≠ [] := by simp [v]
  have hv_head : v.head? = some x := by
    rw [show v = f 0 :: List.ofFn (fun i : Fin n ↦ f i.succ) from List.ofFn_succ]
    simp only [List.head?_cons, Option.some.injEq]
    ext j
    simp [f, x]
  have hv_last : v.getLast? = some y := by
    have hv_len : v.length = n + 1 := List.length_ofFn
    rw [List.getLast?_eq_getElem?, hv_len, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by rw [hv_len]; omega)]
    congr 1
    change (List.ofFn f)[n]'(by simp) = y
    rw [List.getElem_ofFn]
    ext j
    simp [f, y, j.isLt]
  have hv_chain : v.IsChain (fun a b ↦ (hammingDist a b : ℝ) < ξ * (n : ℝ)) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi_n : i < n := by
      have : i + 1 < n + 1 := by simpa [v] using hi
      omega
    have hvi : v[i] = f ⟨i, by omega⟩ := List.getElem_ofFn (by rw [List.length_ofFn]; omega)
    have hvi1 : v[i + 1] = f ⟨i + 1, by omega⟩ :=
      List.getElem_ofFn (by rw [List.length_ofFn]; omega)
    rw [hvi, hvi1]
    have hfilt : (Finset.univ.filter fun j : Fin n ↦
        f ⟨i, by omega⟩ j ≠ f ⟨i + 1, by omega⟩ j) = {⟨i, hi_n⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
      constructor
      · intro hne
        by_cases hlt : (j : ℕ) < i
        · have hlt1 : (j : ℕ) < i + 1 := by omega
          simp [hlt, hlt1] at hne
        · by_cases heq : (j : ℕ) = i
          · exact Fin.ext heq
          · have hnot1 : ¬ (j : ℕ) < i + 1 := by omega
            simp [hlt, hnot1] at hne
      · intro hj
        subst hj
        simp
    have hdist1 : hammingDist (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) = 1 := by
      rw [hammingDist, hfilt, Finset.card_singleton]
    rw [hdist1, Nat.cast_one]
    exact h1_lt_ξn
  have hv : IsXiStepPath Finset.univ ξ v :=
    ⟨hv_ne, fun _ _ ↦ Finset.mem_univ _, hv_chain⟩
  have hbar := energy_barrier_along_path (hexp k) hxy hεδγ hξ hx hv hv_head hv_last
  exact ⟨m, n, H, δ, γ, ε, ξ, x, y, v, hexp k, hε0, hεδγ, hξ0, hξ, hxy, hx, hv, hv_head, hv_last,
    hbar⟩

/-- Unconditional non-degenerate witness for `cluster_diameter_le`: there exists a
`(δ, γ)`-expanding parity-check matrix with `0 < ε < δ * γ / 2`, `0 < ξ ≤ δ - 2 * ε / γ`,
and two distinct configurations `x ≠ y` that are `ξ`-connected in `lowEnergySet H ε` and
satisfy `d_H(x, y) ≤ (2 * ε / γ) * n`. -/
theorem exists_cluster_diameter_witness :
    ∃ (m n : ℕ) (H : Matrix (Fin m) (Fin n) (ZMod 2)) (δ γ ε ξ : ℝ)
      (x y : Fin n → ZMod 2),
      H.IsCodeExpanding δ γ ∧ 0 < ε ∧ ε < δ * γ / 2 ∧ 0 < ξ ∧ ξ ≤ δ - 2 * ε / γ ∧
      x ≠ y ∧ XiConnected (lowEnergySet H ε) ξ x y ∧
      (hammingDist x y : ℝ) ≤ (2 * ε / γ) * (n : ℝ) := by
  obtain ⟨F, δ, hδ0, _, _, hn, hn_pos, _, hsparse, hexp, _, _⟩ :=
    exists_gallager_5_6_spinGlassOrder
  set γ : ℝ := 5 / 2
  set ε : ℝ := δ / 2
  set ξ : ℝ := 3 * δ / 5
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hεδγ : ε < δ * γ / 2 := by dsimp [ε, γ]; linarith
  have hξ0 : 0 < ξ := by dsimp [ξ]; positivity
  have hξ : ξ ≤ δ - 2 * ε / γ := by dsimp [ξ, ε, γ]; linarith
  have hlen_real : Tendsto (fun k ↦ (F.blockLen k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  obtain ⟨k, hk⟩ := (hlen_real.eventually_gt_atTop (max (5 / ε) (1 / ξ))).exists
  set n : ℕ := F.blockLen k
  set m : ℕ := F.checkCount k
  set H : Matrix (Fin m) (Fin n) (ZMod 2) := F.matrix k
  have h5_le : (5 : ℝ) ≤ ε * (n : ℝ) := by
    have hgt : 5 / ε < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
    have hmul := (div_lt_iff₀ hε0).mp hgt
    linarith
  have h1_lt_ξn : (1 : ℝ) < ξ * (n : ℝ) := by
    have hgt : 1 / ξ < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have hmul := (div_lt_iff₀ hξ0).mp hgt
    linarith
  let j₀ : Fin n := ⟨0, hn_pos k⟩
  let x : Fin n → ZMod 2 := 0
  let y : Fin n → ZMod 2 := Pi.single j₀ 1
  have hne : x ≠ y := by
    intro hxy
    have h0 := congrFun hxy j₀
    simp [x, y] at h0
  have hx_mem : x ∈ lowEnergySet H ε := zero_mem_lowEnergySet H hε0.le
  have hy_syn : H *ᵥ y = H.col j₀ := by
    ext i
    simp [y, Matrix.mulVec, dotProduct, Matrix.col, Pi.single_apply]
  have hy_mem : y ∈ lowEnergySet H ε := by
    rw [mem_lowEnergySet_iff, hy_syn]
    have hcol_le : (hammingNorm (H.col j₀) : ℝ) ≤ (5 : ℝ) :=
      Nat.cast_le.mpr ((hsparse k).2 j₀)
    exact hcol_le.trans h5_le
  have hdist1 : hammingDist x y = 1 := by
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x, y,
        Pi.zero_apply]
      by_cases hj : j = j₀
      · subst hj; simp
      · simp [hj, Pi.single_eq_of_ne]
    rw [hammingDist, hfilt, Finset.card_singleton]
  have hconn : XiConnected (lowEnergySet H ε) ξ x y :=
    xiConnected_of_hammingDist_lt hx_mem hy_mem (by rw [hdist1, Nat.cast_one]; exact h1_lt_ξn)
  have hdiam := cluster_diameter_le (hexp k) hε0.le hξ hconn
  exact ⟨m, n, H, δ, γ, ε, ξ, x, y, hexp k, hε0, hεδγ, hξ0, hξ, hne, hconn, hdiam⟩

/-- Unconditional non-degenerate witness for `tendsto_gibbs_bottleneck_around_lowEnergy_state`:
there exists an expanding code family with diverging block length, low-energy reference states,
and inverse temperature `β > log 2 / (ε - ε_x)` whose relative Gibbs bottleneck ratio vanishes
along the family. -/
theorem exists_tendsto_gibbs_bottleneck_witness :
    ∃ (F : CodeFamily) (δ γ β ε_x ε η : ℝ) (x : ∀ k, Fin (F.blockLen k) → ZMod 2),
      Tendsto F.blockLen atTop atTop ∧
      (∀ k, (F.matrix k).IsCodeExpanding δ γ) ∧
      ε_x < ε ∧ 0 < η ∧ η ≤ δ - 2 * ε / γ ∧
      Real.log 2 / (ε - ε_x) < β ∧
      (∀ k, (syndromeEnergy (F.matrix k) (x k) : ℝ) ≤ ε_x * (F.blockLen k : ℝ)) ∧
      Tendsto (fun k ↦
        gibbsSetProb (F.matrix k) β (hammingBoundary η (lowEnergyBall (x k) (2 * ε / γ))) /
          gibbsSetProb (F.matrix k) β (lowEnergyBall (x k) (2 * ε / γ)))
        atTop (nhds 0) := by
  obtain ⟨F, δ, hδ0, _, _, hn, _, _, _, hexp, _, _⟩ := exists_gallager_5_6_spinGlassOrder
  set γ : ℝ := 5 / 2
  set ε_x : ℝ := 0
  set ε : ℝ := δ / 2
  set η : ℝ := δ / 2
  set β : ℝ := 4 / δ
  let x : ∀ k, Fin (F.blockLen k) → ZMod 2 := fun _ ↦ 0
  have hεx : ε_x < ε := by dsimp [ε_x, ε]; positivity
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη : η ≤ δ - 2 * ε / γ := by dsimp [η, ε, γ]; linarith
  have hβ : Real.log 2 / (ε - ε_x) < β := by
    have hlog2_lt : Real.log 2 < 2 := by
      have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hdiff_pos : 0 < ε - ε_x := sub_pos.mpr hεx
    rw [div_lt_iff₀ hdiff_pos]
    have hδ_ne : δ ≠ 0 := by linarith
    have hmul : β * (ε - ε_x) = 2 := by
      dsimp [β, ε, ε_x]
      field_simp [hδ_ne]
      ring
    linarith
  have hx : ∀ k, (syndromeEnergy (F.matrix k) (x k) : ℝ) ≤ ε_x * (F.blockLen k : ℝ) := by
    intro k
    simp [x, ε_x]
  have htend := tendsto_gibbs_bottleneck_around_lowEnergy_state x hn hexp hεx hη hβ hx
  exact ⟨F, δ, γ, β, ε_x, ε, η, x, hn, hexp, hεx, hη0, hη, hβ, hx, htend⟩

end GallagerInstantiations

end Papers.arxiv_2507_13342
