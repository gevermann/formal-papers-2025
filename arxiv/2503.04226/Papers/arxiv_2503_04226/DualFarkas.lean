module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Dinh, Miguel A. Goberna, Michel
   Volle, "Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness
   Criteria", arXiv:2503.04226 (v1), https://arxiv.org/abs/2503.04226v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04226.DualClosedness

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Dual Farkas Characterizations and Conjugate-Graph Identities

This module establishes the main weak$^\star$ dual closedness characterizations for convex
inequality systems in Nguyen Dinh, Miguel A. Goberna, and Michel Volle, *Primal and Dual
Characterizations for Farkas type Lemmas in Terms of Closedness Criteria* (`arXiv:2503.04226v1`),
stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

Given locally convex real topological vector spaces $X$ and $Y$, a continuous linear map
$\mathbb{A} : X \to Y$, closed convex sets $C \subseteq X$ and $D \subseteq Y$, and a lower
semicontinuous proper convex function $f \in \Gamma(X)$, we derive the weak$^\star$-closure
identities $\mathrm{epi}\,\sigma_{\mathbb{A}^{-1}(D) \cap C} = \overline{K}$ and
$\mathrm{epi}\,(f + \delta_{\mathbb{A}^{-1}(D) \cap C})^\star =
\overline{\mathrm{epi}\,f^\star + K}$, prove the dual feasibility characterizations of
$C \cap \mathbb{A}^{-1}(D) \neq \emptyset$ and $\mathbb{A}^{-1}(D) \neq \emptyset$, prove the
weak$^\star$-closedness-regarding characterization of the equivalence between $(\mathcal{A})$ and
$(\mathcal{B})$, and establish the conjugate-graph identity
$\mathrm{epi}\,f^\star + K = \mathrm{gph}\,f^\star + K$.

## Main declarations

- `Papers.arxiv_2503_04226.epigraph_supportFun_inter_eq_closure_dualConeK`,
  `Papers.arxiv_2503_04226.epigraph_supportFun_inter_preimage_eq_closure_dualConeK`,
  `Papers.arxiv_2503_04226.epigraph_fenchelConjugate_add_charIndicator_eq_closure`,
  `Papers.arxiv_2503_04226.epigraph_fenchelConjugate_add_charIndicator_inter_preimage_eq_closure`:
  weak$^\star$ closure representations $\mathrm{epi}\,\sigma_{\mathbb{A}^{-1}(D) \cap C} =
  \overline{K}$ and $\mathrm{epi}\,(f + \delta_{\mathbb{A}^{-1}(D) \cap C})^\star =
  \overline{\mathrm{epi}\,f^\star + K}$.
- `Papers.arxiv_2503_04226.nonempty_inter_preimage_iff_notMem_closure_dualConeK`,
  `Papers.arxiv_2503_04226.nonempty_preimage_iff_notMem_closure_dualSetLambda_add_ray`: dual
  existence characterizations of $C \cap \mathbb{A}^{-1}(D) \neq \emptyset$ and
  $\mathbb{A}^{-1}(D) \neq \emptyset$.
- `Papers.arxiv_2503_04226.zero_mem_epigraph_fenchelConjugate_add_charIndicator_iff`,
  `Papers.arxiv_2503_04226.zero_mem_epigraph_fenchelConjugate_add_dualConeK_iff_farkasDual`,
  `Papers.arxiv_2503_04226.farkasPrimal_iff_farkasDual_iff_dualConeK`: third characterization of
  Farkas' lemma via weak$^\star$-closedness of $\mathrm{epi}\,f^\star + K$ regarding
  $\{(0_{X'}, 0)\}$.
- `Papers.arxiv_2503_04226.epigraph_fenchelConjugate_eq_conjugateGraph_add_ray`,
  `Papers.arxiv_2503_04226.epigraph_fenchelConjugate_add_dualConeK_eq_conjugateGraph_add`,
  `Papers.arxiv_2503_04226.InGamma.epigraph_fenchelConjugate_add_dualConeK_eq_conjugateGraph_add`:
  conjugate-graph representation $\mathrm{epi}\,f^\star + K = \mathrm{gph}\,f^\star + K$.

## Source correspondence

Anchored to `DGV_25_3_3.tex` (`arXiv:2503.04226v1`, Section 3,
lines 1655–1881):

- Lemma 3 (`\label{lemma3}`, lines 1655–1687): `epigraph_supportFun_inter_eq_closure_dualConeK`,
  `epigraph_supportFun_inter_preimage_eq_closure_dualConeK`.
- Lemma 4 (`\label{lemma4}`, lines 1689–1714):
  `epigraph_fenchelConjugate_add_charIndicator_eq_closure`,
  `epigraph_fenchelConjugate_add_charIndicator_inter_preimage_eq_closure`.
- Proposition 1 (`\label{prop1}`, lines 1720–1765):
  `nonempty_inter_preimage_iff_notMem_closure_dualConeK`.
- Corollary 3 (`\label{Cor3}`, lines 1767–1779):
  `nonempty_preimage_iff_notMem_closure_dualSetLambda_add_ray`.
- Theorem 3 (`\label{Th3}`, lines 1784–1860):
  `zero_mem_epigraph_fenchelConjugate_add_charIndicator_iff`,
  `zero_mem_epigraph_fenchelConjugate_add_dualConeK_iff_farkasDual`,
  `farkasPrimal_iff_farkasDual_iff_dualConeK`.
- Remark (lines 1862–1881): `epigraph_fenchelConjugate_eq_conjugateGraph_add_ray`,
  `epigraph_fenchelConjugate_add_dualConeK_eq_conjugateGraph_add`,
  `InGamma.epigraph_fenchelConjugate_add_dualConeK_eq_conjugateGraph_add`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2503_04226

open Set Topology TauCeti LocallyConvex VariationalAnalysis
open scoped Pointwise

/-! ### Conjugate-epigraph formulas, existence criteria, and dual Farkas characterization -/

section DualClosednessMain

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- For closed convex sets $C \subseteq X$ and $D \subseteq Y$ such that
$\mathbb{A}^{-1}(D) \cap C \neq \emptyset$, the epigraph of the support function of
$\mathbb{A}^{-1}(D) \cap C$ equals the weak$^\star$ closure $\overline{K}$ of
$K = \Lambda + \mathrm{epi}\,\sigma_C$. -/
theorem epigraph_supportFun_inter_eq_closure_dualConeK
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hBC : (A ⁻¹' D ∩ C).Nonempty) :
    epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip (A ⁻¹' D ∩ C)) =
      closure (dualConeK A C D) := by
  obtain ⟨x₀, hx₀B, hx₀C⟩ := hBC
  have hBconv : Convex ℝ (A ⁻¹' D) := hDconv.linear_preimage A.toLinearMap
  have hBcl : IsClosed (A ⁻¹' D) := hDcl.preimage A.continuous
  have hepi := TauCeti.epigraph_fenchelConjugate_add_eq_closure
    (g := charIndicator (A ⁻¹' D)) (h := charIndicator C)
    (TauCeti.isProper_iff.mpr ⟨charIndicator_ne_bot (A ⁻¹' D), x₀, by
      rw [charIndicator_of_mem hx₀B]; exact EReal.coe_ne_top 0⟩)
    (convex_epigraph_charIndicator_iff.mpr hBconv)
    (lowerSemicontinuous_charIndicator_iff.mpr hBcl)
    (TauCeti.isProper_iff.mpr ⟨charIndicator_ne_bot C, x₀, by
      rw [charIndicator_of_mem hx₀C]; exact EReal.coe_ne_top 0⟩)
    (convex_epigraph_charIndicator_iff.mpr hCconv)
    (lowerSemicontinuous_charIndicator_iff.mpr hCcl)
    ⟨x₀, by rw [charIndicator_of_mem hx₀B]; exact EReal.coe_ne_top 0,
      by rw [charIndicator_of_mem hx₀C]; exact EReal.coe_ne_top 0⟩
  simp_rw [← epigraph_def] at hepi
  rw [← charIndicator_inter (A ⁻¹' D) C, fenchelConjugate_charIndicator,
    fenchelConjugate_charIndicator, fenchelConjugate_charIndicator] at hepi
  rw [hepi, ← closure_dualSetLambda_add_ray_eq_epigraph_supportFun hDconv hDcl ⟨x₀, hx₀B⟩,
    TauCeti.closure_closure_add, ← dualConeK_eq_dualSetLambda_add_ray_add_epigraph]

/-- Symmetric-intersection form of `epigraph_supportFun_inter_eq_closure_dualConeK` for
$C \cap \mathbb{A}^{-1}(D)$. -/
theorem epigraph_supportFun_inter_preimage_eq_closure_dualConeK
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hCB : (C ∩ A ⁻¹' D).Nonempty) :
    epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip (C ∩ A ⁻¹' D)) =
      closure (dualConeK A C D) := by
  rw [Set.inter_comm]
  exact epigraph_supportFun_inter_eq_closure_dualConeK hCconv hCcl hDconv hDcl
    (by rwa [Set.inter_comm])

/-- For $f \in \Gamma(X)$ and closed convex sets $C \subseteq X$ and $D \subseteq Y$ satisfying
$\mathbb{A}^{-1}(D) \cap C \cap \mathrm{dom}\,f \neq \emptyset$, the epigraph of
$(f + \delta_{\mathbb{A}^{-1}(D) \cap C})^\star$ equals the weak$^\star$ closure of
$\mathrm{epi}\,f^\star + K$. -/
theorem epigraph_fenchelConjugate_add_charIndicator_eq_closure
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hfeas : (A ⁻¹' D ∩ C ∩ effectiveDomain f).Nonempty) :
    epigraph (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip
        (f + charIndicator (A ⁻¹' D ∩ C))) =
      closure (epigraph (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f) +
        dualConeK A C D) := by
  obtain ⟨x₀, ⟨hx₀B, hx₀C⟩, hx₀f⟩ := hfeas
  have hx₀BC : x₀ ∈ A ⁻¹' D ∩ C := ⟨hx₀B, hx₀C⟩
  have hBC_conv : Convex ℝ (A ⁻¹' D ∩ C) :=
    (hDconv.linear_preimage A.toLinearMap).inter hCconv
  have hBC_cl : IsClosed (A ⁻¹' D ∩ C) :=
    (hDcl.preimage A.continuous).inter hCcl
  have hepi := TauCeti.epigraph_fenchelConjugate_add_eq_closure
    (g := f) (h := charIndicator (A ⁻¹' D ∩ C))
    (TauCeti.isProper_iff.mpr ⟨hf.ne_bot, x₀, mem_effectiveDomain_iff.mp hx₀f⟩)
    (by rw [← epigraph_def]; exact hf.convex_epigraph)
    hf.lowerSemicontinuous
    (TauCeti.isProper_iff.mpr ⟨charIndicator_ne_bot (A ⁻¹' D ∩ C), x₀, by
      rw [charIndicator_of_mem hx₀BC]; exact EReal.coe_ne_top 0⟩)
    (convex_epigraph_charIndicator_iff.mpr hBC_conv)
    (lowerSemicontinuous_charIndicator_iff.mpr hBC_cl)
    ⟨x₀, mem_effectiveDomain_iff.mp hx₀f, by
      rw [charIndicator_of_mem hx₀BC]; exact EReal.coe_ne_top 0⟩
  simp_rw [← epigraph_def] at hepi
  rw [fenchelConjugate_charIndicator,
    epigraph_supportFun_inter_eq_closure_dualConeK hCconv hCcl hDconv hDcl ⟨x₀, hx₀BC⟩,
    TauCeti.closure_add_closure] at hepi
  exact hepi

/-- Symmetric-intersection form of `epigraph_fenchelConjugate_add_charIndicator_eq_closure` for
$C \cap \mathbb{A}^{-1}(D)$. -/
theorem epigraph_fenchelConjugate_add_charIndicator_inter_preimage_eq_closure
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hfeas : (C ∩ A ⁻¹' D ∩ effectiveDomain f).Nonempty) :
    epigraph (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip
        (f + charIndicator (C ∩ A ⁻¹' D))) =
      closure (epigraph (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f) +
        dualConeK A C D) := by
  rw [Set.inter_comm C (A ⁻¹' D)]
  exact epigraph_fenchelConjugate_add_charIndicator_eq_closure hf hCconv hCcl hDconv hDcl
    (by rwa [Set.inter_comm (A ⁻¹' D) C])

/-- **Dual existence theorem for convex operator constraints.** For nonempty closed convex sets
$C \subseteq X$ and $D \subseteq Y$, the feasible intersection $C \cap \mathbb{A}^{-1}(D)$ is
nonempty if and only if $(0_{X'}, -1) \notin \overline{K}$. -/
theorem nonempty_inter_preimage_iff_notMem_closure_dualConeK
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDne : D.Nonempty) (hDconv : Convex ℝ D) (hDcl : IsClosed D) :
    (C ∩ A ⁻¹' D).Nonempty ↔
      ((0 : WeakDual ℝ X), (-1 : ℝ)) ∉ closure (dualConeK A C D) := by
  constructor
  · intro hCB hmem
    rw [← epigraph_supportFun_inter_preimage_eq_closure_dualConeK
      hCconv hCcl hDconv hDcl hCB, mem_epigraph_iff,
      supportFun_zero_right (TauCeti.weakDualPairing ℝ X).flip hCB] at hmem
    have hbad : (0 : ℝ) ≤ -1 := EReal.coe_le_coe_iff.mp hmem
    linarith
  · intro hnot
    let M : Set (WeakDual ℝ X × ℝ) := closure (dualConeK A C D)
    have hM_conv : Convex ℝ M := (convex_dualConeK A C D).closure
    obtain ⟨Φ, α, hM_lt, hα_lt⟩ :=
      geometric_hahn_banach_closed_point hM_conv isClosed_closure hnot
    let L : StrongDual ℝ (WeakDual ℝ X) :=
      Φ.comp (ContinuousLinearMap.inl ℝ (WeakDual ℝ X) ℝ)
    obtain ⟨a, ha⟩ := WeakDual.exists_forall_apply_eq_apply L
    let r : ℝ := Φ (0, 1)
    have hΦ_apply : ∀ (u' : WeakDual ℝ X) (t : ℝ), Φ (u', t) = u' a + r * t := by
      intro u' t
      have hdecomp : ((u', t) : WeakDual ℝ X × ℝ) =
          (u', 0) + t • ((0 : WeakDual ℝ X), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, smul_eq_mul]
      change L u' + t * r = u' a + r * t
      rw [ha u', mul_comm]
    have h0_mem : ((0 : WeakDual ℝ X), (0 : ℝ)) ∈ M :=
      subset_closure (zero_mem_dualConeK hCne hDne)
    have h0_lt : 0 < α := by
      have h := hM_lt (0, 0) h0_mem
      rwa [hΦ_apply, mul_zero, add_zero] at h
    have hα_neg_r : α < -r := by
      have h := hα_lt
      rw [hΦ_apply] at h
      have h0a : (0 : WeakDual ℝ X) a = 0 := rfl
      rw [h0a] at h
      linarith
    let c : ℝ := -r
    have hc_pos : 0 < c := by linarith
    let x₁ : X := c⁻¹ • a
    have hx'_a : ∀ u' : WeakDual ℝ X, u' a = c * u' x₁ := by
      intro u'
      simp [x₁, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hc_pos.ne']
    have hy'_Aa : ∀ y' : WeakDual ℝ Y, y' (A a) = c * y' (A x₁) := by
      intro y'
      simp [x₁, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hc_pos.ne']
    have hsep : ∀ y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D,
        ∀ v' ∈ barrierCone (TauCeti.weakDualPairing ℝ X).flip C,
        (y' (A x₁) - (supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal) +
          (v' x₁ - (supportFun (TauCeti.weakDualPairing ℝ X).flip C v').toReal) ≤ α / c := by
      intro y' hy' v' hv'
      have hmemL : (A.weakDualMap y',
          (supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal) ∈
          dualSetLambda A D := by
        rw [mem_dualSetLambda_iff_barrierCone hDne]
        exact ⟨y', hy', rfl⟩
      have hv'_top : supportFun (TauCeti.weakDualPairing ℝ X).flip C v' ≠ ⊤ := by
        rwa [mem_barrierCone_iff] at hv'
      have hv'_bot : supportFun (TauCeti.weakDualPairing ℝ X).flip C v' ≠ ⊥ :=
        supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ X).flip hCne v'
      have hmemC : (v', (supportFun (TauCeti.weakDualPairing ℝ X).flip C v').toReal) ∈
          epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C) := by
        rw [mem_epigraph_iff, EReal.coe_toReal hv'_top hv'_bot]
      have hsum : (A.weakDualMap y' + v',
          (supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal +
            (supportFun (TauCeti.weakDualPairing ℝ X).flip C v').toReal) ∈ M := by
        have hK : (A.weakDualMap y' + v',
            (supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal +
              (supportFun (TauCeti.weakDualPairing ℝ X).flip C v').toReal) ∈
            dualConeK A C D := by
          rw [dualConeK_def]
          simpa using Set.add_mem_add hmemL hmemC
        exact subset_closure hK
      have hlt := hM_lt _ hsum
      have hadd_a : (A.weakDualMap y' + v') a = y' (A a) + v' a := by
        have h1 : (A.weakDualMap y' + v') a = A.weakDualMap y' a + v' a := rfl
        rw [h1, A.weakDualMap_apply]
      rw [hΦ_apply, hadd_a, hy'_Aa y', hx'_a v'] at hlt
      rw [le_div_iff₀ hc_pos]
      linarith
    have hbiconjD :=
      fenchelConjugate_flip_supportFun_eq_charIndicator
        (B := (TauCeti.weakDualPairing ℝ Y).flip)
        (LocallyConvex.weakDualPairing_flip_surjective (E := Y)) hDconv hDcl
    have hbiconjC :=
      fenchelConjugate_flip_supportFun_eq_charIndicator
        (B := (TauCeti.weakDualPairing ℝ X).flip)
        (LocallyConvex.weakDualPairing_flip_surjective (E := X)) hCconv hCcl
    have hD_le : charIndicator D (A x₁) ≤ ((α / c : ℝ) : EReal) := by
      rw [← hbiconjD, TauCeti.fenchelConjugate_apply]
      refine iSup_le fun y' ↦ ?_
      by_cases hy' : y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D
      · have h0C : (0 : WeakDual ℝ X) ∈
            barrierCone (TauCeti.weakDualPairing ℝ X).flip C :=
          zero_mem_barrierCone (TauCeti.weakDualPairing ℝ X).flip C
        have hbd := hsep y' hy' 0 h0C
        rw [supportFun_zero_right (TauCeti.weakDualPairing ℝ X).flip hCne] at hbd
        have h0x₁ : (0 : WeakDual ℝ X) x₁ = 0 := rfl
        rw [h0x₁] at hbd
        simp only [EReal.toReal_zero, sub_zero, add_zero] at hbd
        have hy'_top : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≠ ⊤ := by
          rwa [mem_barrierCone_iff] at hy'
        have hy'_bot : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≠ ⊥ :=
          supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ Y).flip hDne y'
        rw [LinearMap.flip_apply, TauCeti.weakDualPairing_flip_apply,
          ← EReal.coe_toReal hy'_top hy'_bot, ← EReal.coe_sub]
        exact EReal.coe_le_coe_iff.mpr hbd
      · rw [mem_barrierCone_iff, not_not] at hy'
        simp [hy']
    have hC_le : charIndicator C x₁ ≤ ((α / c : ℝ) : EReal) := by
      rw [← hbiconjC, TauCeti.fenchelConjugate_apply]
      refine iSup_le fun v' ↦ ?_
      by_cases hv' : v' ∈ barrierCone (TauCeti.weakDualPairing ℝ X).flip C
      · have h0D : (0 : WeakDual ℝ Y) ∈
            barrierCone (TauCeti.weakDualPairing ℝ Y).flip D :=
          zero_mem_barrierCone (TauCeti.weakDualPairing ℝ Y).flip D
        have hbd := hsep 0 h0D v' hv'
        rw [supportFun_zero_right (TauCeti.weakDualPairing ℝ Y).flip hDne] at hbd
        have h0Ax₁ : (0 : WeakDual ℝ Y) (A x₁) = 0 := rfl
        rw [h0Ax₁] at hbd
        simp only [EReal.toReal_zero, sub_zero, zero_add] at hbd
        have hv'_top : supportFun (TauCeti.weakDualPairing ℝ X).flip C v' ≠ ⊤ := by
          rwa [mem_barrierCone_iff] at hv'
        have hv'_bot : supportFun (TauCeti.weakDualPairing ℝ X).flip C v' ≠ ⊥ :=
          supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ X).flip hCne v'
        rw [LinearMap.flip_apply, TauCeti.weakDualPairing_flip_apply,
          ← EReal.coe_toReal hv'_top hv'_bot, ← EReal.coe_sub]
        exact EReal.coe_le_coe_iff.mpr hbd
      · rw [mem_barrierCone_iff, not_not] at hv'
        simp [hv']
    have hx₁D : A x₁ ∈ D :=
      not_not.mp (charIndicator_eq_top_iff.not.mp
        (ne_of_lt (hD_le.trans_lt (EReal.coe_lt_top _))))
    have hx₁C : x₁ ∈ C :=
      not_not.mp (charIndicator_eq_top_iff.not.mp
        (ne_of_lt (hC_le.trans_lt (EReal.coe_lt_top _))))
    exact ⟨x₁, hx₁C, hx₁D⟩

/-- For any nonempty closed convex set $D \subseteq Y$, the preimage $\mathbb{A}^{-1}(D)$ is
nonempty if and only if $(0_{X'}, -1)$ does not belong to the weak$^\star$ closure of
$\Lambda + (\{0_{X'}\} \times \mathbb{R}_+)$. -/
theorem nonempty_preimage_iff_notMem_closure_dualSetLambda_add_ray
    {A : X →L[ℝ] Y} {D : Set Y}
    (hDne : D.Nonempty) (hDconv : Convex ℝ D) (hDcl : IsClosed D) :
    (A ⁻¹' D).Nonempty ↔
      ((0 : WeakDual ℝ X), (-1 : ℝ)) ∉
        closure (dualSetLambda A D +
          (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ))) := by
  have h := nonempty_inter_preimage_iff_notMem_closure_dualConeK
    (A := A) Set.univ_nonempty convex_univ isClosed_univ hDne hDconv hDcl
  rw [Set.univ_inter, dualConeK_def, epigraph_supportFun_univ] at h
  exact h

end DualClosednessMain

section FarkasZeroEpigraph

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

private lemma ereal_neg_nonpos_iff {z : EReal} : -z ≤ 0 ↔ 0 ≤ z := by
  cases z <;> simp

/-- For any function $f : X \to \overline{\mathbb{R}}$ avoiding $-\infty$, the origin
$(0_{X'}, 0)$ belongs to $\mathrm{epi}\,(f + \delta_{C \cap \mathbb{A}^{-1}(D)})^\star$ if and only
if the primal consequence statement `FarkasPrimal A C D f` holds. -/
theorem zero_mem_epigraph_fenchelConjugate_add_charIndicator_iff
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) :
    ((0 : WeakDual ℝ X), (0 : ℝ)) ∈
        epigraph (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip
          (f + charIndicator (C ∩ A ⁻¹' D))) ↔
      FarkasPrimal A C D f := by
  rw [mem_epigraph_iff, TauCeti.fenchelConjugate_le_iff, farkasPrimal_iff]
  constructor
  · intro h x hx
    have hx0 := h x
    rw [Pi.add_apply, charIndicator_of_mem hx, add_zero,
      TauCeti.weakDualPairing_flip_apply] at hx0
    have h0x : (0 : WeakDual ℝ X) x = 0 := rfl
    rw [h0x, EReal.coe_zero, zero_sub] at hx0
    exact ereal_neg_nonpos_iff.mp hx0
  · intro h x
    rw [Pi.add_apply, TauCeti.weakDualPairing_flip_apply]
    have h0x : (0 : WeakDual ℝ X) x = 0 := rfl
    rw [h0x, EReal.coe_zero]
    by_cases hx : x ∈ C ∩ A ⁻¹' D
    · rw [charIndicator_of_mem hx, add_zero, zero_sub]
      exact ereal_neg_nonpos_iff.mpr (h x hx)
    · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hf_bot x), EReal.sub_top]
      exact bot_le

/-- For nonempty $C \subseteq X$, nonempty $D \subseteq Y$, and $f : X \to \overline{\mathbb{R}}$
with nonempty effective domain, the origin $(0_{X'}, 0)$ belongs to $\mathrm{epi}\,f^\star + K$ if
and only if the dual Farkas certificate `FarkasDual A C D f` holds. -/
theorem zero_mem_epigraph_fenchelConjugate_add_dualConeK_iff_farkasDual
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf_dom : (effectiveDomain f).Nonempty) (hCne : C.Nonempty) (hDne : D.Nonempty) :
    ((0 : WeakDual ℝ X), (0 : ℝ)) ∈
        epigraph (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f) + dualConeK A C D ↔
      FarkasDual A C D f := by
  constructor
  · rw [dualConeK_def, farkasDual_def]
    rintro ⟨⟨u', s⟩, hu's, _, ⟨⟨w', ry⟩, hw'ry, ⟨v', t⟩, hv't, rfl⟩, hsum⟩
    rw [mem_epigraph_iff] at hu's hv't
    rw [mem_dualSetLambda_iff] at hw'ry
    rcases hw'ry with ⟨y', rfl : w' = A.weakDualMap y', hry⟩
    have hfst : u' + (A.weakDualMap y' + v') = 0 := by
      simpa using congr_arg Prod.fst hsum
    have hsnd : s + (ry + t) = 0 := by
      simpa using congr_arg Prod.snd hsum
    have hu'_dom : u' ∈
        effectiveDomain (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f) :=
      mem_effectiveDomain_iff.mpr (ne_of_lt (hu's.trans_lt (EReal.coe_lt_top s)))
    have hv'_barr : v' ∈ barrierCone (TauCeti.weakDualPairing ℝ X).flip C := by
      rw [mem_barrierCone_iff]
      exact ne_of_lt (hv't.trans_lt (EReal.coe_lt_top t))
    have hy'_barr : y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D := by
      rw [mem_barrierCone_iff, hry]
      exact EReal.coe_ne_top ry
    refine ⟨u', hu'_dom, v', hv'_barr, y', hy'_barr, ?_, ?_⟩
    · calc
        fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u' +
            supportFun (TauCeti.weakDualPairing ℝ X).flip C v' +
            supportFun (TauCeti.weakDualPairing ℝ Y).flip D y'
            ≤ (s : EReal) + (t : EReal) + (ry : EReal) := by
              rw [hry]
              exact add_le_add (add_le_add hu's hv't) le_rfl
        _ = ((s + (ry + t) : ℝ) : EReal) := by
              rw [← EReal.coe_add, ← EReal.coe_add]
              congr 1
              ring
        _ = 0 := by simp [hsnd]
    · exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc, add_comm] using hfst)
  · rw [farkasDual_def, dualConeK_def]
    rintro ⟨u', hu'_dom, v', hv'_barr, y', hy'_barr, hsum_le, huv_eq⟩
    obtain ⟨x₀, hx₀⟩ := hf_dom
    rw [mem_effectiveDomain_iff] at hx₀ hu'_dom
    rw [mem_barrierCone_iff] at hv'_barr hy'_barr
    have hu'_bot : fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u' ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (TauCeti.weakDualPairing ℝ X).flip hx₀ u'
    have hv'_bot : supportFun (TauCeti.weakDualPairing ℝ X).flip C v' ≠ ⊥ :=
      supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ X).flip hCne v'
    have hy'_bot : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≠ ⊥ :=
      supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ Y).flip hDne y'
    let ru : ℝ := (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u').toReal
    let rv : ℝ := (supportFun (TauCeti.weakDualPairing ℝ X).flip C v').toReal
    let ry : ℝ := (supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal
    have hru : fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u' = (ru : EReal) :=
      (EReal.coe_toReal hu'_dom hu'_bot).symm
    have hrv : supportFun (TauCeti.weakDualPairing ℝ X).flip C v' = (rv : EReal) :=
      (EReal.coe_toReal hv'_barr hv'_bot).symm
    have hry : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' = (ry : EReal) :=
      (EReal.coe_toReal hy'_barr hy'_bot).symm
    have hreal_le : ru + rv + ry ≤ 0 := by
      rw [hru, hrv, hry, ← EReal.coe_add, ← EReal.coe_add] at hsum_le
      exact EReal.coe_le_coe_iff.mp hsum_le
    have hu'_epi :
        (u', -rv - ry) ∈ epigraph (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f) := by
      rw [mem_epigraph_iff, hru]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hy'_L : (A.weakDualMap y', ry) ∈ dualSetLambda A D := by
      rw [mem_dualSetLambda_iff]
      exact ⟨y', rfl, hry⟩
    have hv'_C : (v', rv) ∈ epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C) := by
      rw [mem_epigraph_iff, hrv]
    refine ⟨(u', -rv - ry), hu'_epi, (A.weakDualMap y' + v', ry + rv),
      Set.add_mem_add hy'_L hv'_C, ?_⟩
    ext
    · change u' + (A.weakDualMap y' + v') = 0
      rw [← add_assoc, add_right_comm, huv_eq, neg_add_cancel]
    · dsimp
      linarith

private lemma farkasDual_imp_farkasPrimal_aux
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hdual : FarkasDual A C D f) :
    FarkasPrimal A C D f := by
  rw [farkasDual_def] at hdual
  rcases hdual with ⟨u', hu'_dom, v', hv'_barr, y', hy'_barr, hsum_le, huv_eq⟩
  rw [farkasPrimal_iff]
  rintro x ⟨hxC, hxD⟩
  by_cases hfx_top : f x = ⊤
  · rw [hfx_top]
    exact le_top
  · rw [mem_effectiveDomain_iff] at hu'_dom
    rw [mem_barrierCone_iff] at hv'_barr hy'_barr
    have hu'_bot : fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u' ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (TauCeti.weakDualPairing ℝ X).flip hfx_top u'
    have hv'_bot : supportFun (TauCeti.weakDualPairing ℝ X).flip C v' ≠ ⊥ :=
      supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ X).flip ⟨x, hxC⟩ v'
    have hy'_bot : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≠ ⊥ :=
      supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ Y).flip ⟨A x, hxD⟩ y'
    have hfy : u' x ≤ (f x).toReal +
        (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u').toReal := by
      have h := TauCeti.le_toReal_add_toReal_fenchelConjugate
        (TauCeti.weakDualPairing ℝ X).flip hfx_top hu'_dom
      rwa [TauCeti.weakDualPairing_flip_apply] at h
    have hvx : v' x ≤ (supportFun (TauCeti.weakDualPairing ℝ X).flip C v').toReal := by
      have h := le_supportFun (TauCeti.weakDualPairing ℝ X).flip hxC v'
      rw [TauCeti.weakDualPairing_flip_apply, ← EReal.coe_toReal hv'_barr hv'_bot] at h
      exact EReal.coe_le_coe_iff.mp h
    have hyAx : y' (A x) ≤ (supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal := by
      have h := le_supportFun (TauCeti.weakDualPairing ℝ Y).flip hxD y'
      rw [TauCeti.weakDualPairing_flip_apply, ← EReal.coe_toReal hy'_barr hy'_bot] at h
      exact EReal.coe_le_coe_iff.mp h
    have hsum_real :
        (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u').toReal +
          (supportFun (TauCeti.weakDualPairing ℝ X).flip C v').toReal +
          (supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal ≤ 0 := by
      rw [← EReal.coe_toReal hu'_dom hu'_bot, ← EReal.coe_toReal hv'_barr hv'_bot,
        ← EReal.coe_toReal hy'_barr hy'_bot, ← EReal.coe_add, ← EReal.coe_add] at hsum_le
      exact EReal.coe_le_coe_iff.mp hsum_le
    have hcancel : u' x + v' x + y' (A x) = 0 := by
      have happ := congr_arg (fun w' : WeakDual ℝ X ↦ w' x) huv_eq
      have h1 : (u' + v') x = u' x + v' x := rfl
      have h2 : (-A.weakDualMap y') x = -(A.weakDualMap y' x) := rfl
      rw [h1, h2, A.weakDualMap_apply] at happ
      linarith
    have hfx_nonneg : 0 ≤ (f x).toReal := by linarith
    rw [← EReal.coe_toReal hfx_top (hf_bot x)]
    exact EReal.coe_nonneg.mpr hfx_nonneg

end FarkasZeroEpigraph

section DualFarkasTheorem

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- **Third characterization of Farkas' lemma (dual weak$^\star$-closedness criterion).** Let
$f \in \Gamma(X)$, and let $C \subseteq X$ and $D \subseteq Y$ be closed convex sets such that
$C \cap \mathbb{A}^{-1}(D) \cap \mathrm{dom}\,f \neq \emptyset$. Then the primal consequence
statement `FarkasPrimal A C D f` and its dual certificate `FarkasDual A C D f` are equivalent if
and only if $\mathrm{epi}\,f^\star + K$ is weak$^\star$-closed regarding $\{(0_{X'}, 0)\}$. -/
theorem farkasPrimal_iff_farkasDual_iff_dualConeK
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hfeas : (C ∩ A ⁻¹' D ∩ effectiveDomain f).Nonempty) :
    (FarkasPrimal A C D f ↔ FarkasDual A C D f) ↔
      (epigraph (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f) +
        dualConeK A C D).IsClosedRegarding {((0 : WeakDual ℝ X), (0 : ℝ))} := by
  obtain ⟨x₀, ⟨hx₀C, hx₀D⟩, hx₀f⟩ := id hfeas
  have hCne : C.Nonempty := ⟨x₀, hx₀C⟩
  have hDne : D.Nonempty := ⟨A x₀, hx₀D⟩
  have hf_dom : (effectiveDomain f).Nonempty := ⟨x₀, hx₀f⟩
  rw [Set.isClosedRegarding_singleton_iff,
    ← epigraph_fenchelConjugate_add_charIndicator_inter_preimage_eq_closure
      hf hCconv hCcl hDconv hDcl hfeas,
    zero_mem_epigraph_fenchelConjugate_add_charIndicator_iff hf.ne_bot,
    zero_mem_epigraph_fenchelConjugate_add_dualConeK_iff_farkasDual hf_dom hCne hDne]
  exact ⟨fun hiff ↦ hiff.mp, fun himp ↦ ⟨himp, farkasDual_imp_farkasPrimal_aux hf.ne_bot⟩⟩

end DualFarkasTheorem

/-! ### Conjugate-graph decomposition of $\mathrm{epi}\,f^\star + K$ -/

section ConjugateGraphRemark

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- For any extended-real function $f : X \to \overline{\mathbb{R}}$ with nonempty effective
domain, the epigraph of $f^\star$ decomposes as the Minkowski sum of $\mathrm{gph}\,f^\star$ and
the vertical ray $\{0_{X'}\} \times \mathbb{R}_+$. -/
theorem epigraph_fenchelConjugate_eq_conjugateGraph_add_ray
    {f : X → EReal} (hdom : (effectiveDomain f).Nonempty) :
    epigraph (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f) =
      conjugateGraph f +
        (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)) := by
  obtain ⟨x₀, hx₀⟩ := hdom
  rw [mem_effectiveDomain_iff] at hx₀
  refine Set.Subset.antisymm ?_ ?_
  · rintro ⟨x', s⟩ hxs
    rw [mem_epigraph_iff] at hxs
    have htop : fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f x' ≠ ⊤ :=
      ne_of_lt (hxs.trans_lt (EReal.coe_lt_top s))
    have hbot : fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f x' ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (TauCeti.weakDualPairing ℝ X).flip hx₀ x'
    let r : ℝ := (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f x').toReal
    have hr_eq : fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f x' = (r : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    have hr_le : r ≤ s := by
      rw [hr_eq] at hxs
      exact EReal.coe_le_coe_iff.mp hxs
    refine ⟨(x', r), ?_, (0, s - r), ⟨rfl, sub_nonneg.mpr hr_le⟩, ?_⟩
    · rw [mem_conjugateGraph_iff]
      exact hr_eq
    · ext <;> simp
  · rintro _ ⟨⟨x', r⟩, hxr, ⟨w, θ⟩, ⟨rfl : w = 0, hθ : 0 ≤ θ⟩, rfl⟩
    rw [mem_conjugateGraph_iff] at hxr
    change (x' + 0, r + θ) ∈ epigraph (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f)
    rw [add_zero, mem_epigraph_iff, hxr]
    exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- When $f : X \to \overline{\mathbb{R}}$ has nonempty effective domain, the Minkowski sum
$\mathrm{epi}\,f^\star + K$ coincides with $\mathrm{gph}\,f^\star + K$. -/
theorem epigraph_fenchelConjugate_add_dualConeK_eq_conjugateGraph_add
    {f : X → EReal} (hdom : (effectiveDomain f).Nonempty)
    (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) :
    epigraph (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f) + dualConeK A C D =
      conjugateGraph f + dualConeK A C D := by
  rw [epigraph_fenchelConjugate_eq_conjugateGraph_add_ray hdom,
    dualConeK_eq_epigraph_add_dualSetLambda,
    add_assoc (conjugateGraph f),
    ← add_assoc (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)),
    zero_prod_Ici_add_epigraph,
    ← dualConeK_eq_epigraph_add_dualSetLambda]

/-- Specialization of `epigraph_fenchelConjugate_add_dualConeK_eq_conjugateGraph_add` to functions
$f \in \Gamma(X)$. -/
theorem InGamma.epigraph_fenchelConjugate_add_dualConeK_eq_conjugateGraph_add
    {f : X → EReal} (hf : InGamma f)
    (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) :
    epigraph (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f) + dualConeK A C D =
      conjugateGraph f + dualConeK A C D :=
  Papers.arxiv_2503_04226.epigraph_fenchelConjugate_add_dualConeK_eq_conjugateGraph_add
    hf.nonempty_effectiveDomain A C D

end ConjugateGraphRemark

end Papers.arxiv_2503_04226
