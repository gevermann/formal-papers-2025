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

public import Papers.arxiv_2503_04226.PerturbationPrimal

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Second Primal Characterization and Affine and Homogeneous Corollaries

This module formalizes the reduced primal closedness characterization (Theorem 2) and its
affine and homogeneous conic specializations (Corollaries 1 and 2) from Section 2 of Nguyen Dinh,
Miguel A. Goberna, and Michel Volle, *Primal and Dual Characterizations for Farkas type Lemmas in
Terms of Closedness Criteria* (`arXiv:2503.04226v1`), stated on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_04226.farkasPrimal_imp_farkasSimpleDual_iff_primalSetF0`,
  `Papers.arxiv_2503_04226.farkasPrimal_iff_farkasSimpleDual_iff_primalSetF0`: second primal
  characterization of Farkas' lemma in terms of closedness of $\mathbb{R}_+\mathcal{F}_0$
  regarding $\{(0_Y, -1)\}$.
- `Papers.arxiv_2503_04226.farkasAffine_iff_isClosedRegarding`: primal closedness
  characterization for inhomogeneous affine systems on $C \cap \mathbb{A}^{-1}(D)$.
- `Papers.arxiv_2503_04226.smul_Ici_graph_add_neg_cone_prod`,
  `Papers.arxiv_2503_04226.closure_smul_Ici_graph_add_neg_cone_prod`,
  `Papers.arxiv_2503_04226.farkasHomogeneous_iff_isClosedRegarding`: conic-scaling invariance,
  closure invariance, and primal closedness characterization for homogeneous conic systems without
  pointedness or closedness of the target cone $Q$.

## Source correspondence

Anchored to `DGV_25_3_3.tex` (`arXiv:2503.04226v1`), Section 2
(`DGV_25_3_3.tex:1389–1486`):

- Theorem 2 (`\label{Th2}`, lines 1389–1408):
  `farkasPrimal_imp_farkasSimpleDual_iff_primalSetF0`,
  `farkasPrimal_iff_farkasSimpleDual_iff_primalSetF0`.
- Corollary 1 (`\label{Cor1}`, lines 1410–1435): `farkasAffine_iff_isClosedRegarding`.
- Corollary 2 (`\label{Cor2}`, lines 1436–1486): `smul_Ici_graph_add_neg_cone_prod`,
  `closure_smul_Ici_graph_add_neg_cone_prod`, `farkasHomogeneous_iff_isClosedRegarding`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2503_04226

open Set Topology Filter TauCeti LocallyConvex VariationalAnalysis
open scoped Pointwise

/-! ### Internal separation helper -/

section Helpers

private lemma nonpos_of_closure_smul_Ici_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {S : Set E} (Φ : E →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (h : ∀ z ∈ closure (Set.Ici (0 : ℝ) • S), Φ z < α) :
    ∀ p ∈ S, Φ p ≤ 0 := by
  intro p hp
  by_contra hnot
  have hpos : 0 < Φ p := lt_of_not_ge hnot
  let θ : ℝ := α / Φ p
  have hmem : θ • p ∈ closure (Set.Ici (0 : ℝ) • S) :=
    subset_closure (Set.mem_smul.mpr ⟨θ, (div_pos hα hpos).le, p, hp, rfl⟩)
  have hlt := h (θ • p) hmem
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ α hpos.ne'] at hlt
  exact lt_irrefl α hlt

end Helpers

/-! ### Second primal characterization and affine / homogeneous corollaries -/

section SecondCharacterizationAndCorollaries

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- Second primal closedness characterization of Farkas' lemma (implication form): for convex $C$,
nonempty convex $D$, and proper convex $f$ with $C \cap \mathrm{dom}\,f \neq \emptyset$, the
implication $(\mathcal{A}) \implies (\mathcal{B}_0)$ holds if and only if
$\mathbb{R}_+\mathcal{F}_0$ is closed regarding $\{(0_Y, -1)\}$. -/
theorem farkasPrimal_imp_farkasSimpleDual_iff_primalSetF0
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hCconv : Convex ℝ C) (hDne : D.Nonempty) (hDconv : Convex ℝ D)
    (hf : IsProperConvex f) (hCdom : (C ∩ effectiveDomain f).Nonempty) :
    (FarkasPrimal A C D f → FarkasSimpleDual A C D f) ↔
      (Set.Ici (0 : ℝ) • primalSetF0 A C D f).IsClosedRegarding {((0 : Y), (-1 : ℝ))} := by
  constructor
  · intro himp
    rw [Set.isClosedRegarding_singleton_iff]
    intro hcl
    by_contra hnot
    have hA := (farkasPrimal_iff_notMem_smul_Ici_primalSetF0 hf.ne_bot).mpr hnot
    have hB0 : FarkasSimpleDual A C D f := himp hA
    rw [farkasSimpleDual_def] at hB0
    rcases hB0 with ⟨y', _, hy'⟩
    let E₀ : Set (Y × ℝ) := {p | -y' p.1 ≤ p.2}
    have hE₀_cl : IsClosed E₀ :=
      isClosed_le ((y'.continuous.comp continuous_fst).neg) continuous_snd
    have hsub_cone : Set.Ici (0 : ℝ) • primalSetF0 A C D f ⊆ E₀ := by
      intro z hz
      rw [Set.mem_smul] at hz
      rcases hz with ⟨θ, hθ, p, hp, rfl⟩
      rw [mem_primalSetF0_iff_of_ne_bot hf.ne_bot] at hp
      rcases hp with ⟨x, ⟨hxC, hxdom⟩, d, hdD, η, hη, rfl⟩
      have h1 : ((y' d : ℝ) : EReal) ≤
          supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' := by
        simpa [TauCeti.weakDualPairing_flip_apply] using
          le_supportFun (TauCeti.weakDualPairing ℝ Y).flip hdD y'
      have h2 := h1.trans (hy' x hxC)
      rw [← EReal.coe_toReal (mem_effectiveDomain_iff.mp hxdom) (hf.ne_bot x),
        ← EReal.coe_add] at h2
      have hreal : y' d ≤ (f x).toReal + y' (A x) := EReal.coe_le_coe_iff.mp h2
      change -y' (θ • (A x - d)) ≤ θ * ((f x).toReal + η)
      rw [map_smul, smul_eq_mul, map_sub]
      have hθ_nn : 0 ≤ θ := hθ
      nlinarith
    have hmem_E₀ : ((0 : Y), (-1 : ℝ)) ∈ E₀ :=
      (hE₀_cl.closure_subset_iff.mpr hsub_cone) hcl
    change -y' 0 ≤ (-1 : ℝ) at hmem_E₀
    rw [map_zero] at hmem_E₀
    linarith
  · intro hcl hA
    have hnot := (farkasPrimal_iff_notMem_smul_Ici_primalSetF0 hf.ne_bot).mp hA
    have hnot_cl :
        ((0 : Y), (-1 : ℝ)) ∉ closure (Set.Ici (0 : ℝ) • primalSetF0 A C D f) :=
      fun hmem_cl ↦ hnot ((Set.isClosedRegarding_singleton_iff.mp hcl) hmem_cl)
    let K₀ : Set (Y × ℝ) := closure (Set.Ici (0 : ℝ) • primalSetF0 A C D f)
    have hK₀_conv : Convex ℝ K₀ := (convex_smul_Ici_primalSetF0 hCconv hDconv hf).closure
    obtain ⟨Φ, α, hK₀_lt, hα_lt⟩ :=
      geometric_hahn_banach_closed_point hK₀_conv isClosed_closure hnot_cl
    rcases nonempty_primalSetF0 hDne hf.ne_bot hCdom with ⟨p₀, hp₀⟩
    have h0_mem : (0 : Y × ℝ) ∈ K₀ :=
      subset_closure (Set.mem_smul.mpr ⟨0, Set.mem_Ici.mpr le_rfl, p₀, hp₀, zero_smul ℝ p₀⟩)
    have hα_pos : 0 < α := by
      have h := hK₀_lt 0 h0_mem
      rwa [map_zero] at h
    let μ : WeakDual ℝ Y := StrongDual.toWeakDual (Φ.comp (ContinuousLinearMap.inl ℝ Y ℝ))
    let s : ℝ := Φ (0, 1)
    have hΦ_apply : ∀ (y : Y) (r : ℝ), Φ (y, r) = μ y + s * r := by
      intro y r
      have hdecomp : ((y, r) : Y × ℝ) = (y, 0) + r • ((0 : Y), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm r s]
      rfl
    have hs_neg : s < 0 := by
      rw [hΦ_apply] at hα_lt
      simp only [map_zero, zero_add, mul_neg, mul_one] at hα_lt
      linarith
    have hle_F0 : ∀ p ∈ primalSetF0 A C D f, Φ p ≤ 0 :=
      nonpos_of_closure_smul_Ici_lt Φ hα_pos hK₀_lt
    let t : ℝ := (-s)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (neg_pos.mpr hs_neg)
    have hts : t * s = -1 := by
      dsimp only [t]
      calc
        (-s)⁻¹ * s = -((-s)⁻¹ * (-s)) := by ring
        _ = -1 := by rw [inv_mul_cancel₀ (neg_pos.mpr hs_neg).ne']
    let y' : WeakDual ℝ Y := (-t) • μ
    have hmain : ∀ x ∈ C ∩ effectiveDomain f, ∀ d ∈ D,
        y' d ≤ (f x).toReal + y' (A x) := by
      intro x hx d hdD
      have hp : (A x - d, (f x).toReal) ∈ primalSetF0 A C D f := by
        rw [mem_primalSetF0_iff_of_ne_bot hf.ne_bot]
        exact ⟨x, hx, d, hdD, 0, le_rfl, by simp⟩
      have hΦp : μ (A x - d) + s * (f x).toReal ≤ 0 := by
        simpa [hΦ_apply] using hle_F0 _ hp
      have hmul : t * (μ (A x - d) + s * (f x).toReal) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht_pos.le hΦp
      rw [map_sub] at hmul
      change (-t) * μ d ≤ (f x).toReal + (-t) * μ (A x)
      have hcalc : (-t) * μ d - (f x).toReal - (-t) * μ (A x) =
          t * (μ (A x) - μ d + s * (f x).toReal) := by
        linear_combination -(f x).toReal * hts
      linarith
    rcases hCdom with ⟨x₀, hx₀⟩
    have hy'_bar : y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D := by
      rw [mem_barrierCone_iff]
      have hle : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≤
          (((f x₀).toReal + y' (A x₀) : ℝ) : EReal) := by
        rw [supportFun_le_iff]
        intro d hdD
        rw [TauCeti.weakDualPairing_flip_apply]
        exact EReal.coe_le_coe_iff.mpr (hmain x₀ hx₀ d hdD)
      exact ne_of_lt (hle.trans_lt (EReal.coe_lt_top _))
    rw [farkasSimpleDual_def]
    refine ⟨y', hy'_bar, fun x hxC ↦ ?_⟩
    by_cases hfx : f x = ⊤
    · rw [hfx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · rw [← EReal.coe_toReal hfx (hf.ne_bot x), ← EReal.coe_add, supportFun_le_iff]
      intro d hdD
      rw [TauCeti.weakDualPairing_flip_apply]
      exact EReal.coe_le_coe_iff.mpr (hmain x ⟨hxC, mem_effectiveDomain_iff.mpr hfx⟩ d hdD)

/-- Second primal closedness characterization of Farkas' lemma (equivalence form): for convex $C$,
nonempty convex $D$, and proper convex $f$ with $C \cap \mathrm{dom}\,f \neq \emptyset$, the
equivalence $(\mathcal{A}) \iff (\mathcal{B}_0)$ holds if and only if $\mathbb{R}_+\mathcal{F}_0$
is closed regarding $\{(0_Y, -1)\}$. -/
theorem farkasPrimal_iff_farkasSimpleDual_iff_primalSetF0
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hCconv : Convex ℝ C) (hDne : D.Nonempty) (hDconv : Convex ℝ D)
    (hf : IsProperConvex f) (hCdom : (C ∩ effectiveDomain f).Nonempty) :
    (FarkasPrimal A C D f ↔ FarkasSimpleDual A C D f) ↔
      (Set.Ici (0 : ℝ) • primalSetF0 A C D f).IsClosedRegarding {((0 : Y), (-1 : ℝ))} := by
  have heq : (FarkasPrimal A C D f ↔ FarkasSimpleDual A C D f) ↔
      (FarkasPrimal A C D f → FarkasSimpleDual A C D f) :=
    ⟨fun h ↦ h.mp, fun h ↦ ⟨h, farkasSimpleDual_imp_farkasPrimal⟩⟩
  rw [heq]
  exact farkasPrimal_imp_farkasSimpleDual_iff_primalSetF0 hCconv hDne hDconv hf hCdom

/-- Primal closedness characterization of the inhomogeneous affine Farkas equivalence on
$C \cap \mathbb{A}^{-1}(D)$ for nonempty convex subsets $C \subseteq X$ and $D \subseteq Y$. -/
theorem farkasAffine_iff_isClosedRegarding
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C) (hDne : D.Nonempty) (hDconv : Convex ℝ D)
    (x' : WeakDual ℝ X) (r : ℝ) :
    ((∀ x ∈ C ∩ A ⁻¹' D, x' x ≤ r) ↔
      (∃ y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D,
        supportFun (TauCeti.weakDualPairing ℝ X).flip C (x' - A.weakDualMap y') +
          supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≤ (r : EReal))) ↔
      (Set.Ici (0 : ℝ) •
        ((⋃ x ∈ C, {(A x, -x' x)}) + {((0 : Y), r)} +
          (-D) ×ˢ Set.Ici (0 : ℝ))).IsClosedRegarding {((0 : Y), (-1 : ℝ))} := by
  let f : X → EReal := fun x ↦ ((r - x' x : ℝ) : EReal)
  have hf_eq : f = fun x ↦ (((-x') x + r : ℝ) : EReal) := by
    ext x
    change ((r - x' x : ℝ) : EReal) = ((-(x' x) + r : ℝ) : EReal)
    congr 1; ring
  have hf : IsProperConvex f := by
    rw [hf_eq]
    exact (inGamma_affine (-x') r).isProperConvex
  have hdom : effectiveDomain f = Set.univ := effectiveDomain_coe (fun x ↦ r - x' x)
  have hCdom : (C ∩ effectiveDomain f).Nonempty := by
    rw [hdom, Set.inter_univ]
    exact hCne
  have hA_iff : FarkasPrimal A C D f ↔ ∀ x ∈ C ∩ A ⁻¹' D, x' x ≤ r := by
    rw [farkasPrimal_iff]
    refine forall₂_congr fun x _ ↦ ?_
    dsimp only [f]
    rw [EReal.coe_nonneg, sub_nonneg]
  have hB_iff : FarkasSimpleDual A C D f ↔
      ∃ y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D,
        supportFun (TauCeti.weakDualPairing ℝ X).flip C (x' - A.weakDualMap y') +
          supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≤ (r : EReal) := by
    rw [farkasSimpleDual_def]
    refine exists_congr fun y' ↦ and_congr_right fun hy' ↦ ?_
    have hy'_top : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≠ ⊤ := by
      rwa [mem_barrierCone_iff] at hy'
    have hy'_bot : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≠ ⊥ :=
      supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ Y).flip hDne y'
    have hC_bot :
        supportFun (TauCeti.weakDualPairing ℝ X).flip C (x' - A.weakDualMap y') ≠ ⊥ :=
      supportFun_ne_bot_of_nonempty
        (TauCeti.weakDualPairing ℝ X).flip hCne (x' - A.weakDualMap y')
    let sD : ℝ := (supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal
    have hsD : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' = (sD : EReal) :=
      (EReal.coe_toReal hy'_top hy'_bot).symm
    rw [hsD]
    constructor
    · intro hall
      have hsup : supportFun (TauCeti.weakDualPairing ℝ X).flip C (x' - A.weakDualMap y') ≤
          ((r - sD : ℝ) : EReal) := by
        rw [supportFun_le_iff]
        intro x hxC
        have hx_le := hall x hxC
        dsimp only [f] at hx_le
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hx_le
        rw [TauCeti.weakDualPairing_flip_apply, EReal.coe_le_coe_iff]
        change x' x - A.weakDualMap y' x ≤ r - sD
        rw [ContinuousLinearMap.weakDualMap_apply]
        linarith
      have hC_top :
          supportFun (TauCeti.weakDualPairing ℝ X).flip C (x' - A.weakDualMap y') ≠ ⊤ :=
        ne_of_lt (hsup.trans_lt (EReal.coe_lt_top _))
      rw [← EReal.coe_toReal hC_top hC_bot] at hsup ⊢
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [EReal.coe_le_coe_iff.mp hsup]
    · intro hsum x hxC
      have hC_top :
          supportFun (TauCeti.weakDualPairing ℝ X).flip C (x' - A.weakDualMap y') ≠ ⊤ := by
        intro htop
        rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hsum
        exact not_le_of_gt (EReal.coe_lt_top r) hsum
      have hx_le : (x' - A.weakDualMap y') x ≤
          (supportFun (TauCeti.weakDualPairing ℝ X).flip C (x' - A.weakDualMap y')).toReal := by
        have h := le_supportFun (TauCeti.weakDualPairing ℝ X).flip hxC (x' - A.weakDualMap y')
        rw [TauCeti.weakDualPairing_flip_apply, ← EReal.coe_toReal hC_top hC_bot] at h
        exact EReal.coe_le_coe_iff.mp h
      rw [← EReal.coe_toReal hC_top hC_bot, ← EReal.coe_add] at hsum
      have hsum_real := EReal.coe_le_coe_iff.mp hsum
      change x' x - A.weakDualMap y' x ≤ _ at hx_le
      rw [ContinuousLinearMap.weakDualMap_apply] at hx_le
      dsimp only [f]
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  have hF0_eq : primalSetF0 A C D f =
      (⋃ x ∈ C, {(A x, -x' x)}) + {((0 : Y), r)} + (-D) ×ˢ Set.Ici (0 : ℝ) := by
    rw [primalSetF0_eq_iUnion_add A C D hf.ne_bot, hdom, Set.inter_univ]
    congr 1
    ext p
    rw [Set.mem_add]
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, f, EReal.toReal_coe]
    constructor
    · rintro ⟨x, hxC, rfl⟩
      refine ⟨(A x, -x' x), ⟨x, hxC, rfl⟩, ((0 : Y), r), rfl, ?_⟩
      ext <;> simp [sub_eq_add_neg, add_comm]
    · rintro ⟨_, ⟨x, hxC, rfl⟩, _, rfl, rfl⟩
      refine ⟨x, hxC, ?_⟩
      ext <;> simp [sub_eq_add_neg, add_comm]
  have hth2 :=
    farkasPrimal_iff_farkasSimpleDual_iff_primalSetF0 (A := A) hCconv hDne hDconv hf hCdom
  rwa [hA_iff, hB_iff, hF0_eq] at hth2

omit [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] in
/-- Conic-scaling identity for $\bigcup_{x \in X}\{(\mathbb{A}x, \langle a', x\rangle)\} +
(-Q) \times [0, +\infty)$ when $Q \subseteq Y$ is a nonempty convex cone (not necessarily
containing $0_Y$). -/
theorem smul_Ici_graph_add_neg_cone_prod (A : X →L[ℝ] Y) (a' : WeakDual ℝ X)
    {Q : ConvexCone ℝ Y} (hQne : (Q : Set Y).Nonempty) :
    Set.Ici (0 : ℝ) •
      ((⋃ x : X, {(A x, a' x)}) + (-(Q : Set Y)) ×ˢ Set.Ici (0 : ℝ)) =
      {((0 : Y), (0 : ℝ))} ∪
        ((⋃ x : X, {(A x, a' x)}) + (-(Q : Set Y)) ×ˢ Set.Ici (0 : ℝ)) := by
  let M : Set (Y × ℝ) := (⋃ x : X, {(A x, a' x)}) + (-(Q : Set Y)) ×ˢ Set.Ici (0 : ℝ)
  change Set.Ici (0 : ℝ) • M = {((0 : Y), (0 : ℝ))} ∪ M
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    rw [Set.mem_smul] at hz
    rcases hz with ⟨t, ht, m, hm, rfl⟩
    rcases eq_or_lt_of_le (ht : 0 ≤ t) with rfl | ht_pos
    · refine Or.inl ?_
      rw [zero_smul]
      rfl
    · refine Or.inr ?_
      rw [Set.mem_add] at hm ⊢
      rcases hm with ⟨p₁, hp₁, ⟨y₀, η⟩, ⟨hy₀, hη⟩, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hp₁
      rcases hp₁ with ⟨x, rfl⟩
      rw [Set.mem_neg] at hy₀
      have hη_nn : 0 ≤ η := hη
      refine ⟨(A (t • x), a' (t • x)), Set.mem_iUnion.mpr ⟨t • x, rfl⟩,
        (-(t • (-y₀)), t * η),
        ⟨Set.neg_mem_neg.mpr (Q.smul_mem ht_pos hy₀), mul_nonneg ht_pos.le hη_nn⟩, ?_⟩
      ext <;> simp [smul_add, map_smul, smul_eq_mul, mul_add]
  · intro z hz
    rw [Set.mem_smul]
    rcases hz with hz0 | hzM
    · rw [Set.mem_singleton_iff] at hz0
      subst hz0
      rcases hQne with ⟨q₀, hq₀⟩
      have hm₀ : ((-q₀), (0 : ℝ)) ∈ M := by
        rw [Set.mem_add]
        refine ⟨((0 : Y), (0 : ℝ)), Set.mem_iUnion.mpr ⟨0, by simp⟩,
          (-q₀, 0), ⟨Set.neg_mem_neg.mpr hq₀, Set.mem_Ici.mpr le_rfl⟩, ?_⟩
        simp
      exact ⟨0, Set.mem_Ici.mpr le_rfl, (-q₀, 0), hm₀, zero_smul ℝ _⟩
    · exact ⟨1, Set.mem_Ici.mpr zero_le_one, z, hzM, one_smul ℝ z⟩

omit [LocallyConvexSpace ℝ Y] in
/-- Closure invariance under nonnegative scaling for
$\bigcup_{x \in X}\{(\mathbb{A}x, \langle a', x\rangle)\} + (-Q) \times [0, +\infty)$ when
$Q \subseteq Y$ is a nonempty convex cone (not necessarily containing $0_Y$). -/
theorem closure_smul_Ici_graph_add_neg_cone_prod (A : X →L[ℝ] Y) (a' : WeakDual ℝ X)
    {Q : ConvexCone ℝ Y} (hQne : (Q : Set Y).Nonempty) :
    closure (Set.Ici (0 : ℝ) •
      ((⋃ x : X, {(A x, a' x)}) + (-(Q : Set Y)) ×ˢ Set.Ici (0 : ℝ))) =
      closure ((⋃ x : X, {(A x, a' x)}) + (-(Q : Set Y)) ×ˢ Set.Ici (0 : ℝ)) := by
  let M : Set (Y × ℝ) := (⋃ x : X, {(A x, a' x)}) + (-(Q : Set Y)) ×ˢ Set.Ici (0 : ℝ)
  rw [smul_Ici_graph_add_neg_cone_prod A a' hQne]
  change closure ({((0 : Y), (0 : ℝ))} ∪ M) = closure M
  have h0_cl : ((0 : Y), (0 : ℝ)) ∈ closure M := by
    rcases hQne with ⟨q₀, hq₀⟩
    let u : ℕ → Y × ℝ := fun n ↦ (-((1 / ((n : ℝ) + 1)) • q₀), (0 : ℝ))
    have hu_mem : ∀ᶠ n in atTop, u n ∈ M := by
      refine Filter.Eventually.of_forall fun n ↦ ?_
      have ht_pos : 0 < (1 / ((n : ℝ) + 1) : ℝ) := by positivity
      rw [Set.mem_add]
      refine ⟨((0 : Y), (0 : ℝ)), Set.mem_iUnion.mpr ⟨0, by simp⟩,
        (-((1 / ((n : ℝ) + 1)) • q₀), 0),
        ⟨Set.neg_mem_neg.mpr (Q.smul_mem ht_pos hq₀), Set.mem_Ici.mpr le_rfl⟩, ?_⟩
      simp [u]
    have htend_t : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htend_y : Tendsto (fun n : ℕ ↦ -((1 / ((n : ℝ) + 1)) • q₀)) atTop (𝓝 (0 : Y)) := by
      simpa using (htend_t.smul_const q₀).neg
    exact mem_closure_of_tendsto (htend_y.prodMk_nhds tendsto_const_nhds) hu_mem
  refine Set.Subset.antisymm ?_ (closure_mono Set.subset_union_right)
  refine isClosed_closure.closure_subset_iff.mpr ?_
  rw [Set.union_subset_iff, Set.singleton_subset_iff]
  exact ⟨h0_cl, subset_closure⟩

/-- Primal closedness characterization of the homogeneous conic Farkas equivalence for any
continuous linear operator $\mathbb{A} : X \to Y$, linear functional $a' \in X'$, and nonempty
convex cone $Q \subseteq Y$ (not assumed pointed or closed). -/
theorem farkasHomogeneous_iff_isClosedRegarding
    (A : X →L[ℝ] Y) (a' : WeakDual ℝ X) {Q : ConvexCone ℝ Y} (hQne : (Q : Set Y).Nonempty) :
    ((∀ x : X, A x ∈ Q → 0 ≤ a' x) ↔
      (∃ μ ∈ posDualCone (Q : Set Y), A.weakDualMap μ = a')) ↔
      ((⋃ x : X, {(A x, a' x)}) + (-(Q : Set Y)) ×ˢ Set.Ici (0 : ℝ)).IsClosedRegarding
        {((0 : Y), (-1 : ℝ))} := by
  have hcor1 := farkasAffine_iff_isClosedRegarding
    (A := A) (C := (Set.univ : Set X)) (D := (Q : Set Y))
    Set.univ_nonempty convex_univ hQne Q.convex (-a') 0
  have hA2 : (∀ x ∈ (Set.univ : Set X) ∩ A ⁻¹' (Q : Set Y), (-a') x ≤ 0) ↔
      (∀ x : X, A x ∈ Q → 0 ≤ a' x) := by
    constructor
    · intro h x hxQ
      have hx := h x ⟨trivial, hxQ⟩
      change -(a' x) ≤ 0 at hx
      linarith
    · rintro h x ⟨_, hxQ⟩
      change -(a' x) ≤ 0
      linarith [h x hxQ]
  have hB2 : (∃ y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip (Q : Set Y),
      supportFun (TauCeti.weakDualPairing ℝ X).flip (Set.univ : Set X)
        (-a' - A.weakDualMap y') +
        supportFun (TauCeti.weakDualPairing ℝ Y).flip (Q : Set Y) y' ≤
          ((0 : ℝ) : EReal)) ↔
      (∃ μ ∈ posDualCone (Q : Set Y), A.weakDualMap μ = a') := by
    rw [barrierCone_convexCone_eq_negDualCone Q hQne,
      supportFun_convexCone_eq_charIndicator_negDualCone Q hQne,
      supportFun_univ_eq_charIndicator_zero]
    constructor
    · rintro ⟨y', hy', hle⟩
      rw [charIndicator_of_mem hy', add_zero] at hle
      have hzero : -a' - A.weakDualMap y' = 0 := by
        by_contra hne
        rw [charIndicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)] at hle
        exact not_le_of_gt (EReal.coe_lt_top (0 : ℝ)) hle
      refine ⟨-y', neg_mem_posDualCone_iff.mpr hy', ?_⟩
      rw [map_neg, (sub_eq_zero.mp hzero).symm, neg_neg]
    · rintro ⟨μ, hμ, hAμ⟩
      have hy' : -μ ∈ negDualCone (Q : Set Y) := neg_mem_negDualCone_iff.mpr hμ
      refine ⟨-μ, hy', ?_⟩
      have hzero : -a' - A.weakDualMap (-μ) = 0 := by
        rw [map_neg, hAμ, sub_neg_eq_add, neg_add_cancel]
      rw [hzero, charIndicator_of_mem (Set.mem_singleton 0), charIndicator_of_mem hy', add_zero]
      exact le_rfl
  let M : Set (Y × ℝ) := (⋃ x : X, {(A x, a' x)}) + (-(Q : Set Y)) ×ˢ Set.Ici (0 : ℝ)
  have hset_eq :
      (⋃ x ∈ (Set.univ : Set X), {(A x, -((-a') x))}) + {((0 : Y), (0 : ℝ))} +
        (-(Q : Set Y)) ×ˢ Set.Ici (0 : ℝ) = M := by
    have h1 : (⋃ x ∈ (Set.univ : Set X), {(A x, -((-a') x))}) + {((0 : Y), (0 : ℝ))} =
        ⋃ x : X, {(A x, a' x)} := by
      ext p
      rw [Set.mem_add]
      simp only [Set.mem_iUnion, Set.mem_univ, exists_true_left, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, _, rfl, rfl⟩
        refine ⟨x, ?_⟩
        change (A x, -(-(a' x))) + (0, 0) = (A x, a' x)
        ext <;> simp
      · rintro ⟨x, rfl⟩
        refine ⟨(A x, -((-a') x)), ⟨x, rfl⟩, (0, 0), rfl, ?_⟩
        change (A x, -(-(a' x))) + (0, 0) = (A x, a' x)
        ext <;> simp
    rw [h1]
  have hcl_iff : (Set.Ici (0 : ℝ) • M).IsClosedRegarding {((0 : Y), (-1 : ℝ))} ↔
      M.IsClosedRegarding {((0 : Y), (-1 : ℝ))} := by
    rw [Set.isClosedRegarding_singleton_iff, Set.isClosedRegarding_singleton_iff,
      closure_smul_Ici_graph_add_neg_cone_prod A a' hQne,
      smul_Ici_graph_add_neg_cone_prod A a' hQne]
    refine imp_congr_right fun _ ↦ ?_
    rw [Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.resolve_left ?_, Or.inr⟩
    intro heq
    have h2 := congr_arg Prod.snd heq
    norm_num at h2
  rwa [hA2, hB2, hset_eq, hcl_iff] at hcor1

end SecondCharacterizationAndCorollaries

end Papers.arxiv_2503_04226
