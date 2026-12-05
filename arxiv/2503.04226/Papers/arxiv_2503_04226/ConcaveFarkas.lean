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

public import Papers.arxiv_2503_04226.DualFarkas

import TauCeti.Analysis.Convex.Conjugate
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Characterization of a Concave Farkas Lemma via Simili-Closedness

This module formalizes the concave Farkas theory in Nguyen Dinh, Miguel A. Goberna, and Michel
Volle, *Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness Criteria*
(`arXiv:2503.04226v1`), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under
standard Lean axioms.

Given real topological vector spaces $X$ and $Y$, a continuous linear map $\mathbb{A} : X \to Y$,
subsets $C \subseteq X$ and $D \subseteq Y$, and an extended-real function $f \in \Gamma(X)$
(so that $-f$ is upper semicontinuous, proper, and concave), we study the primal consequence
relation $(\mathcal{A}')$: $x \in C \cap \mathbb{A}^{-1}(D) \implies f(x) \le 0$ and its universal
dual decomposition $(\mathcal{B}')$ over $\mathrm{dom}\,f^\star$. Using epigraphical inclusions in
$\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$, we introduce simili-closedness regarding a
reference set and characterize the equivalence $(\mathcal{A}') \iff (\mathcal{B}')$ in terms of the
simili-weak$^\star$-closedness of $K = \Lambda + \mathrm{epi}\,\sigma_C$ regarding
$\mathrm{epi}\,f^\star$.

## Main declarations

- `Papers.arxiv_2503_04226.ConcaveFarkasPrimal`,
  `Papers.arxiv_2503_04226.ConcaveFarkasDual`: the concave Farkas consequence statement
  $(\mathcal{A}')$ and its universal dual decomposition statement $(\mathcal{B}')$.
- `Papers.arxiv_2503_04226.dualSetLambda_union_epigraph_subset_epigraph_supportFun_inter`,
  `Papers.arxiv_2503_04226.closure_dualConeK_subset_epigraph_supportFun_inter_preimage`,
  `Papers.arxiv_2503_04226.concaveFarkasPrimal_iff_le_charIndicator`,
  `Papers.arxiv_2503_04226.concaveFarkasPrimal_iff_epigraph_subset`,
  `Papers.arxiv_2503_04226.concaveFarkasDual_iff_epigraph_subset_dualConeK`,
  `Papers.arxiv_2503_04226.concaveFarkasDual_imp_primal`: epigraphical reformulations of
  $(\mathcal{A}')$ and $(\mathcal{B}')$, unconditional closure inclusion for $K$, and the
  implication $(\mathcal{B}') \implies (\mathcal{A}')$.
- `Papers.arxiv_2503_04226.IsSimiliClosedRegarding`,
  `Papers.arxiv_2503_04226.IsClosedRegarding.isSimiliClosedRegarding`,
  `Papers.arxiv_2503_04226.IsClosed.isSimiliClosedRegarding`,
  `Papers.arxiv_2503_04226.exists_isSimiliClosedRegarding_not_isClosedRegarding`:
  simili-closedness regarding a set, the closedness implication chain, and a strict-separation
  witness on $\mathbb{R}$.
- `Papers.arxiv_2503_04226.concaveFarkas_equiv_imp_isSimiliClosedRegarding`,
  `Papers.arxiv_2503_04226.concaveFarkas_iff_isSimiliClosedRegarding`: characterization of the
  concave Farkas equivalence $(\mathcal{A}') \iff (\mathcal{B}')$ via simili-weak$^\star$-closedness
  of $K$ regarding $\mathrm{epi}\,f^\star$.

## Source correspondence

Anchored to `DGV_25_3_3.tex` (`arXiv:2503.04226v1`, Section 5,
lines 2288–2393):

- Statements $(\mathcal{A}')$ and $(\mathcal{B}')$ (lines 2294–2305): `ConcaveFarkasPrimal`,
  `ConcaveFarkasDual`.
- Implication $(\mathcal{B}') \implies (\mathcal{A}')$ (line 2306): `concaveFarkasDual_imp_primal`.
- Equation `\label{V1}` (lines 2315–2328):
  `dualSetLambda_union_epigraph_subset_epigraph_supportFun_inter`,
  `closure_dualConeK_subset_epigraph_supportFun_inter_preimage` (together with
  `closure_dualConeK_subset_epigraph_supportFun_inter` in `DualClosedness.lean`).
- Equation `\label{V2}` (lines 2329–2333): `concaveFarkasPrimal_iff_le_charIndicator`,
  `ConcaveFarkasPrimal.epigraph_subset`, `concaveFarkasPrimal_iff_epigraph_subset`,
  `concaveFarkasPrimal_iff_epigraph_subset_inter`.
- Equation `\label{V3}` (lines 2334–2337): `concaveFarkasDual_iff_epigraph_subset_dualConeK`,
  `InGamma.concaveFarkasDual_iff_epigraph_subset_dualConeK`.
- Equation `\label{V4}` (lines 2338–2346): `epigraph_supportFun_inter_eq_closure_dualConeK` and
  `epigraph_supportFun_inter_preimage_eq_closure_dualConeK` in `DualClosedness.lean`.
- Definition and implication chain for simili-closedness regarding a set (lines 2348–2364):
  `IsSimiliClosedRegarding`, `IsClosedRegarding.isSimiliClosedRegarding`,
  `IsClosed.isSimiliClosedRegarding`, `isSimiliClosedRegarding_singleton_iff`,
  `isSimiliClosedRegarding_Ioo_zero_one_Icc_one_two`,
  `not_isClosedRegarding_Ioo_zero_one_Icc_one_two`,
  `exists_isSimiliClosedRegarding_not_isClosedRegarding`.
- Theorem (`\label{thmV1}`, lines 2366–2392): `concaveFarkas_equiv_imp_isSimiliClosedRegarding`,
  `concaveFarkas_equiv_of_isSimiliClosedRegarding`, `concaveFarkas_iff_isSimiliClosedRegarding`,
  `exists_nontrivial_concaveFarkas_isSimiliClosedRegarding`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2503_04226

open Set Topology TauCeti LocallyConvex VariationalAnalysis
open scoped Pointwise

/-! ### Concave Farkas statements -/

section ConcaveFarkasDefs

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The primal concave Farkas consequence statement: every feasible point
$x \in C \cap \mathbb{A}^{-1}(D)$ satisfies $f(x) \le 0$ (equivalently $-f(x) \ge 0$ for the
concave function $-f$). -/
def ConcaveFarkasPrimal (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) : Prop :=
  ∀ x ∈ C ∩ A ⁻¹' D, f x ≤ (0 : EReal)

/-- Definitional unfolding of `ConcaveFarkasPrimal`. -/
theorem concaveFarkasPrimal_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    ConcaveFarkasPrimal A C D f = (∀ x ∈ C ∩ A ⁻¹' D, f x ≤ (0 : EReal)) := by rfl

@[simp, grind =]
theorem concaveFarkasPrimal_iff {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal} :
    ConcaveFarkasPrimal A C D f ↔ ∀ x ∈ C ∩ A ⁻¹' D, f x ≤ (0 : EReal) := by rfl

/-- The dual concave Farkas statement: every functional $x' \in \mathrm{dom}\,f^\star$ decomposes
as $x' = u' + \mathbb{A}^\# y'$ with $u' \in \beta(C)$, $y' \in \beta(D)$, and
$\sigma_C(u') + \sigma_D(y') \le f^\star(x')$. -/
def ConcaveFarkasDual (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) : Prop :=
  ∀ x' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f),
    ∃ u' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
    ∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D,
      x' = u' + A.weakDualMap y' ∧
      supportFun ((TauCeti.weakDualPairing ℝ X).flip) C u' +
        supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤
        fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f x'

/-- Definitional unfolding of `ConcaveFarkasDual`. -/
theorem concaveFarkasDual_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    ConcaveFarkasDual A C D f =
      (∀ x' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f),
        ∃ u' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
        ∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D,
          x' = u' + A.weakDualMap y' ∧
          supportFun ((TauCeti.weakDualPairing ℝ X).flip) C u' +
            supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤
            fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f x') := by rfl

end ConcaveFarkasDefs

/-! ### Epigraphical inclusions and reformulations -/

section EpigraphicalReformulations

private lemma epigraph_subset_epigraph_iff {Z : Type*} {g₁ g₂ : Z → EReal} :
    epigraph g₁ ⊆ epigraph g₂ ↔ g₂ ≤ g₁ := by
  constructor
  · intro h z
    cases h1 : g₁ z with
    | top => exact le_top
    | coe a =>
      have hm : (z, a) ∈ epigraph g₁ := by rw [mem_epigraph_iff, h1]
      exact mem_epigraph_iff.mp (h hm)
    | bot =>
      cases h2 : g₂ z with
      | bot => exact le_rfl
      | top =>
        have hm : (z, (0 : ℝ)) ∈ epigraph g₁ := by rw [mem_epigraph_iff, h1]; exact bot_le
        have h0 := mem_epigraph_iff.mp (h hm)
        simp [h2] at h0
      | coe b =>
        have hm : (z, b - 1) ∈ epigraph g₁ := by rw [mem_epigraph_iff, h1]; exact bot_le
        have hb := mem_epigraph_iff.mp (h hm)
        rw [h2, EReal.coe_le_coe_iff] at hb
        linarith
  · intro h p hp
    rw [mem_epigraph_iff] at hp ⊢
    exact (h p.1).trans hp

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Both generating sets $\Lambda$ and $\mathrm{epi}\,\sigma_C$ of $K$ are contained in
$\mathrm{epi}\,\sigma_{\mathbb{A}^{-1}(D) \cap C}$. -/
theorem dualSetLambda_union_epigraph_subset_epigraph_supportFun_inter
    (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) :
    dualSetLambda A D ∪ epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) C) ⊆
      epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) (A ⁻¹' D ∩ C)) := by
  rintro p (hpL | hpC)
  · have hpB := dualSetLambda_subset_epigraph_supportFun_preimage A D hpL
    rw [mem_epigraph_iff] at hpB ⊢
    exact (supportFun_mono
      ((TauCeti.weakDualPairing ℝ X).flip) Set.inter_subset_left p.1).trans hpB
  · rw [mem_epigraph_iff] at hpC ⊢
    exact (supportFun_mono
      ((TauCeti.weakDualPairing ℝ X).flip) Set.inter_subset_right p.1).trans hpC

/-- Unconditional inclusion
$\overline{K} \subseteq \mathrm{epi}\,\sigma_{C \cap \mathbb{A}^{-1}(D)}$ in
$\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$. -/
theorem closure_dualConeK_subset_epigraph_supportFun_inter_preimage
    (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) :
    closure (dualConeK A C D) ⊆
      epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) (C ∩ A ⁻¹' D)) := by
  rw [Set.inter_comm]
  exact closure_dualConeK_subset_epigraph_supportFun_inter A C D

/-- Pointwise dominance reformulation of `ConcaveFarkasPrimal`: $x \in C \cap \mathbb{A}^{-1}(D)
\implies f(x) \le 0$ holds if and only if $f \le \delta_{C \cap \mathbb{A}^{-1}(D)}$. -/
theorem concaveFarkasPrimal_iff_le_charIndicator
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal} :
    ConcaveFarkasPrimal A C D f ↔ f ≤ charIndicator (C ∩ A ⁻¹' D) := by
  rw [concaveFarkasPrimal_iff]
  constructor
  · intro h x
    by_cases hx : x ∈ C ∩ A ⁻¹' D
    · rw [charIndicator_of_mem hx]
      exact h x hx
    · rw [charIndicator_of_notMem hx]
      exact le_top
  · intro h x hx
    have hx0 := h x
    rwa [charIndicator_of_mem hx] at hx0

/-- Unconditional epigraphical consequence of `ConcaveFarkasPrimal`: if $f \le
\delta_{C \cap \mathbb{A}^{-1}(D)}$, then $\mathrm{epi}\,f^\star \subseteq
\mathrm{epi}\,\sigma_{C \cap \mathbb{A}^{-1}(D)}$. -/
theorem ConcaveFarkasPrimal.epigraph_subset
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (h : ConcaveFarkasPrimal A C D f) :
    epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) ⊆
      epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) (C ∩ A ⁻¹' D)) := by
  rw [epigraph_subset_epigraph_iff,
    ← fenchelConjugate_charIndicator ((TauCeti.weakDualPairing ℝ X).flip)]
  exact TauCeti.fenchelConjugate_antitone ((TauCeti.weakDualPairing ℝ X).flip)
    (concaveFarkasPrimal_iff_le_charIndicator.mp h)

/-- Epigraphical characterization of `ConcaveFarkasPrimal` on a locally convex space: for
$f \in \Gamma(X)$, `ConcaveFarkasPrimal A C D f` holds if and only if
$\mathrm{epi}\,f^\star \subseteq \mathrm{epi}\,\sigma_{C \cap \mathbb{A}^{-1}(D)}$. -/
theorem concaveFarkasPrimal_iff_epigraph_subset
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal} (hf : InGamma f) :
    ConcaveFarkasPrimal A C D f ↔
      epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) ⊆
        epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) (C ∩ A ⁻¹' D)) := by
  refine ⟨ConcaveFarkasPrimal.epigraph_subset, fun hsub ↦ ?_⟩
  rw [epigraph_subset_epigraph_iff,
    ← fenchelConjugate_charIndicator ((TauCeti.weakDualPairing ℝ X).flip)] at hsub
  rw [concaveFarkasPrimal_iff_le_charIndicator]
  have hflip := TauCeti.fenchelConjugate_antitone ((TauCeti.weakDualPairing ℝ X).flip).flip hsub
  rw [TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
    (LocallyConvex.weakDualPairing_flip_surjective (E := X))
    hf.convex_epigraph hf.lowerSemicontinuous hf.ne_bot] at hflip
  exact hflip.trans
    (TauCeti.fenchelConjugate_flip_fenchelConjugate_le ((TauCeti.weakDualPairing ℝ X).flip)
      (charIndicator (C ∩ A ⁻¹' D)))

/-- Symmetric-intersection form of `concaveFarkasPrimal_iff_epigraph_subset` for
$\mathbb{A}^{-1}(D) \cap C$. -/
theorem concaveFarkasPrimal_iff_epigraph_subset_inter
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal} (hf : InGamma f) :
    ConcaveFarkasPrimal A C D f ↔
      epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) ⊆
        epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) (A ⁻¹' D ∩ C)) := by
  rw [Set.inter_comm (A ⁻¹' D) C]
  exact concaveFarkasPrimal_iff_epigraph_subset hf

/-- Epigraphical characterization of `ConcaveFarkasDual`: for nonempty $C \subseteq X$, nonempty
$D \subseteq Y$, and $f : X \to \overline{\mathbb{R}}$ with nonempty effective domain,
`ConcaveFarkasDual A C D f` holds if and only if $\mathrm{epi}\,f^\star \subseteq K$. -/
theorem concaveFarkasDual_iff_epigraph_subset_dualConeK
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf_dom : (effectiveDomain f).Nonempty) (hCne : C.Nonempty) (hDne : D.Nonempty) :
    ConcaveFarkasDual A C D f ↔
      epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) ⊆ dualConeK A C D := by
  constructor
  · intro hdual
    rintro ⟨x', r⟩ hxr
    rw [mem_epigraph_iff] at hxr
    have hx'_dom : x' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) :=
      mem_effectiveDomain_iff.mpr (ne_of_lt (hxr.trans_lt (EReal.coe_lt_top r)))
    rw [concaveFarkasDual_def] at hdual
    obtain ⟨u', hu'_barr, y', hy'_barr, hx'_eq, hsum_le⟩ := hdual x' hx'_dom
    rw [mem_barrierCone_iff] at hu'_barr hy'_barr
    have hu'_bot : supportFun ((TauCeti.weakDualPairing ℝ X).flip) C u' ≠ ⊥ :=
      supportFun_ne_bot_of_nonempty ((TauCeti.weakDualPairing ℝ X).flip) hCne u'
    have hy'_bot : supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≠ ⊥ :=
      supportFun_ne_bot_of_nonempty ((TauCeti.weakDualPairing ℝ Y).flip) hDne y'
    let ru : ℝ := (supportFun ((TauCeti.weakDualPairing ℝ X).flip) C u').toReal
    let ry : ℝ := (supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y').toReal
    have hru : supportFun ((TauCeti.weakDualPairing ℝ X).flip) C u' = (ru : EReal) :=
      (EReal.coe_toReal hu'_barr hu'_bot).symm
    have hry : supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' = (ry : EReal) :=
      (EReal.coe_toReal hy'_barr hy'_bot).symm
    have hle_r : (ru : EReal) + (ry : EReal) ≤ (r : EReal) := by
      rw [← hru, ← hry]
      exact hsum_le.trans hxr
    have hreal_le : ru + ry ≤ r := by
      rw [← EReal.coe_add] at hle_r
      exact EReal.coe_le_coe_iff.mp hle_r
    have hy'_L : (A.weakDualMap y', ry) ∈ dualSetLambda A D := by
      rw [mem_dualSetLambda_iff]
      exact ⟨y', rfl, hry⟩
    have hu'_C : (u', r - ry) ∈ epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) C) := by
      rw [mem_epigraph_iff, hru]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    rw [dualConeK_def]
    refine ⟨(A.weakDualMap y', ry), hy'_L, (u', r - ry), hu'_C, ?_⟩
    ext
    · change A.weakDualMap y' + u' = x'
      rw [add_comm, ← hx'_eq]
    · dsimp
      linarith
  · intro hsub
    rw [concaveFarkasDual_def]
    intro x' hx'_dom
    obtain ⟨x₀, hx₀⟩ := hf_dom
    rw [mem_effectiveDomain_iff] at hx₀ hx'_dom
    have hx'_bot : fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f x' ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot ((TauCeti.weakDualPairing ℝ X).flip) hx₀ x'
    let r : ℝ := (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f x').toReal
    have hr : fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f x' = (r : EReal) :=
      (EReal.coe_toReal hx'_dom hx'_bot).symm
    have hx'_epi :
        (x', r) ∈ epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) := by
      rw [mem_epigraph_iff, hr]
    have hx'_K : (x', r) ∈ dualConeK A C D := hsub hx'_epi
    rw [dualConeK_def] at hx'_K
    rcases hx'_K with ⟨⟨w', ry⟩, hw'ry, ⟨u', ru⟩, hu'ru, hsum⟩
    rw [mem_dualSetLambda_iff] at hw'ry
    rcases hw'ry with ⟨y', rfl : w' = A.weakDualMap y', hry⟩
    rw [mem_epigraph_iff] at hu'ru
    have hfst : A.weakDualMap y' + u' = x' := by
      simpa using congr_arg Prod.fst hsum
    have hsnd : ry + ru = r := by
      simpa using congr_arg Prod.snd hsum
    have hu'_barr : u' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C := by
      rw [mem_barrierCone_iff]
      exact ne_of_lt (hu'ru.trans_lt (EReal.coe_lt_top ru))
    have hy'_barr : y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D := by
      rw [mem_barrierCone_iff, hry]
      exact EReal.coe_ne_top ry
    refine ⟨u', hu'_barr, y', hy'_barr, ?_, ?_⟩
    · rw [add_comm, hfst]
    · calc
        supportFun ((TauCeti.weakDualPairing ℝ X).flip) C u' +
            supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y'
            ≤ (ru : EReal) + (ry : EReal) := by
              rw [hry]
              exact add_le_add hu'ru le_rfl
        _ = ((ry + ru : ℝ) : EReal) := by
              rw [← EReal.coe_add, add_comm]
        _ = fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f x' := by
              rw [hsnd, hr]

/-- Specialization of `concaveFarkasDual_iff_epigraph_subset_dualConeK` to $f \in \Gamma(X)$. -/
theorem InGamma.concaveFarkasDual_iff_epigraph_subset_dualConeK
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCne : C.Nonempty) (hDne : D.Nonempty) :
    ConcaveFarkasDual A C D f ↔
      epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) ⊆ dualConeK A C D :=
  Papers.arxiv_2503_04226.concaveFarkasDual_iff_epigraph_subset_dualConeK
    hf.nonempty_effectiveDomain hCne hDne

/-- Unconditional dual-to-primal implication for concave Farkas systems on locally convex $X$: for
$f \in \Gamma(X)$ and nonempty $C \subseteq X$ and $D \subseteq Y$,
`ConcaveFarkasDual A C D f` implies `ConcaveFarkasPrimal A C D f`. -/
theorem concaveFarkasDual_imp_primal
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCne : C.Nonempty) (hDne : D.Nonempty)
    (hdual : ConcaveFarkasDual A C D f) :
    ConcaveFarkasPrimal A C D f := by
  rw [concaveFarkasPrimal_iff_epigraph_subset hf]
  exact ((hf.concaveFarkasDual_iff_epigraph_subset_dualConeK hCne hDne).mp hdual).trans
    (subset_closure.trans (closure_dualConeK_subset_epigraph_supportFun_inter_preimage A C D))

end EpigraphicalReformulations

/-! ### Simili-closedness regarding a set and implication chain -/

section SimiliClosedness

/-- A subset $U \subseteq Z$ of a topological space is *simili-closed regarding* $V \subseteq Z$ if
$V \subseteq \overline{U} \implies V \subseteq U$. -/
def IsSimiliClosedRegarding {Z : Type*} [TopologicalSpace Z] (U V : Set Z) : Prop :=
  V ⊆ closure U → V ⊆ U

/-- Definitional unfolding of `IsSimiliClosedRegarding`. -/
theorem isSimiliClosedRegarding_def {Z : Type*} [TopologicalSpace Z] (U V : Set Z) :
    IsSimiliClosedRegarding U V = (V ⊆ closure U → V ⊆ U) := by rfl

@[simp, grind =]
theorem isSimiliClosedRegarding_iff {Z : Type*} [TopologicalSpace Z] {U V : Set Z} :
    IsSimiliClosedRegarding U V ↔ (V ⊆ closure U → V ⊆ U) := by rfl

/-- Closedness of $U$ regarding $V$ ($\overline{U} \cap V = U \cap V$) implies simili-closedness of
$U$ regarding $V$. -/
theorem IsClosedRegarding.isSimiliClosedRegarding {Z : Type*} [TopologicalSpace Z]
    {U V : Set Z} (h : U.IsClosedRegarding V) :
    IsSimiliClosedRegarding U V := by
  rw [isSimiliClosedRegarding_iff]
  intro hV z hzV
  exact Set.isClosedRegarding_iff.mp h z hzV (hV hzV)

/-- Global closedness of $U$ implies simili-closedness of $U$ regarding every subset $V$. -/
theorem IsClosed.isSimiliClosedRegarding {Z : Type*} [TopologicalSpace Z]
    {U : Set Z} (hU : IsClosed U) (V : Set Z) :
    IsSimiliClosedRegarding U V :=
  IsClosedRegarding.isSimiliClosedRegarding (hU.isClosedRegarding V)

/-- For a singleton reference set $\{z\}$, simili-closedness of $U$ regarding $\{z\}$ is equivalent
to closedness of $U$ regarding $\{z\}$. -/
theorem isSimiliClosedRegarding_singleton_iff {Z : Type*} [TopologicalSpace Z]
    {U : Set Z} {z : Z} :
    IsSimiliClosedRegarding U {z} ↔ U.IsClosedRegarding {z} := by
  rw [isSimiliClosedRegarding_iff, Set.isClosedRegarding_singleton_iff,
    Set.singleton_subset_iff, Set.singleton_subset_iff]

/-- The open interval $(0, 1) \subseteq \mathbb{R}$ is simili-closed regarding $[1, 2]$ because
$[1, 2] \not\subseteq [0, 1] = \overline{(0, 1)}$. -/
theorem isSimiliClosedRegarding_Ioo_zero_one_Icc_one_two :
    IsSimiliClosedRegarding (Set.Ioo (0 : ℝ) 1) (Set.Icc (1 : ℝ) 2) := by
  rw [isSimiliClosedRegarding_iff]
  intro hsub
  have h2 : (2 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := hsub ⟨by norm_num, le_rfl⟩
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at h2
  norm_num at h2

/-- The open interval $(0, 1) \subseteq \mathbb{R}$ is not closed regarding $[1, 2]$ because
$1 \in \overline{(0, 1)} \cap [1, 2]$ while $1 \notin (0, 1)$. -/
theorem not_isClosedRegarding_Ioo_zero_one_Icc_one_two :
    ¬ (Set.Ioo (0 : ℝ) 1).IsClosedRegarding (Set.Icc (1 : ℝ) 2) := by
  intro h
  exact not_isClosedRegarding_Ioo_zero_one_singleton_one
    (h.mono_right (Set.singleton_subset_iff.mpr ⟨le_rfl, by norm_num⟩))

/-- Strict-separation witness on $\mathbb{R}$: `IsSimiliClosedRegarding` is strictly weaker than
`Set.IsClosedRegarding`. -/
theorem exists_isSimiliClosedRegarding_not_isClosedRegarding :
    ∃ U V : Set ℝ, U.Nonempty ∧ V.Nonempty ∧
      IsSimiliClosedRegarding U V ∧ ¬ U.IsClosedRegarding V :=
  ⟨Set.Ioo 0 1, Set.Icc 1 2, ⟨1 / 2, by norm_num⟩, ⟨1, le_rfl, by norm_num⟩,
    isSimiliClosedRegarding_Ioo_zero_one_Icc_one_two,
    not_isClosedRegarding_Ioo_zero_one_Icc_one_two⟩

end SimiliClosedness

/-! ### Characterization of the concave Farkas lemma -/

section ConcaveFarkasTheorem

/-- **Necessity of simili-weak$^\star$-closedness in the concave Farkas lemma.** On a locally convex
space $X$, for $f \in \Gamma(X)$ and nonempty sets $C \subseteq X$ and $D \subseteq Y$, if
`ConcaveFarkasPrimal A C D f` and `ConcaveFarkasDual A C D f` are equivalent, then
$K = \Lambda + \mathrm{epi}\,\sigma_C$ is simili-weak$^\star$-closed regarding
$\mathrm{epi}\,f^\star$. -/
theorem concaveFarkas_equiv_imp_isSimiliClosedRegarding
    {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCne : C.Nonempty) (hDne : D.Nonempty)
    (hequiv : ConcaveFarkasPrimal A C D f ↔ ConcaveFarkasDual A C D f) :
    IsSimiliClosedRegarding (dualConeK A C D)
      (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f)) := by
  rw [isSimiliClosedRegarding_iff]
  intro hsub
  have hBC : epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) ⊆
      epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) (C ∩ A ⁻¹' D)) :=
    hsub.trans (closure_dualConeK_subset_epigraph_supportFun_inter_preimage A C D)
  have hprimal : ConcaveFarkasPrimal A C D f :=
    (concaveFarkasPrimal_iff_epigraph_subset hf).mpr hBC
  exact (hf.concaveFarkasDual_iff_epigraph_subset_dualConeK hCne hDne).mp
    (hequiv.mp hprimal)

/-- **Sufficiency of simili-weak$^\star$-closedness under primal feasibility.** Let $X$ and $Y$ be
locally convex real topological vector spaces, $C \subseteq X$ and $D \subseteq Y$ closed convex
sets with $C \cap \mathbb{A}^{-1}(D) \neq \emptyset$, and $f \in \Gamma(X)$. If $K$ is
simili-weak$^\star$-closed regarding $\mathrm{epi}\,f^\star$, then `ConcaveFarkasPrimal A C D f`
and `ConcaveFarkasDual A C D f` are equivalent. -/
theorem concaveFarkas_equiv_of_isSimiliClosedRegarding
    {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hf : InGamma f) (hfeas : (C ∩ A ⁻¹' D).Nonempty)
    (hsim : IsSimiliClosedRegarding (dualConeK A C D)
      (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f))) :
    ConcaveFarkasPrimal A C D f ↔ ConcaveFarkasDual A C D f := by
  obtain ⟨x₀, hx₀C, hx₀D⟩ := id hfeas
  have hCne : C.Nonempty := ⟨x₀, hx₀C⟩
  have hDne : D.Nonempty := ⟨A x₀, hx₀D⟩
  refine ⟨fun hprimal ↦ ?_, concaveFarkasDual_imp_primal hf hCne hDne⟩
  have hepi : epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) ⊆
      closure (dualConeK A C D) := by
    rw [← epigraph_supportFun_inter_preimage_eq_closure_dualConeK
      hCconv hCcl hDconv hDcl hfeas]
    exact (concaveFarkasPrimal_iff_epigraph_subset hf).mp hprimal
  exact (hf.concaveFarkasDual_iff_epigraph_subset_dualConeK hCne hDne).mpr
    (isSimiliClosedRegarding_iff.mp hsim hepi)

/-- **Characterization of the concave Farkas lemma via simili-weak$^\star$-closedness.** Let $X$
and $Y$ be locally convex real topological vector spaces, let $C \subseteq X$ and $D \subseteq Y$
be closed convex sets satisfying $C \cap \mathbb{A}^{-1}(D) \neq \emptyset$, let
$\mathbb{A} : X \to Y$ be a continuous linear operator, and let $f \in \Gamma(X)$. Then the
equivalence `ConcaveFarkasPrimal A C D f ↔ ConcaveFarkasDual A C D f` holds if and only if
$K = \Lambda + \mathrm{epi}\,\sigma_C$ is simili-weak$^\star$-closed regarding
$\mathrm{epi}\,f^\star$. -/
theorem concaveFarkas_iff_isSimiliClosedRegarding
    {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hf : InGamma f) (hfeas : (C ∩ A ⁻¹' D).Nonempty) :
    (ConcaveFarkasPrimal A C D f ↔ ConcaveFarkasDual A C D f) ↔
      IsSimiliClosedRegarding (dualConeK A C D)
        (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f)) := by
  obtain ⟨x₀, hx₀C, hx₀D⟩ := id hfeas
  exact ⟨concaveFarkas_equiv_imp_isSimiliClosedRegarding hf ⟨x₀, hx₀C⟩ ⟨A x₀, hx₀D⟩,
    concaveFarkas_equiv_of_isSimiliClosedRegarding hCconv hCcl hDconv hDcl hf hfeas⟩

/-- Concrete non-vacuity witness on $\mathbb{R}$: all hypotheses of
`concaveFarkas_iff_isSimiliClosedRegarding` hold jointly on proper closed intervals
$C = [0, +\infty)$ and $D = (-\infty, 1]$ with $f(x) = x - 1 \in \Gamma(\mathbb{R})$, where both
`ConcaveFarkasPrimal` and `ConcaveFarkasDual` hold and $K$ is simili-weak$^\star$-closed regarding
$\mathrm{epi}\,f^\star$. -/
theorem exists_nontrivial_concaveFarkas_isSimiliClosedRegarding :
    ∃ (A : ℝ →L[ℝ] ℝ) (C D : Set ℝ) (f : ℝ → EReal),
      C ≠ Set.univ ∧ D ≠ Set.univ ∧
      Convex ℝ C ∧ IsClosed C ∧ Convex ℝ D ∧ IsClosed D ∧
      InGamma f ∧ (C ∩ A ⁻¹' D).Nonempty ∧
      ConcaveFarkasPrimal A C D f ∧ ConcaveFarkasDual A C D f ∧
      IsSimiliClosedRegarding (dualConeK A C D)
        (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ ℝ).flip) f)) := by
  let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let C : Set ℝ := Set.Ici 0
  let D : Set ℝ := Set.Iic 1
  let e1 : WeakDual ℝ ℝ := StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)
  let f : ℝ → EReal := fun x ↦ ((e1 x + (-1 : ℝ) : ℝ) : EReal)
  have hC_ne_univ : C ≠ Set.univ := by
    intro h
    have hmem : (-1 : ℝ) ∈ C := h ▸ trivial
    change (0 : ℝ) ≤ -1 at hmem
    linarith
  have hD_ne_univ : D ≠ Set.univ := by
    intro h
    have hmem : (2 : ℝ) ∈ D := h ▸ trivial
    change (2 : ℝ) ≤ 1 at hmem
    linarith
  have hf : InGamma f := inGamma_affine e1 (-1)
  have hfeas : (C ∩ A ⁻¹' D).Nonempty := ⟨0, le_rfl, show (0 : ℝ) ≤ 1 by norm_num⟩
  have hprimal : ConcaveFarkasPrimal A C D f := by
    rw [concaveFarkasPrimal_iff]
    rintro x ⟨_, hxD⟩
    change x ≤ 1 at hxD
    change ((x + (-1 : ℝ) : ℝ) : EReal) ≤ (0 : EReal)
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hdual : ConcaveFarkasDual A C D f := by
    rw [concaveFarkasDual_def]
    intro x' hx'
    rw [mem_effectiveDomain_iff] at hx'
    have hx'_eq : x' = e1 := by
      by_contra hne
      have hne1 : x' 1 ≠ 1 := by
        intro h1
        apply hne
        apply WeakDual.toStrongDual.injective
        ext
        simpa [e1] using h1
      apply hx'
      rw [EReal.eq_top_iff_forall_lt]
      intro M
      let t : ℝ := (M + 1) / (x' 1 - 1)
      have hle := TauCeti.sub_le_fenchelConjugate ((TauCeti.weakDualPairing ℝ ℝ).flip) f t x'
      have hxt : (TauCeti.weakDualPairing ℝ ℝ).flip t x' = t * x' 1 := by
        rw [TauCeti.weakDualPairing_flip_apply]
        conv_lhs => rw [show t = t • (1 : ℝ) by simp, map_smul, smul_eq_mul]
      have hft : f t = ((t - 1 : ℝ) : EReal) := by
        simp [f, e1, sub_eq_add_neg]
      rw [hxt, hft, ← EReal.coe_sub] at hle
      have hsub_eq : t * x' 1 - (t - 1) = M + 2 := by
        have hnz : x' 1 - 1 ≠ 0 := sub_ne_zero.mpr hne1
        calc
          t * x' 1 - (t - 1) = t * (x' 1 - 1) + 1 := by ring
          _ = M + 1 + 1 := by rw [div_mul_cancel₀ _ hnz]
          _ = M + 2 := by ring
      rw [hsub_eq] at hle
      exact (EReal.coe_lt_coe_iff.mpr (by linarith : M < M + 2)).trans_le hle
    subst hx'_eq
    have h0C : (0 : WeakDual ℝ ℝ) ∈ barrierCone ((TauCeti.weakDualPairing ℝ ℝ).flip) C :=
      zero_mem_barrierCone ((TauCeti.weakDualPairing ℝ ℝ).flip) C
    have hσD : supportFun ((TauCeti.weakDualPairing ℝ ℝ).flip) D e1 ≤ (1 : EReal) := by
      rw [supportFun_le_iff]
      intro y hy
      change y ≤ 1 at hy
      rw [TauCeti.weakDualPairing_flip_apply]
      exact EReal.coe_le_coe_iff.mpr hy
    have he1D : e1 ∈ barrierCone ((TauCeti.weakDualPairing ℝ ℝ).flip) D := by
      rw [mem_barrierCone_iff]
      exact ne_of_lt (hσD.trans_lt (EReal.coe_lt_top 1))
    have hfstar : (1 : EReal) ≤ fenchelConjugate ((TauCeti.weakDualPairing ℝ ℝ).flip) f e1 := by
      have h0 := TauCeti.sub_le_fenchelConjugate ((TauCeti.weakDualPairing ℝ ℝ).flip) f 0 e1
      simpa [f, e1, TauCeti.weakDualPairing_flip_apply] using h0
    refine ⟨0, h0C, e1, he1D, ?_, ?_⟩
    · apply WeakDual.toStrongDual.injective
      ext
      simp [A, e1]
    · rw [supportFun_zero_right ((TauCeti.weakDualPairing ℝ ℝ).flip) ⟨0, le_rfl⟩, zero_add]
      exact hσD.trans hfstar
  have hsim : IsSimiliClosedRegarding (dualConeK A C D)
      (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ ℝ).flip) f)) :=
    (concaveFarkas_iff_isSimiliClosedRegarding
      (convex_Ici 0) isClosed_Ici (convex_Iic 1) isClosed_Iic hf hfeas).mp
      ⟨fun _ ↦ hdual, fun _ ↦ hprimal⟩
  exact ⟨A, C, D, f, hC_ne_univ, hD_ne_univ, convex_Ici 0, isClosed_Ici, convex_Iic 1,
    isClosed_Iic, hf, hfeas, hprimal, hdual, hsim⟩

end ConcaveFarkasTheorem

end Papers.arxiv_2503_04226
