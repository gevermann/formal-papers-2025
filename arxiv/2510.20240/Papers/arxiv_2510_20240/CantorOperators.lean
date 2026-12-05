module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Álvarez, Antoni López-Martínez,
   "Li-Yorke chaos on fuzzy dynamical systems", arXiv:2510.20240 (v2),
   https://arxiv.org/abs/2510.20240v2, DOI: https://doi.org/10.1016/j.ins.2026.123527. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20240.CantorMycielski
public import Papers.arxiv_2510_20240.FrechetIrregular
public import Papers.arxiv_2510_20240.ZadehMetrics

import Papers.arxiv_2510_20240.FuzzyCompleteness
import Papers.arxiv_2510_20240.ProximalitySensitivity

/-!
# Cantor-Dense Li-Yorke Chaos Descent and Infinite-Dimensional Linear Operators

This module formalizes Section 5 (`\label{Sec_5:Cantor}`, lines 1318–1462) of *Li-Yorke chaos on
fuzzy dynamical systems* by Illych Álvarez and Antoni López-Martínez (`arXiv:2510.20240v2`),
together with concrete infinite-dimensional weighted-shift instantiations on
$\ell^2(\mathbb{N}, \mathbb{R})$:
1. **Descent of Cantor-dense Li-Yorke chaos from fuzzy extensions to $\mathcal{K}(X)$**:
   `isCantorDenseLiYorkeChaotic_hyperMap_of_zadeh` proves on any complete metric space $(X, d)$ that
   if $(\mathcal{F}_\infty(X), \widehat{f})$, $(\mathcal{F}_0(X), \widehat{f})$, or
   $(\mathcal{F}_S(X), \widehat{f})$ is Cantor-densely Li-Yorke chaotic, then
   $(\mathcal{K}(X), \overline{f})$ is Cantor-densely Li-Yorke chaotic.
2. **Equicontinuous Fréchet-space operators with dense $\mathrm{span}(NS(T))$**:
   `tendsto_hyperMap_and_zadehSup_zero_of_isEquicontinuousSys` proves Hausdorff convergence
   $\overline{T}^n(K) \to \{0\}$ and supremum-metric convergence
   $d_\infty(\widehat{T}^n(u), \chi_{\{0\}}) \to 0$, and
   `not_isLiYorkePair_extensions_of_isEquicontinuousSys` /
   `not_liYorkeChaotic_extensions_of_isEquicontinuousSys` rule out Li-Yorke pairs and Li-Yorke,
   uniform Li-Yorke, and Cantor-dense Li-Yorke chaos across $X$, $\mathcal{K}(X)$,
   $\mathcal{F}_\infty(X)$, $\mathcal{F}_0(X)$, $\mathcal{F}_S(X)$, and $\mathcal{F}_E(X)$.
3. **Sensitivity and collective sensitivity of linear operators**:
   `not_isEquicontinuousSys_tfae` establishes the equivalence of non-equicontinuity, sensitivity,
   and collective sensitivity for continuous linear operators on Fréchet spaces.
4. **Seven-way uniform and Cantor-dense Li-Yorke characterizations for linear operators**:
   `isUniformLiYorkeChaotic_clm_tfae`, `isLiYorkeChaotic_clm_iff_not_isEquicontinuousSys`,
   `isUniformLiYorkeChaotic_clm_iff_isLiYorkeChaotic`, `isCantorDenseLiYorkeChaotic_clm_tfae`, and
   `isCantorDenseLiYorkeChaotic_clm_iff_isLiYorkeChaotic`.
5. **Hypercyclic operators and Rolewicz's weighted shift on $\ell^2(\mathbb{N}, \mathbb{R})$**:
   `isCantorDenseLiYorkeChaotic_of_isHypercyclic` and `isHypercyclic_cantorOperators_consequences`,
   instantiated unconditionally on `rolewiczDoubledShift` (and contrasted with the equicontinuous
   contractive shift `(1 / 4 : ℝ) • rolewiczDoubledShift`).

## Main declarations

- `isCantorDenseLiYorkeChaotic_hyperMap_of_zadeh`
- `tendsto_hyperMap_and_zadehSup_zero_of_isEquicontinuousSys`,
  `not_isLiYorkePair_extensions_of_isEquicontinuousSys`,
  `not_liYorkeChaotic_extensions_of_isEquicontinuousSys`
- `not_isEquicontinuousSys_tfae`
- `isUniformLiYorkeChaotic_clm_tfae`,
  `isLiYorkeChaotic_clm_iff_not_isEquicontinuousSys`,
  `isUniformLiYorkeChaotic_clm_iff_isLiYorkeChaotic`,
  `isCantorDenseLiYorkeChaotic_clm_tfae`,
  `isCantorDenseLiYorkeChaotic_clm_iff_isLiYorkeChaotic`
- `isCantorDenseLiYorkeChaotic_of_isHypercyclic`,
  `isHypercyclic_cantorOperators_consequences`,
  `isUniformLiYorkeChaotic_rolewiczShift_tfae`,
  `exists_strictMono_isCantorDenseLiYorkeChaotic_rolewiczShift_tfae`,
  `cantorOperators_rolewiczShift`,
  `tendsto_hyperMap_and_zadehSup_zero_quarter_rolewiczShift`

## Source correspondence

`arXiv:2510.20240v2` (`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`),
Section 5:
- `\label{The:cantor}` (lines 1318–1323): `isCantorDenseLiYorkeChaotic_hyperMap_of_zadeh`.
- `\label{Lem:equicontinuous}` and proof of `\label{The:operators}`(a) (lines 1337–1353,
  1431–1438): `tendsto_hyperMap_and_zadehSup_zero_of_isEquicontinuousSys`,
  `not_isLiYorkePair_extensions_of_isEquicontinuousSys`,
  `not_liYorkeChaotic_extensions_of_isEquicontinuousSys`,
  `tendsto_hyperMap_and_zadehSup_zero_quarter_rolewiczShift`.
- `\label{Lem:collective}` (lines 1355–1384): `not_isEquicontinuousSys_tfae`.
- `\label{The:operators}` and line 1451 remark (lines 1388–1451):
  `isUniformLiYorkeChaotic_clm_tfae`, `isLiYorkeChaotic_clm_iff_not_isEquicontinuousSys`,
  `isUniformLiYorkeChaotic_clm_iff_isLiYorkeChaotic`, `isCantorDenseLiYorkeChaotic_clm_tfae`,
  `isCantorDenseLiYorkeChaotic_clm_iff_isLiYorkeChaotic`,
  `isUniformLiYorkeChaotic_rolewiczShift_tfae`,
  `exists_strictMono_isCantorDenseLiYorkeChaotic_rolewiczShift_tfae`.
- Corollary on hypercyclic operators and weighted shifts (lines 1451–1458):
  `isCantorDenseLiYorkeChaotic_of_isHypercyclic`,
  `isHypercyclic_cantorOperators_consequences`, `cantorOperators_rolewiczShift`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_20240

/-! ### Descent of Cantor-dense Li-Yorke chaos from fuzzy extensions to $\mathcal{K}(X)$ -/

section CantorDescent

/-- On a complete metric space $X$, if any of the fuzzy dynamical systems
$(\mathcal{F}_\infty(X), \widehat{f})$, $(\mathcal{F}_0(X), \widehat{f})$, or
$(\mathcal{F}_S(X), \widehat{f})$ is Cantor-densely Li-Yorke chaotic, then the compact hyperspace
system $(\mathcal{K}(X), \overline{f})$ is Cantor-densely Li-Yorke chaotic. -/
theorem isCantorDenseLiYorkeChaotic_hyperMap_of_zadeh {X : Type*} [MetricSpace X] [CompleteSpace X]
    (f : C(X, X))
    (h : IsCantorDenseLiYorkeChaotic (zadehSup f) ∨
      IsCantorDenseLiYorkeChaotic (zadehSkorokhod f) ∨
      IsCantorDenseLiYorkeChaotic (zadehSendograph f)) :
    IsCantorDenseLiYorkeChaotic (hyperMap f) := by
  rw [isCantorDenseLiYorkeChaotic_iff_hasDenseProximalRelation_and_isSensitive]
  rcases h with hSup | hSko | hSen
  · obtain ⟨hpr, hs⟩ := hSup.hasDenseProximalRelation_and_isSensitive (zadehSup f)
    exact ⟨hasDenseProximalRelation_hyperMap_of_fuzzy f (Or.inl hpr),
      isSensitive_hyperMap_of_fuzzy f (Or.inl hs)⟩
  · obtain ⟨hpr, hs⟩ := hSko.hasDenseProximalRelation_and_isSensitive (zadehSkorokhod f)
    exact ⟨hasDenseProximalRelation_hyperMap_of_fuzzy f (Or.inr (Or.inl hpr)),
      isSensitive_hyperMap_of_fuzzy f (Or.inr (Or.inl hs))⟩
  · obtain ⟨hpr, hs⟩ := hSen.hasDenseProximalRelation_and_isSensitive (zadehSendograph f)
    exact ⟨hasDenseProximalRelation_hyperMap_of_fuzzy f (Or.inr (Or.inr hpr)),
      isSensitive_hyperMap_of_fuzzy f (Or.inr (Or.inr (Or.inl hs)))⟩

end CantorDescent

/-! ### Equicontinuous linear systems and Li-Yorke obstructions -/

section EquicontinuousObstructions

private lemma not_isLiYorkePair_of_le_tendsto_zero {Y : Type*} [MetricSpace Y] {g : Y → Y}
    {x y : Y} {a : ℕ → ℝ} (ha : Filter.Tendsto a Filter.atTop (nhds 0))
    (hle : ∀ n : ℕ, dist (g^[n] x) (g^[n] y) ≤ a n) :
    ¬ IsLiYorkePair g x y := by
  intro hly
  obtain ⟨δ, hδ, hfreq⟩ := pos_asymptoticLimSup_iff.mp (isLiYorkePair_iff.mp hly).2
  have hev : ∀ᶠ n : ℕ in Filter.atTop, a n < δ := ha.eventually (gt_mem_nhds hδ)
  obtain ⟨n, hge, hlt⟩ := (hfreq.and_eventually hev).exists
  exact not_lt_of_ge (hge.trans (hle n)) hlt

private lemma not_chaos_of_forall_not_isLiYorkePair {Y : Type*} [MetricSpace Y] [Nonempty Y]
    {g : Y → Y} (hno : ∀ x y : Y, ¬ IsLiYorkePair g x y) :
    ¬ IsLiYorkeChaotic g ∧ ¬ IsUniformLiYorkeChaotic g ∧ ¬ IsCantorDenseLiYorkeChaotic g := by
  have hnot_lyc : ¬ IsLiYorkeChaotic g := by
    rintro ⟨S, hcnt, hscr⟩
    have hnt : S.Nontrivial := by
      by_contra hsub
      exact hcnt (Set.not_nontrivial_iff.mp hsub).countable
    obtain ⟨x, hx, y, hy, hne⟩ := hnt
    exact hno x y (hscr hx hy hne)
  exact ⟨hnot_lyc, fun hu ↦ hnot_lyc hu.isLiYorkeChaotic, fun hc ↦ hnot_lyc hc.isLiYorkeChaotic⟩

section FrechetEquicontinuous

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [MetricSpace X]
  [IsIsometricVAdd X X] [ContinuousConstSMul 𝕜 X]

/-- For an equicontinuous continuous linear operator $T$ on a metric module $X$ with
translation-invariant metric, continuous scalar multiplication, and dense
$\mathrm{span}_{\mathbb{K}}(NS(T))$, every compact-set orbit $\overline{T}^n(K)$ converges in
Hausdorff distance to $\{0\}$ and every fuzzy-set orbit $\widehat{T}^n(u)$ converges in $d_\infty$
to $\chi_{\{0\}}$. -/
theorem tendsto_hyperMap_and_zadehSup_zero_of_isEquicontinuousSys {T : X →L[𝕜] X}
    (hdense : Dense (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X))
    (hT : IsEquicontinuousSys (⇑T)) :
    (∀ K : NonemptyCompacts X,
      Filter.Tendsto
        (fun n : ℕ ↦
          dist ((⇑(hyperMap (⟨T, T.continuous⟩ : C(X, X))))^[n] K) (singletonCompact 0))
        Filter.atTop (nhds 0)) ∧
    (∀ u : NormalFuzzySet X,
      Filter.Tendsto
        (fun n : ℕ ↦
          dist ((⇑(zadehSup (⟨T, T.continuous⟩ : C(X, X))))^[n] (.ofFuzzy u))
            (.ofFuzzy (charFuzzy (singletonCompact 0))))
        Filter.atTop (nhds 0)) := by
  let Tcont : C(X, X) := ⟨T, T.continuous⟩
  have hK := (tendsto_zero_of_dense_span_nullSuborbitSet_of_isEquicontinuousSys hdense hT).2
  refine ⟨hK, fun u ↦ (hK (u.levelSet 0)).congr fun n ↦ ?_⟩
  rw [iterate_zadehSup_ofFuzzy, FuzzySup.dist_ofFuzzy, distSup_comm, distSup_charFuzzy_singleton,
    levelSet_iterate_zadehMap, dist_comm]

/-- For an equicontinuous continuous linear operator $T$ on a metric module $X$ with
translation-invariant metric, continuous scalar multiplication, and dense
$\mathrm{span}_{\mathbb{K}}(NS(T))$, none of $(X, T)$, $(\mathcal{K}(X), \overline{T})$,
$(\mathcal{F}_\infty(X), \widehat{T})$, $(\mathcal{F}_0(X), \widehat{T})$,
$(\mathcal{F}_S(X), \widehat{T})$, or $(\mathcal{F}_E(X), \widehat{T})$ admits a Li-Yorke pair. -/
theorem not_isLiYorkePair_extensions_of_isEquicontinuousSys {T : X →L[𝕜] X}
    (hdense : Dense (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X))
    (hT : IsEquicontinuousSys (⇑T)) :
    (∀ x y : X, ¬ IsLiYorkePair (⇑T) x y) ∧
      (∀ K L : NonemptyCompacts X,
        ¬ IsLiYorkePair (hyperMap (⟨T, T.continuous⟩ : C(X, X))) K L) ∧
      (∀ u v : FuzzySup X,
        ¬ IsLiYorkePair (zadehSup (⟨T, T.continuous⟩ : C(X, X))) u v) ∧
      (∀ u v : FuzzySkorokhod X,
        ¬ IsLiYorkePair (zadehSkorokhod (⟨T, T.continuous⟩ : C(X, X))) u v) ∧
      (∀ u v : FuzzySendograph X,
        ¬ IsLiYorkePair (zadehSendograph (⟨T, T.continuous⟩ : C(X, X))) u v) ∧
      (∀ u v : FuzzyEndograph X,
        ¬ IsLiYorkePair (zadehEndograph (⟨T, T.continuous⟩ : C(X, X))) u v) := by
  let Tcont : C(X, X) := ⟨T, T.continuous⟩
  obtain ⟨h0, hK⟩ := tendsto_zero_of_dense_span_nullSuborbitSet_of_isEquicontinuousSys hdense hT
  have hF := (tendsto_hyperMap_and_zadehSup_zero_of_isEquicontinuousSys hdense hT).2
  have hsum_sup : ∀ u v : NormalFuzzySet X,
      Filter.Tendsto
        (fun n : ℕ ↦
          dist ((⇑(zadehSup Tcont))^[n] (.ofFuzzy u)) (.ofFuzzy (charFuzzy (singletonCompact 0))) +
          dist ((⇑(zadehSup Tcont))^[n] (.ofFuzzy v)) (.ofFuzzy (charFuzzy (singletonCompact 0))))
        Filter.atTop (nhds 0) :=
    fun u v ↦ by simpa only [add_zero] using (hF u).add (hF v)
  have hle_sup : ∀ (u v : NormalFuzzySet X) (n : ℕ),
      distSup ((zadehMap Tcont)^[n] u) ((zadehMap Tcont)^[n] v) ≤
        dist ((⇑(zadehSup Tcont))^[n] (.ofFuzzy u)) (.ofFuzzy (charFuzzy (singletonCompact 0))) +
        dist ((⇑(zadehSup Tcont))^[n] (.ofFuzzy v)) (.ofFuzzy (charFuzzy (singletonCompact 0))) :=
    fun u v n ↦ by
      rw [← FuzzySup.dist_ofFuzzy, ← iterate_zadehSup_ofFuzzy, ← iterate_zadehSup_ofFuzzy]
      exact dist_triangle_right _ _ _
  refine ⟨fun x y ↦ ?_, fun K L ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · have hx := tendsto_iff_dist_tendsto_zero.mp (h0 x)
    have hy := tendsto_iff_dist_tendsto_zero.mp (h0 y)
    exact not_isLiYorkePair_of_le_tendsto_zero (by simpa only [add_zero] using hx.add hy)
      fun n ↦ dist_triangle_right _ _ 0
  · exact not_isLiYorkePair_of_le_tendsto_zero (by simpa only [add_zero] using (hK K).add (hK L))
      fun n ↦ dist_triangle_right _ _ (singletonCompact 0)
  · exact not_isLiYorkePair_of_le_tendsto_zero (hsum_sup u.toFuzzy v.toFuzzy) fun n ↦ by
      conv_lhs => rw [← u.ofFuzzy_toFuzzy, ← v.ofFuzzy_toFuzzy]
      exact dist_triangle_right _ _ _
  · exact not_isLiYorkePair_of_le_tendsto_zero (hsum_sup u.toFuzzy v.toFuzzy) fun n ↦ by
      rw [← u.ofFuzzy_toFuzzy, ← v.ofFuzzy_toFuzzy, iterate_zadehSkorokhod_ofFuzzy,
        iterate_zadehSkorokhod_ofFuzzy, FuzzySkorokhod.dist_ofFuzzy]
      exact (distSkorokhod_le_distSup _ _).trans (hle_sup u.toFuzzy v.toFuzzy n)
  · exact not_isLiYorkePair_of_le_tendsto_zero (hsum_sup u.toFuzzy v.toFuzzy) fun n ↦ by
      rw [← u.ofFuzzy_toFuzzy, ← v.ofFuzzy_toFuzzy, iterate_zadehSendograph_ofFuzzy,
        iterate_zadehSendograph_ofFuzzy, FuzzySendograph.dist_ofFuzzy]
      exact ((distSendograph_le_distSkorokhod _ _).trans (distSkorokhod_le_distSup _ _)).trans
        (hle_sup u.toFuzzy v.toFuzzy n)
  · exact not_isLiYorkePair_of_le_tendsto_zero (hsum_sup u.toFuzzy v.toFuzzy) fun n ↦ by
      rw [← u.ofFuzzy_toFuzzy, ← v.ofFuzzy_toFuzzy, iterate_zadehEndograph_ofFuzzy,
        iterate_zadehEndograph_ofFuzzy, FuzzyEndograph.dist_ofFuzzy]
      exact (((distEndograph_le_distSendograph _ _).trans
        (distSendograph_le_distSkorokhod _ _)).trans (distSkorokhod_le_distSup _ _)).trans
        (hle_sup u.toFuzzy v.toFuzzy n)

/-- For an equicontinuous continuous linear operator $T$ on a metric module $X$ with
translation-invariant metric, continuous scalar multiplication, and dense
$\mathrm{span}_{\mathbb{K}}(NS(T))$, none of $(X, T)$, $(\mathcal{K}(X), \overline{T})$,
$(\mathcal{F}_\infty(X), \widehat{T})$, $(\mathcal{F}_0(X), \widehat{T})$,
$(\mathcal{F}_S(X), \widehat{T})$, or $(\mathcal{F}_E(X), \widehat{T})$ is Li-Yorke chaotic,
uniformly Li-Yorke chaotic, or Cantor-densely Li-Yorke chaotic. -/
theorem not_liYorkeChaotic_extensions_of_isEquicontinuousSys {T : X →L[𝕜] X}
    (hdense : Dense (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X))
    (hT : IsEquicontinuousSys (⇑T)) :
    (¬ IsLiYorkeChaotic (⇑T) ∧ ¬ IsUniformLiYorkeChaotic (⇑T) ∧
      ¬ IsCantorDenseLiYorkeChaotic (⇑T)) ∧
    (¬ IsLiYorkeChaotic (hyperMap (⟨T, T.continuous⟩ : C(X, X))) ∧
      ¬ IsUniformLiYorkeChaotic (hyperMap (⟨T, T.continuous⟩ : C(X, X))) ∧
      ¬ IsCantorDenseLiYorkeChaotic (hyperMap (⟨T, T.continuous⟩ : C(X, X)))) ∧
    (¬ IsLiYorkeChaotic (zadehSup (⟨T, T.continuous⟩ : C(X, X))) ∧
      ¬ IsUniformLiYorkeChaotic (zadehSup (⟨T, T.continuous⟩ : C(X, X))) ∧
      ¬ IsCantorDenseLiYorkeChaotic (zadehSup (⟨T, T.continuous⟩ : C(X, X)))) ∧
    (¬ IsLiYorkeChaotic (zadehSkorokhod (⟨T, T.continuous⟩ : C(X, X))) ∧
      ¬ IsUniformLiYorkeChaotic (zadehSkorokhod (⟨T, T.continuous⟩ : C(X, X))) ∧
      ¬ IsCantorDenseLiYorkeChaotic (zadehSkorokhod (⟨T, T.continuous⟩ : C(X, X)))) ∧
    (¬ IsLiYorkeChaotic (zadehSendograph (⟨T, T.continuous⟩ : C(X, X))) ∧
      ¬ IsUniformLiYorkeChaotic (zadehSendograph (⟨T, T.continuous⟩ : C(X, X))) ∧
      ¬ IsCantorDenseLiYorkeChaotic (zadehSendograph (⟨T, T.continuous⟩ : C(X, X)))) ∧
    (¬ IsLiYorkeChaotic (zadehEndograph (⟨T, T.continuous⟩ : C(X, X))) ∧
      ¬ IsUniformLiYorkeChaotic (zadehEndograph (⟨T, T.continuous⟩ : C(X, X))) ∧
      ¬ IsCantorDenseLiYorkeChaotic (zadehEndograph (⟨T, T.continuous⟩ : C(X, X)))) := by
  have : Nonempty X := ⟨0⟩
  have : Nonempty (NonemptyCompacts X) := ⟨singletonCompact 0⟩
  have : Nonempty (FuzzySup X) := ⟨.ofFuzzy (charFuzzy (singletonCompact 0))⟩
  have : Nonempty (FuzzySkorokhod X) := ⟨.ofFuzzy (charFuzzy (singletonCompact 0))⟩
  have : Nonempty (FuzzySendograph X) := ⟨.ofFuzzy (charFuzzy (singletonCompact 0))⟩
  have : Nonempty (FuzzyEndograph X) := ⟨.ofFuzzy (charFuzzy (singletonCompact 0))⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := not_isLiYorkePair_extensions_of_isEquicontinuousSys hdense hT
  exact ⟨not_chaos_of_forall_not_isLiYorkePair h1, not_chaos_of_forall_not_isLiYorkePair h2,
    not_chaos_of_forall_not_isLiYorkePair h3, not_chaos_of_forall_not_isLiYorkePair h4,
    not_chaos_of_forall_not_isLiYorkePair h5, not_chaos_of_forall_not_isLiYorkePair h6⟩

end FrechetEquicontinuous

end EquicontinuousObstructions

/-! ### Non-equicontinuity, sensitivity, and collective sensitivity of linear operators -/

section CollectiveSensitivityLinear

section TranslationInvariantHelpers

private lemma iterate_clm_add {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) (n : ℕ) (x y : X) :
    (⇑T)^[n] (x + y) = (⇑T)^[n] x + (⇑T)^[n] y := by
  rw [← Dynamics.clm_pow_apply_eq_iterate, ← Dynamics.clm_pow_apply_eq_iterate,
    ← Dynamics.clm_pow_apply_eq_iterate, map_add]

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [MetricSpace X]
  [IsIsometricVAdd X X]

private lemma dist_self_add_right (x z : X) : dist x (x + z) = dist z 0 := by
  calc dist x (x + z) = dist (x + 0) (x + z) := by rw [add_zero]
    _ = dist 0 z := dist_add_left x 0 z
    _ = dist z 0 := dist_comm 0 z

private lemma isSensitive_of_not_isEquicontinuousSys {T : X →L[𝕜] X}
    (hnot : ¬ IsEquicontinuousSys (⇑T)) : IsSensitive (⇑T) := by
  rw [isEquicontinuousSys_clm_iff_at_zero T] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  refine ⟨ε / 2, half_pos hε, fun x δ hδ ↦ ?_⟩
  obtain ⟨z, hz, n, hn, hfar⟩ := hbad δ hδ
  refine ⟨x + z, n, hn, ?_, ?_⟩
  · rwa [dist_self_add_right]
  · rw [iterate_clm_add, dist_self_add_right]
    exact (half_lt_self hε).trans_le hfar

private lemma isCollectivelySensitive_of_isSensitive {T : X →L[𝕜] X}
    (hsens : IsSensitive (⇑T)) : IsCollectivelySensitive (⇑T) := by
  classical
  obtain ⟨ε, hε, hstep⟩ := hsens
  refine ⟨ε / 2, half_pos hε, fun N hN x _ δ hδ ↦ ?_⟩
  obtain ⟨z, n, hn, hz_lt, hz_gt⟩ := hstep 0 δ hδ
  rw [dist_comm] at hz_lt
  rw [Function.iterate_fixed T.map_zero n, dist_comm] at hz_gt
  let j₀ : Fin N := ⟨0, hN⟩
  let y : Fin N → X := fun j ↦
    if dist ((⇑T)^[n] (x j₀)) ((⇑T)^[n] (x j)) ≤ ε / 2 then x j + z else x j
  refine ⟨y, n, hn, fun j ↦ ?_, j₀, Or.inl fun j ↦ ?_⟩
  · dsimp only [y]
    split_ifs
    · rwa [dist_self_add_right]
    · simpa using hδ
  · dsimp only [y]
    split_ifs with hle
    · rw [iterate_clm_add]
      have htri := dist_triangle ((⇑T)^[n] (x j)) ((⇑T)^[n] (x j₀)) ((⇑T)^[n] (x j) + (⇑T)^[n] z)
      rw [dist_self_add_right, dist_comm ((⇑T)^[n] (x j)) ((⇑T)^[n] (x j₀))] at htri
      linarith
    · exact not_le.mp hle

end TranslationInvariantHelpers

/-- For a continuous linear operator $T$ on a metric module $(X, d)$ with translation-invariant
metric, non-equicontinuity of $(X, T)$, sensitivity of $(X, T)$, and collective sensitivity of
$(X, T)$ are equivalent. -/
theorem not_isEquicontinuousSys_tfae {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [MetricSpace X] [IsIsometricVAdd X X] (T : X →L[𝕜] X) :
    List.TFAE [¬ IsEquicontinuousSys (⇑T), IsSensitive (⇑T), IsCollectivelySensitive (⇑T)] := by
  have h12 : ¬ IsEquicontinuousSys (⇑T) ↔ IsSensitive (⇑T) := by
    refine ⟨isSensitive_of_not_isEquicontinuousSys, fun ⟨ε, hε, hsens⟩ hequi ↦ ?_⟩
    obtain ⟨δ, hδ, hdist⟩ := hequi ε hε
    obtain ⟨y, n, hn, hy, hgt⟩ := hsens 0 δ hδ
    exact not_lt_of_ge (hdist 0 y hy n hn).le hgt
  refine List.tfae_of_forall (b := IsSensitive (⇑T)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact h12
  · exact Iff.rfl
  · exact ⟨IsCollectivelySensitive.isSensitive, isCollectivelySensitive_of_isSensitive⟩

end CollectiveSensitivityLinear

/-! ### Uniform and Cantor-dense Li-Yorke characterizations for Fréchet-space operators -/

section LinearOperatorCharacterizations

section UniformLiYorkeTransferHelpers

private lemma isUniformLiYorkeChaotic_of_dist_eq {Y₁ Y₂ : Type*} [MetricSpace Y₁] [MetricSpace Y₂]
    {g₁ : Y₁ → Y₁} {g₂ : Y₂ → Y₂} (ι : Y₁ → Y₂)
    (hdist : ∀ (n : ℕ) (x y : Y₁), dist (g₂^[n] (ι x)) (g₂^[n] (ι y)) = dist (g₁^[n] x) (g₁^[n] y))
    (h : IsUniformLiYorkeChaotic g₁) : IsUniformLiYorkeChaotic g₂ := by
  obtain ⟨ε, S, hcnt, hε, hscr⟩ := h
  have hinj : Function.Injective ι := (Isometry.of_dist_eq (hdist 0)).injective
  have hlift := image_pairwise_and_uncountable_of_inj (S := S)
    (P := IsLiYorkeModulusPair g₁ ε) (Q := IsLiYorkeModulusPair g₂ ε) hinj
    fun x _ y _ _ hpair ↦ ((isPair_iff_of_dist_eq fun n ↦ hdist n x y).1 ε).mpr hpair
  exact ⟨ε, ι '' S, hlift.2 hcnt, hε, hlift.1 hscr⟩

private lemma isUniformLiYorkeChaotic_of_dist_eq_min_one {Y₁ Y₂ : Type*} [MetricSpace Y₁]
    [MetricSpace Y₂] {g₁ : Y₁ → Y₁} {g₂ : Y₂ → Y₂} (ι : Y₁ → Y₂)
    (hdist : ∀ (n : ℕ) (x y : Y₁),
      dist (g₂^[n] (ι x)) (g₂^[n] (ι y)) = min (dist (g₁^[n] x) (g₁^[n] y)) 1)
    (h : IsUniformLiYorkeChaotic g₁) : IsUniformLiYorkeChaotic g₂ := by
  obtain ⟨ε, S, hcnt, hε, hscr⟩ := h
  have hinj : Function.Injective ι := fun x y hxy ↦ by
    have h0 : min (dist x y) 1 = 0 := by simpa only [Function.iterate_zero_apply, hxy, dist_self]
      using (hdist 0 x y).symm
    rcases min_eq_iff.mp h0 with ⟨hd, -⟩ | ⟨hone, -⟩
    · exact dist_eq_zero.mp hd
    · norm_num at hone
  have hlift := image_pairwise_and_uncountable_of_inj (S := S)
    (P := IsLiYorkeModulusPair g₁ ε) (Q := IsLiYorkeModulusPair g₂ (min ε 1)) hinj
    fun x _ y _ _ hpair ↦
      isLiYorkeModulusPair_of_dist_eq_min zero_lt_one (fun n ↦ hdist n x y) hpair
  exact ⟨min ε 1, ι '' S, hlift.2 hcnt, lt_min hε zero_lt_one, hlift.1 hscr⟩

private lemma isUniformLiYorkeChaotic_extensions_of_base {X : Type*} [MetricSpace X] (f : C(X, X))
    (h : IsUniformLiYorkeChaotic f) :
    IsUniformLiYorkeChaotic (hyperMap f) ∧
      IsUniformLiYorkeChaotic (zadehSup f) ∧
      IsUniformLiYorkeChaotic (zadehSkorokhod f) ∧
      IsUniformLiYorkeChaotic (zadehSendograph f) ∧
      IsUniformLiYorkeChaotic (zadehEndograph f) := by
  have hHyp : IsUniformLiYorkeChaotic (hyperMap f) :=
    isUniformLiYorkeChaotic_of_dist_eq singletonCompact
      (fun n x y ↦ by rw [iterate_hyperMap_singletonCompact, iterate_hyperMap_singletonCompact,
        dist_singletonCompact]) h
  have hSup : IsUniformLiYorkeChaotic (zadehSup f) :=
    isUniformLiYorkeChaotic_of_dist_eq (fun K ↦ FuzzySup.ofFuzzy (charFuzzy K))
      (fun n K L ↦ by rw [iterate_zadehSup_ofFuzzy, iterate_zadehSup_ofFuzzy, FuzzySup.dist_ofFuzzy,
        iterate_zadehMap_charFuzzy, iterate_zadehMap_charFuzzy, distSup_charFuzzy]) hHyp
  have hSko : IsUniformLiYorkeChaotic (zadehSkorokhod f) :=
    isUniformLiYorkeChaotic_of_dist_eq (fun K ↦ FuzzySkorokhod.ofFuzzy (charFuzzy K))
      (fun n K L ↦ by rw [iterate_zadehSkorokhod_ofFuzzy, iterate_zadehSkorokhod_ofFuzzy,
        FuzzySkorokhod.dist_ofFuzzy, iterate_zadehMap_charFuzzy, iterate_zadehMap_charFuzzy,
        distSkorokhod_charFuzzy]) hHyp
  have hSen : IsUniformLiYorkeChaotic (zadehSendograph f) :=
    isUniformLiYorkeChaotic_of_dist_eq (fun K ↦ FuzzySendograph.ofFuzzy (charFuzzy K))
      (fun n K L ↦ by rw [iterate_zadehSendograph_ofFuzzy, iterate_zadehSendograph_ofFuzzy,
        FuzzySendograph.dist_ofFuzzy, iterate_zadehMap_charFuzzy, iterate_zadehMap_charFuzzy,
        distSendograph_charFuzzy]) hHyp
  have hEnd : IsUniformLiYorkeChaotic (zadehEndograph f) :=
    isUniformLiYorkeChaotic_of_dist_eq_min_one (fun K ↦ FuzzyEndograph.ofFuzzy (charFuzzy K))
      (fun n K L ↦ by rw [iterate_zadehEndograph_ofFuzzy, iterate_zadehEndograph_ofFuzzy,
        FuzzyEndograph.dist_ofFuzzy, iterate_zadehMap_charFuzzy, iterate_zadehMap_charFuzzy,
        distEndograph_charFuzzy]) hHyp
  exact ⟨hHyp, hSup, hSko, hSen, hEnd⟩

end UniformLiYorkeTransferHelpers

section SharedSubsequenceProximality

private lemma add_one_le_of_strictMono_pos {n : ℕ → ℕ} (hn_mono : StrictMono n)
    (hn_pos : ∀ k : ℕ, 1 ≤ n k) (k : ℕ) : k + 1 ≤ n k := by
  induction k with
  | zero => exact hn_pos 0
  | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hn_mono (Nat.lt_succ_self k)))

private lemma hasDenseProximalRelation_prodIterMap_of_dense_tendsto_zero {X : Type*} [MetricSpace X]
    [Zero X] (f : C(X, X)) {n : ℕ → ℕ} (hn_mono : StrictMono n) (hn_pos : ∀ k : ℕ, 1 ≤ n k)
    (hdense : Dense {x : X | Filter.Tendsto (fun k : ℕ ↦ (⇑f)^[n k] x) Filter.atTop (nhds 0)})
    {N : ℕ} (hN : 1 ≤ N) :
    HasDenseProximalRelation (prodIterMap N f) := by
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [hasDenseProximalRelation_iff_forall_pos]
  intro x y ε hε
  choose x' hx'_ball hx'_lim using fun i : Fin N ↦ Metric.dense_iff.mp hdense (x i) ε hε
  choose y' hy'_ball hy'_lim using fun i : Fin N ↦ Metric.dense_iff.mp hdense (y i) ε hε
  have hx_lt : dist x x' < ε := (dist_pi_lt_iff hε).mpr fun i ↦ by
    simpa only [Metric.mem_ball, dist_comm] using hx'_ball i
  have hy_lt : dist y y' < ε := (dist_pi_lt_iff hε).mpr fun i ↦ by
    simpa only [Metric.mem_ball, dist_comm] using hy'_ball i
  refine ⟨x', y', max_lt hx_lt hy_lt, isProximalPair_iff_frequently.mpr fun δ hδ ↦ ?_⟩
  have hev : ∀ᶠ k : ℕ in Filter.atTop, ∀ i : Fin N,
      dist ((⇑f)^[n k] (x' i)) 0 < δ / 2 ∧ dist ((⇑f)^[n k] (y' i)) 0 < δ / 2 :=
    Filter.eventually_all.mpr fun i ↦
      ((hx'_lim i).eventually (Metric.ball_mem_nhds 0 (half_pos hδ))).and
        ((hy'_lim i).eventually (Metric.ball_mem_nhds 0 (half_pos hδ)))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  refine Filter.frequently_atTop.mpr fun M ↦ ?_
  let k : ℕ := max K M
  have hkM : M ≤ n k :=
    (le_max_right K M).trans ((Nat.le_succ k).trans (add_one_le_of_strictMono_pos hn_mono hn_pos k))
  refine ⟨n k, hkM, (dist_pi_lt_iff hδ).mpr fun i ↦ ?_⟩
  rw [iterate_prodIterMap_apply, iterate_prodIterMap_apply]
  obtain ⟨hx_i, hy_i⟩ := hK k (le_max_left K M) i
  linarith [dist_triangle_right ((⇑f)^[n k] (x' i)) ((⇑f)^[n k] (y' i)) 0]

end SharedSubsequenceProximality

section FrechetOperatorTFAE

variable (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [MetricSpace X]
  [IsFrechetSpace 𝕜 X] [IsIsometricVAdd X X]

/-- For a continuous linear operator $T$ on a Fréchet space $X$ with dense
$\mathrm{span}_{\mathbb{K}}(NS(T))$, non-equicontinuity of $(X, T)$ is equivalent to uniform
Li-Yorke chaos for each of $(X, T)$, $(\mathcal{K}(X), \overline{T})$,
$(\mathcal{F}_\infty(X), \widehat{T})$, $(\mathcal{F}_0(X), \widehat{T})$,
$(\mathcal{F}_S(X), \widehat{T})$, and $(\mathcal{F}_E(X), \widehat{T})$. -/
theorem isUniformLiYorkeChaotic_clm_tfae {T : X →L[𝕜] X}
    (hdense : Dense (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X)) :
    List.TFAE
      [¬ IsEquicontinuousSys (⇑T),
       IsUniformLiYorkeChaotic (⇑T),
       IsUniformLiYorkeChaotic (hyperMap (⟨T, T.continuous⟩ : C(X, X))),
       IsUniformLiYorkeChaotic (zadehSup (⟨T, T.continuous⟩ : C(X, X))),
       IsUniformLiYorkeChaotic (zadehSkorokhod (⟨T, T.continuous⟩ : C(X, X))),
       IsUniformLiYorkeChaotic (zadehSendograph (⟨T, T.continuous⟩ : C(X, X))),
       IsUniformLiYorkeChaotic (zadehEndograph (⟨T, T.continuous⟩ : C(X, X)))] := by
  let Tcont : C(X, X) := ⟨T, T.continuous⟩
  have h12 : ¬ IsEquicontinuousSys (⇑T) → IsUniformLiYorkeChaotic (⇑T) :=
    isUniformLiYorkeChaotic_of_dense_span_not_isEquicontinuousSys 𝕜 hdense
  have hext : ¬ IsEquicontinuousSys (⇑T) →
      IsUniformLiYorkeChaotic (hyperMap Tcont) ∧
      IsUniformLiYorkeChaotic (zadehSup Tcont) ∧
      IsUniformLiYorkeChaotic (zadehSkorokhod Tcont) ∧
      IsUniformLiYorkeChaotic (zadehSendograph Tcont) ∧
      IsUniformLiYorkeChaotic (zadehEndograph Tcont) :=
    fun hnot ↦ isUniformLiYorkeChaotic_extensions_of_base Tcont (h12 hnot)
  have hno := not_liYorkeChaotic_extensions_of_isEquicontinuousSys (T := T) hdense
  refine List.tfae_of_forall (b := ¬ IsEquicontinuousSys (⇑T)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h heq ↦ (hno heq).1.2.1 h, h12⟩
  · exact ⟨fun h heq ↦ (hno heq).2.1.2.1 h, fun hnot ↦ (hext hnot).1⟩
  · exact ⟨fun h heq ↦ (hno heq).2.2.1.2.1 h, fun hnot ↦ (hext hnot).2.1⟩
  · exact ⟨fun h heq ↦ (hno heq).2.2.2.1.2.1 h, fun hnot ↦ (hext hnot).2.2.1⟩
  · exact ⟨fun h heq ↦ (hno heq).2.2.2.2.1.2.1 h, fun hnot ↦ (hext hnot).2.2.2.1⟩
  · exact ⟨fun h heq ↦ (hno heq).2.2.2.2.2.2.1 h, fun hnot ↦ (hext hnot).2.2.2.2⟩

/-- For a continuous linear operator $T$ on a Fréchet space $X$ with dense
$\mathrm{span}_{\mathbb{K}}(NS(T))$, Li-Yorke chaos of $(X, T)$ is equivalent to
non-equicontinuity of $(X, T)$. -/
theorem isLiYorkeChaotic_clm_iff_not_isEquicontinuousSys {T : X →L[𝕜] X}
    (hdense : Dense (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X)) :
    IsLiYorkeChaotic (⇑T) ↔ ¬ IsEquicontinuousSys (⇑T) :=
  ⟨fun h heq ↦ (not_liYorkeChaotic_extensions_of_isEquicontinuousSys hdense heq).1.1 h,
    fun hnot ↦ (isUniformLiYorkeChaotic_of_dense_span_not_isEquicontinuousSys 𝕜 hdense hnot)
      |>.isLiYorkeChaotic⟩

/-- For a continuous linear operator $T$ on a Fréchet space $X$ with dense
$\mathrm{span}_{\mathbb{K}}(NS(T))$, uniform Li-Yorke chaos of $(X, T)$ is equivalent to
Li-Yorke chaos of $(X, T)$. -/
theorem isUniformLiYorkeChaotic_clm_iff_isLiYorkeChaotic {T : X →L[𝕜] X}
    (hdense : Dense (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X)) :
    IsUniformLiYorkeChaotic (⇑T) ↔ IsLiYorkeChaotic (⇑T) :=
  ((isUniformLiYorkeChaotic_clm_tfae 𝕜 hdense).out 2 1).trans
    (isLiYorkeChaotic_clm_iff_not_isEquicontinuousSys 𝕜 hdense).symm

/-- For a continuous linear operator $T$ on a Fréchet space $X$, if
$\{x \in X : T^{n_k} x \to 0\}$ is dense in $X$ along a strictly increasing sequence $(n_k)$ of
positive integers, then non-equicontinuity of $(X, T)$ is equivalent to Cantor-dense Li-Yorke chaos
for $(X, T)$, $(\mathcal{K}(X), \overline{T})$, $(\mathcal{F}_\infty(X), \widehat{T})$, and
$(\mathcal{F}_0(X), \widehat{T})$, and to uniform Li-Yorke chaos for
$(\mathcal{F}_S(X), \widehat{T})$ and $(\mathcal{F}_E(X), \widehat{T})$. -/
theorem isCantorDenseLiYorkeChaotic_clm_tfae {T : X →L[𝕜] X}
    {n : ℕ → ℕ} (hn_mono : StrictMono n) (hn_pos : ∀ k : ℕ, 1 ≤ n k)
    (hdense : Dense {x : X | Filter.Tendsto (fun k : ℕ ↦ (⇑T)^[n k] x) Filter.atTop (nhds 0)}) :
    List.TFAE
      [¬ IsEquicontinuousSys (⇑T),
       IsCantorDenseLiYorkeChaotic (⇑T),
       IsCantorDenseLiYorkeChaotic (hyperMap (⟨T, T.continuous⟩ : C(X, X))),
       IsCantorDenseLiYorkeChaotic (zadehSup (⟨T, T.continuous⟩ : C(X, X))),
       IsCantorDenseLiYorkeChaotic (zadehSkorokhod (⟨T, T.continuous⟩ : C(X, X))),
       IsUniformLiYorkeChaotic (zadehSendograph (⟨T, T.continuous⟩ : C(X, X))),
       IsUniformLiYorkeChaotic (zadehEndograph (⟨T, T.continuous⟩ : C(X, X)))] := by
  let Tcont : C(X, X) := ⟨T, T.continuous⟩
  have : CompleteSpace X := (‹IsFrechetSpace 𝕜 X›).completeSpace
  have hdense_span : Dense (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X) :=
    hdense.mono fun x hx ↦ Submodule.subset_span ⟨n, hn_mono, hx⟩
  have htfae_a := isUniformLiYorkeChaotic_clm_tfae 𝕜 (T := T) hdense_span
  have hno := not_liYorkeChaotic_extensions_of_isEquicontinuousSys (T := T) hdense_span
  have hprod : ∀ N : ℕ, 1 ≤ N → HasDenseProximalRelation (prodIterMap N Tcont) :=
    fun _ hN ↦ hasDenseProximalRelation_prodIterMap_of_dense_tendsto_zero Tcont hn_mono hn_pos
      hdense hN
  have hprox_base : HasDenseProximalRelation Tcont :=
    (hasDenseProximalRelation_prodIterMap_one_iff Tcont).mp (hprod 1 le_rfl)
  have hprox_hyp : HasDenseProximalRelation (hyperMap Tcont) :=
    (hasDenseProximalRelation_prodIterMap_one_iff (hyperMap Tcont)).mp
      (hasDenseProximalRelation_prodIterMap_hyperMap Tcont hprod le_rfl)
  obtain ⟨hprox_sup, hprox_sko, -, -⟩ := hasDenseProximalRelation_fuzzy_of_prodIterMap Tcont hprod
  have hcd_of_not : ¬ IsEquicontinuousSys (⇑T) →
      IsCantorDenseLiYorkeChaotic (⇑T) ∧
      IsCantorDenseLiYorkeChaotic (hyperMap Tcont) ∧
      IsCantorDenseLiYorkeChaotic (zadehSup Tcont) ∧
      IsCantorDenseLiYorkeChaotic (zadehSkorokhod Tcont) := fun hnot ↦ by
    have hcoll_tfae := not_isEquicontinuousSys_tfae T
    have hsens_base : IsSensitive Tcont := (hcoll_tfae.out 1 2).mp hnot
    have hcoll_base : IsCollectivelySensitive Tcont := (hcoll_tfae.out 1 3).mp hnot
    have hfuzz_sens := isSensitive_fuzzy_tfae Tcont
    have hsens_hyp : IsSensitive (hyperMap Tcont) := (hfuzz_sens.out 1 2).mp hcoll_base
    have hsens_sup : IsSensitive (zadehSup Tcont) := (hfuzz_sens.out 1 3).mp hcoll_base
    have hsens_sko : IsSensitive (zadehSkorokhod Tcont) := (hfuzz_sens.out 1 4).mp hcoll_base
    exact ⟨(isCantorDenseLiYorkeChaotic_iff_hasDenseProximalRelation_and_isSensitive Tcont).mpr
        ⟨hprox_base, hsens_base⟩,
      (isCantorDenseLiYorkeChaotic_iff_hasDenseProximalRelation_and_isSensitive
        (hyperMap Tcont)).mpr ⟨hprox_hyp, hsens_hyp⟩,
      (isCantorDenseLiYorkeChaotic_iff_hasDenseProximalRelation_and_isSensitive
        (zadehSup Tcont)).mpr ⟨hprox_sup, hsens_sup⟩,
      (isCantorDenseLiYorkeChaotic_iff_hasDenseProximalRelation_and_isSensitive
        (zadehSkorokhod Tcont)).mpr ⟨hprox_sko, hsens_sko⟩⟩
  refine List.tfae_of_forall (b := ¬ IsEquicontinuousSys (⇑T)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h heq ↦ (hno heq).1.2.2 h, fun hnot ↦ (hcd_of_not hnot).1⟩
  · exact ⟨fun h heq ↦ (hno heq).2.1.2.2 h, fun hnot ↦ (hcd_of_not hnot).2.1⟩
  · exact ⟨fun h heq ↦ (hno heq).2.2.1.2.2 h, fun hnot ↦ (hcd_of_not hnot).2.2.1⟩
  · exact ⟨fun h heq ↦ (hno heq).2.2.2.1.2.2 h, fun hnot ↦ (hcd_of_not hnot).2.2.2⟩
  · exact htfae_a.out 6 1
  · exact htfae_a.out 7 1

/-- Under the shared-subsequence density hypothesis
$\overline{\{x \in X : T^{n_k} x \to 0\}} = X$ on a Fréchet space, Cantor-dense Li-Yorke chaos of
$(X, T)$ is equivalent to Li-Yorke chaos of $(X, T)$. -/
theorem isCantorDenseLiYorkeChaotic_clm_iff_isLiYorkeChaotic {T : X →L[𝕜] X}
    {n : ℕ → ℕ} (hn_mono : StrictMono n) (hn_pos : ∀ k : ℕ, 1 ≤ n k)
    (hdense : Dense {x : X | Filter.Tendsto (fun k : ℕ ↦ (⇑T)^[n k] x) Filter.atTop (nhds 0)}) :
    IsCantorDenseLiYorkeChaotic (⇑T) ↔ IsLiYorkeChaotic (⇑T) := by
  have hdense_span : Dense (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X) :=
    hdense.mono fun x hx ↦ Submodule.subset_span ⟨n, hn_mono, hx⟩
  exact ((isCantorDenseLiYorkeChaotic_clm_tfae 𝕜 hn_mono hn_pos hdense).out 2 1).trans
    (isLiYorkeChaotic_clm_iff_not_isEquicontinuousSys 𝕜 hdense_span).symm

end FrechetOperatorTFAE

end LinearOperatorCharacterizations

/-! ### Hypercyclic operators and concrete Rolewicz shift instantiations -/

section HypercyclicAndRolewicz

section HypercyclicOperators

variable (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [MetricSpace X]
  [IsFrechetSpace 𝕜 X] [IsIsometricVAdd X X] [Nontrivial X]

/-- Every hypercyclic continuous linear operator on a nontrivial Fréchet space is Cantor-densely
Li-Yorke chaotic. -/
theorem isCantorDenseLiYorkeChaotic_of_isHypercyclic {T : X →L[𝕜] X}
    (hT : Dynamics.IsHypercyclic T) : IsCantorDenseLiYorkeChaotic (⇑T) := by
  obtain ⟨n, hn_mono, hn_pos, hdense⟩ := exists_strictMono_dense_tendsto_zero_of_isHypercyclic hT
  exact ((isCantorDenseLiYorkeChaotic_clm_tfae 𝕜 hn_mono hn_pos hdense).out 1 2).mp
    (not_isEquicontinuousSys_of_isHypercyclic 𝕜 hT)

/-- If a continuous linear operator $T$ on a nontrivial Fréchet space $X$ is hypercyclic, then
$(\mathcal{K}(X), \overline{T})$, $(\mathcal{F}_\infty(X), \widehat{T})$, and
$(\mathcal{F}_0(X), \widehat{T})$ are Cantor-densely Li-Yorke chaotic, and
$(\mathcal{F}_S(X), \widehat{T})$ and $(\mathcal{F}_E(X), \widehat{T})$ are uniformly Li-Yorke
chaotic. -/
theorem isHypercyclic_cantorOperators_consequences {T : X →L[𝕜] X}
    (hT : Dynamics.IsHypercyclic T) :
    IsCantorDenseLiYorkeChaotic (hyperMap (⟨T, T.continuous⟩ : C(X, X))) ∧
      IsCantorDenseLiYorkeChaotic (zadehSup (⟨T, T.continuous⟩ : C(X, X))) ∧
      IsCantorDenseLiYorkeChaotic (zadehSkorokhod (⟨T, T.continuous⟩ : C(X, X))) ∧
      IsUniformLiYorkeChaotic (zadehSendograph (⟨T, T.continuous⟩ : C(X, X))) ∧
      IsUniformLiYorkeChaotic (zadehEndograph (⟨T, T.continuous⟩ : C(X, X))) := by
  obtain ⟨n, hn_mono, hn_pos, hdense⟩ := exists_strictMono_dense_tendsto_zero_of_isHypercyclic hT
  have hnot := not_isEquicontinuousSys_of_isHypercyclic 𝕜 hT
  have htfae := isCantorDenseLiYorkeChaotic_clm_tfae 𝕜 hn_mono hn_pos hdense
  exact ⟨(htfae.out 1 3).mp hnot, (htfae.out 1 4).mp hnot, (htfae.out 1 5).mp hnot,
    (htfae.out 1 6).mp hnot, (htfae.out 1 7).mp hnot⟩

end HypercyclicOperators

section RolewiczInstantiation

private lemma nontrivial_lp_two_real : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := by
  refine ⟨⟨lp.single 2 0 1, 0, fun h ↦ ?_⟩⟩
  simpa [lp.single_apply] using congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) h

/-- Concrete instantiation of the seven-way uniform Li-Yorke characterization on the
infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ for Rolewicz's doubled backward
shift. -/
theorem isUniformLiYorkeChaotic_rolewiczShift_tfae :
    List.TFAE
      [¬ IsEquicontinuousSys (⇑rolewiczDoubledShift),
       IsUniformLiYorkeChaotic (⇑rolewiczDoubledShift),
       IsUniformLiYorkeChaotic
         (hyperMap (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
           C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))),
       IsUniformLiYorkeChaotic
         (zadehSup (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
           C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))),
       IsUniformLiYorkeChaotic
         (zadehSkorokhod (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
           C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))),
       IsUniformLiYorkeChaotic
         (zadehSendograph (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
           C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))),
       IsUniformLiYorkeChaotic
         (zadehEndograph (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
           C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2)))] := by
  have : IsFrechetSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := IsFrechetSpace.of_normed
  obtain ⟨n, hn_mono, -, hdense⟩ :=
    exists_strictMono_dense_tendsto_zero_of_isHypercyclic isHypercyclic_rolewiczShift
  exact isUniformLiYorkeChaotic_clm_tfae ℝ
    (hdense.mono fun x hx ↦ Submodule.subset_span ⟨n, hn_mono, hx⟩)

/-- Concrete instantiation of the shared-subsequence hypothesis and the seven-way Cantor-dense /
uniform Li-Yorke characterization on $\ell^2(\mathbb{N}, \mathbb{R})$ for Rolewicz's doubled
backward shift. -/
theorem exists_strictMono_isCantorDenseLiYorkeChaotic_rolewiczShift_tfae :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 1 ≤ n k) ∧
      Dense {x : lp (fun _ : ℕ ↦ ℝ) 2 |
        Filter.Tendsto (fun k : ℕ ↦ (⇑rolewiczDoubledShift)^[n k] x) Filter.atTop (nhds 0)} ∧
      List.TFAE
        [¬ IsEquicontinuousSys (⇑rolewiczDoubledShift),
         IsCantorDenseLiYorkeChaotic (⇑rolewiczDoubledShift),
         IsCantorDenseLiYorkeChaotic
           (hyperMap (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
             C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))),
         IsCantorDenseLiYorkeChaotic
           (zadehSup (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
             C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))),
         IsCantorDenseLiYorkeChaotic
           (zadehSkorokhod (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
             C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))),
         IsUniformLiYorkeChaotic
           (zadehSendograph (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
             C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))),
         IsUniformLiYorkeChaotic
           (zadehEndograph (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
             C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2)))] := by
  have : IsFrechetSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := IsFrechetSpace.of_normed
  obtain ⟨n, hn_mono, hn_pos, hdense⟩ :=
    exists_strictMono_dense_tendsto_zero_of_isHypercyclic isHypercyclic_rolewiczShift
  exact ⟨n, hn_mono, hn_pos, hdense, isCantorDenseLiYorkeChaotic_clm_tfae ℝ hn_mono hn_pos hdense⟩

/-- Unconditional chaos consequences for Rolewicz's doubled backward shift on the
infinite-dimensional space $\ell^2(\mathbb{N}, \mathbb{R})$: Cantor-dense Li-Yorke chaos holds on
$\ell^2$, $\mathcal{K}(\ell^2)$, $\mathcal{F}_\infty(\ell^2)$, and $\mathcal{F}_0(\ell^2)$, while
uniform Li-Yorke chaos holds on $\mathcal{F}_S(\ell^2)$ and $\mathcal{F}_E(\ell^2)$. -/
theorem cantorOperators_rolewiczShift :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      IsCantorDenseLiYorkeChaotic (⇑rolewiczDoubledShift) ∧
      IsCantorDenseLiYorkeChaotic
        (hyperMap (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
          C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))) ∧
      IsCantorDenseLiYorkeChaotic
        (zadehSup (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
          C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))) ∧
      IsCantorDenseLiYorkeChaotic
        (zadehSkorokhod (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
          C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))) ∧
      IsUniformLiYorkeChaotic
        (zadehSendograph (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
          C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))) ∧
      IsUniformLiYorkeChaotic
        (zadehEndograph (⟨rolewiczDoubledShift, rolewiczDoubledShift.continuous⟩ :
          C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))) := by
  have : IsFrechetSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := IsFrechetSpace.of_normed
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := nontrivial_lp_two_real
  exact ⟨not_finiteDimensional_lp_two_real,
    isCantorDenseLiYorkeChaotic_of_isHypercyclic ℝ isHypercyclic_rolewiczShift,
    isHypercyclic_cantorOperators_consequences ℝ isHypercyclic_rolewiczShift⟩

/-- Nonzero equicontinuous weighted-shift witness `(1 / 4 : ℝ) • rolewiczDoubledShift` on
$\ell^2(\mathbb{N}, \mathbb{R})$ (mapping $(x_k) \mapsto (\frac{1}{2} x_{k+1})$), satisfying dense
$\mathrm{span}_{\mathbb{R}}(NS(T))$ and `IsEquicontinuousSys`, so Hausdorff and $d_\infty$ orbits
converge to $\{0\}$ and $\chi_{\{0\}}$ and none of its hyperspace or fuzzy extensions is Li-Yorke
chaotic. -/
theorem tendsto_hyperMap_and_zadehSup_zero_quarter_rolewiczShift :
    ((1 / 4 : ℝ) • rolewiczDoubledShift) ≠ 0 ∧
      IsEquicontinuousSys (⇑((1 / 4 : ℝ) • rolewiczDoubledShift)) ∧
      Dense (Submodule.span ℝ (nullSuborbitSet (⇑((1 / 4 : ℝ) • rolewiczDoubledShift))) :
        Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      (∀ K : NonemptyCompacts (lp (fun _ : ℕ ↦ ℝ) 2),
        Filter.Tendsto
          (fun n : ℕ ↦
            dist ((⇑(hyperMap (⟨(1 / 4 : ℝ) • rolewiczDoubledShift,
              ((1 / 4 : ℝ) • rolewiczDoubledShift).continuous⟩ :
              C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))))^[n] K) (singletonCompact 0))
          Filter.atTop (nhds 0)) ∧
      (∀ u : NormalFuzzySet (lp (fun _ : ℕ ↦ ℝ) 2),
        Filter.Tendsto
          (fun n : ℕ ↦
            dist ((⇑(zadehSup (⟨(1 / 4 : ℝ) • rolewiczDoubledShift,
              ((1 / 4 : ℝ) • rolewiczDoubledShift).continuous⟩ :
              C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))))^[n] (.ofFuzzy u))
              (.ofFuzzy (charFuzzy (singletonCompact 0))))
          Filter.atTop (nhds 0)) ∧
      ¬ IsLiYorkeChaotic
        (hyperMap (⟨(1 / 4 : ℝ) • rolewiczDoubledShift,
          ((1 / 4 : ℝ) • rolewiczDoubledShift).continuous⟩ :
          C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))) ∧
      ¬ IsLiYorkeChaotic
        (zadehSup (⟨(1 / 4 : ℝ) • rolewiczDoubledShift,
          ((1 / 4 : ℝ) • rolewiczDoubledShift).continuous⟩ :
          C(lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 2))) := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let T : E →L[ℝ] E := (1 / 4 : ℝ) • rolewiczDoubledShift
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have heval : T (lp.single 2 1 1) 0 = (1 / 2 : ℝ) := by
      dsimp only [T]
      rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, rolewiczDoubledShift_apply,
        lp.single_apply_self, smul_eq_mul]
      norm_num
    have heval0 : T (lp.single 2 1 1) 0 = 0 := by rw [h0]; rfl
    linarith
  have hnorm_step : ∀ x : E, ‖T x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := fun x ↦ by
    have hR : ‖rolewiczDoubledShift x‖ ≤ 2 * ‖x‖ := by
      have hle := rolewiczDoubledShift.le_opNorm x
      have hop : ‖rolewiczDoubledShift‖ ≤ 2 := LinearMap.mkContinuous_norm_le _ (by positivity) _
      exact hle.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg x))
    calc ‖T x‖ = (1 / 4 : ℝ) * ‖rolewiczDoubledShift x‖ := by
          rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / 4 : ℝ) * (2 * ‖x‖) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = (1 / 2 : ℝ) * ‖x‖ := by ring
  have hpow_le : ∀ (n : ℕ) (x : E), ‖(⇑T)^[n] x‖ ≤ (1 / 2 : ℝ) ^ n * ‖x‖ := fun n x ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hnorm_step _).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  have hequi : IsEquicontinuousSys (⇑T) := (isEquicontinuousSys_clm_iff_at_zero T).mpr
    fun ε hε ↦ ⟨ε, hε, fun x hx n _ ↦ by
      rw [dist_zero_right] at hx ⊢
      have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      exact (hpow_le n x).trans_lt
        (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x) hp) hx)⟩
  have hdense : Dense (Submodule.span ℝ (nullSuborbitSet (⇑T)) : Set E) := by
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun x ↦ subset_closure ?_)
    refine Submodule.subset_span ⟨id, strictMono_id, ?_⟩
    have hpow0 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * ‖x‖) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).mul_const ‖x‖
    exact squeeze_zero_norm (fun n ↦ hpow_le n x) hpow0
  obtain ⟨hK, hF⟩ := tendsto_hyperMap_and_zadehSup_zero_of_isEquicontinuousSys hdense hequi
  have hno := not_liYorkeChaotic_extensions_of_isEquicontinuousSys hdense hequi
  exact ⟨hT_ne, hequi, hdense, hK, hF, hno.2.1.1, hno.2.2.1.1⟩

end RolewiczInstantiation

end HypercyclicAndRolewicz

end Papers.arxiv_2510_20240
