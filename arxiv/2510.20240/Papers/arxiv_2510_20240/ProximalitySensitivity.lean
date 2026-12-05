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
public import Papers.arxiv_2510_20240.ZadehMetrics

/-!
# Proximality, Sensitivity, and Endograph Open Problems on Fuzzy Dynamical Systems

This module formalizes the fuzzy hyperspace results of Section 4 and
the open problems of Section 6 of *Li-Yorke chaos on fuzzy dynamical systems*
by Illych Álvarez and Antoni López-Martínez (`arXiv:2510.20240v2`):
1. **Common $\alpha$-level partition refinements and dense proximal relations**
   (`exists_strictMono_common_levelSet_partition`,
   `hasDenseProximalRelation_fuzzy_of_prodIterMap_hyperMap`,
   `hasDenseProximalRelation_fuzzy_of_prodIterMap`,
   `hasDenseProximalRelation_hyperMap_of_fuzzy`): simultaneous finite $\varepsilon$-partitions of
   $[0, 1]$ for pairs of normal fuzzy sets, lifting dense proximal relations from
   $(\mathcal{K}(X)^N, \overline{f}_{(N)})$ (and $(X^N, f_{(N)})$) to all four fuzzy extensions
   $(\mathcal{F}_\infty(X), \widehat{f})$, $(\mathcal{F}_0(X), \widehat{f})$,
   $(\mathcal{F}_S(X), \widehat{f})$, and $(\mathcal{F}_E(X), \widehat{f})$, and descent of dense
   proximality from $\mathcal{F}_\infty$, $\mathcal{F}_0$, or $\mathcal{F}_S$ to
   $(\mathcal{K}(X), \overline{f})$.
2. **Sensitivity and strong sensitivity across fuzzy metrics**
   (`isSensitive_hyperMap_of_fuzzy`, `isStronglySensitive_hyperMap_of_fuzzy`,
   `isSensitive_fuzzy_of_hyperMap`, `isStronglySensitive_fuzzy_of_hyperMap`,
   `isSensitive_fuzzy_tfae`, `isSensitive_and_isStronglySensitive_of_hyperMap`,
   `isStronglySensitive_fuzzy_tfae`,
   `isSensitive_and_isStronglySensitive_hyperMap_of_zadehEndograph`): crisp-perturbation level-set
   descent from all four fuzzy metrics ($d_\infty, d_0, d_S, d_E$) to $\mathcal{K}(X)$,
   step-fuzzy perturbation lifting from $\mathcal{K}(X)$ to $d_\infty, d_0, d_S$, and the resulting
   five-way equivalences for sensitivity and strong sensitivity.
3. **Endograph open problems and conditional equivalences**
   (`OpenProblemStrongSensitivityEndograph`, `OpenProblemSensitivityEndograph`,
   `OpenProblemDenseProximalEndograph`,
   `isStronglySensitive_fuzzy_endograph_tfae_of_openProblem`,
   `isSensitive_fuzzy_endograph_tfae_of_openProblem`,
   `hasDenseProximalRelation_hyperMap_of_fuzzy_of_openProblem`,
   `isCantorDenseLiYorkeChaotic_hyperMap_of_fuzzy_of_openProblem`): universe-polymorphic statements
   of the three open questions for $(\mathcal{F}_E(X), \widehat{f})$ and their conditional six-way
   sensitivity equivalences and dense-proximality / Cantor-dense Li-Yorke chaos descent.

## Main declarations

- **Common partitions and proximality**:
  `exists_strictMono_common_levelSet_partition`,
  `hasDenseProximalRelation_fuzzy_of_prodIterMap_hyperMap`,
  `hasDenseProximalRelation_fuzzy_of_prodIterMap`,
  `hasDenseProximalRelation_hyperMap_of_fuzzy`.
- **Sensitivity and strong sensitivity**:
  `isSensitive_hyperMap_of_fuzzy`,
  `isStronglySensitive_hyperMap_of_fuzzy`,
  `isSensitive_fuzzy_of_hyperMap`,
  `isStronglySensitive_fuzzy_of_hyperMap`,
  `isSensitive_fuzzy_tfae`,
  `isSensitive_and_isStronglySensitive_of_hyperMap`,
  `isStronglySensitive_fuzzy_tfae`,
  `isSensitive_and_isStronglySensitive_hyperMap_of_zadehEndograph`.
- **Endograph open problems**:
  `OpenProblemStrongSensitivityEndograph`,
  `OpenProblemSensitivityEndograph`,
  `OpenProblemDenseProximalEndograph`,
  `isStronglySensitive_fuzzy_endograph_tfae_of_openProblem`,
  `isSensitive_fuzzy_endograph_tfae_of_openProblem`,
  `hasDenseProximalRelation_hyperMap_of_fuzzy_of_openProblem`,
  `isCantorDenseLiYorkeChaotic_hyperMap_of_fuzzy_of_openProblem`.

## Source correspondence

Corresponds to `arXiv:2510.20240v2`
(`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`):
- Section 4, Subsection 4.1 (`\label{SubSec_4.1:proximality}`,
  lines 1109–1200; part (a) is `hasDenseProximalRelation_prodIterMap_hyperMap` in
  `CantorMycielski.lean`): `exists_strictMono_common_levelSet_partition`,
  `hasDenseProximalRelation_fuzzy_of_prodIterMap_hyperMap`,
  `hasDenseProximalRelation_fuzzy_of_prodIterMap`,
  `hasDenseProximalRelation_hyperMap_of_fuzzy`.
- Section 4, Subsection 4.2 (`\label{SubSec_4.2:sensitivity}`,
  lines 1224–1290): `isSensitive_hyperMap_of_fuzzy`,
  `isStronglySensitive_hyperMap_of_fuzzy`,
  `isSensitive_fuzzy_of_hyperMap`,
  `isStronglySensitive_fuzzy_of_hyperMap`,
  `isSensitive_fuzzy_tfae`,
  `isSensitive_and_isStronglySensitive_of_hyperMap`,
  `isStronglySensitive_fuzzy_tfae`,
  `isSensitive_and_isStronglySensitive_hyperMap_of_zadehEndograph`.
- Section 6 (`\label{Prob:last}` and line 1506 consequences, lines 1495–1506):
  `OpenProblemStrongSensitivityEndograph`,
  `OpenProblemSensitivityEndograph`,
  `OpenProblemDenseProximalEndograph`,
  `isStronglySensitive_fuzzy_endograph_tfae_of_openProblem`,
  `isSensitive_fuzzy_endograph_tfae_of_openProblem`,
  `hasDenseProximalRelation_hyperMap_of_fuzzy_of_openProblem`,
  `isCantorDenseLiYorkeChaotic_hyperMap_of_fuzzy_of_openProblem`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_20240

section Proximality

variable {X : Type*} [MetricSpace X]

private lemma coe_finset_sup'_nonemptyCompacts {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (K : ι → NonemptyCompacts X) :
    ((s.sup' hs K : NonemptyCompacts X) : Set X) = ⋃ i ∈ s, (K i : Set X) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons a t _ hne ih =>
    rw [Finset.sup'_cons hne, NonemptyCompacts.coe_sup, ih]
    ext x; simp

private lemma filter_ge_nonempty {M : ℕ} (l : Fin (M + 1)) :
    (Finset.univ.filter (l ≤ ·)).Nonempty :=
  ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, le_rfl⟩⟩

private lemma finset_sup'_filter_ge_of_antitone {M : ℕ} (K : Fin (M + 1) → NonemptyCompacts X)
    (hanti : Antitone K) (l : Fin (M + 1)) :
    (Finset.univ.filter (l ≤ ·)).sup' (filter_ge_nonempty l) K = K l := by
  apply SetLike.ext'
  rw [coe_finset_sup'_nonemptyCompacts]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun j hj ↦ hanti (Finset.mem_filter.mp hj).2) ?_
  exact Set.subset_biUnion_of_mem (u := fun j ↦ (K j : Set X))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ l, le_rfl⟩)

private lemma exists_mem_Ioc_of_endpoints {M : ℕ} {α : Fin (M + 2) → unitInterval}
    (h0 : α 0 = 0) (hlast : α (Fin.last (M + 1)) = 1) {β : unitInterval} (hβ : 0 < β) :
    ∃ l : Fin (M + 1), α l.castSucc < β ∧ β ≤ α l.succ := by
  let A : Finset (Fin (M + 2)) := Finset.univ.filter fun i ↦ α i < β
  have hA_ne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0 ▸ hβ⟩⟩
  let i₀ : Fin (M + 2) := A.max' hA_ne
  have hi₀_lt : α i₀ < β := (Finset.mem_filter.mp (A.max'_mem hA_ne)).2
  have hi₀_ne_last : i₀ ≠ Fin.last (M + 1) := fun h ↦ by
    rw [h, hlast] at hi₀_lt; exact hi₀_lt.not_ge unitInterval.le_one'
  have hi₀_val : i₀.1 < M + 1 := lt_of_le_of_ne (Fin.le_last i₀) (Fin.val_ne_of_ne hi₀_ne_last)
  let l : Fin (M + 1) := ⟨i₀.1, hi₀_val⟩
  have hl_cast : l.castSucc = i₀ := Fin.ext rfl
  refine ⟨l, hl_cast ▸ hi₀_lt, ?_⟩
  by_contra! hlt
  have hmem : l.succ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  have hle : l.succ ≤ i₀ := A.le_max' l.succ hmem
  exact (hl_cast ▸ l.castSucc_lt_succ).not_ge hle

private lemma levelSet_stepFuzzy_succ_zero_eq_sup' {M : ℕ} (K : Fin (M + 1) → NonemptyCompacts X)
    {α : Fin (M + 2) → unitInterval} (hmono : StrictMono α) (h0 : α 0 = 0)
    (hlast : (fun j : Fin (M + 1) ↦ α j.succ) (Fin.last M) = 1) :
    (stepFuzzy K (fun j ↦ α j.succ) hlast).levelSet 0 =
      (Finset.univ.filter ((0 : Fin (M + 1)) ≤ ·)).sup' (filter_ge_nonempty 0) K := by
  apply SetLike.ext'
  rw [coe_levelSet_stepFuzzy_zero, coe_finset_sup'_nonemptyCompacts]
  ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
    true_and, Fin.zero_le]
  exact exists_congr fun j ↦ ⟨fun ⟨_, hx⟩ ↦ ⟨trivial, hx⟩,
    fun ⟨_, hx⟩ ↦ ⟨h0 ▸ hmono (Fin.succ_pos j), hx⟩⟩

private lemma levelSet_stepFuzzy_succ_of_mem_Ioc_eq_sup' {M : ℕ}
    (K : Fin (M + 1) → NonemptyCompacts X) {α : Fin (M + 2) → unitInterval}
    (hmono : StrictMono α) (h0 : α 0 = 0)
    (hlast : (fun j : Fin (M + 1) ↦ α j.succ) (Fin.last M) = 1)
    {l : Fin (M + 1)} {β : unitInterval} (hlβ : α l.castSucc < β) (hβl : β ≤ α l.succ) :
    (stepFuzzy K (fun j ↦ α j.succ) hlast).levelSet β =
      (Finset.univ.filter (l ≤ ·)).sup' (filter_ge_nonempty l) K := by
  have hβ_pos : 0 < β := (h0 ▸ hmono.monotone (Fin.zero_le l.castSucc)).trans_lt hlβ
  apply SetLike.ext'
  rw [coe_levelSet_stepFuzzy_of_pos _ _ _ hβ_pos, coe_finset_sup'_nonemptyCompacts]
  ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
    true_and, exists_prop]
  refine exists_congr fun j ↦ and_congr_left fun _ ↦ ⟨fun hle ↦ ?_, fun hlj ↦ ?_⟩
  · by_contra! hjl
    have hsucc : j.succ ≤ l.castSucc := Fin.succ_le_castSucc_iff.mpr hjl
    exact (hlβ.trans_le hle).not_ge (hmono.monotone hsucc)
  · exact hβl.trans (hmono.monotone (Fin.succ_le_succ_iff.mpr hlj))

private lemma partition_bound_of_range_subset (w : NormalFuzzySet X) {ε : ℝ}
    {N₀ N : ℕ} (hN₀ : 1 ≤ N₀) (hN : 1 ≤ N)
    {α₀ : Fin (N₀ + 1) → unitInterval} {α : Fin (N + 1) → unitInterval}
    (hmono₀ : StrictMono α₀) (hα₀_zero : α₀ 0 = 0) (hα₀_last : α₀ (Fin.last N₀) = 1)
    (hd₀ : dist (w.levelSet 0) (w.levelSet (α₀ ⟨1, by omega⟩)) < ε)
    (hstep₀ : ∀ m : Fin N₀, ∀ β : unitInterval,
      α₀ m.castSucc < β → β ≤ α₀ m.succ → dist (w.levelSet β) (w.levelSet (α₀ m.succ)) < ε)
    (hmono : StrictMono α) (hα_zero : α 0 = 0) (hsub : Set.range α₀ ⊆ Set.range α) :
    dist (w.levelSet 0) (w.levelSet (α ⟨1, by omega⟩)) < ε ∧
      ∀ l : Fin N, ∀ β : unitInterval,
        α l.castSucc < β → β ≤ α l.succ → dist (w.levelSet β) (w.levelSet (α l.succ)) < ε := by
  constructor
  · obtain ⟨k, hk⟩ := hsub ⟨⟨1, by omega⟩, rfl⟩
    have hk_ne_zero : k ≠ 0 := fun h ↦ by
      have heq : α₀ ⟨1, by omega⟩ = α₀ 0 := hk.symm.trans ((congrArg α h).trans (hα_zero.trans
        hα₀_zero.symm))
      exact (hmono₀ (show (0 : Fin (N₀ + 1)) < ⟨1, by omega⟩ by simp [Fin.lt_def])).ne heq.symm
    have hk_ge : (⟨1, by omega⟩ : Fin (N + 1)) ≤ k :=
      Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hk_ne_zero)
    have hle_α : α ⟨1, by omega⟩ ≤ α₀ ⟨1, by omega⟩ := hk ▸ hmono.monotone hk_ge
    exact (dist_nonemptyCompacts_le_of_subset_of_subset (w.levelSet_antitone hle_α)
      (w.levelSet_subset_levelSet_zero _)).2.trans_lt hd₀
  · intro l β hlβ hβl
    let A : Finset (Fin (N₀ + 1)) := Finset.univ.filter fun i ↦ α₀ i ≤ α l.castSucc
    have hA_ne : A.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hα₀_zero ▸ unitInterval.nonneg'⟩⟩
    let i₀ : Fin (N₀ + 1) := A.max' hA_ne
    have hi₀_le : α₀ i₀ ≤ α l.castSucc := (Finset.mem_filter.mp (A.max'_mem hA_ne)).2
    have hi₀_ne_last : i₀ ≠ Fin.last N₀ := fun h ↦ by
      rw [h, hα₀_last] at hi₀_le
      exact (hlβ.trans_le (hβl.trans unitInterval.le_one')).not_ge hi₀_le
    have hi₀_lt : i₀.1 < N₀ := lt_of_le_of_ne (Fin.le_last i₀) (Fin.val_ne_of_ne hi₀_ne_last)
    let m : Fin N₀ := ⟨i₀.1, hi₀_lt⟩
    have hm_cast : m.castSucc = i₀ := Fin.ext rfl
    have hlt_succ : α l.castSucc < α₀ m.succ := by
      by_contra! hle
      have hmem : m.succ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      exact (hm_cast ▸ m.castSucc_lt_succ).not_ge (A.le_max' m.succ hmem)
    obtain ⟨k, hk⟩ := hsub ⟨m.succ, rfl⟩
    have hlk : l.succ ≤ k :=
      Nat.succ_le_of_lt (Fin.lt_def.mp (hmono.lt_iff_lt.mp (hk ▸ hlt_succ)))
    have hle_succ : α l.succ ≤ α₀ m.succ := hk ▸ hmono.monotone hlk
    exact (dist_nonemptyCompacts_le_of_subset_of_subset (w.levelSet_antitone hle_succ)
      (w.levelSet_antitone hβl)).2.trans_lt
      (hstep₀ m β ((hm_cast ▸ hi₀_le).trans_lt hlβ) (hβl.trans hle_succ))

/-- Simultaneous finite $\varepsilon$-partition lemma for $\alpha$-levels of two normal fuzzy sets
`u, v : NormalFuzzySet X`: for any $\varepsilon > 0$, there exist $N \ge 1$ and strictly increasing
levels `0 = α 0 < α 1 < ... < α N = 1` in `unitInterval` bounding the Hausdorff level-set variation
by $< \varepsilon$ on `[0, α 1]` and on every subinterval `(α l, α (l + 1)]` simultaneously for both
`u` and `v`. -/
theorem exists_strictMono_common_levelSet_partition (u v : NormalFuzzySet X) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (N : ℕ) (hN : 1 ≤ N) (α : Fin (N + 1) → unitInterval),
      StrictMono α ∧ α 0 = 0 ∧ α (Fin.last N) = 1 ∧
      dist (u.levelSet 0) (u.levelSet (α ⟨1, by omega⟩)) < ε ∧
      dist (v.levelSet 0) (v.levelSet (α ⟨1, by omega⟩)) < ε ∧
      (∀ l : Fin N, ∀ β : unitInterval,
        α l.castSucc < β → β ≤ α l.succ → dist (u.levelSet β) (u.levelSet (α l.succ)) < ε) ∧
      (∀ l : Fin N, ∀ β : unitInterval,
        α l.castSucc < β → β ≤ α l.succ → dist (v.levelSet β) (v.levelSet (α l.succ)) < ε) := by
  classical
  obtain ⟨N₁, hN₁, α₁, hmono₁, h0₁, h1₁, hd₁, hstep₁⟩ :=
    exists_strictMono_levelSet_partition u hε
  obtain ⟨N₂, hN₂, α₂, hmono₂, h0₂, h1₂, hd₂, hstep₂⟩ :=
    exists_strictMono_levelSet_partition v hε
  let S : Finset unitInterval := Finset.univ.image α₁ ∪ Finset.univ.image α₂
  have h0S : (0 : unitInterval) ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h0₁⟩)
  have h1S : (1 : unitInterval) ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last N₁, Finset.mem_univ _, h1₁⟩)
  have hcard_ge : 2 ≤ S.card := by
    have hpair : ({0, 1} : Finset unitInterval) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact h0S
      · rw [Finset.mem_singleton.mp hx1]; exact h1S
    exact (by simp : ({0, 1} : Finset unitInterval).card = 2) ▸ Finset.card_le_card hpair
  let N : ℕ := S.card - 1
  have hN : 1 ≤ N := by omega
  have hcard : S.card = N + 1 := by omega
  let α : Fin (N + 1) → unitInterval := S.orderEmbOfFin hcard
  have hmono : StrictMono α := (S.orderEmbOfFin hcard).strictMono
  have hα0 : α 0 = 0 := by
    dsimp only [α]
    rw [show (0 : Fin (N + 1)) = ⟨0, Nat.succ_pos N⟩ from rfl,
      Finset.orderEmbOfFin_zero hcard (Nat.succ_pos N)]
    exact le_antisymm (Finset.min'_le S 0 h0S) unitInterval.nonneg'
  have hαlast : α (Fin.last N) = 1 := by
    dsimp only [α]
    rw [show Fin.last N = ⟨(N + 1) - 1, Nat.sub_lt (Nat.succ_pos N) Nat.zero_lt_one⟩ from rfl,
      Finset.orderEmbOfFin_last hcard (Nat.succ_pos N)]
    exact le_antisymm unitInterval.le_one' (Finset.le_max' S 1 h1S)
  have hrange : Set.range α = (S : Set unitInterval) := Finset.range_orderEmbOfFin S hcard
  have hsub₁ : Set.range α₁ ⊆ Set.range α := by
    rw [hrange]; rintro _ ⟨i, rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem α₁ (Finset.mem_univ i))
  have hsub₂ : Set.range α₂ ⊆ Set.range α := by
    rw [hrange]; rintro _ ⟨i, rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem α₂ (Finset.mem_univ i))
  obtain ⟨hdu0, hdu_step⟩ :=
    partition_bound_of_range_subset u hN₁ hN hmono₁ h0₁ h1₁ hd₁ hstep₁ hmono hα0 hsub₁
  obtain ⟨hdv0, hdv_step⟩ :=
    partition_bound_of_range_subset v hN₂ hN hmono₂ h0₂ h1₂ hd₂ hstep₂ hmono hα0 hsub₂
  exact ⟨N, hN, α, hmono, hα0, hαlast, hdu0, hdv0, hdu_step, hdv_step⟩

private lemma distSup_stepFuzzy_succ_le_of_partition {M : ℕ} (w : NormalFuzzySet X)
    {α : Fin (M + 2) → unitInterval} (hmono : StrictMono α) (h0 : α 0 = 0)
    (h1 : α (Fin.last (M + 1)) = 1)
    (hlast : (fun j : Fin (M + 1) ↦ α j.succ) (Fin.last M) = 1)
    {r₁ r₂ : ℝ} (hd0 : dist (w.levelSet 0) (w.levelSet (α ⟨1, by omega⟩)) ≤ r₁)
    (hstep : ∀ l : Fin (M + 1), ∀ β : unitInterval,
      α l.castSucc < β → β ≤ α l.succ → dist (w.levelSet β) (w.levelSet (α l.succ)) ≤ r₁)
    (K : Fin (M + 1) → NonemptyCompacts X)
    (hdK : ∀ j : Fin (M + 1), dist (w.levelSet (α j.succ)) (K j) ≤ r₂) :
    distSup w (stepFuzzy K (fun j ↦ α j.succ) hlast) ≤ r₁ + r₂ := by
  have hanti : Antitone (fun j : Fin (M + 1) ↦ w.levelSet (α j.succ)) :=
    fun _ _ h ↦ w.levelSet_antitone (hmono.monotone (Fin.succ_le_succ_iff.mpr h))
  refine distSup_le_iff.mpr fun β ↦ ?_
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := β)) with hβ0 | hβpos
  · subst hβ0
    rw [levelSet_stepFuzzy_succ_zero_eq_sup' K hmono h0 hlast]
    have hsup_le : dist (w.levelSet (α (0 : Fin (M + 1)).succ))
        ((Finset.univ.filter ((0 : Fin (M + 1)) ≤ ·)).sup' (filter_ge_nonempty 0) K) ≤ r₂ := by
      rw [← finset_sup'_filter_ge_of_antitone _ hanti 0]
      exact (dist_finset_sup'_nonemptyCompacts_le _ _ _ _).trans
        (Finset.sup'_le _ _ fun j _ ↦ hdK j)
    have h1_eq : (0 : Fin (M + 1)).succ = (⟨1, by omega⟩ : Fin (M + 2)) := rfl
    rw [h1_eq] at hsup_le
    linarith [dist_triangle (w.levelSet 0) (w.levelSet (α ⟨1, by omega⟩))
      ((Finset.univ.filter ((0 : Fin (M + 1)) ≤ ·)).sup' (filter_ge_nonempty 0) K)]
  · obtain ⟨l, hlβ, hβl⟩ := exists_mem_Ioc_of_endpoints h0 h1 hβpos
    rw [levelSet_stepFuzzy_succ_of_mem_Ioc_eq_sup' K hmono h0 hlast hlβ hβl]
    have hsup_le : dist (w.levelSet (α l.succ))
        ((Finset.univ.filter (l ≤ ·)).sup' (filter_ge_nonempty l) K) ≤ r₂ := by
      rw [← finset_sup'_filter_ge_of_antitone _ hanti l]
      exact (dist_finset_sup'_nonemptyCompacts_le _ _ _ _).trans
        (Finset.sup'_le _ _ fun j _ ↦ hdK j)
    linarith [dist_triangle (w.levelSet β) (w.levelSet (α l.succ))
      ((Finset.univ.filter (l ≤ ·)).sup' (filter_ge_nonempty l) K), hstep l β hlβ hβl]

private lemma distSup_stepFuzzy_succ_le {M : ℕ} {α : Fin (M + 2) → unitInterval}
    (hmono : StrictMono α) (h0 : α 0 = 0) (h1 : α (Fin.last (M + 1)) = 1)
    (hlast : (fun j : Fin (M + 1) ↦ α j.succ) (Fin.last M) = 1)
    (K L : Fin (M + 1) → NonemptyCompacts X) {c : ℝ}
    (hKL : ∀ j : Fin (M + 1), dist (K j) (L j) ≤ c) :
    distSup (stepFuzzy K (fun j ↦ α j.succ) hlast)
      (stepFuzzy L (fun j ↦ α j.succ) hlast) ≤ c := by
  refine distSup_le_iff.mpr fun β ↦ ?_
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := β)) with hβ0 | hβpos
  · subst hβ0
    rw [levelSet_stepFuzzy_succ_zero_eq_sup' K hmono h0 hlast,
      levelSet_stepFuzzy_succ_zero_eq_sup' L hmono h0 hlast]
    exact (dist_finset_sup'_nonemptyCompacts_le _ _ _ _).trans
      (Finset.sup'_le _ _ fun j _ ↦ hKL j)
  · obtain ⟨l, hlβ, hβl⟩ := exists_mem_Ioc_of_endpoints h0 h1 hβpos
    rw [levelSet_stepFuzzy_succ_of_mem_Ioc_eq_sup' K hmono h0 hlast hlβ hβl,
      levelSet_stepFuzzy_succ_of_mem_Ioc_eq_sup' L hmono h0 hlast hlβ hβl]
    exact (dist_finset_sup'_nonemptyCompacts_le _ _ _ _).trans
      (Finset.sup'_le _ _ fun j _ ↦ hKL j)

private lemma hasDenseProximalRelation_of_equiv_dist_le {Y₁ Y₂ : Type*}
    [MetricSpace Y₁] [MetricSpace Y₂] (e : Y₁ ≃ Y₂) {g₁ : Y₁ → Y₁} {g₂ : Y₂ → Y₂}
    (hiter : ∀ (n : ℕ) (x : Y₁), g₂^[n] (e x) = e (g₁^[n] x))
    (hdist : ∀ x y : Y₁, dist (e x) (e y) ≤ dist x y)
    (h : HasDenseProximalRelation g₁) : HasDenseProximalRelation g₂ := by
  rw [hasDenseProximalRelation_iff_forall_pos] at h ⊢
  intro a b ε hε
  obtain ⟨x', y', hmax, hprox⟩ := h (e.symm a) (e.symm b) ε hε
  refine ⟨e x', e y', ?_, isProximalPair_iff_frequently.mpr fun δ hδ ↦
    (isProximalPair_iff_frequently.mp hprox δ hδ).mono fun n hn ↦ ?_⟩
  · have ha : dist a (e x') ≤ dist (e.symm a) x' := by
      simpa using hdist (e.symm a) x'
    have hb : dist b (e y') ≤ dist (e.symm b) y' := by
      simpa using hdist (e.symm b) y'
    exact max_lt (ha.trans_lt (max_lt_iff.mp hmax).1) (hb.trans_lt (max_lt_iff.mp hmax).2)
  · rw [hiter n x', hiter n y']
    exact (hdist _ _).trans_lt hn

/-- If every $N$-fold direct product hyperspace system $(\mathcal{K}(X)^N, \overline{f}_{(N)})$
($N \ge 1$) has a dense proximal relation, then all four fuzzy extensions
$(\mathcal{F}_\infty(X), \widehat{f})$, $(\mathcal{F}_0(X), \widehat{f})$,
$(\mathcal{F}_S(X), \widehat{f})$, and $(\mathcal{F}_E(X), \widehat{f})$ have dense proximal
relations. -/
theorem hasDenseProximalRelation_fuzzy_of_prodIterMap_hyperMap (f : C(X, X))
    (h : ∀ N : ℕ, 1 ≤ N → HasDenseProximalRelation (prodIterMap N (hyperMap f))) :
    HasDenseProximalRelation (zadehSup f) ∧ HasDenseProximalRelation (zadehSkorokhod f) ∧
      HasDenseProximalRelation (zadehSendograph f) ∧
      HasDenseProximalRelation (zadehEndograph f) := by
  have hSup : HasDenseProximalRelation (zadehSup f) := by
    rw [hasDenseProximalRelation_iff_forall_pos]
    intro u₀ v₀ ε hε
    let u := u₀.toFuzzy
    let v := v₀.toFuzzy
    obtain ⟨N, hN, α, hmono, hα0, hαlast, hdu0, hdv0, hdu_step, hdv_step⟩ :=
      exists_strictMono_common_levelSet_partition u v (by positivity : 0 < ε / 3)
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hlast_succ : (fun j : Fin (M + 1) ↦ α j.succ) (Fin.last M) = 1 := by
      simpa [Fin.succ_last] using hαlast
    let Ku : Fin (M + 1) → NonemptyCompacts X := fun j ↦ u.levelSet (α j.succ)
    let Lv : Fin (M + 1) → NonemptyCompacts X := fun j ↦ v.levelSet (α j.succ)
    obtain ⟨K, L, hmax, hprox⟩ := hasDenseProximalRelation_iff_forall_pos.mp
      (h (M + 1) (Nat.succ_pos M)) Ku Lv (ε / 3) (by positivity)
    let u' : NormalFuzzySet X := stepFuzzy K (fun j ↦ α j.succ) hlast_succ
    let v' : NormalFuzzySet X := stepFuzzy L (fun j ↦ α j.succ) hlast_succ
    have hdu : distSup u u' ≤ 2 * ε / 3 := by
      have h := distSup_stepFuzzy_succ_le_of_partition u hmono hα0 hαlast hlast_succ
        (r₁ := ε / 3) (r₂ := ε / 3) hdu0.le
        (fun l β hlβ hβl ↦ (hdu_step l β hlβ hβl).le) K fun j ↦
          ((dist_le_pi_dist Ku K j).trans (max_lt_iff.mp hmax).1.le)
      linarith
    have hdv : distSup v v' ≤ 2 * ε / 3 := by
      have h := distSup_stepFuzzy_succ_le_of_partition v hmono hα0 hαlast hlast_succ
        (r₁ := ε / 3) (r₂ := ε / 3) hdv0.le
        (fun l β hlβ hβl ↦ (hdv_step l β hlβ hβl).le) L fun j ↦
          ((dist_le_pi_dist Lv L j).trans (max_lt_iff.mp hmax).2.le)
      linarith
    refine ⟨.ofFuzzy u', .ofFuzzy v', ?_, isProximalPair_iff_frequently.mpr fun δ hδ ↦
      (isProximalPair_iff_frequently.mp hprox δ hδ).mono fun n hn ↦ ?_⟩
    · rw [← u₀.ofFuzzy_toFuzzy, ← v₀.ofFuzzy_toFuzzy, FuzzySup.dist_ofFuzzy,
        FuzzySup.dist_ofFuzzy]
      exact max_lt (by linarith) (by linarith)
    · rw [iterate_zadehSup_ofFuzzy, iterate_zadehSup_ofFuzzy, FuzzySup.dist_ofFuzzy,
        iterate_zadehMap_stepFuzzy, iterate_zadehMap_stepFuzzy]
      refine (distSup_stepFuzzy_succ_le hmono hα0 hαlast hlast_succ _ _ fun j ↦ ?_).trans_lt hn
      simpa [iterate_prodIterMap_apply] using
        dist_le_pi_dist ((⇑(prodIterMap (M + 1) (hyperMap f)))^[n] K)
          ((⇑(prodIterMap (M + 1) (hyperMap f)))^[n] L) j
  have hSko : HasDenseProximalRelation (zadehSkorokhod f) :=
    hasDenseProximalRelation_of_equiv_dist_le
      (FuzzySup.equivFuzzy.symm.trans FuzzySkorokhod.equivFuzzy)
      (fun n x ↦ by cases x; simp) (fun x y ↦ distSkorokhod_le_distSup x.toFuzzy y.toFuzzy) hSup
  have hSen : HasDenseProximalRelation (zadehSendograph f) :=
    hasDenseProximalRelation_of_equiv_dist_le
      (FuzzySkorokhod.equivFuzzy.symm.trans FuzzySendograph.equivFuzzy)
      (fun n x ↦ by cases x; simp)
      (fun x y ↦ distSendograph_le_distSkorokhod x.toFuzzy y.toFuzzy) hSko
  have hEnd : HasDenseProximalRelation (zadehEndograph f) :=
    hasDenseProximalRelation_of_equiv_dist_le
      (FuzzySendograph.equivFuzzy.symm.trans FuzzyEndograph.equivFuzzy)
      (fun n x ↦ by cases x; simp)
      (fun x y ↦ distEndograph_le_distSendograph x.toFuzzy y.toFuzzy) hSen
  exact ⟨hSup, hSko, hSen, hEnd⟩

/-- If every $N$-fold direct product system $(X^N, f_{(N)})$ ($N \ge 1$) has a dense proximal
relation, then all four fuzzy extensions $(\mathcal{F}_\infty(X), \widehat{f})$,
$(\mathcal{F}_0(X), \widehat{f})$, $(\mathcal{F}_S(X), \widehat{f})$, and
$(\mathcal{F}_E(X), \widehat{f})$ have dense proximal relations. -/
theorem hasDenseProximalRelation_fuzzy_of_prodIterMap (f : C(X, X))
    (h : ∀ N : ℕ, 1 ≤ N → HasDenseProximalRelation (prodIterMap N f)) :
    HasDenseProximalRelation (zadehSup f) ∧ HasDenseProximalRelation (zadehSkorokhod f) ∧
      HasDenseProximalRelation (zadehSendograph f) ∧
      HasDenseProximalRelation (zadehEndograph f) :=
  hasDenseProximalRelation_fuzzy_of_prodIterMap_hyperMap f fun _ hN ↦
    hasDenseProximalRelation_prodIterMap_hyperMap f h hN

/-- If any of the fuzzy dynamical systems $(\mathcal{F}_\infty(X), \widehat{f})$,
$(\mathcal{F}_0(X), \widehat{f})$, or $(\mathcal{F}_S(X), \widehat{f})$ has a dense proximal
relation, then the compact hyperspace system $(\mathcal{K}(X), \overline{f})$ has a dense proximal
relation. -/
theorem hasDenseProximalRelation_hyperMap_of_fuzzy (f : C(X, X))
    (h : HasDenseProximalRelation (zadehSup f) ∨ HasDenseProximalRelation (zadehSkorokhod f) ∨
      HasDenseProximalRelation (zadehSendograph f)) :
    HasDenseProximalRelation (hyperMap f) := by
  have hSen : HasDenseProximalRelation (zadehSendograph f) := by
    rcases h with hSup | hSko | hSen
    · exact hasDenseProximalRelation_of_equiv_dist_le
        (FuzzySup.equivFuzzy.symm.trans FuzzySendograph.equivFuzzy)
        (fun n x ↦ by cases x; simp)
        (fun x y ↦ (distSendograph_le_distSkorokhod x.toFuzzy y.toFuzzy).trans
          (distSkorokhod_le_distSup x.toFuzzy y.toFuzzy)) hSup
    · exact hasDenseProximalRelation_of_equiv_dist_le
        (FuzzySkorokhod.equivFuzzy.symm.trans FuzzySendograph.equivFuzzy)
        (fun n x ↦ by cases x; simp)
        (fun x y ↦ distSendograph_le_distSkorokhod x.toFuzzy y.toFuzzy) hSko
    · exact hSen
  rw [hasDenseProximalRelation_iff_forall_pos]
  intro K L ε hε
  obtain ⟨u', v', hmax, hprox⟩ := hasDenseProximalRelation_iff_forall_pos.mp hSen
    (.ofFuzzy (charFuzzy K)) (.ofFuzzy (charFuzzy L)) ε hε
  let u := u'.toFuzzy
  let v := v'.toFuzzy
  have hu' : u' = .ofFuzzy u := u'.ofFuzzy_toFuzzy.symm
  have hv' : v' = .ofFuzzy v := v'.ofFuzzy_toFuzzy.symm
  rw [hu', hv', FuzzySendograph.dist_ofFuzzy, FuzzySendograph.dist_ofFuzzy] at hmax
  refine ⟨u.levelSet 0, v.levelSet 0, ?_,
    isProximalPair_iff_frequently.mpr fun δ hδ ↦
      (isProximalPair_iff_frequently.mp hprox δ hδ).mono fun n hn ↦ ?_⟩
  · have hK : dist K (u.levelSet 0) ≤ distSendograph (charFuzzy K) u := by
      simpa using dist_levelSet_zero_le_distSendograph (charFuzzy K) u
    have hL : dist L (v.levelSet 0) ≤ distSendograph (charFuzzy L) v := by
      simpa using dist_levelSet_zero_le_distSendograph (charFuzzy L) v
    exact max_lt (hK.trans_lt (max_lt_iff.mp hmax).1) (hL.trans_lt (max_lt_iff.mp hmax).2)
  · rw [hu', hv', iterate_zadehSendograph_ofFuzzy, iterate_zadehSendograph_ofFuzzy,
      FuzzySendograph.dist_ofFuzzy] at hn
    rw [← levelSet_iterate_zadehMap, ← levelSet_iterate_zadehMap]
    exact (dist_levelSet_zero_le_distSendograph _ _).trans_lt hn

end Proximality

section Sensitivity

variable {X : Type*} [MetricSpace X]

private lemma exists_levelSet_of_distSup_charFuzzy (f : C(X, X)) {K : NonemptyCompacts X}
    {v : NormalFuzzySet X} {n : ℕ} {ε δ' : ℝ}
    (hd : distSup (charFuzzy K) v < δ')
    (hgt : ε < distSup (charFuzzy ((⇑(hyperMap f))^[n] K)) ((zadehMap f)^[n] v)) :
    ∃ α : unitInterval,
      dist K (v.levelSet α) < δ' ∧
        ε < dist ((⇑(hyperMap f))^[n] K) ((⇑(hyperMap f))^[n] (v.levelSet α)) := by
  rw [distSup_charFuzzy_eq_max] at hgt
  rcases lt_max_iff.mp hgt with h0 | h1
  · refine ⟨0, ?_, by simpa [levelSet_iterate_zadehMap] using h0⟩
    exact (by simpa using dist_levelSet_le_distSup (charFuzzy K) v 0 :
      dist K (v.levelSet 0) ≤ distSup (charFuzzy K) v).trans_lt hd
  · refine ⟨1, ?_, by simpa [levelSet_iterate_zadehMap] using h1⟩
    exact (by simpa using dist_levelSet_le_distSup (charFuzzy K) v 1 :
      dist K (v.levelSet 1) ≤ distSup (charFuzzy K) v).trans_lt hd

private lemma exists_levelSet_of_distSkorokhod_charFuzzy (f : C(X, X)) {K : NonemptyCompacts X}
    {v : NormalFuzzySet X} {n : ℕ} {ε δ' : ℝ}
    (hd : distSkorokhod (charFuzzy K) v < δ')
    (hgt : ε < distSkorokhod (charFuzzy ((⇑(hyperMap f))^[n] K)) ((zadehMap f)^[n] v)) :
    ∃ α : unitInterval,
      dist K (v.levelSet α) < δ' ∧
        ε < dist ((⇑(hyperMap f))^[n] K) ((⇑(hyperMap f))^[n] (v.levelSet α)) := by
  rw [distSkorokhod_charFuzzy_eq_max, ← distSup_charFuzzy_eq_max] at hd hgt
  exact exists_levelSet_of_distSup_charFuzzy f hd hgt

private lemma exists_levelSet_of_distSendograph_charFuzzy (f : C(X, X)) {K : NonemptyCompacts X}
    {v : NormalFuzzySet X} {n : ℕ} {ε δ' : ℝ} (hε₀ : 0 < ε) (hε_le : ε ≤ 1 / 3)
    (hδ'_le : δ' ≤ ε) (hd : distSendograph (charFuzzy K) v < δ')
    (hgt : ε < distSendograph (charFuzzy ((⇑(hyperMap f))^[n] K)) ((zadehMap f)^[n] v)) :
    ∃ α : unitInterval,
      dist K (v.levelSet α) < δ' ∧
        ε < dist ((⇑(hyperMap f))^[n] K) ((⇑(hyperMap f))^[n] (v.levelSet α)) := by
  obtain ⟨α, hα_le, hsep⟩ := exists_levelSet_gt_of_lt_min_distSendograph_charFuzzy hε₀
    (lt_min hgt (by linarith))
  refine ⟨α, ?_, by simpa [levelSet_iterate_zadehMap] using hsep⟩
  exact (dist_levelSet_le_distSendograph_charFuzzy (by linarith) α (by linarith)).trans_lt hd

private lemma exists_levelSet_of_distEndograph_charFuzzy (f : C(X, X)) {K : NonemptyCompacts X}
    {v : NormalFuzzySet X} {n : ℕ} {ε δ' : ℝ} (hε₀ : 0 < ε) (hε_le : ε ≤ 1 / 3)
    (hδ'_le : δ' ≤ ε) (hd : distEndograph (charFuzzy K) v < δ')
    (hgt : ε < distEndograph (charFuzzy ((⇑(hyperMap f))^[n] K)) ((zadehMap f)^[n] v)) :
    ∃ α : unitInterval,
      dist K (v.levelSet α) < δ' ∧
        ε < dist ((⇑(hyperMap f))^[n] K) ((⇑(hyperMap f))^[n] (v.levelSet α)) := by
  obtain ⟨α, hα₁, hα₂, hsep⟩ := exists_levelSet_gt_of_lt_min_distEndograph_charFuzzy hε₀
    (lt_min hgt (by linarith))
  refine ⟨α, ?_, by simpa [levelSet_iterate_zadehMap] using hsep⟩
  exact (dist_levelSet_le_distEndograph_charFuzzy (by linarith) α (by linarith)
    (by linarith)).trans_lt hd

private lemma isSensitive_hyperMap_of_charFuzzy_step {Z : Type*} [MetricSpace Z] (f : C(X, X))
    (e : NormalFuzzySet X ≃ Z) {g : Z → Z}
    (hiter : ∀ (n : ℕ) (u : NormalFuzzySet X), g^[n] (e u) = e ((zadehMap f)^[n] u))
    (hstep : ∀ {K : NonemptyCompacts X} {v : NormalFuzzySet X} {n : ℕ} {ε δ' : ℝ},
      0 < ε → ε ≤ 1 / 3 → δ' ≤ ε →
      dist (e (charFuzzy K)) (e v) < δ' →
      ε < dist (e (charFuzzy ((⇑(hyperMap f))^[n] K))) (e ((zadehMap f)^[n] v)) →
      ∃ α : unitInterval, dist K (v.levelSet α) < δ' ∧
        ε < dist ((⇑(hyperMap f))^[n] K) ((⇑(hyperMap f))^[n] (v.levelSet α)))
    (hsens : IsSensitive g) : IsSensitive (hyperMap f) := by
  obtain ⟨ε₀, hε₀⟩ := hsens
  let ε : ℝ := min ε₀ (1 / 3)
  have hε_pos : 0 < ε := lt_min hε₀.1 (by norm_num)
  have hw : IsSensitiveWith g ε := hε₀.mono hε_pos (min_le_left _ _)
  refine ⟨ε, hε_pos, fun K δ hδ ↦ ?_⟩
  obtain ⟨z, n, hn, hd, hgt⟩ := hw.2 (e (charFuzzy K)) (min δ ε) (lt_min hδ hε_pos)
  let v : NormalFuzzySet X := e.symm z
  have hz : z = e v := (e.apply_symm_apply z).symm
  rw [hz] at hd hgt
  rw [hiter n (charFuzzy K), hiter n v, iterate_zadehMap_charFuzzy] at hgt
  obtain ⟨α, hdα, hsep⟩ := hstep hε_pos (min_le_right _ _) (min_le_right _ _) hd hgt
  exact ⟨v.levelSet α, n, hn, hdα.trans_le (min_le_left _ _), hsep⟩

private lemma isStronglySensitive_hyperMap_of_charFuzzy_step {Z : Type*} [MetricSpace Z]
    (f : C(X, X)) (e : NormalFuzzySet X ≃ Z) {g : Z → Z}
    (hiter : ∀ (n : ℕ) (u : NormalFuzzySet X), g^[n] (e u) = e ((zadehMap f)^[n] u))
    (hstep : ∀ {K : NonemptyCompacts X} {v : NormalFuzzySet X} {n : ℕ} {ε δ' : ℝ},
      0 < ε → ε ≤ 1 / 3 → δ' ≤ ε →
      dist (e (charFuzzy K)) (e v) < δ' →
      ε < dist (e (charFuzzy ((⇑(hyperMap f))^[n] K))) (e ((zadehMap f)^[n] v)) →
      ∃ α : unitInterval, dist K (v.levelSet α) < δ' ∧
        ε < dist ((⇑(hyperMap f))^[n] K) ((⇑(hyperMap f))^[n] (v.levelSet α)))
    (hstrong : IsStronglySensitive g) : IsStronglySensitive (hyperMap f) := by
  obtain ⟨ε₀, hε₀⟩ := hstrong
  let ε : ℝ := min ε₀ (1 / 3)
  have hε_pos : 0 < ε := lt_min hε₀.1 (by norm_num)
  have hw : IsStronglySensitiveWith g ε := hε₀.mono hε_pos (min_le_left _ _)
  refine ⟨ε, hε_pos, fun K δ hδ ↦ ?_⟩
  obtain ⟨n₀, hn₀, hall⟩ := hw.2 (e (charFuzzy K)) (min δ ε) (lt_min hδ hε_pos)
  refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
  obtain ⟨z, hd, hgt⟩ := hall n hn
  let v : NormalFuzzySet X := e.symm z
  have hz : z = e v := (e.apply_symm_apply z).symm
  rw [hz] at hd hgt
  rw [hiter n (charFuzzy K), hiter n v, iterate_zadehMap_charFuzzy] at hgt
  obtain ⟨α, hdα, hsep⟩ := hstep hε_pos (min_le_right _ _) (min_le_right _ _) hd hgt
  exact ⟨v.levelSet α, hdα.trans_le (min_le_left _ _), hsep⟩

/-- If any of the four fuzzy dynamical systems $(\mathcal{F}_\infty(X), \widehat{f})$,
$(\mathcal{F}_0(X), \widehat{f})$, $(\mathcal{F}_S(X), \widehat{f})$, or
$(\mathcal{F}_E(X), \widehat{f})$ is sensitive, then the compact hyperspace system
$(\mathcal{K}(X), \overline{f})$ is sensitive. -/
theorem isSensitive_hyperMap_of_fuzzy (f : C(X, X))
    (h : IsSensitive (zadehSup f) ∨ IsSensitive (zadehSkorokhod f) ∨
      IsSensitive (zadehSendograph f) ∨ IsSensitive (zadehEndograph f)) :
    IsSensitive (hyperMap f) := by
  rcases h with hSup | hSko | hSen | hEnd
  · exact isSensitive_hyperMap_of_charFuzzy_step f FuzzySup.equivFuzzy
      (fun n u ↦ by simp) (fun _ _ _ hd hgt ↦ exists_levelSet_of_distSup_charFuzzy f hd hgt) hSup
  · exact isSensitive_hyperMap_of_charFuzzy_step f FuzzySkorokhod.equivFuzzy
      (fun n u ↦ by simp)
      (fun _ _ _ hd hgt ↦ exists_levelSet_of_distSkorokhod_charFuzzy f hd hgt) hSko
  · exact isSensitive_hyperMap_of_charFuzzy_step f FuzzySendograph.equivFuzzy
      (fun n u ↦ by simp)
      (fun hε₀ hε_le hδ' hd hgt ↦ exists_levelSet_of_distSendograph_charFuzzy f hε₀ hε_le hδ' hd
        hgt) hSen
  · exact isSensitive_hyperMap_of_charFuzzy_step f FuzzyEndograph.equivFuzzy
      (fun n u ↦ by simp)
      (fun hε₀ hε_le hδ' hd hgt ↦ exists_levelSet_of_distEndograph_charFuzzy f hε₀ hε_le hδ' hd
        hgt) hEnd

/-- If any of the four fuzzy dynamical systems $(\mathcal{F}_\infty(X), \widehat{f})$,
$(\mathcal{F}_0(X), \widehat{f})$, $(\mathcal{F}_S(X), \widehat{f})$, or
$(\mathcal{F}_E(X), \widehat{f})$ is strongly sensitive, then the compact hyperspace system
$(\mathcal{K}(X), \overline{f})$ is strongly sensitive. -/
theorem isStronglySensitive_hyperMap_of_fuzzy (f : C(X, X))
    (h : IsStronglySensitive (zadehSup f) ∨ IsStronglySensitive (zadehSkorokhod f) ∨
      IsStronglySensitive (zadehSendograph f) ∨ IsStronglySensitive (zadehEndograph f)) :
    IsStronglySensitive (hyperMap f) := by
  rcases h with hSup | hSko | hSen | hEnd
  · exact isStronglySensitive_hyperMap_of_charFuzzy_step f FuzzySup.equivFuzzy
      (fun n u ↦ by simp)
      (fun _ _ _ hd hgt ↦ exists_levelSet_of_distSup_charFuzzy f hd hgt) hSup
  · exact isStronglySensitive_hyperMap_of_charFuzzy_step f FuzzySkorokhod.equivFuzzy
      (fun n u ↦ by simp)
      (fun _ _ _ hd hgt ↦ exists_levelSet_of_distSkorokhod_charFuzzy f hd hgt) hSko
  · exact isStronglySensitive_hyperMap_of_charFuzzy_step f FuzzySendograph.equivFuzzy
      (fun n u ↦ by simp)
      (fun hε₀ hε_le hδ' hd hgt ↦ exists_levelSet_of_distSendograph_charFuzzy f hε₀ hε_le hδ' hd
        hgt) hSen
  · exact isStronglySensitive_hyperMap_of_charFuzzy_step f FuzzyEndograph.equivFuzzy
      (fun n u ↦ by simp)
      (fun hε₀ hε_le hδ' hd hgt ↦ exists_levelSet_of_distEndograph_charFuzzy f hε₀ hε_le hδ' hd
        hgt) hEnd

private lemma exists_subset_nonemptyCompacts_dist_le {A K₁ L : NonemptyCompacts X}
    (hsub : (A : Set X) ⊆ K₁) {r η : ℝ} (hr : 0 ≤ r) (hd : dist K₁ L ≤ r) (hη : 0 < η) :
    ∃ F : NonemptyCompacts X, (F : Set X) ⊆ L ∧ dist A F ≤ r + η := by
  classical
  obtain ⟨T, hTcov⟩ := A.isCompact.elim_finite_subcover
    (fun a : A ↦ Metric.ball (a : X) η) (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self hη⟩)
  have hT_ne : T.Nonempty := by
    rcases A.nonempty with ⟨z₀, hz₀⟩
    rcases Set.mem_iUnion₂.mp (hTcov hz₀) with ⟨a, haT, -⟩; exact ⟨a, haT⟩
  obtain ⟨hK₁L, -⟩ := (dist_nonemptyCompacts_le_iff K₁ L hr).mp hd
  choose b hbL hdist_b using fun a : A ↦ hK₁L (hsub a.2)
  let F : NonemptyCompacts X := T.sup' hT_ne fun a ↦ singletonCompact (b a)
  refine ⟨F, ?_, (dist_nonemptyCompacts_le_iff A F (by positivity)).mpr ⟨fun z hz ↦ ?_, ?_⟩⟩
  · rw [coe_finset_sup'_nonemptyCompacts]
    rintro _ hx; rcases Set.mem_iUnion₂.mp hx with ⟨a, -, hba⟩
    rw [coe_singletonCompact, Set.mem_singleton_iff] at hba; exact hba ▸ hbL a
  · rcases Set.mem_iUnion₂.mp (hTcov hz) with ⟨a, haT, hza⟩
    refine ⟨b a, ?_, by linarith [dist_triangle z a.1 (b a), Metric.mem_ball.mp hza, hdist_b a]⟩
    rw [coe_finset_sup'_nonemptyCompacts]
    exact Set.mem_biUnion haT rfl
  · rw [coe_finset_sup'_nonemptyCompacts]
    rintro _ hy; rcases Set.mem_iUnion₂.mp hy with ⟨a, -, rfl⟩
    exact ⟨a.1, a.2, by linarith [dist_comm (b a) a.1, hdist_b a]⟩

private lemma exists_distSup_lt_and_distSendograph_iterate_gt_of_hyperMap (f : C(X, X))
    (u : NormalFuzzySet X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₁ : NonemptyCompacts X, ∀ {L : NonemptyCompacts X} {ε : ℝ} {n : ℕ},
      dist K₁ L < δ / 3 →
      ε < dist ((⇑(hyperMap f))^[n] K₁) ((⇑(hyperMap f))^[n] L) →
      ∃ u' v' : NormalFuzzySet X,
        distSup u u' < δ ∧ distSup u v' < δ ∧
        ε < distSendograph ((zadehMap f)^[n] u') ((zadehMap f)^[n] v') := by
  classical
  obtain ⟨N, hN, α, hmono, hα0, hαlast, hd0, hstep⟩ :=
    exists_strictMono_levelSet_partition u (by positivity : 0 < δ / 3)
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hlast_succ : (fun j : Fin (M + 1) ↦ α j.succ) (Fin.last M) = 1 := by
    simpa [Fin.succ_last] using hαlast
  let Ku : Fin (M + 1) → NonemptyCompacts X := fun j ↦ u.levelSet (α j.succ)
  have hKu_anti : Antitone Ku :=
    fun _ _ h ↦ u.levelSet_antitone (hmono.monotone (Fin.succ_le_succ_iff.mpr h))
  let u' : NormalFuzzySet X := stepFuzzy Ku (fun j ↦ α j.succ) hlast_succ
  have hu'_le : distSup u u' ≤ δ / 3 := by
    have h := distSup_stepFuzzy_succ_le_of_partition u hmono hα0 hαlast hlast_succ
      (r₁ := δ / 3) (r₂ := 0) hd0.le
      (fun l β hlβ hβl ↦ (hstep l β hlβ hβl).le) Ku (fun j ↦ by simp [Ku])
    linarith
  have hu'_lvl0 : u'.levelSet 0 = Ku 0 :=
    (levelSet_stepFuzzy_succ_zero_eq_sup' Ku hmono hα0 hlast_succ).trans
      (finset_sup'_filter_ge_of_antitone Ku hKu_anti 0)
  refine ⟨Ku 0, fun {L ε n} hdKL hgt ↦ ?_⟩
  choose F hFL hdF using fun j : Fin (M + 1) ↦
    exists_subset_nonemptyCompacts_dist_le (hKu_anti (Fin.zero_le j)) dist_nonneg le_rfl
      (L := L) (η := δ / 6) (by positivity)
  let Lraw : Fin (M + 1) → NonemptyCompacts X := fun j ↦ if j = 0 then L else F j
  let v' : NormalFuzzySet X := stepFuzzy Lraw (fun j ↦ α j.succ) hlast_succ
  have hdu'v' : distSup u' v' ≤ dist (Ku 0) L + δ / 6 :=
    distSup_stepFuzzy_succ_le hmono hα0 hαlast hlast_succ Ku Lraw fun j ↦ by
      dsimp only [Lraw]; split_ifs with hj
      · subst hj; linarith
      · exact hdF j
  have hv'_lvl0 : v'.levelSet 0 = L := by
    apply SetLike.ext'
    rw [levelSet_stepFuzzy_succ_zero_eq_sup' Lraw hmono hα0 hlast_succ,
      coe_finset_sup'_nonemptyCompacts]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun j _ ↦ ?_) fun z hz ↦
      Set.mem_biUnion (x := (0 : Fin (M + 1)))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, le_rfl⟩) (by simpa [Lraw] using hz)
    dsimp only [Lraw]; split_ifs
    · exact Subset.rfl
    · exact hFL j
  refine ⟨u', v', by linarith, by linarith [distSup_triangle u u' v'], ?_⟩
  refine hgt.trans_le ?_
  rw [← hu'_lvl0, ← hv'_lvl0, ← levelSet_iterate_zadehMap, ← levelSet_iterate_zadehMap]
  exact dist_levelSet_zero_le_distSendograph _ _

private lemma isSensitiveWith_of_hyperMap_sandwich {Z : Type*} [MetricSpace Z] (f : C(X, X))
    (e : NormalFuzzySet X ≃ Z) {g : Z → Z}
    (hiter : ∀ (n : ℕ) (u : NormalFuzzySet X), g^[n] (e u) = e ((zadehMap f)^[n] u))
    (hlow : ∀ u v : NormalFuzzySet X, distSendograph u v ≤ dist (e u) (e v))
    (hhigh : ∀ u v : NormalFuzzySet X, dist (e u) (e v) ≤ distSup u v)
    {ε : ℝ} (h : IsSensitiveWith (hyperMap f) ε) : IsSensitiveWith g (ε / 2) := by
  refine ⟨half_pos h.1, fun z δ hδ ↦ ?_⟩
  let u : NormalFuzzySet X := e.symm z
  have hz : z = e u := (e.apply_symm_apply z).symm
  obtain ⟨K₁, hlift⟩ := exists_distSup_lt_and_distSendograph_iterate_gt_of_hyperMap f u hδ
  obtain ⟨L, n, hn, hdKL, hgt⟩ := h.2 K₁ (δ / 3) (by positivity)
  obtain ⟨u', v', hdu', hdv', hsep⟩ := hlift hdKL hgt
  have hsepZ : ε < dist (g^[n] (e u')) (g^[n] (e v')) := by
    rw [hiter n u', hiter n v']; exact hsep.trans_le (hlow _ _)
  have htri := dist_triangle (g^[n] (e u')) (g^[n] z) (g^[n] (e v'))
  rw [dist_comm (g^[n] (e u')) (g^[n] z)] at htri
  by_cases h1 : ε / 2 < dist (g^[n] z) (g^[n] (e u'))
  · exact ⟨e u', n, hn, by rw [hz]; exact (hhigh u u').trans_lt hdu', h1⟩
  · exact ⟨e v', n, hn, by rw [hz]; exact (hhigh u v').trans_lt hdv', by linarith⟩

private lemma isStronglySensitiveWith_of_hyperMap_sandwich {Z : Type*} [MetricSpace Z]
    (f : C(X, X)) (e : NormalFuzzySet X ≃ Z) {g : Z → Z}
    (hiter : ∀ (n : ℕ) (u : NormalFuzzySet X), g^[n] (e u) = e ((zadehMap f)^[n] u))
    (hlow : ∀ u v : NormalFuzzySet X, distSendograph u v ≤ dist (e u) (e v))
    (hhigh : ∀ u v : NormalFuzzySet X, dist (e u) (e v) ≤ distSup u v)
    {ε : ℝ} (h : IsStronglySensitiveWith (hyperMap f) ε) : IsStronglySensitiveWith g (ε / 2) := by
  refine ⟨half_pos h.1, fun z δ hδ ↦ ?_⟩
  let u : NormalFuzzySet X := e.symm z
  have hz : z = e u := (e.apply_symm_apply z).symm
  obtain ⟨K₁, hlift⟩ := exists_distSup_lt_and_distSendograph_iterate_gt_of_hyperMap f u hδ
  obtain ⟨n₀, hn₀, hall⟩ := h.2 K₁ (δ / 3) (by positivity)
  refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
  obtain ⟨L, hdKL, hgt⟩ := hall n hn
  obtain ⟨u', v', hdu', hdv', hsep⟩ := hlift hdKL hgt
  have hsepZ : ε < dist (g^[n] (e u')) (g^[n] (e v')) := by
    rw [hiter n u', hiter n v']; exact hsep.trans_le (hlow _ _)
  have htri := dist_triangle (g^[n] (e u')) (g^[n] z) (g^[n] (e v'))
  rw [dist_comm (g^[n] (e u')) (g^[n] z)] at htri
  by_cases h1 : ε / 2 < dist (g^[n] z) (g^[n] (e u'))
  · exact ⟨e u', by rw [hz]; exact (hhigh u u').trans_lt hdu', h1⟩
  · exact ⟨e v', by rw [hz]; exact (hhigh u v').trans_lt hdv', by linarith⟩

/-- If the compact hyperspace system $(\mathcal{K}(X), \overline{f})$ is sensitive, then the three
fuzzy extensions $(\mathcal{F}_\infty(X), \widehat{f})$, $(\mathcal{F}_0(X), \widehat{f})$, and
$(\mathcal{F}_S(X), \widehat{f})$ are all sensitive. -/
theorem isSensitive_fuzzy_of_hyperMap (f : C(X, X)) (h : IsSensitive (hyperMap f)) :
    IsSensitive (zadehSup f) ∧ IsSensitive (zadehSkorokhod f) ∧
      IsSensitive (zadehSendograph f) := by
  obtain ⟨ε, hε⟩ := h
  exact ⟨⟨ε / 2, isSensitiveWith_of_hyperMap_sandwich f FuzzySup.equivFuzzy
      (fun n u ↦ by simp)
      (fun u v ↦ (distSendograph_le_distSkorokhod u v).trans (distSkorokhod_le_distSup u v))
      (fun _ _ ↦ le_rfl) hε⟩,
    ⟨ε / 2, isSensitiveWith_of_hyperMap_sandwich f FuzzySkorokhod.equivFuzzy
      (fun n u ↦ by simp) distSendograph_le_distSkorokhod distSkorokhod_le_distSup hε⟩,
    ⟨ε / 2, isSensitiveWith_of_hyperMap_sandwich f FuzzySendograph.equivFuzzy
      (fun n u ↦ by simp) (fun _ _ ↦ le_rfl)
      (fun u v ↦ (distSendograph_le_distSkorokhod u v).trans (distSkorokhod_le_distSup u v)) hε⟩⟩

/-- If the compact hyperspace system $(\mathcal{K}(X), \overline{f})$ is strongly sensitive, then
the three fuzzy extensions $(\mathcal{F}_\infty(X), \widehat{f})$,
$(\mathcal{F}_0(X), \widehat{f})$, and $(\mathcal{F}_S(X), \widehat{f})$ are all strongly
sensitive. -/
theorem isStronglySensitive_fuzzy_of_hyperMap (f : C(X, X))
    (h : IsStronglySensitive (hyperMap f)) :
    IsStronglySensitive (zadehSup f) ∧ IsStronglySensitive (zadehSkorokhod f) ∧
      IsStronglySensitive (zadehSendograph f) := by
  obtain ⟨ε, hε⟩ := h
  exact ⟨⟨ε / 2, isStronglySensitiveWith_of_hyperMap_sandwich f FuzzySup.equivFuzzy
      (fun n u ↦ by simp)
      (fun u v ↦ (distSendograph_le_distSkorokhod u v).trans (distSkorokhod_le_distSup u v))
      (fun _ _ ↦ le_rfl) hε⟩,
    ⟨ε / 2, isStronglySensitiveWith_of_hyperMap_sandwich f FuzzySkorokhod.equivFuzzy
      (fun n u ↦ by simp) distSendograph_le_distSkorokhod distSkorokhod_le_distSup hε⟩,
    ⟨ε / 2, isStronglySensitiveWith_of_hyperMap_sandwich f FuzzySendograph.equivFuzzy
      (fun n u ↦ by simp) (fun _ _ ↦ le_rfl)
      (fun u v ↦ (distSendograph_le_distSkorokhod u v).trans (distSkorokhod_le_distSup u v)) hε⟩⟩

/-- Five-way equivalence between collective sensitivity of $f : C(X, X)$ and sensitivity of
$\overline{f}$, $\widehat{f}$ on $\mathcal{F}_\infty(X)$, $\widehat{f}$ on $\mathcal{F}_0(X)$, and
$\widehat{f}$ on $\mathcal{F}_S(X)$. -/
theorem isSensitive_fuzzy_tfae (f : C(X, X)) :
    List.TFAE [IsCollectivelySensitive f, IsSensitive (hyperMap f), IsSensitive (zadehSup f),
      IsSensitive (zadehSkorokhod f), IsSensitive (zadehSendograph f)] := by
  refine List.tfae_of_forall (b := IsSensitive (hyperMap f)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (isSensitive_hyperMap_iff_isCollectivelySensitive f).symm
  · exact Iff.rfl
  · exact ⟨fun h ↦ isSensitive_hyperMap_of_fuzzy f (Or.inl h),
      fun h ↦ (isSensitive_fuzzy_of_hyperMap f h).1⟩
  · exact ⟨fun h ↦ isSensitive_hyperMap_of_fuzzy f (Or.inr (Or.inl h)),
      fun h ↦ (isSensitive_fuzzy_of_hyperMap f h).2.1⟩
  · exact ⟨fun h ↦ isSensitive_hyperMap_of_fuzzy f (Or.inr (Or.inr (Or.inl h))),
      fun h ↦ (isSensitive_fuzzy_of_hyperMap f h).2.2⟩

/-- Descent of sensitivity and strong sensitivity from the compact hyperspace system
$(\mathcal{K}(X), \overline{f})$ to the base dynamical system $(X, f)$. -/
theorem isSensitive_and_isStronglySensitive_of_hyperMap (f : C(X, X)) :
    (IsSensitive (hyperMap f) → IsSensitive f) ∧
      (IsStronglySensitive (hyperMap f) → IsStronglySensitive f) :=
  ⟨IsSensitive.of_hyperMap f, (isStronglySensitive_hyperMap_iff f).mp⟩

/-- Five-way equivalence between strong sensitivity of $f : C(X, X)$, $\overline{f}$ on
$\mathcal{K}(X)$, $\widehat{f}$ on $\mathcal{F}_\infty(X)$, $\widehat{f}$ on $\mathcal{F}_0(X)$,
and $\widehat{f}$ on $\mathcal{F}_S(X)$. -/
theorem isStronglySensitive_fuzzy_tfae (f : C(X, X)) :
    List.TFAE [IsStronglySensitive f, IsStronglySensitive (hyperMap f),
      IsStronglySensitive (zadehSup f), IsStronglySensitive (zadehSkorokhod f),
      IsStronglySensitive (zadehSendograph f)] := by
  refine List.tfae_of_forall (b := IsStronglySensitive (hyperMap f)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (isStronglySensitive_hyperMap_iff f).symm
  · exact Iff.rfl
  · exact ⟨fun h ↦ isStronglySensitive_hyperMap_of_fuzzy f (Or.inl h),
      fun h ↦ (isStronglySensitive_fuzzy_of_hyperMap f h).1⟩
  · exact ⟨fun h ↦ isStronglySensitive_hyperMap_of_fuzzy f (Or.inr (Or.inl h)),
      fun h ↦ (isStronglySensitive_fuzzy_of_hyperMap f h).2.1⟩
  · exact ⟨fun h ↦ isStronglySensitive_hyperMap_of_fuzzy f (Or.inr (Or.inr (Or.inl h))),
      fun h ↦ (isStronglySensitive_fuzzy_of_hyperMap f h).2.2⟩

/-- Descent of both sensitivity and strong sensitivity from the endograph fuzzy dynamical system
$(\mathcal{F}_E(X), \widehat{f})$ to $(\mathcal{K}(X), \overline{f})$. -/
theorem isSensitive_and_isStronglySensitive_hyperMap_of_zadehEndograph (f : C(X, X)) :
    (IsSensitive (zadehEndograph f) → IsSensitive (hyperMap f)) ∧
      (IsStronglySensitive (zadehEndograph f) → IsStronglySensitive (hyperMap f)) :=
  ⟨fun h ↦ isSensitive_hyperMap_of_fuzzy f (Or.inr (Or.inr (Or.inr h))),
    fun h ↦ isStronglySensitive_hyperMap_of_fuzzy f (Or.inr (Or.inr (Or.inr h)))⟩

end Sensitivity

section OpenProblems

universe u

/-- Open problem asking whether strong sensitivity of any continuous self-map $f : C(X, X)$ on a
metric space $X$ implies strong sensitivity of its endograph Zadeh extension
$\widehat{f} : \mathcal{F}_E(X) \to \mathcal{F}_E(X)$ (Jardón and Sánchez, *Iran. J. Fuzzy Syst.*
18(4) (2021), 69–78; Álvarez and López-Martínez, *Inf. Sci.* 749 (2026), 123527). -/
def OpenProblemStrongSensitivityEndograph : Prop :=
  ∀ (X : Type u) [MetricSpace X] (f : C(X, X)),
    IsStronglySensitive f → IsStronglySensitive (zadehEndograph f)

lemma openProblemStrongSensitivityEndograph_def :
    OpenProblemStrongSensitivityEndograph.{u} =
      ∀ (X : Type u) [MetricSpace X] (f : C(X, X)),
        IsStronglySensitive f → IsStronglySensitive (zadehEndograph f) := rfl

@[simp, grind =] lemma openProblemStrongSensitivityEndograph_iff :
    OpenProblemStrongSensitivityEndograph.{u} ↔
      ∀ (X : Type u) [MetricSpace X] (f : C(X, X)),
        IsStronglySensitive f → IsStronglySensitive (zadehEndograph f) := Iff.rfl

/-- Open problem asking whether sensitivity of the compact hyperextension $\overline{f}$ on
$\mathcal{K}(X)$ for any continuous self-map $f : C(X, X)$ on a metric space $X$ implies sensitivity
of its endograph Zadeh extension $\widehat{f} : \mathcal{F}_E(X) \to \mathcal{F}_E(X)$ (Jardón and
Sánchez, *Iran. J. Fuzzy Syst.* 18(4) (2021), 69–78; Álvarez and López-Martínez, *Inf. Sci.* 749
(2026), 123527). -/
def OpenProblemSensitivityEndograph : Prop :=
  ∀ (X : Type u) [MetricSpace X] (f : C(X, X)),
    IsSensitive (hyperMap f) → IsSensitive (zadehEndograph f)

lemma openProblemSensitivityEndograph_def :
    OpenProblemSensitivityEndograph.{u} =
      ∀ (X : Type u) [MetricSpace X] (f : C(X, X)),
        IsSensitive (hyperMap f) → IsSensitive (zadehEndograph f) := rfl

@[simp, grind =] lemma openProblemSensitivityEndograph_iff :
    OpenProblemSensitivityEndograph.{u} ↔
      ∀ (X : Type u) [MetricSpace X] (f : C(X, X)),
        IsSensitive (hyperMap f) → IsSensitive (zadehEndograph f) := Iff.rfl

/-- Open problem asking whether a dense proximal relation for the endograph Zadeh extension
$\widehat{f} : \mathcal{F}_E(X) \to \mathcal{F}_E(X)$ of a continuous self-map $f : C(X, X)$ on a
metric space $X$ implies a dense proximal relation for $(\mathcal{K}(X), \overline{f})$ (Álvarez
and López-Martínez, *Inf. Sci.* 749 (2026), 123527). -/
def OpenProblemDenseProximalEndograph : Prop :=
  ∀ (X : Type u) [MetricSpace X] (f : C(X, X)),
    HasDenseProximalRelation (zadehEndograph f) → HasDenseProximalRelation (hyperMap f)

lemma openProblemDenseProximalEndograph_def :
    OpenProblemDenseProximalEndograph.{u} =
      ∀ (X : Type u) [MetricSpace X] (f : C(X, X)),
        HasDenseProximalRelation (zadehEndograph f) → HasDenseProximalRelation (hyperMap f) := rfl

@[simp, grind =] lemma openProblemDenseProximalEndograph_iff :
    OpenProblemDenseProximalEndograph.{u} ↔
      ∀ (X : Type u) [MetricSpace X] (f : C(X, X)),
        HasDenseProximalRelation (zadehEndograph f) → HasDenseProximalRelation (hyperMap f) :=
  Iff.rfl

/-- Assuming `OpenProblemStrongSensitivityEndograph`, strong sensitivity is equivalent across $(X,
f)$, $(\mathcal{K}(X), \overline{f})$, $(\mathcal{F}_\infty(X), \widehat{f})$,
$(\mathcal{F}_0(X), \widehat{f})$, $(\mathcal{F}_S(X), \widehat{f})$, and
$(\mathcal{F}_E(X), \widehat{f})$. -/
theorem isStronglySensitive_fuzzy_endograph_tfae_of_openProblem
    (hOpen : OpenProblemStrongSensitivityEndograph.{u}) {X : Type u} [MetricSpace X]
    (f : C(X, X)) :
    List.TFAE [IsStronglySensitive f, IsStronglySensitive (hyperMap f),
      IsStronglySensitive (zadehSup f), IsStronglySensitive (zadehSkorokhod f),
      IsStronglySensitive (zadehSendograph f), IsStronglySensitive (zadehEndograph f)] := by
  have h5 := isStronglySensitive_fuzzy_tfae f
  refine List.tfae_of_forall (b := IsStronglySensitive (hyperMap f)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h5.out 1 2
  · exact Iff.rfl
  · exact h5.out 3 2
  · exact h5.out 4 2
  · exact h5.out 5 2
  · exact ⟨(isSensitive_and_isStronglySensitive_hyperMap_of_zadehEndograph f).2,
      fun h ↦ hOpen X f ((isStronglySensitive_hyperMap_iff f).mp h)⟩

/-- Assuming `OpenProblemSensitivityEndograph`, collective sensitivity of $(X, f)$ is equivalent to
sensitivity across $(\mathcal{K}(X), \overline{f})$, $(\mathcal{F}_\infty(X), \widehat{f})$,
$(\mathcal{F}_0(X), \widehat{f})$, $(\mathcal{F}_S(X), \widehat{f})$, and
$(\mathcal{F}_E(X), \widehat{f})$. -/
theorem isSensitive_fuzzy_endograph_tfae_of_openProblem
    (hOpen : OpenProblemSensitivityEndograph.{u}) {X : Type u} [MetricSpace X] (f : C(X, X)) :
    List.TFAE [IsCollectivelySensitive f, IsSensitive (hyperMap f), IsSensitive (zadehSup f),
      IsSensitive (zadehSkorokhod f), IsSensitive (zadehSendograph f),
      IsSensitive (zadehEndograph f)] := by
  have h5 := isSensitive_fuzzy_tfae f
  refine List.tfae_of_forall (b := IsSensitive (hyperMap f)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h5.out 1 2
  · exact Iff.rfl
  · exact h5.out 3 2
  · exact h5.out 4 2
  · exact h5.out 5 2
  · exact ⟨(isSensitive_and_isStronglySensitive_hyperMap_of_zadehEndograph f).1, hOpen X f⟩

/-- Assuming `OpenProblemDenseProximalEndograph`, a dense proximal relation for any of the four
fuzzy dynamical systems $(\mathcal{F}_\infty(X), \widehat{f})$,
$(\mathcal{F}_0(X), \widehat{f})$, $(\mathcal{F}_S(X), \widehat{f})$, or
$(\mathcal{F}_E(X), \widehat{f})$ implies a dense proximal relation for
$(\mathcal{K}(X), \overline{f})$. -/
theorem hasDenseProximalRelation_hyperMap_of_fuzzy_of_openProblem
    (hOpen : OpenProblemDenseProximalEndograph.{u}) {X : Type u} [MetricSpace X] (f : C(X, X))
    (h : HasDenseProximalRelation (zadehSup f) ∨ HasDenseProximalRelation (zadehSkorokhod f) ∨
      HasDenseProximalRelation (zadehSendograph f) ∨
      HasDenseProximalRelation (zadehEndograph f)) :
    HasDenseProximalRelation (hyperMap f) := by
  rcases h with hSup | hSko | hSen | hEnd
  · exact hasDenseProximalRelation_hyperMap_of_fuzzy f (Or.inl hSup)
  · exact hasDenseProximalRelation_hyperMap_of_fuzzy f (Or.inr (Or.inl hSko))
  · exact hasDenseProximalRelation_hyperMap_of_fuzzy f (Or.inr (Or.inr hSen))
  · exact hOpen X f hEnd

/-- Assuming `OpenProblemDenseProximalEndograph`, on any complete metric space $X$, Cantor-dense
Li-Yorke chaos for any of the four fuzzy systems $(\mathcal{F}_\infty(X), \widehat{f})$,
$(\mathcal{F}_0(X), \widehat{f})$, $(\mathcal{F}_S(X), \widehat{f})$, or
$(\mathcal{F}_E(X), \widehat{f})$ descends to Cantor-dense Li-Yorke chaos for
$(\mathcal{K}(X), \overline{f})$. -/
theorem isCantorDenseLiYorkeChaotic_hyperMap_of_fuzzy_of_openProblem
    (hOpen : OpenProblemDenseProximalEndograph.{u}) {X : Type u} [MetricSpace X] [CompleteSpace X]
    (f : C(X, X))
    (h : IsCantorDenseLiYorkeChaotic (zadehSup f) ∨
      IsCantorDenseLiYorkeChaotic (zadehSkorokhod f) ∨
      IsCantorDenseLiYorkeChaotic (zadehSendograph f) ∨
      IsCantorDenseLiYorkeChaotic (zadehEndograph f)) :
    IsCantorDenseLiYorkeChaotic (hyperMap f) := by
  rw [isCantorDenseLiYorkeChaotic_iff_hasDenseProximalRelation_and_isSensitive]
  rcases h with hSup | hSko | hSen | hEnd
  · obtain ⟨hpr, hs⟩ := hSup.hasDenseProximalRelation_and_isSensitive (zadehSup f)
    exact ⟨hasDenseProximalRelation_hyperMap_of_fuzzy_of_openProblem hOpen f (Or.inl hpr),
      isSensitive_hyperMap_of_fuzzy f (Or.inl hs)⟩
  · obtain ⟨hpr, hs⟩ := hSko.hasDenseProximalRelation_and_isSensitive (zadehSkorokhod f)
    exact ⟨hasDenseProximalRelation_hyperMap_of_fuzzy_of_openProblem hOpen f (Or.inr (Or.inl hpr)),
      isSensitive_hyperMap_of_fuzzy f (Or.inr (Or.inl hs))⟩
  · obtain ⟨hpr, hs⟩ := hSen.hasDenseProximalRelation_and_isSensitive (zadehSendograph f)
    exact ⟨hasDenseProximalRelation_hyperMap_of_fuzzy_of_openProblem hOpen f
        (Or.inr (Or.inr (Or.inl hpr))),
      isSensitive_hyperMap_of_fuzzy f (Or.inr (Or.inr (Or.inl hs)))⟩
  · obtain ⟨hpr, hs⟩ := hEnd.hasDenseProximalRelation_and_isSensitive (zadehEndograph f)
    exact ⟨hasDenseProximalRelation_hyperMap_of_fuzzy_of_openProblem hOpen f
        (Or.inr (Or.inr (Or.inr hpr))),
      isSensitive_hyperMap_of_fuzzy f (Or.inr (Or.inr (Or.inr hs)))⟩

end OpenProblems

end Papers.arxiv_2510_20240
