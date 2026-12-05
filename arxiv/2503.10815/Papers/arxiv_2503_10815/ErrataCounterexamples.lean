module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Set-valued metrics and generalized Hausdorff distances", arXiv:2503.10815
(2026-03-11), https://arxiv.org/abs/2503.10815. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2503_10815.GeometricDistances
public import Papers.arxiv_2503_10815.DoubleIntegralHausdorff

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Counterexamples for Source Statement Discrepancies

Compiling Lean 4 counterexamples on genuine carriers for the statement discrepancies documented in
`README.md#formalization-notes` for Earnest Akofor, *Set-valued metrics and generalized
Hausdorff distances* (`arXiv:2503.10815`, `2026-03-11`).

## Main declarations

- `erratum_intSvMetEx_union_not_strictly_monotone`: $(\mathcal{P}(\mathrm{Bool}), \subseteq, \cup)$
  fails `PartAlgAx5`.
- `erratum_hausDistDec_le_sup_not_antisymmetric`: $(\mathcal{P}^*(\mathbb{R}_+), \le_{\sup})$ fails
  antisymmetry on $\{0, 1\} \neq \{1\}$.
- `erratum_practSvMetEx1_grid_card_and_pseudometric`: $\{0/k, \dots, k/k\}^n$ has
  $(k + 1)^n$ points rather than $k^n$, and $d_m$ vanishes on distinct curves agreeing on the grid.
- `erratum_relHausDist1_asymmetric_and_empty_ti`: $d^R$ fails symmetry without
  $R(B, A) = R(A, B)^{-1}$ and fails necessity in `Definition UrbGhdTIC` when $R(A, B) = \emptyset$.
- `erratum_hdrRmk2_noncompact_empty_rel`: on a non-compact complete metric space, $R_H(A, B)$ can be
  empty, so $d^{R_H}(A, B) = 0 \neq d_H(A, B)$.
- `erratum_relHausDist2_claim_requires_directedness`: $d^{\mathcal{R}}$ fails the triangle
  inequality when $\mathcal{R}$ is not downward-directed.
- `erratum_relHausDist3_not_faithful_or_symmetric`: $d_S$ fails faithfulness on distinct sets with
  equal active projections and fails symmetry without $S(B, A) = S(A, B)^{-1}$.
- `erratum_avgHausDist_pair_weight_triangle`: pair-dependent weights
  $\rho_{fg} = \chi_{q(f) \cup q(g)} \rho$ fail faithfulness and violate the triangle inequality.
- `erratum_dIntHausDist_contradictory_conditions`: conditions `(i)`, `(ii)`, and `(v)` in
  `Example DIntHausDist` are jointly inconsistent whenever $|BCl_Y(X)| \ge 2$.
- `erratum_metVecSpDist_asymmetric_weights`: $(y, y')$-dependent weights $\alpha, \beta$ can break
  symmetry in `Example MetVecSpDist`.
-/

@[expose] public section

namespace Papers.arxiv_2503_10815

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal

private def singleCloseds {X : Type*} [PseudoMetricSpace X] [T1Space X] (x : X) :
    BoundedCloseds X :=
  ⟨{x}, isClosed_singleton, (Set.finite_singleton x).isBounded, ⟨x, rfl⟩⟩

private lemma coe_singleCloseds {X : Type*} [PseudoMetricSpace X] [T1Space X] (x : X) :
    (singleCloseds x : Set X) = {x} := rfl

private def pairCloseds {X : Type*} [PseudoMetricSpace X] [T1Space X] (x y : X) :
    BoundedCloseds X :=
  ⟨{x, y}, isClosed_singleton.union isClosed_singleton,
    ((Set.finite_singleton x).union (Set.finite_singleton y)).isBounded, ⟨x, by simp⟩⟩

private lemma coe_pairCloseds {X : Type*} [PseudoMetricSpace X] [T1Space X] (x y : X) :
    (pairCloseds x y : Set X) = {x, y} := rfl

private def HasTwoPts {X : Type*} (U : Set X) : Prop :=
  ∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ ≠ u₂

private lemma isIntersectionComplete_empty_of_two {X : Type*} {U V : Set X}
    (hU : HasTwoPts U) (hV : HasTwoPts V) :
    IsIntersectionComplete U V ∅ := by
  classical
  rcases hU with ⟨u₁, hu₁, u₂, hu₂, hu12⟩
  rcases hV with ⟨v₁, hv₁, v₂, hv₂, hv12⟩
  let S₁ : Set (X × X) :=
    (fun u ↦ (u, if u = u₁ then v₁ else v₂)) '' U ∪
    (fun v ↦ (if v = v₁ then u₁ else u₂, v)) '' V
  let S₂ : Set (X × X) :=
    (fun u ↦ (u, if u = u₁ then v₂ else v₁)) '' U ∪
    (fun v ↦ (if v = v₁ then u₂ else u₁, v)) '' V
  have hS₁ : IsCompleteRelation U V S₁ := by
    refine ⟨?_, ext fun x ↦ ?_, ext fun y ↦ ?_⟩
    · rintro _ (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
      · dsimp only; exact ⟨hu, by split_ifs <;> assumption⟩
      · dsimp only; exact ⟨by split_ifs <;> assumption, hv⟩
    · simp only [SetRel.mem_dom, S₁, Set.mem_union, Set.mem_image, Prod.mk.injEq]
      refine ⟨?_, fun hx ↦ ⟨_, Or.inl ⟨x, hx, rfl, rfl⟩⟩⟩
      rintro ⟨_, ⟨u, hu, rfl, _⟩ | ⟨v, hv, rfl, _⟩⟩
      · exact hu
      · split_ifs <;> assumption
    · simp only [SetRel.mem_cod, S₁, Set.mem_union, Set.mem_image, Prod.mk.injEq]
      refine ⟨?_, fun hy ↦ ⟨_, Or.inr ⟨y, hy, rfl, rfl⟩⟩⟩
      rintro ⟨_, ⟨u, hu, _, rfl⟩ | ⟨v, hv, _, rfl⟩⟩
      · split_ifs <;> assumption
      · exact hv
  have hS₂ : IsCompleteRelation U V S₂ := by
    refine ⟨?_, ext fun x ↦ ?_, ext fun y ↦ ?_⟩
    · rintro _ (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
      · dsimp only; exact ⟨hu, by split_ifs <;> assumption⟩
      · dsimp only; exact ⟨by split_ifs <;> assumption, hv⟩
    · simp only [SetRel.mem_dom, S₂, Set.mem_union, Set.mem_image, Prod.mk.injEq]
      refine ⟨?_, fun hx ↦ ⟨_, Or.inl ⟨x, hx, rfl, rfl⟩⟩⟩
      rintro ⟨_, ⟨u, hu, rfl, _⟩ | ⟨v, hv, rfl, _⟩⟩
      · exact hu
      · split_ifs <;> assumption
    · simp only [SetRel.mem_cod, S₂, Set.mem_union, Set.mem_image, Prod.mk.injEq]
      refine ⟨?_, fun hy ↦ ⟨_, Or.inr ⟨y, hy, rfl, rfl⟩⟩⟩
      rintro ⟨_, ⟨u, hu, _, rfl⟩ | ⟨v, hv, _, rfl⟩⟩
      · split_ifs <;> assumption
      · exact hv
  refine ⟨Set.empty_subset _, {S₁, S₂}, ⟨S₁, Or.inl rfl⟩, ?_, ?_⟩
  · rintro S (rfl | rfl)
    · exact hS₁
    · exact hS₂
  · ext ⟨x, y⟩
    simp only [Set.mem_empty_iff_false, Set.mem_sInter, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, false_iff, not_and]
    intro h1 h2
    rcases h1 with ⟨u, hu, heq1⟩ | ⟨v, hv, heq1⟩ <;>
      rcases h2 with ⟨u', hu', heq2⟩ | ⟨v', hv', heq2⟩
    · obtain ⟨rfl, hy1⟩ := (Prod.mk.injEq _ _ _ _).mp heq1
      obtain ⟨hu_eq, hy2⟩ := (Prod.mk.injEq _ _ _ _).mp heq2
      subst hu_eq
      by_cases hu : u' = u₁
      · simp only [hu, ↓reduceIte] at hy1 hy2
        exact hv12 (hy1.trans hy2.symm)
      · simp only [hu, ↓reduceIte] at hy1 hy2
        exact hv12 (hy2.trans hy1.symm)
    · obtain ⟨rfl, hy1⟩ := (Prod.mk.injEq _ _ _ _).mp heq1
      obtain ⟨hx2, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp heq2
      by_cases hu : u = u₁
      · simp only [hu, ↓reduceIte] at hy1
        simp only [hy1.symm, ↓reduceIte] at hx2
        exact hu12 (hu.symm.trans hx2.symm)
      · simp only [hu, ↓reduceIte] at hy1
        have hv' : v' ≠ v₁ := fun h ↦ hv12 (h.symm.trans hy1.symm)
        simp only [hv', ↓reduceIte] at hx2
        exact hu hx2.symm
    · obtain ⟨hx1, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp heq1
      obtain ⟨rfl, hy2⟩ := (Prod.mk.injEq _ _ _ _).mp heq2
      by_cases hv : v = v₁
      · simp only [hv, ↓reduceIte] at hx1
        simp only [hx1.symm, ↓reduceIte] at hy2
        exact hv12 (hv.symm.trans hy2.symm)
      · simp only [hv, ↓reduceIte] at hx1
        have hu' : u' ≠ u₁ := fun h ↦ hu12 (h.symm.trans hx1.symm)
        simp only [hu', ↓reduceIte] at hy2
        exact hv hy2.symm
    · obtain ⟨hx1, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp heq1
      obtain ⟨hx2, hv_eq⟩ := (Prod.mk.injEq _ _ _ _).mp heq2
      subst hv_eq
      by_cases hv : v' = v₁
      · simp only [hv, ↓reduceIte] at hx1 hx2
        exact hu12 (hx1.trans hx2.symm)
      · simp only [hv, ↓reduceIte] at hx1 hx2
        exact hu12 (hx2.trans hx1.symm)

private lemma isIntersectionComplete_singleton_right {X : Type*} {U V : Set X}
    (hU : HasTwoPts U) {v₀ : X} (hv₀ : v₀ ∈ V) :
    IsIntersectionComplete U V (U ×ˢ {v₀}) := by
  classical
  rcases hU with ⟨u₁, hu₁, u₂, hu₂, hu12⟩
  let S₁ : Set (X × X) := (U ×ˢ {v₀}) ∪ ({u₁} ×ˢ V)
  let S₂ : Set (X × X) := (U ×ˢ {v₀}) ∪ ({u₂} ×ˢ V)
  have hS₁ : IsCompleteRelation U V S₁ := by
    refine ⟨?_, ext fun x ↦ ?_, ext fun y ↦ ?_⟩
    · rintro ⟨x, y⟩ (⟨hx, rfl⟩ | ⟨rfl, hy⟩)
      · exact ⟨hx, hv₀⟩
      · exact ⟨hu₁, hy⟩
    · simp only [SetRel.mem_dom, S₁, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1 ▸ hu₁),
        fun hx ↦ ⟨v₀, Or.inl ⟨hx, rfl⟩⟩⟩
    · simp only [SetRel.mem_cod, S₁, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ h.2 ▸ hv₀) (fun h ↦ h.2),
        fun hy ↦ ⟨u₁, Or.inr ⟨rfl, hy⟩⟩⟩
  have hS₂ : IsCompleteRelation U V S₂ := by
    refine ⟨?_, ext fun x ↦ ?_, ext fun y ↦ ?_⟩
    · rintro ⟨x, y⟩ (⟨hx, rfl⟩ | ⟨rfl, hy⟩)
      · exact ⟨hx, hv₀⟩
      · exact ⟨hu₂, hy⟩
    · simp only [SetRel.mem_dom, S₂, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1 ▸ hu₂),
        fun hx ↦ ⟨v₀, Or.inl ⟨hx, rfl⟩⟩⟩
    · simp only [SetRel.mem_cod, S₂, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ h.2 ▸ hv₀) (fun h ↦ h.2),
        fun hy ↦ ⟨u₂, Or.inr ⟨rfl, hy⟩⟩⟩
  refine ⟨fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ⟨hx, hy ▸ hv₀⟩, {S₁, S₂}, ⟨S₁, Or.inl rfl⟩, ?_, ?_⟩
  · rintro S (rfl | rfl)
    · exact hS₁
    · exact hS₂
  · ext ⟨x, y⟩
    simp only [S₁, S₂, Set.mem_sInter, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, Set.mem_union, Set.mem_prod]
    constructor
    · intro h; exact ⟨Or.inl h, Or.inl h⟩
    · rintro ⟨h1 | ⟨rfl, _⟩, h2 | ⟨hxu, _⟩⟩
      · exact h1
      · exact h1
      · exact h2
      · exact (hu12 hxu).elim

private lemma isIntersectionComplete_singleton_left {X : Type*} {U V : Set X}
    {u₀ : X} (hu₀ : u₀ ∈ U) (hV : HasTwoPts V) :
    IsIntersectionComplete U V ({u₀} ×ˢ V) := by
  have h := (isIntersectionComplete_singleton_right hV hu₀).inv
  have heq : SetRel.inv (V ×ˢ {u₀}) = ({u₀} ×ˢ V : Set (X × X)) := by
    ext ⟨x, y⟩; simp [SetRel.mem_inv, and_comm]
  rwa [heq] at h

/-- Two-sided sequence `{false, true} × ℕ` equipped with the metric
`d((false, m), (true, n)) = 1 + 1 / (m + n + 2)` and `d = 2` within each side, used in
`erratum_hdrRmk2_noncompact_empty_rel`. -/
@[ext]
structure SpikePt where
  /-- Which copy of `ℕ` (`false` or `true`). -/
  side : Bool
  /-- Natural number index within the copy. -/
  idx : ℕ
deriving DecidableEq

private noncomputable def spikeDist (x y : SpikePt) : ℝ :=
  if x = y then 0
  else if x.side ≠ y.side then 1 + ((x.idx : ℝ) + (y.idx : ℝ) + 2)⁻¹
  else 2

private lemma spikeDist_self (x : SpikePt) : spikeDist x x = 0 := by
  simp [spikeDist]

private lemma spikeDist_comm (x y : SpikePt) : spikeDist x y = spikeDist y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · simp only [spikeDist, hxy, Ne.symm hxy, ↓reduceIte]
    by_cases hs : x.side = y.side
    · simp [hs]
    · simp only [ne_eq, hs, not_false_eq_true, Ne.symm hs, ↓reduceIte]
      ring

private lemma one_le_spikeDist_of_ne {x y : SpikePt} (hxy : x ≠ y) : 1 ≤ spikeDist x y := by
  simp only [spikeDist, hxy, ↓reduceIte]
  split_ifs
  · have : (0 : ℝ) < ((x.idx : ℝ) + (y.idx : ℝ) + 2)⁻¹ := by positivity
    linarith
  · norm_num

private lemma spikeDist_le_two (x y : SpikePt) : spikeDist x y ≤ 2 := by
  simp only [spikeDist]
  split_ifs
  · norm_num
  · have : ((x.idx : ℝ) + (y.idx : ℝ) + 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by
        linarith [show (0 : ℝ) ≤ x.idx by positivity, show (0 : ℝ) ≤ y.idx by positivity])
    linarith
  · norm_num

private lemma spikeDist_triangle (x y z : SpikePt) :
    spikeDist x z ≤ spikeDist x y + spikeDist y z := by
  by_cases hxy : x = y
  · subst hxy; simp [spikeDist_self]
  by_cases hyz : y = z
  · subst hyz; simp [spikeDist_self]
  have h1 := one_le_spikeDist_of_ne hxy
  have h2 := one_le_spikeDist_of_ne hyz
  have h3 := spikeDist_le_two x z
  linarith

private lemma eq_of_spikeDist_eq_zero {x y : SpikePt} (h : spikeDist x y = 0) : x = y := by
  by_contra hne
  have h1 := one_le_spikeDist_of_ne hne
  linarith

section Section2Errata

/-- `Example IntSvMetEx` (`lines 268–287`): on `Bool`, `{false} ⊂ Set.univ` and `{true} ⊂ Set.univ`
are strict inclusions, yet `{false} ∪ {true} = Set.univ = Set.univ ∪ Set.univ`, violating
`PartAlgAx5` for $(\mathcal{P}(Z), \subseteq, \cup)$. -/
theorem erratum_intSvMetEx_union_not_strictly_monotone :
    ∃ (R S R' S' : Set Bool),
      (R ⊆ S ∧ R ≠ S) ∧ (R' ⊆ S' ∧ R' ≠ S') ∧ R ∪ R' = S ∪ S' := by
  refine ⟨{false}, Set.univ, {true}, Set.univ, ?_, ?_, ?_⟩
  · refine ⟨Set.subset_univ _, fun h ↦ ?_⟩
    have : true ∈ ({false} : Set Bool) := h ▸ Set.mem_univ true
    simp at this
  · refine ⟨Set.subset_univ _, fun h ↦ ?_⟩
    have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
    simp at this
  · ext b
    cases b <;> simp

/-- `Theorem HausDistDec` (`lines 338–345`): the relation $R \le_{\sup} S \iff \sup R \le \sup S$
on nonempty subsets of $\mathbb{R}_+$ is not antisymmetric, witnessed by $\{0, 1\} \neq \{1\}$. -/
theorem erratum_hausDistDec_le_sup_not_antisymmetric :
    ∃ (R S : Set ℝ), R.Nonempty ∧ S.Nonempty ∧
      (∀ r ∈ R, 0 ≤ r) ∧ (∀ s ∈ S, 0 ≤ s) ∧
      sSup R ≤ sSup S ∧ sSup S ≤ sSup R ∧ R ≠ S := by
  refine ⟨{0, 1}, {1}, ⟨1, by simp⟩, ⟨1, by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro r (rfl | rfl) <;> norm_num
  · rintro s rfl; norm_num
  · rw [csSup_pair]; norm_num
  · rw [csSup_pair]; norm_num
  · intro h
    have : (0 : ℝ) ∈ ({1} : Set ℝ) := h ▸ by simp
    simp at this

/-- `Example PractSvMetEx1` (`lines 359–364` & `Remark PracSvMetRmk`, `lines 393–400`):
(1) for `n = 1, k = 1`, `gridY 1 1 = {0, 1}` has cardinality `(1 + 1)^1 = 2 ≠ 1 = 1^1`;
(2) distinct functions `f(t) = t(1 - t)` and `g(t) = 0` on `[0, 1]` have distinct closed images
`[0, 1/4] ≠ {0}` in `BoundedCloseds ℝ` yet identical grid approximations `{0}`, so `d_m` vanishes
between distinct elements of $BCl_Y(X)$. -/
theorem erratum_practSvMetEx1_grid_card_and_pseudometric :
    (Fintype.card (Fin 1 → Fin (1 + 1)) ≠ 1 ^ 1) ∧
    ∃ (f g : (Fin 1 → ℝ) → ℝ),
      closure (f '' {y : Fin 1 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}) ≠
        closure (g '' {y : Fin 1 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}) ∧
      discreteGridSubset (n := 1) (k := 1) f = discreteGridSubset (n := 1) (k := 1) g := by
  refine ⟨by decide, fun y ↦ y 0 * (1 - y 0), fun _ ↦ 0, ?_, ?_⟩
  · intro h
    have hmem : (1 / 4 : ℝ) ∈
        closure ((fun y : Fin 1 → ℝ ↦ y 0 * (1 - y 0)) ''
          {y : Fin 1 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}) :=
      subset_closure ⟨fun _ ↦ 1 / 2, fun _ ↦ ⟨by norm_num, by norm_num⟩, by norm_num⟩
    rw [h] at hmem
    have hzero : ((fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) ''
        {y : Fin 1 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}) ⊆ ({0} : Set ℝ) := by
      rintro _ ⟨_, _, rfl⟩
      exact Set.mem_singleton 0
    have hcl : closure ((fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) ''
        {y : Fin 1 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}) ⊆ ({0} : Set ℝ) :=
      isClosed_singleton.closure_subset_iff.mpr hzero
    have hne := hcl hmem
    simp at hne
  · ext x
    simp only [mem_discreteGridSubset_iff, gridY_def, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, hj⟩ := hy 0
      refine ⟨y, hy, ?_⟩
      fin_cases j <;> simp [hj]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, hj⟩ := hy 0
      refine ⟨y, hy, ?_⟩
      fin_cases j <;> simp [hj]

end Section2Errata

section Section3Errata

/-- `Example RelHausDist1` & `Definition UrbGhdTIC` (`lines 443–450`):
(1) A selection of complete relations on `BoundedCloseds ℝ` fails symmetry of `d^R` without
`R(B, A) = R(A, B)⁻¹`;
(2) On a 3-point metric space (`Fin 3`), `∅` is an intersection of complete relations on 2-point
sets, so setting `R(U, V) = ∅` on distinct 2-point sets gives a selection satisfying the triangle
inequality everywhere while failing the literal TI-criterion. -/
theorem erratum_relHausDist1_asymmetric_and_empty_ti :
    (∃ (R : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ)),
      (∀ (A B : BoundedCloseds ℝ), IsCompleteRelation (A : Set ℝ) B (R A B)) ∧
      ∃ (A B : BoundedCloseds ℝ), upperRelDist R A B ≠ upperRelDist R B A) ∧
    (let m3 : MetricSpace (Fin 3) :=
      { dist := fun x y ↦ if x = y then 0 else 1
        dist_self := fun x ↦ by simp
        dist_comm := fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm]
        dist_triangle := fun x y z ↦ by split_ifs <;> simp_all
        eq_of_dist_eq_zero := fun {x y} h ↦ by split_ifs at h with h1 <;> simp_all }
    ∃ (R : @BoundedCloseds (Fin 3) m3.toPseudoMetricSpace →
           @BoundedCloseds (Fin 3) m3.toPseudoMetricSpace → Set (Fin 3 × Fin 3)),
      (∀ (A : @BoundedCloseds (Fin 3) m3.toPseudoMetricSpace),
        R A A = diagonalRel (A : Set (Fin 3))) ∧
      (∀ (A B : @BoundedCloseds (Fin 3) m3.toPseudoMetricSpace),
        IsIntersectionComplete (A : Set (Fin 3)) B (R A B)) ∧
      (∀ (A B C : @BoundedCloseds (Fin 3) m3.toPseudoMetricSpace),
        @upperRelDist (Fin 3) m3 R A B ≤
          @upperRelDist (Fin 3) m3 R A C + @upperRelDist (Fin 3) m3 R C B) ∧
      ∃ (A B C : @BoundedCloseds (Fin 3) m3.toPseudoMetricSpace),
        ∃ a b, (a, b) ∈ R A A ∧
        ¬ ∃ a' ∈ (A : Set (Fin 3)), ∃ c₁ ∈ (C : Set (Fin 3)),
          ∃ c₂ ∈ (C : Set (Fin 3)), ∃ b' ∈ (B : Set (Fin 3)),
          (a', c₁) ∈ R A C ∧ (c₂, b') ∈ R C B ∧
          @dist (Fin 3) m3.toDist a b ≤
            @dist (Fin 3) m3.toDist a' c₁ + @dist (Fin 3) m3.toDist c₂ b' + 1) := by
  classical
  refine ⟨?_, ?_⟩
  · let U : BoundedCloseds ℝ := pairCloseds 0 1
    let V : BoundedCloseds ℝ := pairCloseds 0 2
    let R : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ) := fun A B ↦
      if A = U ∧ B = V then {(0, 0), (1, 2)}
      else if A = V ∧ B = U then {(0, 1), (2, 0)}
      else (A : Set ℝ) ×ˢ B
    have hUV : U ≠ V := fun h ↦ by
      have : (1 : ℝ) ∈ (V : Set ℝ) := h ▸ by simp [U, coe_pairCloseds]
      simp [V, coe_pairCloseds] at this
    refine ⟨R, fun A B ↦ ?_, U, V, ?_⟩
    · dsimp only [R]
      split_ifs with h1 h2
      · obtain ⟨rfl, rfl⟩ := h1
        refine ⟨?_, ?_, ?_⟩
        · rintro _ (rfl | rfl) <;> simp [U, V, coe_pairCloseds]
        · ext x
          simp only [SetRel.mem_dom, U, coe_pairCloseds, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.mk.injEq]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1),
            fun h ↦ h.elim (fun h ↦ ⟨0, Or.inl ⟨h, rfl⟩⟩) (fun h ↦ ⟨2, Or.inr ⟨h, rfl⟩⟩)⟩
        · ext y
          simp only [SetRel.mem_cod, V, coe_pairCloseds, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.mk.injEq]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2),
            fun h ↦ h.elim (fun h ↦ ⟨0, Or.inl ⟨rfl, h⟩⟩) (fun h ↦ ⟨1, Or.inr ⟨rfl, h⟩⟩)⟩
      · obtain ⟨rfl, rfl⟩ := h2
        refine ⟨?_, ?_, ?_⟩
        · rintro _ (rfl | rfl) <;> simp [U, V, coe_pairCloseds]
        · ext x
          simp only [SetRel.mem_dom, V, coe_pairCloseds, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.mk.injEq]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1),
            fun h ↦ h.elim (fun h ↦ ⟨1, Or.inl ⟨h, rfl⟩⟩) (fun h ↦ ⟨0, Or.inr ⟨h, rfl⟩⟩)⟩
        · ext y
          simp only [SetRel.mem_cod, U, coe_pairCloseds, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.mk.injEq]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2),
            fun h ↦ h.elim (fun h ↦ ⟨2, Or.inr ⟨rfl, h⟩⟩) (fun h ↦ ⟨0, Or.inl ⟨rfl, h⟩⟩)⟩
      · exact isCompleteRelation_prod A.nonempty B.nonempty
    · have hRUV : R U V = {(0, 0), (1, 2)} := by simp [R]
      have hRVU : R V U = {(0, 1), (2, 0)} := by simp [R, hUV.symm]
      have hd1 : upperRelDist R U V = 1 := by
        rw [upperRelDist_def, hRUV]
        refine le_antisymm (csSup_le ⟨0, ⟨(0, 0), by simp, by simp⟩⟩ ?_) ?_
        · rintro _ ⟨p, hp | hp, rfl⟩ <;> subst hp <;> simp [Real.dist_eq]; norm_num
        · exact le_csSup ⟨1, by
            rintro _ ⟨p, hp | hp, rfl⟩ <;> subst hp <;> simp [Real.dist_eq]; norm_num⟩
            ⟨(1, 2), by simp, by simp [Real.dist_eq]; norm_num⟩
      have hd2 : upperRelDist R V U = 2 := by
        rw [upperRelDist_def, hRVU]
        refine le_antisymm (csSup_le ⟨1, ⟨(0, 1), by simp, by norm_num⟩⟩ ?_) ?_
        · rintro _ ⟨p, hp | hp, rfl⟩ <;> subst hp <;> norm_num
        · exact le_csSup ⟨2, by rintro _ ⟨p, hp | hp, rfl⟩ <;> subst hp <;> norm_num⟩
            ⟨(2, 0), by simp, by norm_num⟩
      linarith
  · intro m3
    let _ : MetricSpace (Fin 3) := m3
    let R : BoundedCloseds (Fin 3) → BoundedCloseds (Fin 3) → Set (Fin 3 × Fin 3) := fun A B ↦
      if A = B then diagonalRel (A : Set (Fin 3))
      else if HasTwoPts (A : Set (Fin 3)) ∧ HasTwoPts (B : Set (Fin 3)) then ∅
      else (A : Set (Fin 3)) ×ˢ B
    have hdiag : ∀ A : BoundedCloseds (Fin 3), R A A = diagonalRel (A : Set (Fin 3)) :=
      fun A ↦ by simp [R]
    have hle1 : ∀ U V : BoundedCloseds (Fin 3), upperRelDist R U V ≤ 1 := by
      intro U V
      by_cases hne : (R U V).Nonempty
      · rw [upperRelDist_def]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨⟨u, v⟩, _, rfl⟩
        change m3.dist u v ≤ 1
        rw [show m3.dist u v = if u = v then 0 else 1 from rfl]
        split_ifs <;> norm_num
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        simp [upperRelDist_def, hne]
    have hnot2_eq_singleton : ∀ U : BoundedCloseds (Fin 3), ¬ HasTwoPts (U : Set (Fin 3)) →
        ∃ u₀ : Fin 3, (U : Set (Fin 3)) = {u₀} := by
      intro U hU
      obtain ⟨u₀, hu₀⟩ := U.nonempty
      refine ⟨u₀, ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hu₀⟩⟩
      by_contra hne
      exact hU ⟨x, hx, u₀, hu₀, hne⟩
    refine ⟨R, hdiag, fun A B ↦ ?_, fun A B C ↦ ?_,
      pairCloseds 0 1, pairCloseds 1 2, pairCloseds 0 2, 0, 0, ?_, ?_⟩
    · dsimp only [R]
      split_ifs with h1 h2
      · subst h1; exact isIntersectionComplete_diagonalRel (A : Set (Fin 3))
      · exact isIntersectionComplete_empty_of_two h2.1 h2.2
      · exact (isCompleteRelation_prod A.nonempty B.nonempty).isIntersectionComplete
    · by_cases hAB : A = B
      · subst hAB; rw [upperRelDist_self_of_diagonal A (hdiag A)]
        exact add_nonneg (upperRelDist_nonneg R A C) (upperRelDist_nonneg R C A)
      by_cases hAC : A = C
      · subst hAC; rw [upperRelDist_self_of_diagonal A (hdiag A), zero_add]
      by_cases hCB : C = B
      · subst hCB; rw [upperRelDist_self_of_diagonal C (hdiag C), add_zero]
      by_cases h2AB : HasTwoPts (A : Set (Fin 3)) ∧ HasTwoPts (B : Set (Fin 3))
      · have h0 : upperRelDist R A B = 0 := by
          dsimp only [R]
          simp [upperRelDist_def, hAB, h2AB]
        rw [h0]
        exact add_nonneg (upperRelDist_nonneg R A C) (upperRelDist_nonneg R C B)
      · rw [not_and_or] at h2AB
        rcases h2AB with hA1 | hB1
        · obtain ⟨a₀, ha₀⟩ := hnot2_eq_singleton A hA1
          have hex : ∃ c₁ ∈ (C : Set (Fin 3)), c₁ ≠ a₀ := by
            by_contra hall
            push Not at hall
            exact hAC (SetLike.coe_injective (ha₀.trans (ext fun x ↦
              ⟨fun hx ↦ hall x hx, fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ by
                rw [← hall _ C.nonempty.some_mem]; exact C.nonempty.some_mem⟩).symm))
          obtain ⟨c₁, hc₁, hc1a⟩ := hex
          have hRAC : R A C = (A : Set (Fin 3)) ×ˢ C := by
            dsimp only [R]; split_ifs <;> simp_all
          have h1 : (1 : ℝ) ≤ upperRelDist R A C := by
            have hd1 : dist a₀ c₁ = 1 := by
              change m3.dist a₀ c₁ = 1
              rw [show m3.dist a₀ c₁ = if a₀ = c₁ then 0 else 1 from rfl]
              simp [hc1a.symm]
            rw [← hd1]
            exact dist_le_upperRelDist (fun _ h ↦ by rwa [hRAC] at h)
              (by rw [hRAC]; exact ⟨ha₀ ▸ rfl, hc₁⟩)
          exact (hle1 A B).trans (le_add_of_le_of_nonneg h1 (upperRelDist_nonneg R C B))
        · obtain ⟨b₀, hb₀⟩ := hnot2_eq_singleton B hB1
          have hex : ∃ c₁ ∈ (C : Set (Fin 3)), c₁ ≠ b₀ := by
            by_contra hall
            push Not at hall
            exact hCB (SetLike.coe_injective ((ext fun x ↦
              ⟨fun hx ↦ hall x hx, fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ by
                rw [← hall _ C.nonempty.some_mem]; exact C.nonempty.some_mem⟩).trans hb₀.symm))
          obtain ⟨c₁, hc₁, hc1b⟩ := hex
          have hRCB : R C B = (C : Set (Fin 3)) ×ˢ B := by
            dsimp only [R]; split_ifs <;> simp_all
          have h1 : (1 : ℝ) ≤ upperRelDist R C B := by
            have hd1 : dist c₁ b₀ = 1 := by
              change m3.dist c₁ b₀ = 1
              rw [show m3.dist c₁ b₀ = if c₁ = b₀ then 0 else 1 from rfl]
              simp [hc1b]
            rw [← hd1]
            exact dist_le_upperRelDist (fun _ h ↦ by rwa [hRCB] at h)
              (by rw [hRCB]; exact ⟨hc₁, hb₀ ▸ rfl⟩)
          exact (hle1 A B).trans (le_add_of_nonneg_of_le (upperRelDist_nonneg R A C) h1)
    · simp [hdiag, mem_diagonalRel, coe_pairCloseds]
    · rintro ⟨a', _, c₁, _, c₂, _, b', _, hac, _, _⟩
      have hne : pairCloseds (0 : Fin 3) 1 ≠ pairCloseds 0 2 := fun h ↦ by
        have : (1 : Fin 3) ∈ (pairCloseds (0 : Fin 3) 2 : Set (Fin 3)) :=
          h ▸ by simp [coe_pairCloseds]
        simp [coe_pairCloseds] at this
      have h2A : HasTwoPts (pairCloseds (0 : Fin 3) 1 : Set (Fin 3)) :=
        ⟨0, by simp [coe_pairCloseds], 1, by simp [coe_pairCloseds], by decide⟩
      have h2C : HasTwoPts (pairCloseds (0 : Fin 3) 2 : Set (Fin 3)) :=
        ⟨0, by simp [coe_pairCloseds], 2, by simp [coe_pairCloseds], by decide⟩
      dsimp only [R] at hac
      split_ifs at hac with h1 h2
      · exact hne h1
      · exact hac
      · exact h2 ⟨h2A, h2C⟩

/-- `Remark HDRrmk2` (`lines 453–462`): on a non-compact complete metric space (`SpikePt` with
$d((0, m), (1, n)) = 1 + 1/(m + n + 2)$ and $d = 2$ within each copy),
$d_H(\{0\} \times \mathbb{N}, \{1\} \times \mathbb{N}) = 1$ while
$R_H(\{0\} \times \mathbb{N}, \{1\} \times \mathbb{N}) = \emptyset$, giving
$d^{R_H}(\{0\} \times \mathbb{N}, \{1\} \times \mathbb{N}) = 0 \neq 1$. -/
theorem erratum_hdrRmk2_noncompact_empty_rel :
    ∃ (pm : MetricSpace SpikePt)
      (A B : @BoundedCloseds SpikePt pm.toPseudoMetricSpace),
      @hausdorffDist SpikePt pm.toPseudoMetricSpace A B = 1 ∧
      @hausdorffRel SpikePt pm A B = ∅ ∧
      @upperRelDist SpikePt pm (fun U V ↦ @hausdorffRel SpikePt pm U V) A B = 0 := by
  let pm : MetricSpace SpikePt :=
    { dist := spikeDist
      dist_self := spikeDist_self
      dist_comm := spikeDist_comm
      dist_triangle := spikeDist_triangle
      eq_of_dist_eq_zero := eq_of_spikeDist_eq_zero }
  let _ : MetricSpace SpikePt := pm
  have hdist_eq : ∀ u v : SpikePt, dist u v = spikeDist u v := fun _ _ ↦ rfl
  have hdisc : DiscreteTopology SpikePt := discreteTopology_iff_isOpen_singleton.mpr fun m ↦ by
    rw [Metric.isOpen_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball] at hy
    by_contra hne
    have hge1 := one_le_spikeDist_of_ne hne
    rw [← hdist_eq] at hge1
    linarith
  have hbdd : Bornology.IsBounded (Set.univ : Set SpikePt) := by
    rw [Metric.isBounded_iff]
    exact ⟨2, fun x _ y _ ↦ spikeDist_le_two x y⟩
  let A : BoundedCloseds SpikePt :=
    ⟨{x : SpikePt | x.side = false}, isClosed_discrete _, hbdd.subset (Set.subset_univ _),
      ⟨⟨false, 0⟩, rfl⟩⟩
  let B : BoundedCloseds SpikePt :=
    ⟨{x : SpikePt | x.side = true}, isClosed_discrete _, hbdd.subset (Set.subset_univ _),
      ⟨⟨true, 0⟩, rfl⟩⟩
  have hdist_cross : ∀ (m n : ℕ),
      dist (⟨false, m⟩ : SpikePt) ⟨true, n⟩ = 1 + ((m : ℝ) + (n : ℝ) + 2)⁻¹ := by
    intro m n
    have hne : (⟨false, m⟩ : SpikePt) ≠ ⟨true, n⟩ := by intro h; cases h
    rw [hdist_eq]
    simp [spikeDist, hne]
  have hinfA : ∀ m : ℕ, infDist (⟨false, m⟩ : SpikePt) (B : Set SpikePt) = 1 := by
    intro m
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hNB : (⟨true, N⟩ : SpikePt) ∈ (B : Set SpikePt) := rfl
      have hle := infDist_le_dist_of_mem (x := (⟨false, m⟩ : SpikePt)) (y := ⟨true, N⟩) hNB
      rw [hdist_cross] at hle
      have hinv : ((m : ℝ) + (N : ℝ) + 2)⁻¹ ≤ ε := by
        rw [← one_div, div_le_iff₀ (by positivity)]
        have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith [show (0 : ℝ) ≤ m by positivity]
      linarith
    · rw [le_infDist B.nonempty]
      rintro ⟨s, n⟩ hs
      change s = true at hs
      subst hs
      rw [hdist_cross]
      have : (0 : ℝ) < ((m : ℝ) + (n : ℝ) + 2)⁻¹ := by positivity
      linarith
  have hinfB : ∀ n : ℕ, infDist (⟨true, n⟩ : SpikePt) (A : Set SpikePt) = 1 := by
    intro n
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hNA : (⟨false, N⟩ : SpikePt) ∈ (A : Set SpikePt) := rfl
      have hle := infDist_le_dist_of_mem (x := (⟨true, n⟩ : SpikePt)) (y := ⟨false, N⟩) hNA
      rw [dist_comm, hdist_cross] at hle
      have hinv : ((N : ℝ) + (n : ℝ) + 2)⁻¹ ≤ ε := by
        rw [← one_div, div_le_iff₀ (by positivity)]
        have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith [show (0 : ℝ) ≤ n by positivity]
      linarith
    · rw [le_infDist A.nonempty]
      rintro ⟨s, m⟩ hs
      change s = false at hs
      subst hs
      rw [dist_comm, hdist_cross]
      have : (0 : ℝ) < ((m : ℝ) + (n : ℝ) + 2)⁻¹ := by positivity
      linarith
  have hdH : hausdorffDist (A : Set SpikePt) B = 1 := by
    rw [hausdorffDist_eq_max_iSup_infDist A.nonempty A.isBounded B.nonempty B.isBounded]
    have hA_sup : (⨆ a : A, infDist (a : SpikePt) (B : Set SpikePt)) = 1 := by
      have : Nonempty A := A.nonempty.to_subtype
      refine le_antisymm (ciSup_le fun ⟨⟨s, m⟩, hs⟩ ↦ ?_) ?_
      · change s = false at hs
        subst hs
        exact (hinfA m).le
      · exact (hinfA 0).ge.trans (le_ciSup
          (f := fun a : A ↦ infDist (a : SpikePt) (B : Set SpikePt))
          ⟨1, by
            rintro _ ⟨⟨⟨s, m⟩, hs⟩, rfl⟩
            change s = false at hs
            subst hs
            exact (hinfA m).le⟩ ⟨⟨false, 0⟩, rfl⟩)
    have hB_sup : (⨆ b : B, infDist (b : SpikePt) (A : Set SpikePt)) = 1 := by
      have : Nonempty B := B.nonempty.to_subtype
      refine le_antisymm (ciSup_le fun ⟨⟨s, n⟩, hs⟩ ↦ ?_) ?_
      · change s = true at hs
        subst hs
        exact (hinfB n).le
      · exact (hinfB 0).ge.trans (le_ciSup
          (f := fun b : B ↦ infDist (b : SpikePt) (A : Set SpikePt))
          ⟨1, by
            rintro _ ⟨⟨⟨s, n⟩, hs⟩, rfl⟩
            change s = true at hs
            subst hs
            exact (hinfB n).le⟩ ⟨⟨true, 0⟩, rfl⟩)
    rw [← max_self (1 : ℝ)]
    congr 1
  have hrel : hausdorffRel SpikePt A B = ∅ := by
    ext ⟨⟨sa, m⟩, ⟨sb, n⟩⟩
    simp only [mem_hausdorffRel, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha hb hle
    change sa = false at ha
    change sb = true at hb
    subst ha hb
    rw [hdist_cross] at hle
    have : (0 : ℝ) < ((m : ℝ) + (n : ℝ) + 2)⁻¹ := by positivity
    linarith [hdH]
  refine ⟨pm, A, B, hdH, hrel, ?_⟩
  simp [upperRelDist_def, hrel]

/-- `Example RelHausDist2` `Claim` (`lines 471–477`): without downward-directedness of
$\mathcal{R}$, each $d^R$ ($R \in \mathcal{R}$) can satisfy the triangle inequality while
$d^{\mathcal{R}} = \inf_{R \in \mathcal{R}} d^R$ violates it. -/
theorem erratum_relHausDist2_claim_requires_directedness :
    ∃ (ℛ : Set (BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ))),
      ℛ.Nonempty ∧
      (∀ R ∈ ℛ, ∀ (U V : BoundedCloseds ℝ), IsIntersectionComplete (U : Set ℝ) V (R U V)) ∧
      (∀ R ∈ ℛ, ∀ (U V W : BoundedCloseds ℝ),
        upperRelDist R U V ≤ upperRelDist R U W + upperRelDist R W V) ∧
      ∃ (A B C : BoundedCloseds ℝ),
        collectiveUpperRelDist ℛ A C + collectiveUpperRelDist ℛ C B <
          collectiveUpperRelDist ℛ A B := by
  classical
  let A : BoundedCloseds ℝ := pairCloseds 0 1
  let C : BoundedCloseds ℝ := pairCloseds 0 2
  let B : BoundedCloseds ℝ := pairCloseds 2 4
  have hAC : A ≠ C := fun h ↦ by
    have : (2 : ℝ) ∈ (A : Set ℝ) := h ▸ by simp [C, coe_pairCloseds]
    simp [A, coe_pairCloseds] at this
  have hCB : C ≠ B := fun h ↦ by
    have : (0 : ℝ) ∈ (B : Set ℝ) := h ▸ by simp [C, coe_pairCloseds]
    simp [B, coe_pairCloseds] at this
  have hAB : A ≠ B := fun h ↦ by
    have : (2 : ℝ) ∈ (A : Set ℝ) := h ▸ by simp [B, coe_pairCloseds]
    simp [A, coe_pairCloseds] at this
  have h0A : (0 : ℝ) ∈ (A : Set ℝ) := by simp [A, coe_pairCloseds]
  have h1A : (1 : ℝ) ∈ (A : Set ℝ) := by simp [A, coe_pairCloseds]
  have h0C : (0 : ℝ) ∈ (C : Set ℝ) := by simp [C, coe_pairCloseds]
  have h2C : (2 : ℝ) ∈ (C : Set ℝ) := by simp [C, coe_pairCloseds]
  have h2B : (2 : ℝ) ∈ (B : Set ℝ) := by simp [B, coe_pairCloseds]
  have h4B : (4 : ℝ) ∈ (B : Set ℝ) := by simp [B, coe_pairCloseds]
  let R₁ : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ) := fun U V ↦
    if U = V then diagonalRel (U : Set ℝ)
    else if U = A ∧ V = C then (A : Set ℝ) ×ˢ {0}
    else (U : Set ℝ) ×ˢ V
  let R₂ : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ) := fun U V ↦
    if U = V then diagonalRel (U : Set ℝ)
    else if U = C ∧ V = B then {2} ×ˢ (B : Set ℝ)
    else (U : Set ℝ) ×ˢ V
  have hR₁_ne : ∀ U V, (R₁ U V).Nonempty := fun U V ↦ by
    dsimp only [R₁]
    split_ifs with h1 h2
    · exact ⟨(U.nonempty.some, U.nonempty.some), U.nonempty.some_mem, rfl⟩
    · exact ⟨(0, 0), h0A, rfl⟩
    · exact ⟨(U.nonempty.some, V.nonempty.some), U.nonempty.some_mem, V.nonempty.some_mem⟩
  have hR₂_ne : ∀ U V, (R₂ U V).Nonempty := fun U V ↦ by
    dsimp only [R₂]
    split_ifs with h1 h2
    · exact ⟨(U.nonempty.some, U.nonempty.some), U.nonempty.some_mem, rfl⟩
    · exact ⟨(2, 2), rfl, h2B⟩
    · exact ⟨(U.nonempty.some, V.nonempty.some), U.nonempty.some_mem, V.nonempty.some_mem⟩
  have hR₁_sub : ∀ U V, R₁ U V ⊆ (U : Set ℝ) ×ˢ V := fun U V ↦ by
    dsimp only [R₁]
    split_ifs with h1 h2
    · subst h1; rintro ⟨x, y⟩ ⟨hx, hxy⟩; exact ⟨hx, hxy ▸ hx⟩
    · obtain ⟨rfl, rfl⟩ := h2; rintro ⟨x, y⟩ ⟨hx, hxy⟩; exact ⟨hx, hxy ▸ h0C⟩
    · exact Subset.rfl
  have hR₂_sub : ∀ U V, R₂ U V ⊆ (U : Set ℝ) ×ˢ V := fun U V ↦ by
    dsimp only [R₂]
    split_ifs with h1 h2
    · subst h1; rintro ⟨x, y⟩ ⟨hx, hxy⟩; exact ⟨hx, hxy ▸ hx⟩
    · obtain ⟨rfl, rfl⟩ := h2; rintro ⟨x, y⟩ ⟨hxy, hy⟩; exact ⟨hxy ▸ h2C, hy⟩
    · exact Subset.rfl
  have hR₁_tri : ∀ U V W, upperRelDist R₁ U V ≤ upperRelDist R₁ U W + upperRelDist R₁ W V := by
    intro U V W
    by_cases hUV : U = V
    · subst hUV; rw [upperRelDist_self_of_diagonal U (by simp [R₁])]
      exact add_nonneg (upperRelDist_nonneg R₁ U W) (upperRelDist_nonneg R₁ W U)
    by_cases hUW : U = W
    · subst hUW; rw [upperRelDist_self_of_diagonal U (by simp [R₁]), zero_add]
    by_cases hWV : W = V
    · subst hWV; rw [upperRelDist_self_of_diagonal W (by simp [R₁]), add_zero]
    rw [upperRelDist_def]
    refine csSup_le ((hR₁_ne U V).image _) ?_
    rintro _ ⟨⟨u, v⟩, huv, rfl⟩
    have hu : u ∈ (U : Set ℝ) := (hR₁_sub U V huv).1
    have hv : v ∈ (V : Set ℝ) := (hR₁_sub U V huv).2
    by_cases hAC1 : U = A ∧ W = C
    · obtain ⟨rfl, rfl⟩ := hAC1
      have hu0 : (u, 0) ∈ R₁ A C := by
        dsimp only [R₁]; simp only [hAC, and_self, ↓reduceIte]; exact ⟨hu, rfl⟩
      have h0v : (0, v) ∈ R₁ C V := by
        dsimp only [R₁]; simp only [hWV, hAC.symm, false_and, ↓reduceIte]; exact ⟨h0C, hv⟩
      exact (dist_triangle u 0 v).trans
        (add_le_add (dist_le_upperRelDist (hR₁_sub A C) hu0)
          (dist_le_upperRelDist (hR₁_sub C V) h0v))
    by_cases hAC2 : W = A ∧ V = C
    · obtain ⟨rfl, rfl⟩ := hAC2
      have h10 : (1, 0) ∈ R₁ A C := by
        dsimp only [R₁]; simp only [hAC, and_self, ↓reduceIte]; exact ⟨h1A, rfl⟩
      have hd1 : (1 : ℝ) ≤ upperRelDist R₁ A C :=
        (by rw [Real.dist_eq]; norm_num : (1 : ℝ) ≤ dist (1 : ℝ) 0).trans
          (dist_le_upperRelDist (hR₁_sub A C) h10)
      have hvc : v = 0 ∨ v = 2 := by simpa [C, coe_pairCloseds] using hv
      rcases hvc with rfl | rfl
      · have hu0 : (u, 0) ∈ R₁ U A := by
          dsimp only [R₁]; simp only [hUW, hAC, and_false, ↓reduceIte]; exact ⟨hu, h0A⟩
        exact (dist_le_upperRelDist (hR₁_sub U A) hu0).trans
          (le_add_of_nonneg_right (upperRelDist_nonneg R₁ A C))
      · have hu1 : (u, 1) ∈ R₁ U A := by
          dsimp only [R₁]; simp only [hUW, hAC, and_false, ↓reduceIte]; exact ⟨hu, h1A⟩
        have h12 : dist (1 : ℝ) 2 ≤ 1 := by rw [Real.dist_eq]; norm_num
        exact (dist_triangle u 1 2).trans
          (add_le_add (dist_le_upperRelDist (hR₁_sub U A) hu1) (h12.trans hd1))
    · obtain ⟨w, hw⟩ := W.nonempty
      have huw : (u, w) ∈ R₁ U W := by
        dsimp only [R₁]; simp only [hUW, hAC1, ↓reduceIte]; exact ⟨hu, hw⟩
      have hwv : (w, v) ∈ R₁ W V := by
        dsimp only [R₁]; simp only [hWV, hAC2, ↓reduceIte]; exact ⟨hw, hv⟩
      exact (dist_triangle u w v).trans
        (add_le_add (dist_le_upperRelDist (hR₁_sub U W) huw)
          (dist_le_upperRelDist (hR₁_sub W V) hwv))
  have hR₂_tri : ∀ U V W, upperRelDist R₂ U V ≤ upperRelDist R₂ U W + upperRelDist R₂ W V := by
    intro U V W
    by_cases hUV : U = V
    · subst hUV; rw [upperRelDist_self_of_diagonal U (by simp [R₂])]
      exact add_nonneg (upperRelDist_nonneg R₂ U W) (upperRelDist_nonneg R₂ W U)
    by_cases hUW : U = W
    · subst hUW; rw [upperRelDist_self_of_diagonal U (by simp [R₂]), zero_add]
    by_cases hWV : W = V
    · subst hWV; rw [upperRelDist_self_of_diagonal W (by simp [R₂]), add_zero]
    rw [upperRelDist_def]
    refine csSup_le ((hR₂_ne U V).image _) ?_
    rintro _ ⟨⟨u, v⟩, huv, rfl⟩
    have hu : u ∈ (U : Set ℝ) := (hR₂_sub U V huv).1
    have hv : v ∈ (V : Set ℝ) := (hR₂_sub U V huv).2
    by_cases hCB1 : U = C ∧ W = B
    · obtain ⟨rfl, rfl⟩ := hCB1
      have h24 : (2, 4) ∈ R₂ C B := by
        dsimp only [R₂]; simp only [hCB, and_self, ↓reduceIte]; exact ⟨rfl, h4B⟩
      have hd2 : (2 : ℝ) ≤ upperRelDist R₂ C B :=
        (by rw [Real.dist_eq]; norm_num : (2 : ℝ) ≤ dist (2 : ℝ) 4).trans
          (dist_le_upperRelDist (hR₂_sub C B) h24)
      have h2v : (2, v) ∈ R₂ B V := by
        dsimp only [R₂]; simp only [hWV, hCB.symm, false_and, ↓reduceIte]; exact ⟨h2B, hv⟩
      have huc : u = 0 ∨ u = 2 := by simpa [C, coe_pairCloseds] using hu
      rcases huc with rfl | rfl
      · have h02 : dist (0 : ℝ) 2 ≤ 2 := by rw [Real.dist_eq]; norm_num
        exact (dist_triangle 0 2 v).trans
          (add_le_add (h02.trans hd2) (dist_le_upperRelDist (hR₂_sub B V) h2v))
      · exact (dist_le_upperRelDist (hR₂_sub B V) h2v).trans
          (le_add_of_nonneg_left (upperRelDist_nonneg R₂ C B))
    by_cases hCB2 : W = C ∧ V = B
    · obtain ⟨rfl, rfl⟩ := hCB2
      have h24 : (2, 4) ∈ R₂ C B := by
        dsimp only [R₂]; simp only [hCB, and_self, ↓reduceIte]; exact ⟨rfl, h4B⟩
      have hd2 : (2 : ℝ) ≤ upperRelDist R₂ C B :=
        (by rw [Real.dist_eq]; norm_num : (2 : ℝ) ≤ dist (2 : ℝ) 4).trans
          (dist_le_upperRelDist (hR₂_sub C B) h24)
      have hu2 : (u, 2) ∈ R₂ U C := by
        dsimp only [R₂]; simp only [hUW, hCB, and_false, ↓reduceIte]; exact ⟨hu, h2C⟩
      have hvb : v = 2 ∨ v = 4 := by simpa [B, coe_pairCloseds] using hv
      rcases hvb with rfl | rfl
      · exact (dist_le_upperRelDist (hR₂_sub U C) hu2).trans
          (le_add_of_nonneg_right (upperRelDist_nonneg R₂ C B))
      · have h24d : dist (2 : ℝ) 4 ≤ 2 := by rw [Real.dist_eq]; norm_num
        exact (dist_triangle u 2 4).trans
          (add_le_add (dist_le_upperRelDist (hR₂_sub U C) hu2) (h24d.trans hd2))
    · obtain ⟨w, hw⟩ := W.nonempty
      have huw : (u, w) ∈ R₂ U W := by
        dsimp only [R₂]; simp only [hUW, hCB1, ↓reduceIte]; exact ⟨hu, hw⟩
      have hwv : (w, v) ∈ R₂ W V := by
        dsimp only [R₂]; simp only [hWV, hCB2, ↓reduceIte]; exact ⟨hw, hv⟩
      exact (dist_triangle u w v).trans
        (add_le_add (dist_le_upperRelDist (hR₂_sub U W) huw)
          (dist_le_upperRelDist (hR₂_sub W V) hwv))
  let ℛ : Set (BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ)) := {R₁, R₂}
  have hR₁_mem : R₁ ∈ ℛ := Or.inl rfl
  have hR₂_mem : R₂ ∈ ℛ := Or.inr rfl
  have h2A_two : HasTwoPts (A : Set ℝ) := ⟨0, h0A, 1, h1A, by norm_num⟩
  have h2B_two : HasTwoPts (B : Set ℝ) := ⟨2, h2B, 4, h4B, by norm_num⟩
  have hR₁_ic : ∀ U V : BoundedCloseds ℝ, IsIntersectionComplete (U : Set ℝ) V (R₁ U V) := by
    intro U V
    dsimp only [R₁]
    split_ifs with h1 h2
    · subst h1; exact isIntersectionComplete_diagonalRel (U : Set ℝ)
    · obtain ⟨rfl, rfl⟩ := h2; exact isIntersectionComplete_singleton_right h2A_two h0C
    · exact (isCompleteRelation_prod U.nonempty V.nonempty).isIntersectionComplete
  have hR₂_ic : ∀ U V : BoundedCloseds ℝ, IsIntersectionComplete (U : Set ℝ) V (R₂ U V) := by
    intro U V
    dsimp only [R₂]
    split_ifs with h1 h2
    · subst h1; exact isIntersectionComplete_diagonalRel (U : Set ℝ)
    · obtain ⟨rfl, rfl⟩ := h2; exact isIntersectionComplete_singleton_left h2C h2B_two
    · exact (isCompleteRelation_prod U.nonempty V.nonempty).isIntersectionComplete
  refine ⟨ℛ, ⟨R₁, hR₁_mem⟩, ?_, ?_, A, B, C, ?_⟩
  · rintro R (rfl | rfl)
    · exact hR₁_ic
    · exact hR₂_ic
  · rintro R (rfl | rfl)
    · exact hR₁_tri
    · exact hR₂_tri
  · have hd_AC : upperRelDist R₁ A C ≤ 1 := by
      have hR₁AC : R₁ A C = (A : Set ℝ) ×ˢ {0} := by
        dsimp only [R₁]; simp only [hAC, and_self, ↓reduceIte]
      rw [upperRelDist_def, hR₁AC]
      refine csSup_le ⟨0, ⟨(0, 0), ⟨h0A, rfl⟩, by simp⟩⟩ ?_
      rintro _ ⟨⟨x, y⟩, ⟨hx, rfl⟩, rfl⟩
      simp only [A, coe_pairCloseds, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> dsimp only <;> rw [Real.dist_eq] <;> norm_num
    have hd_CB : upperRelDist R₂ C B ≤ 2 := by
      have hR₂CB : R₂ C B = {2} ×ˢ (B : Set ℝ) := by
        dsimp only [R₂]; simp only [hCB, and_self, ↓reduceIte]
      rw [upperRelDist_def, hR₂CB]
      refine csSup_le ⟨0, ⟨(2, 2), ⟨rfl, h2B⟩, by simp⟩⟩ ?_
      rintro _ ⟨⟨x, y⟩, ⟨rfl, hy⟩, rfl⟩
      simp only [B, coe_pairCloseds, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> dsimp only <;> rw [Real.dist_eq] <;> norm_num
    have hcur_AC : collectiveUpperRelDist ℛ A C ≤ 1 := by
      rw [collectiveUpperRelDist_def]
      have hbddAC : BddBelow ((fun R ↦ upperRelDist R A C) '' ℛ) :=
        ⟨0, by rintro _ ⟨S, _, rfl⟩; exact upperRelDist_nonneg S A C⟩
      exact (csInf_le hbddAC ⟨R₁, hR₁_mem, rfl⟩).trans hd_AC
    have hcur_CB : collectiveUpperRelDist ℛ C B ≤ 2 := by
      rw [collectiveUpperRelDist_def]
      have hbddCB : BddBelow ((fun R ↦ upperRelDist R C B) '' ℛ) :=
        ⟨0, by rintro _ ⟨S, _, rfl⟩; exact upperRelDist_nonneg S C B⟩
      exact (csInf_le hbddCB ⟨R₂, hR₂_mem, rfl⟩).trans hd_CB
    have hcur_AB : 4 ≤ collectiveUpperRelDist ℛ A B := by
      rw [collectiveUpperRelDist_def]
      refine le_csInf ⟨upperRelDist R₁ A B, R₁, hR₁_mem, rfl⟩ ?_
      rintro _ ⟨R, rfl | rfl, rfl⟩
      · have hR₁AB : R₁ A B = (A : Set ℝ) ×ˢ B := by
          dsimp only [R₁]; simp only [hAB, hCB.symm, and_false, ↓reduceIte]
        change 4 ≤ upperRelDist R₁ A B
        exact (by rw [Real.dist_eq]; norm_num : (4 : ℝ) ≤ dist (0 : ℝ) 4).trans
          (dist_le_upperRelDist (hR₁_sub A B) (by rw [hR₁AB]; exact ⟨h0A, h4B⟩))
      · have hR₂AB : R₂ A B = (A : Set ℝ) ×ˢ B := by
          dsimp only [R₂]; simp only [hAB, hAC, false_and, ↓reduceIte]
        change 4 ≤ upperRelDist R₂ A B
        exact (by rw [Real.dist_eq]; norm_num : (4 : ℝ) ≤ dist (0 : ℝ) 4).trans
          (dist_le_upperRelDist (hR₂_sub A B) (by rw [hR₂AB]; exact ⟨h0A, h4B⟩))
    linarith

/-- `Example RelHausDist3` (`lines 480–497`): $d_S$ is a pseudometric rather than a semimetric
(witnessed by $[0, 1] \neq [0, 2]$ having equal active projections $\{0\}$) and fails symmetry
unless $S(B, A) = S(A, B)^{-1}$. -/
theorem erratum_relHausDist3_not_faithful_or_symmetric :
    (∃ (S : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ)),
      (∀ (A B : BoundedCloseds ℝ), S A B ⊆ (A : Set ℝ) ×ˢ B) ∧
      ∃ (A B : BoundedCloseds ℝ), A ≠ B ∧ lowerRelDist S A B = 0) ∧
    (∃ (S : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ)),
      (∀ (A B : BoundedCloseds ℝ), S A B ⊆ (A : Set ℝ) ×ˢ B) ∧
      ∃ (A B : BoundedCloseds ℝ), lowerRelDist S A B ≠ lowerRelDist S B A) := by
  let A : BoundedCloseds ℝ :=
    ⟨Set.Icc 0 1, isClosed_Icc, isBounded_Icc 0 1, ⟨0, by norm_num⟩⟩
  let B : BoundedCloseds ℝ :=
    ⟨Set.Icc 0 2, isClosed_Icc, isBounded_Icc 0 2, ⟨0, by norm_num⟩⟩
  have hAB : A ≠ B := fun h ↦ by
    have : (2 : ℝ) ∈ (A : Set ℝ) := h ▸ by change (2 : ℝ) ∈ Set.Icc 0 2; norm_num
    change (2 : ℝ) ∈ Set.Icc 0 1 at this
    linarith [this.2]
  refine ⟨?_, ?_⟩
  · let S : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ) :=
      fun U V ↦ {sInf (U : Set ℝ)} ×ˢ {sInf (V : Set ℝ)}
    have hmem : ∀ U : BoundedCloseds ℝ, sInf (U : Set ℝ) ∈ (U : Set ℝ) := fun U ↦
      U.isClosed.csInf_mem U.nonempty U.isBounded.bddBelow
    refine ⟨S, fun U V ⟨a, b⟩ ⟨ha, hb⟩ ↦ ⟨ha ▸ hmem U, hb ▸ hmem V⟩, A, B, hAB, ?_⟩
    rw [lowerRelDist_def]
    have hAinf : sInf (A : Set ℝ) = 0 := csInf_Icc (zero_le_one' ℝ)
    have hBinf : sInf (B : Set ℝ) = 0 := csInf_Icc (by norm_num : (0 : ℝ) ≤ 2)
    have hdom : SetRel.dom (S A B) = {0} := by ext x; simp [S, SetRel.mem_dom, hAinf]
    have hcod : SetRel.cod (S A B) = {0} := by ext x; simp [S, SetRel.mem_cod, hBinf]
    rw [hdom, hcod, hausdorffDist_self_zero]
  · classical
    let S' : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ) := fun U V ↦
      if U = A ∧ V = B then {(0, 0)}
      else if U = B ∧ V = A then {(2, 0)}
      else (U : Set ℝ) ×ˢ V
    refine ⟨S', fun U V ↦ ?_, A, B, ?_⟩
    · dsimp only [S']
      split_ifs with h1 h2
      · obtain ⟨rfl, rfl⟩ := h1
        rintro ⟨x, y⟩ hxy
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        exact ⟨by change (0 : ℝ) ∈ Set.Icc 0 1; norm_num,
          by change (0 : ℝ) ∈ Set.Icc 0 2; norm_num⟩
      · obtain ⟨rfl, rfl⟩ := h2
        rintro ⟨x, y⟩ hxy
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        exact ⟨by change (2 : ℝ) ∈ Set.Icc 0 2; norm_num,
          by change (0 : ℝ) ∈ Set.Icc 0 1; norm_num⟩
      · exact Subset.rfl
    · have hS1 : S' A B = {(0, 0)} := by simp [S']
      have hS2 : S' B A = {(2, 0)} := by simp [S', hAB.symm]
      have hd1 : lowerRelDist S' A B = 0 := by
        rw [lowerRelDist_def, hS1]
        have hdom : SetRel.dom ({(0, 0)} : Set (ℝ × ℝ)) = {0} := by ext x; simp [SetRel.mem_dom]
        have hcod : SetRel.cod ({(0, 0)} : Set (ℝ × ℝ)) = {0} := by ext x; simp [SetRel.mem_cod]
        rw [hdom, hcod, hausdorffDist_self_zero]
      have hd2 : lowerRelDist S' B A = 2 := by
        rw [lowerRelDist_def, hS2]
        have hdom : SetRel.dom ({(2, 0)} : Set (ℝ × ℝ)) = {2} := by ext x; simp [SetRel.mem_dom]
        have hcod : SetRel.cod ({(2, 0)} : Set (ℝ × ℝ)) = {0} := by ext x; simp [SetRel.mem_cod]
        rw [hdom, hcod, hausdorffDist_singleton, Real.dist_eq]
        norm_num
      linarith

end Section3Errata

section Section32Errata

/-- `Example AvgHausDist` (`lines 534–543`): with pair-dependent weight $\rho_{fg} =
\chi_{q(f) \cup q(g)} \rho$, $\rho \equiv 1$, $p = 1$, and Lebesgue measure on $\mathbb{R}$,
$d_{1,\nu}(\{0\}, \{0, 1/2, 1\}) = 0$ (failing faithfulness) and
$d_{1,\nu}(\{0\}, [0, 1]) = 1/2 > 0 + 1/4 \ge d_{1,\nu}(\{0\}, \{0, 1/2, 1\}) +
d_{1,\nu}(\{0, 1/2, 1\}, [0, 1])$. -/
theorem erratum_avgHausDist_pair_weight_triangle :
    let pairDist : BoundedCloseds ℝ → BoundedCloseds ℝ → ℝ :=
      fun U V ↦ ∫ x in (U : Set ℝ) ∪ V, |infDist x U - infDist x V|
    ∃ A B C : BoundedCloseds ℝ,
      A ≠ C ∧ pairDist A C = 0 ∧
      pairDist A C + pairDist C B < pairDist A B := by
  intro pairDist
  let A : BoundedCloseds ℝ := singleCloseds 0
  let B : BoundedCloseds ℝ :=
    ⟨Set.Icc 0 1, isClosed_Icc, isBounded_Icc 0 1, ⟨0, by norm_num⟩⟩
  let C : BoundedCloseds ℝ :=
    ⟨{0, 1 / 2, 1},
      isClosed_singleton.union (isClosed_singleton.union isClosed_singleton),
      ((Set.finite_singleton 0).union ((Set.finite_singleton (1 / 2)).union
        (Set.finite_singleton 1))).isBounded,
      ⟨0, by simp⟩⟩
  have hAC : A ≠ C := fun h ↦ by
    have : (1 : ℝ) ∈ (A : Set ℝ) := h ▸ by simp [C]
    simp [A, coe_singleCloseds] at this
  have hnull : volume ((A : Set ℝ) ∪ C) = 0 := by
    have hsub : (A : Set ℝ) ∪ C ⊆ {0, 1 / 2, 1} := by
      rintro x (hx | hx)
      · rw [coe_singleCloseds, Set.mem_singleton_iff] at hx; subst hx; simp
      · exact hx
    refine measure_mono_null hsub ?_
    exact ((Set.finite_singleton 0).union ((Set.finite_singleton (1 / 2)).union
      (Set.finite_singleton 1))).measure_zero volume
  have hdAC : pairDist A C = 0 :=
    MeasureTheory.setIntegral_measure_zero _ hnull
  have hunionAB : (A : Set ℝ) ∪ B = Set.Icc 0 1 := by
    ext x
    simp only [Set.mem_union, A, coe_singleCloseds, Set.mem_singleton_iff, B, Set.mem_Icc]
    constructor
    · rintro (rfl | h)
      · exact ⟨le_rfl, zero_le_one⟩
      · exact h
    · intro h; exact Or.inr h
  have hunionCB : (C : Set ℝ) ∪ B = Set.Icc 0 1 := by
    ext x
    simp only [Set.mem_union, C, B, Set.mem_Icc]
    change x ∈ ({0, 1 / 2, 1} : Set ℝ) ∨ x ∈ Set.Icc (0 : ℝ) 1 ↔ x ∈ Set.Icc (0 : ℝ) 1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
    constructor
    · rintro ((rfl | rfl | rfl) | h)
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨by norm_num, by norm_num⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · exact h
    · intro h; exact Or.inr h
  have hdAB : pairDist A B = 1 / 2 := by
    dsimp only [pairDist]
    rw [hunionAB]
    have heq : Set.EqOn (fun x : ℝ ↦ |infDist x A - infDist x B|)
        (fun x : ℝ ↦ x) (Set.Icc 0 1) := by
      intro x hx
      dsimp only
      have hB0 : infDist x B = 0 := infDist_zero_of_mem hx
      have hAx : infDist x A = x := by
        simp only [A, coe_singleCloseds, infDist_singleton, Real.dist_eq, sub_zero]
        exact abs_of_nonneg hx.1
      rw [hB0, sub_zero, hAx, abs_of_nonneg hx.1]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc heq,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp
  have hdCB : pairDist C B ≤ 1 / 4 := by
    dsimp only [pairDist]
    rw [hunionCB]
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖|infDist x C - infDist x B|‖ ≤ 1 / 4 := by
      intro x hx
      have hB0 : infDist x B = 0 := infDist_zero_of_mem hx
      rw [hB0, sub_zero, abs_of_nonneg infDist_nonneg, Real.norm_of_nonneg infDist_nonneg]
      have h0 : infDist x C ≤ x := by
        have := infDist_le_dist_of_mem (x := x) (y := (0 : ℝ))
          (show (0 : ℝ) ∈ ({0, 1 / 2, 1} : Set ℝ) by simp)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at this
      have hhalf : infDist x C ≤ |x - 1 / 2| := by
        have := infDist_le_dist_of_mem (x := x) (y := (1 / 2 : ℝ))
          (show (1 / 2 : ℝ) ∈ ({0, 1 / 2, 1} : Set ℝ) by simp)
        rwa [Real.dist_eq] at this
      have h1 : infDist x C ≤ 1 - x := by
        have := infDist_le_dist_of_mem (x := x) (y := (1 : ℝ))
          (show (1 : ℝ) ∈ ({0, 1 / 2, 1} : Set ℝ) by simp)
        rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hx.2])] at this
      rcases le_total x (1 / 2) with hx2 | hx2
      · rw [abs_of_nonpos (sub_nonpos.mpr hx2)] at hhalf
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hx2)] at hhalf
        linarith
    have hvol : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by
      simp [Measure.real, Real.volume_Icc]
    have hbound := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (by rw [Real.volume_Icc]; simp) hle
    rw [Real.norm_of_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      abs_nonneg _), hvol, mul_one] at hbound
    exact hbound
  refine ⟨A, B, C, hAC, hdAC, ?_⟩
  linarith

/-- `Example DIntHausDist` (`lines 548–566`): conditions `(i)`, `(ii)`, and `(v)` are jointly
inconsistent whenever $|BCl_Y(X)| \ge 2$, witnessed on $X = \mathbb{R}, Y = \mathrm{Unit}$. -/
theorem erratum_dIntHausDist_contradictory_conditions
    (c : (Unit → ℝ) → (Unit → ℝ) → ℝ → Unit → Unit → ℝ)
    (hi : ∀ u v x y y',
      x ∉ symmDiff (closure (Set.range u)) (closure (Set.range v)) → c u v x y y' = 0)
    (hii : ∀ u v x y y',
      x ∈ symmDiff (closure (Set.range u)) (closure (Set.range v)) → 0 < c u v x y y')
    (hv : ∀ u v w x y y',
      c u v x y y' ≤ c u w x y () * c w v x () y') :
    False := by
  let f : Unit → ℝ := fun _ ↦ 0
  let g : Unit → ℝ := fun _ ↦ 1
  have hx : (0 : ℝ) ∈ symmDiff (closure (Set.range f)) (closure (Set.range g)) := by
    left
    refine ⟨subset_closure ⟨(), rfl⟩, ?_⟩
    have hg : closure (Set.range g) ⊆ ({1} : Set ℝ) :=
      isClosed_singleton.closure_subset_iff.mpr (by rintro _ ⟨_, rfl⟩; exact Set.mem_singleton 1)
    intro h0
    have h1 := hg h0
    simp at h1
  have hpos : 0 < c f g 0 () () := hii f g 0 () () hx
  have hzero : c f f 0 () () = 0 := hi f f 0 () () (by simp)
  have hle := hv f g f 0 () ()
  rw [hzero, zero_mul] at hle
  linarith

/-- `Example MetVecSpDist` (`lines 582–595`): arbitrary $(y, y')$-dependent positive weights
$\alpha(x, y, y')$ can break symmetry $d_{p,\nu,\mu,\alpha,\beta}(q(f), q(g)) =
d_{p,\nu,\mu,\alpha,\beta}(q(g), q(f))$ on $X = \mathbb{R}, Y = \mathrm{Fin}\,2$. -/
theorem erratum_metVecSpDist_asymmetric_weights :
    let α : ℝ → Fin 2 → Fin 2 → ℝ := fun _ y y' ↦ if y = 0 ∧ y' = 1 then 4 else 1
    let β : ℝ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1
    let c : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → Fin 2 → Fin 2 → ℝ := fun _ _ _ _ _ ↦ 1
    let f : Fin 2 → ℝ := ![0, 1]
    let g : Fin 2 → ℝ := ![0, 2]
    weightedVecDoubleIntDist (Measure.dirac (0 : ℝ)) Measure.count c α β 1 f g ≠
      weightedVecDoubleIntDist (Measure.dirac (0 : ℝ)) Measure.count c α β 1 g f := by
  intro α β c f g
  have hcount : ∀ t : Set (Fin 2), Measure.count t = t.indicator 1 0 + t.indicator 1 1 :=
    fun t ↦ by
      rw [← lintegral_indicator_one (MeasurableSet.of_discrete), lintegral_count,
        tsum_fintype, Fin.sum_univ_two]
  have hprod : (Measure.dirac (0 : ℝ)).prod ((Measure.count : Measure (Fin 2)).prod Measure.count) =
      Measure.dirac ((0 : ℝ), (0 : Fin 2), (0 : Fin 2)) +
      Measure.dirac ((0 : ℝ), (0 : Fin 2), (1 : Fin 2)) +
      Measure.dirac ((0 : ℝ), (1 : Fin 2), (0 : Fin 2)) +
      Measure.dirac ((0 : ℝ), (1 : Fin 2), (1 : Fin 2)) := by
    ext s hs
    simp only [Measure.prod_apply hs, Measure.dirac_apply' _ hs, add_apply]
    rw [lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
    rw [Measure.prod_apply (hs.preimage measurable_prodMk_left)]
    simp only [lintegral_count, tsum_fintype, Fin.sum_univ_two, hcount,
      Set.indicator, Set.mem_preimage, Pi.one_apply]
    dsimp only [Set.preimage, Set.mem_ofPred_eq]
    ring
  have heval : ∀ u v : Fin 2 → ℝ,
      weightedVecDoubleIntDist (Measure.dirac (0 : ℝ)) Measure.count c α β 1 u v =
        (α 0 0 0 * |dist 0 (u 0) - dist 0 (v 0)| + β 0 0 0 * dist (0 - u 0) (0 - v 0)) +
        (α 0 0 1 * |dist 0 (u 0) - dist 0 (v 1)| + β 0 0 1 * dist (0 - u 0) (0 - v 1)) +
        (α 0 1 0 * |dist 0 (u 1) - dist 0 (v 0)| + β 0 1 0 * dist (0 - u 1) (0 - v 0)) +
        (α 0 1 1 * |dist 0 (u 1) - dist 0 (v 1)| + β 0 1 1 * dist (0 - u 1) (0 - v 1)) := by
    intro u v
    rw [weightedVecDoubleIntDist_def]
    rw [div_one, Real.rpow_one, hprod]
    simp only [lintegral_add_measure, lintegral_dirac, c, ENNReal.ofReal_one, mul_one,
      ENNReal.rpow_one]
    have hnn : ∀ x y : Fin 2, 0 ≤ α 0 x y * |dist 0 (u x) - dist 0 (v y)| +
        β 0 x y * dist (0 - u x) (0 - v y) := fun x y ↦ by
      have hα : 0 ≤ α 0 x y := by dsimp only [α]; split_ifs <;> norm_num
      have hβ : 0 ≤ β 0 x y := by dsimp only [β]; norm_num
      positivity
    have hof : ∀ x y : Fin 2,
        ENNReal.ofReal (α 0 x y) * ENNReal.ofReal |dist 0 (u x) - dist 0 (v y)| +
        ENNReal.ofReal (β 0 x y) * ENNReal.ofReal (dist (0 - u x) (0 - v y)) =
        ENNReal.ofReal (α 0 x y * |dist 0 (u x) - dist 0 (v y)| +
          β 0 x y * dist (0 - u x) (0 - v y)) := fun x y ↦ by
      have hα : 0 ≤ α 0 x y := by dsimp only [α]; split_ifs <;> norm_num
      have hβ : 0 ≤ β 0 x y := by dsimp only [β]; norm_num
      rw [← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul hβ,
        ← ENNReal.ofReal_add (mul_nonneg hα (abs_nonneg _)) (mul_nonneg hβ dist_nonneg)]
    rw [hof 0 0, hof 0 1, hof 1 0, hof 1 1]
    rw [← ENNReal.ofReal_add (hnn 0 0) (hnn 0 1),
      ← ENNReal.ofReal_add (add_nonneg (hnn 0 0) (hnn 0 1)) (hnn 1 0),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (hnn 0 0) (hnn 0 1)) (hnn 1 0)) (hnn 1 1),
      ENNReal.toReal_ofReal (add_nonneg (add_nonneg (add_nonneg (hnn 0 0) (hnn 0 1)) (hnn 1 0))
        (hnn 1 1))]
  rw [heval f g, heval g f]
  simp only [α, β, f, g, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
  norm_num

end Section32Errata

end Papers.arxiv_2503_10815
