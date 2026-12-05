module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Büttner, Rüdiger Kempf, Holger
   Wendland, "Numerical Aspects of the Tensor Product Multilevel Method for High-Dimensional,
   Kernel-Based Reconstruction on Sparse Grids", arXiv:2502.03881,
   https://arxiv.org/abs/2502.03881, DOI: https://doi.org/10.1007/s10915-025-03144-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03881.Defs

/-!
# Nodal Representation of Multilevel and Tensor Product Multilevel Operators

This module formalizes Section 3.2 (`\label{subsec:NodalRepresentation}`, `main.tex:532-571`) and
Appendix B (`\label{app:Proofs2}`, `main.tex:834-873`) of Markus Büttner, Rüdiger Kempf, and
Holger Wendland, *"Numerical Aspects of the Tensor Product Multilevel Method for High-Dimensional,
Kernel-Based Reconstruction on Sparse Grids"* (`arXiv:2502.03881`, 2025), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2502_03881.IsNestedSiteFamily`, `Papers.arxiv_2502_03881.firstLevel`,
  `Papers.arxiv_2502_03881.sitePos`: nested site hierarchies `X_1 \subset \cdots \subset X_L`,
  first-appearance level `u(y) \in \{1, \dots, L\}`, and level-wise site index `k(y, i)`
  (`main.tex:535-541`).
* `Papers.arxiv_2502_03881.localizedMultilevelOp`,
  `Papers.arxiv_2502_03881.multilevelApprox_eq_nodal`: localized multilevel operator
  `A_{\{u(y), \dots, L\}}` and nodal representation of the direction-wise multilevel operator
  (`\label{thrm:NodalRepresentationMultilevel}`, `main.tex:544-553`, proof `main.tex:836-868`).
* `Papers.arxiv_2502_03881.tpmlApprox_eq_nodal`, `Papers.arxiv_2502_03881.tpmlNodalLiteral`:
  nodal representation of the tensor product multilevel operator over the anisotropic sparse grid
  `\mathcal{H}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}`
  (`\label{thrm:NodalRepresentationTPML}`, `main.tex:557-564`, proof `main.tex:871-873`) with the
  corrected Smolyak sign `(-1)^{\|\boldsymbol{\beta}\|_1}`, alongside `tpmlNodalLiteral`
  preserving the printed `(-1)^{\|\boldsymbol{\beta}\|_1 + d}` sign for
  `README.md#formalization-notes`.

## Source correspondence

* `main.tex` (`\label{subsec:NodalRepresentation}`, lines 532--571,
  and `\label{app:Proofs2}`, lines 834--873).

## Formalization Notes

* In `\label{thrm:NodalRepresentationTPML}` (`main.tex:561`), the alternating sign is printed as
  `(-1)^{\|\boldsymbol{\beta}\|_1 + d}` rather than `(-1)^{\|\boldsymbol{\beta}\|_1}` (cf.
  Smolyak's combination formula at `main.tex:157` and `tpmlApprox_eq_smolyakCombination`), which
  introduces a spurious factor of `(-1)^d` when `d` is odd.
-/

@[expose] public section

namespace Papers.arxiv_2502_03881

open PaperLib

/-! ### 1. Nested Site Hierarchies, First-Appearance Level, and Level-Wise Site Index -/

/-- A sequence of site sets `X_1, \dots, X_L` (`main.tex:535-537`) is nested with injective
level-wise indexings `x_i : \mathrm{Fin}(N_i) \hookrightarrow \Omega` and
`X_i \subseteq X_{i+1}` for `1 \le i < L`. -/
def IsNestedSiteFamily {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (L : ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 L, Function.Injective (x i)) ∧
    (∀ i, 1 ≤ i → i < L → levelSiteFinset N x i ⊆ levelSiteFinset N x (i + 1))

/-- Definitional unfolding of `IsNestedSiteFamily`. -/
theorem isNestedSiteFamily_def {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (L : ℕ) :
    IsNestedSiteFamily N x L ↔
      (∀ i ∈ Finset.Icc 1 L, Function.Injective (x i)) ∧
        (∀ i, 1 ≤ i → i < L → levelSiteFinset N x i ⊆ levelSiteFinset N x (i + 1)) :=
  Iff.rfl

/-- Injectivity of the level-`i` site indexing in a nested site family. -/
theorem IsNestedSiteFamily.injective {Ω : Type*} [DecidableEq Ω] {N : ℕ → ℕ}
    {x : ∀ i, Fin (N i) → Ω} {L : ℕ} (h : IsNestedSiteFamily N x L)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 L) : Function.Injective (x i) :=
  h.1 i hi

/-- Monotonicity `X_a \subseteq X_b` for `1 \le a \le b \le L` in a nested site family. -/
theorem IsNestedSiteFamily.mono_siteFinset {Ω : Type*} [DecidableEq Ω] {N : ℕ → ℕ}
    {x : ∀ i, Fin (N i) → Ω} {L : ℕ} (h : IsNestedSiteFamily N x L)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    levelSiteFinset N x a ⊆ levelSiteFinset N x b := by
  induction b, hab using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k hak ih =>
    exact (ih (Nat.le_of_succ_le hb)).trans (h.2 k (ha.trans hak) (Nat.lt_of_succ_le hb))

/-- Truncation of a nested site family from `L_2` down to `L_1 \le L_2`. -/
theorem IsNestedSiteFamily.of_le {Ω : Type*} [DecidableEq Ω] {N : ℕ → ℕ}
    {x : ∀ i, Fin (N i) → Ω} {L₁ L₂ : ℕ} (h : IsNestedSiteFamily N x L₂) (hL : L₁ ≤ L₂) :
    IsNestedSiteFamily N x L₁ :=
  ⟨fun i hi ↦ h.1 i (Finset.Icc_subset_Icc_right hL hi),
    fun i hi1 hi2 ↦ h.2 i hi1 (lt_of_lt_of_le hi2 hL)⟩

/-- First-appearance level `u(y) \in \{1, \dots, L\}` of a site `y` in `X_1, \dots, X_L`
(`main.tex:540`). Defaults to `1` outside `\bigcup_{i=1}^L X_i`. -/
def firstLevel {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (L : ℕ) (y : Ω) : ℕ :=
  if h : ∃ i ∈ Finset.Icc 1 L, y ∈ levelSiteFinset N x i then
    ((Finset.Icc 1 L).filter fun i ↦ y ∈ levelSiteFinset N x i).min'
      (let ⟨i, hi, hy⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨hi, hy⟩⟩)
  else 1

/-- Definitional unfolding of `firstLevel`. -/
theorem firstLevel_def {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (L : ℕ) (y : Ω) :
    firstLevel N x L y =
      if h : ∃ i ∈ Finset.Icc 1 L, y ∈ levelSiteFinset N x i then
        ((Finset.Icc 1 L).filter fun i ↦ y ∈ levelSiteFinset N x i).min'
          (let ⟨i, hi, hy⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨hi, hy⟩⟩)
      else 1 := rfl

/-- When `1 \le L`, `firstLevel N x L y` always belongs to `\{1, \dots, L\}`. -/
theorem firstLevel_mem_Icc {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) {L : ℕ} (hL : 1 ≤ L) (y : Ω) :
    firstLevel N x L y ∈ Finset.Icc 1 L := by
  rw [firstLevel_def]
  split_ifs
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
  · exact Finset.left_mem_Icc.mpr hL

/-- Any site `y \in X_L` belongs to the site set at its first-appearance level `X_{u(y)}`. -/
theorem mem_levelSiteFinset_firstLevel {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) {L : ℕ} (hL : 1 ≤ L) {y : Ω}
    (hy : y ∈ levelSiteFinset N x L) :
    y ∈ levelSiteFinset N x (firstLevel N x L y) := by
  have hex : ∃ i ∈ Finset.Icc 1 L, y ∈ levelSiteFinset N x i :=
    ⟨L, Finset.right_mem_Icc.mpr hL, hy⟩
  rw [firstLevel_def]
  split_ifs
  exact (Finset.mem_filter.mp
    (Finset.min'_mem ((Finset.Icc 1 L).filter fun i ↦ y ∈ levelSiteFinset N x i) _)).2

/-- Minimality of `firstLevel`: if `i \in \{1, \dots, L\}` and `y \in X_i`, then `u(y) \le i`. -/
theorem firstLevel_le_of_mem {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) {L : ℕ} {y : Ω} {i : ℕ}
    (hi : i ∈ Finset.Icc 1 L) (hy : y ∈ levelSiteFinset N x i) :
    firstLevel N x L y ≤ i := by
  have hex : ∃ j ∈ Finset.Icc 1 L, y ∈ levelSiteFinset N x j := ⟨i, hi, hy⟩
  rw [firstLevel_def]
  split_ifs
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hi, hy⟩)

/-- Level-membership characterization in a nested site family: for `y \in X_L` and
`i \in \{1, \dots, L\}`, `u(y) \le i \iff y \in X_i` (`main.tex:540`). -/
theorem firstLevel_le_iff {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) {L : ℕ} (hL : 1 ≤ L) (hnest : IsNestedSiteFamily N x L)
    {y : Ω} (hy : y ∈ levelSiteFinset N x L) {i : ℕ} (hi : i ∈ Finset.Icc 1 L) :
    firstLevel N x L y ≤ i ↔ y ∈ levelSiteFinset N x i := by
  refine ⟨fun hle ↦ ?_, firstLevel_le_of_mem N x hi⟩
  have hu1 : 1 ≤ firstLevel N x L y := (Finset.mem_Icc.mp (firstLevel_mem_Icc N x hL y)).1
  have hiL : i ≤ L := (Finset.mem_Icc.mp hi).2
  exact hnest.mono_siteFinset hu1 hle hiL (mem_levelSiteFinset_firstLevel N x hL hy)

/-- Invariance of `firstLevel` under extending the maximum level from `L_1` to `L_2 \ge L_1`
when `y \in X_{L_1}`. -/
theorem firstLevel_invariant {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₁₂ : L₁ ≤ L₂)
    {y : Ω} (hy : y ∈ levelSiteFinset N x L₁) :
    firstLevel N x L₁ y = firstLevel N x L₂ y := by
  have hu₁_mem := firstLevel_mem_Icc N x hL₁ y
  have hy_u₁ := mem_levelSiteFinset_firstLevel N x hL₁ hy
  have hu₁_mem₂ : firstLevel N x L₁ y ∈ Finset.Icc 1 L₂ :=
    Finset.Icc_subset_Icc_right hL₁₂ hu₁_mem
  have hle₂ : firstLevel N x L₂ y ≤ firstLevel N x L₁ y :=
    firstLevel_le_of_mem N x hu₁_mem₂ hy_u₁
  have hL₂ : 1 ≤ L₂ := hL₁.trans hL₁₂
  have hu₂_mem := firstLevel_mem_Icc N x hL₂ y
  have hy_u₂ : y ∈ levelSiteFinset N x (firstLevel N x L₂ y) := by
    have hex : ∃ i ∈ Finset.Icc 1 L₂, y ∈ levelSiteFinset N x i :=
      ⟨firstLevel N x L₁ y, hu₁_mem₂, hy_u₁⟩
    rw [firstLevel_def]
    split_ifs
    exact (Finset.mem_filter.mp
      (Finset.min'_mem ((Finset.Icc 1 L₂).filter fun i ↦ y ∈ levelSiteFinset N x i) _)).2
  have hu₂_le_L₁ : firstLevel N x L₂ y ≤ L₁ :=
    hle₂.trans (Finset.mem_Icc.mp hu₁_mem).2
  have hle₁ : firstLevel N x L₁ y ≤ firstLevel N x L₂ y :=
    firstLevel_le_of_mem N x
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu₂_mem).1, hu₂_le_L₁⟩) hy_u₂
  exact le_antisymm hle₁ hle₂

/-- Level-wise site position `k(y, i) \in \mathrm{Fin}(N_i)` such that `x_i(k(y, i)) = y`
(`main.tex:540-541`). -/
noncomputable def sitePos {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (i : ℕ) (y : Ω) (hy : y ∈ levelSiteFinset N x i) : Fin (N i) :=
  Classical.choose (Finset.mem_image.mp hy)

/-- Definitional unfolding of `sitePos`. -/
theorem sitePos_def {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (i : ℕ) (y : Ω) (hy : y ∈ levelSiteFinset N x i) :
    sitePos N x i y hy = Classical.choose (Finset.mem_image.mp hy) := rfl

/-- Evaluating `x_i` at `sitePos N x i y hy` recovers `y`. -/
theorem x_sitePos {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (i : ℕ) (y : Ω) (hy : y ∈ levelSiteFinset N x i) :
    x i (sitePos N x i y hy) = y :=
  (Classical.choose_spec (Finset.mem_image.mp hy)).2

/-- Left inverse of `x_i` when `x_i` is injective: `sitePos N x i (x i k) hy = k`. -/
theorem sitePos_x {Ω : Type*} [DecidableEq Ω] {N : ℕ → ℕ}
    {x : ∀ i, Fin (N i) → Ω} {i : ℕ} (hinj : Function.Injective (x i))
    (k : Fin (N i)) (hy : x i k ∈ levelSiteFinset N x i) :
    sitePos N x i (x i k) hy = k :=
  hinj (x_sitePos N x i (x i k) hy)

/-- Proof irrelevance of `sitePos` in `hy` when `x_i` is injective. -/
theorem sitePos_congr {Ω : Type*} [DecidableEq Ω] {N : ℕ → ℕ}
    {x : ∀ i, Fin (N i) → Ω} {i : ℕ} (hinj : Function.Injective (x i))
    {y₁ y₂ : Ω} (hy12 : y₁ = y₂) (hy₁ : y₁ ∈ levelSiteFinset N x i)
    (hy₂ : y₂ ∈ levelSiteFinset N x i) :
    sitePos N x i y₁ hy₁ = sitePos N x i y₂ hy₂ :=
  hinj (by simp [x_sitePos, hy12])

/-! ### 2. Localized Multilevel Operator & Nodal Representation -/

/-- Localized multilevel operator `A_{\{u_0, \dots, L\}}(f)(z) =
\sum_{\emptyset \neq \mathfrak{u} \subseteq \{u_0, \dots, L\}} (-1)^{\#\mathfrak{u} + 1}
\mathcal{I}_{\mathfrak{u}}(f)(z)` (`main.tex:547`). -/
def localizedMultilevelOp {Ω : Type*} (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (u₀ L : ℕ) (f : Ω → ℝ) (z : Ω) : ℝ :=
  ∑ u ∈ (Finset.Icc u₀ L).powerset.filter Finset.Nonempty,
    ((-1 : ℝ) ^ (u.card + 1)) * KernelMultilevel.combinedOp N x χ u f z

/-- Definitional unfolding of `localizedMultilevelOp`. -/
theorem localizedMultilevelOp_def {Ω : Type*} (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (u₀ L : ℕ) (f : Ω → ℝ) :
    localizedMultilevelOp N x χ u₀ L f = fun z ↦
      ∑ u ∈ (Finset.Icc u₀ L).powerset.filter Finset.Nonempty,
        ((-1 : ℝ) ^ (u.card + 1)) * KernelMultilevel.combinedOp N x χ u f z := rfl

/-- Pointwise evaluation of `localizedMultilevelOp`. -/
@[simp, grind =]
theorem localizedMultilevelOp_apply {Ω : Type*} (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (u₀ L : ℕ) (f : Ω → ℝ) (z : Ω) :
    localizedMultilevelOp N x χ u₀ L f z =
      ∑ u ∈ (Finset.Icc u₀ L).powerset.filter Finset.Nonempty,
        ((-1 : ℝ) ^ (u.card + 1)) * KernelMultilevel.combinedOp N x χ u f z := rfl

private theorem orderEmbOfFin_zero_eq_min' {u : Finset ℕ} (hu : u.Nonempty) :
    u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩ = u.min' hu := by
  have : NeZero u.card := ⟨hu.card_pos.ne'⟩
  refine le_antisymm ?_ (Finset.min'_le _ _ (Finset.orderEmbOfFin_mem u rfl _))
  refine Finset.le_min' u hu _ fun a ha ↦ ?_
  obtain ⟨r, hr⟩ := (Finset.orderIsoOfFin u rfl).surjective ⟨a, ha⟩
  have ha_eq : u.orderEmbOfFin rfl r = a := congrArg Subtype.val hr
  rw [← ha_eq]
  exact (u.orderEmbOfFin rfl).monotone (Fin.zero_le r)

private theorem sum_subset_attach {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) (g : α → ℝ) :
    ∑ w ∈ s, g w = ∑ y ∈ t.attach, if y.1 ∈ s then g y.1 else 0 := by
  conv_rhs => rw [Finset.sum_attach t (fun w ↦ if w ∈ s then g w else 0)]
  rw [← Finset.sum_subset (f := fun w ↦ if w ∈ s then g w else 0) hst
    (fun w _ hw_not ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hw_not)]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  exact (ite_eq_left_iff.mpr fun h ↦ absurd hw h).symm

private theorem fin_cast_x {N : ℕ → ℕ} {Ω : Type*} (x : ∀ i, Fin (N i) → Ω)
    {i j : ℕ} (hij : i = j) (k : Fin (N j)) :
    x i (Fin.cast (congrArg N hij.symm) k) = x j k := by
  subst hij
  rfl

private theorem fin_cast_sitePos {Ω : Type*} [DecidableEq Ω] {N : ℕ → ℕ}
    {x : ∀ i, Fin (N i) → Ω} {i j : ℕ} (hij : i = j)
    (hinj : Function.Injective (x j)) (y : Ω)
    (hyj : y ∈ levelSiteFinset N x j) (hyi : y ∈ levelSiteFinset N x i) :
    Fin.cast (congrArg N hij.symm) (sitePos N x j y hyj) = sitePos N x i y hyi := by
  subst hij
  exact sitePos_congr hinj rfl hyj hyi

private def combinedOpAtFirst {Ω : Type*} (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (u : Finset ℕ) (hu : u.Nonempty)
    (k₁ : Fin (N (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩))) (z : Ω) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r)) ↦
      k ⟨0, hu.card_pos⟩ = k₁),
    KernelMultilevel.pathCoeff x χ u k *
      χ (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩)
        (k ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩) z

private theorem combinedOp_eq_sum_combinedOpAtFirst {Ω : Type*} (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    {u : Finset ℕ} (hu : u.Nonempty) (f : Ω → ℝ) (z : Ω) :
    KernelMultilevel.combinedOp N x χ u f z =
      ∑ k₁ : Fin (N (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩)),
        f (x (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) k₁) *
          combinedOpAtFirst N x χ u hu k₁ z := by
  rw [KernelMultilevel.combinedOp_def]
  dsimp only
  split_ifs
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r)) ↦ k ⟨0, hu.card_pos⟩)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [combinedOpAtFirst, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ⟨0, hu.card_pos⟩ = k₁ := (Finset.mem_filter.mp hk).2
  rw [hk0]
  ring

private theorem combinedOp_lagrange_eq_combinedOpAtFirst {Ω : Type*} [DecidableEq Ω]
    (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    {L : ℕ} (hnest : IsNestedSiteFamily N x L)
    (hcard : ∀ k m : Fin (N L), χ L k (x L m) = if k = m then 1 else 0)
    {u : Finset ℕ} (hu : u.Nonempty) (hu_sub : u ⊆ Finset.Icc 1 L)
    {y : Ω} (hyL : y ∈ levelSiteFinset N x L)
    (hyu₁ : y ∈ levelSiteFinset N x (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩)) (z : Ω) :
    KernelMultilevel.combinedOp N x χ u (χ L (sitePos N x L y hyL)) z =
      combinedOpAtFirst N x χ u hu
        (sitePos N x (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) y hyu₁) z := by
  rw [combinedOp_eq_sum_combinedOpAtFirst N x χ hu]
  set u₁ := u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩
  have hu₁_mem : u₁ ∈ Finset.Icc 1 L := hu_sub (Finset.orderEmbOfFin_mem u rfl _)
  have hu₁_bounds := Finset.mem_Icc.mp hu₁_mem
  have hinju₁ : Function.Injective (x u₁) := hnest.injective hu₁_mem
  set k₁_star := sitePos N x u₁ y hyu₁
  rw [Finset.sum_eq_single k₁_star]
  · have hx_eq : x u₁ k₁_star = x L (sitePos N x L y hyL) := by
      simp [k₁_star, x_sitePos]
    rw [hx_eq, hcard]
    split_ifs with h
    · ring
    · exact absurd rfl h
  · intro k₁ _ hk₁_ne
    have hk₁_memL : x u₁ k₁ ∈ levelSiteFinset N x L :=
      hnest.mono_siteFinset hu₁_bounds.1 hu₁_bounds.2 le_rfl
        (Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _, rfl⟩)
    have hneq_pos : sitePos N x L y hyL ≠ sitePos N x L (x u₁ k₁) hk₁_memL := by
      intro heq
      have hy_eq : y = x u₁ k₁ := by
        simpa [x_sitePos] using congrArg (x L) heq
      have hk₁_eq : k₁ = k₁_star := by
        apply hinju₁
        simp [k₁_star, x_sitePos, hy_eq]
      exact hk₁_ne hk₁_eq
    have hx_k₁ : x u₁ k₁ = x L (sitePos N x L (x u₁ k₁) hk₁_memL) := by simp [x_sitePos]
    rw [hx_k₁, hcard]
    split_ifs with h
    · exact absurd h hneq_pos
    · ring
  · intro hnot
    exact absurd (Finset.mem_univ k₁_star) hnot

private def minLevelOrOne (u : Finset ℕ) : ℕ :=
  if hu : u.Nonempty then u.min' hu else 1

private theorem filter_orderedSubsets_minLevelOrOne {u₀ u₁ L : ℕ}
    (hu₀ : u₀ ∈ Finset.Icc 1 L) (hu₁ : u₁ ∈ Finset.Icc u₀ L) :
    ((Finset.Icc 1 L).powerset.filter Finset.Nonempty).filter (fun u ↦ minLevelOrOne u = u₁) =
      ((Finset.Icc u₀ L).powerset.filter Finset.Nonempty).filter
        (fun u ↦ minLevelOrOne u = u₁) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun ⟨⟨hsub, hne⟩, hmin⟩ ↦ ⟨⟨fun a ha ↦ ?_, hne⟩, hmin⟩,
    fun ⟨⟨hsub, hne⟩, hmin⟩ ↦ ⟨⟨hsub.trans (Finset.Icc_subset_Icc_left (Finset.mem_Icc.mp hu₀).1),
      hne⟩, hmin⟩⟩
  dsimp only [minLevelOrOne] at hmin
  split_ifs at hmin
  refine Finset.mem_Icc.mpr ⟨?_, (Finset.mem_Icc.mp (hsub ha)).2⟩
  calc
    u₀ ≤ u₁ := (Finset.mem_Icc.mp hu₁).1
    _ = u.min' hne := hmin.symm
    _ ≤ a := Finset.min'_le u a ha

/-- **Nodal representation of the direction-wise multilevel operator**
(`\label{thrm:NodalRepresentationMultilevel}`, `main.tex:544-553`, proof `main.tex:836-868`):
for a nested site family `X_1 \subset \cdots \subset X_L` and cardinal/Lagrange basis
`\chi_{L,k}(x_{L,m}) = \delta_{km}` on level `L`,
`A_L(f)(z) = \sum_{y \in X_L} f(y) A_{\{u(y), \dots, L\}} \chi_{L, k(y, L)}(z)`. -/
theorem multilevelApprox_eq_nodal {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    {L : ℕ} (hL : 1 ≤ L) (hnest : IsNestedSiteFamily N x L)
    (hcard : ∀ k m : Fin (N L), χ L k (x L m) = if k = m then 1 else 0)
    (f : Ω → ℝ) (z : Ω) :
    KernelMultilevel.multilevelApprox N x χ L f z =
      ∑ y ∈ (levelSiteFinset N x L).attach,
        f y.1 * localizedMultilevelOp N x χ (firstLevel N x L y.1) L
          (χ L (sitePos N x L y.1 y.2)) z := by
  rw [KernelMultilevel.multilevelApprox_apply]
  set S₁ := (Finset.Icc 1 L).powerset.filter Finset.Nonempty
  have hmaps₁ : ∀ u ∈ S₁, minLevelOrOne u ∈ Finset.Icc 1 L := by
    intro u hu
    obtain ⟨hsub, hne⟩ := Finset.mem_filter.mp hu
    dsimp only [minLevelOrOne]
    split_ifs
    exact (Finset.mem_powerset.mp hsub) (Finset.min'_mem u hne)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps₁]
  have hstep1 :
      (∑ u₁ ∈ Finset.Icc 1 L,
        ∑ u ∈ S₁.filter (fun u ↦ minLevelOrOne u = u₁),
          ((-1 : ℝ) ^ (u.card + 1)) * KernelMultilevel.combinedOp N x χ u f z) =
      ∑ u₁ ∈ Finset.Icc 1 L,
        ∑ y ∈ (levelSiteFinset N x L).attach,
          if hyu₁ : y.1 ∈ levelSiteFinset N x u₁ then
            f y.1 *
              ∑ u ∈ S₁.filter (fun u ↦ minLevelOrOne u = u₁),
                ((-1 : ℝ) ^ (u.card + 1)) *
                  KernelMultilevel.combinedOp N x χ u (χ L (sitePos N x L y.1 y.2)) z
          else 0 := by
    refine Finset.sum_congr rfl fun u₁ hu₁ ↦ ?_
    have hu₁_bounds := Finset.mem_Icc.mp hu₁
    have hinju₁ : Function.Injective (x u₁) := hnest.injective hu₁
    have hinner :
        (∑ u ∈ S₁.filter (fun u ↦ minLevelOrOne u = u₁),
          ((-1 : ℝ) ^ (u.card + 1)) * KernelMultilevel.combinedOp N x χ u f z) =
        ∑ u ∈ S₁.filter (fun u ↦ minLevelOrOne u = u₁),
          ∑ y ∈ (levelSiteFinset N x L).attach,
            if hyu₁ : y.1 ∈ levelSiteFinset N x u₁ then
              f y.1 * (((-1 : ℝ) ^ (u.card + 1)) *
                KernelMultilevel.combinedOp N x χ u (χ L (sitePos N x L y.1 y.2)) z)
            else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      obtain ⟨huS₁, hmin⟩ := Finset.mem_filter.mp hu
      obtain ⟨hsub, hne⟩ := Finset.mem_filter.mp huS₁
      have hu_sub : u ⊆ Finset.Icc 1 L := Finset.mem_powerset.mp hsub
      have hmin_eq : u.orderEmbOfFin rfl ⟨0, hne.card_pos⟩ = u₁ := by
        rw [orderEmbOfFin_zero_eq_min' hne]
        dsimp only [minLevelOrOne] at hmin
        split_ifs at hmin
        exact hmin
      rw [combinedOp_eq_sum_combinedOpAtFirst N x χ hne f z, Finset.mul_sum]
      let e : Fin (N (u.orderEmbOfFin rfl ⟨0, hne.card_pos⟩)) ≃ Fin (N u₁) :=
        { toFun := Fin.cast (congrArg N hmin_eq)
          invFun := Fin.cast (congrArg N hmin_eq.symm)
          left_inv := fun k ↦ by ext; rfl
          right_inv := fun k ↦ by ext; rfl }
      rw [Fintype.sum_equiv e
        (fun k₀ ↦ ((-1 : ℝ) ^ (u.card + 1)) *
          (f (x (u.orderEmbOfFin rfl ⟨0, hne.card_pos⟩) k₀) *
            combinedOpAtFirst N x χ u hne k₀ z))
        (fun k₁ ↦ ((-1 : ℝ) ^ (u.card + 1)) *
          (f (x (u.orderEmbOfFin rfl ⟨0, hne.card_pos⟩) (e.symm k₁)) *
            combinedOpAtFirst N x χ u hne (e.symm k₁) z))
        (fun k₀ ↦ by simp)]
      let g_site : Ω → ℝ := fun w ↦
        if hyw : w ∈ levelSiteFinset N x u₁ then
          f w * (((-1 : ℝ) ^ (u.card + 1)) *
            combinedOpAtFirst N x χ u hne (e.symm (sitePos N x u₁ w hyw)) z)
        else 0
      have hsum_k₁ :
          (∑ k₁ : Fin (N u₁),
            ((-1 : ℝ) ^ (u.card + 1)) *
              (f (x (u.orderEmbOfFin rfl ⟨0, hne.card_pos⟩) (e.symm k₁)) *
                combinedOpAtFirst N x χ u hne (e.symm k₁) z)) =
          ∑ w ∈ levelSiteFinset N x u₁, g_site w := by
        have himg : ∑ w ∈ levelSiteFinset N x u₁, g_site w =
            ∑ k₁ : Fin (N u₁), g_site (x u₁ k₁) :=
          Finset.sum_image (fun _ _ _ _ h ↦ hinju₁ h)
        rw [himg]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        have hmem_k₁ : x u₁ k₁ ∈ levelSiteFinset N x u₁ :=
          Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _, rfl⟩
        dsimp only [g_site]
        split_ifs
        rw [sitePos_x hinju₁ k₁ hmem_k₁]
        have hx_cast :
            x (u.orderEmbOfFin rfl ⟨0, hne.card_pos⟩) (e.symm k₁) = x u₁ k₁ :=
          fin_cast_x x hmin_eq k₁
        rw [hx_cast]
        ring
      have hsub_L : levelSiteFinset N x u₁ ⊆ levelSiteFinset N x L :=
        hnest.mono_siteFinset hu₁_bounds.1 hu₁_bounds.2 le_rfl
      rw [hsum_k₁, sum_subset_attach hsub_L g_site]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [g_site]
      split_ifs with hyu₁
      · have hyu₁' : y.1 ∈ levelSiteFinset N x (u.orderEmbOfFin rfl ⟨0, hne.card_pos⟩) := by
          rwa [hmin_eq]
        rw [combinedOp_lagrange_eq_combinedOpAtFirst N x χ hnest hcard hne hu_sub y.2 hyu₁' z]
        have hpos_cast :
            e.symm (sitePos N x u₁ y.1 hyu₁) =
              sitePos N x (u.orderEmbOfFin rfl ⟨0, hne.card_pos⟩) y.1 hyu₁' :=
          fin_cast_sitePos hmin_eq hinju₁ y.1 hyu₁ hyu₁'
        rw [hpos_cast]
      · rfl
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hyu₁
    · rw [← Finset.mul_sum]
    · simp
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hu₀_mem : firstLevel N x L y.1 ∈ Finset.Icc 1 L := firstLevel_mem_Icc N x hL y.1
  have hrew :
      (∑ u₁ ∈ Finset.Icc 1 L,
        if hyu₁ : y.1 ∈ levelSiteFinset N x u₁ then
          f y.1 *
            ∑ u ∈ S₁.filter (fun u ↦ minLevelOrOne u = u₁),
              ((-1 : ℝ) ^ (u.card + 1)) *
                KernelMultilevel.combinedOp N x χ u (χ L (sitePos N x L y.1 y.2)) z
        else 0) =
      f y.1 *
        ∑ u₁ ∈ Finset.Icc (firstLevel N x L y.1) L,
          ∑ u ∈ S₁.filter (fun u ↦ minLevelOrOne u = u₁),
            ((-1 : ℝ) ^ (u.card + 1)) *
              KernelMultilevel.combinedOp N x χ u (χ L (sitePos N x L y.1 y.2)) z := by
    have hcond :
        (∑ u₁ ∈ Finset.Icc 1 L,
          if hyu₁ : y.1 ∈ levelSiteFinset N x u₁ then
            f y.1 *
              ∑ u ∈ S₁.filter (fun u ↦ minLevelOrOne u = u₁),
                ((-1 : ℝ) ^ (u.card + 1)) *
                  KernelMultilevel.combinedOp N x χ u (χ L (sitePos N x L y.1 y.2)) z
          else 0) =
        ∑ u₁ ∈ (Finset.Icc 1 L).filter (fun u₁ ↦ firstLevel N x L y.1 ≤ u₁),
          f y.1 *
            ∑ u ∈ S₁.filter (fun u ↦ minLevelOrOne u = u₁),
              ((-1 : ℝ) ^ (u.card + 1)) *
                KernelMultilevel.combinedOp N x χ u (χ L (sitePos N x L y.1 y.2)) z := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u₁ hu₁ ↦ ?_
      have hiff := firstLevel_le_iff N x hL hnest y.2 hu₁
      by_cases hle : firstLevel N x L y.1 ≤ u₁
      · have hyu₁ : y.1 ∈ levelSiteFinset N x u₁ := hiff.mp hle
        simp [hyu₁, hle]
      · have hyu₁ : y.1 ∉ levelSiteFinset N x u₁ := fun h ↦ hle (hiff.mpr h)
        simp [hyu₁, hle]
    have hfilter_icc :
        (Finset.Icc 1 L).filter (fun u₁ ↦ firstLevel N x L y.1 ≤ u₁) =
          Finset.Icc (firstLevel N x L y.1) L := by
      ext u₁
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have h1 : 1 ≤ firstLevel N x L y.1 := (Finset.mem_Icc.mp hu₀_mem).1
      omega
    rw [hcond, hfilter_icc, ← Finset.mul_sum]
  rw [hrew, localizedMultilevelOp_apply]
  congr 1
  set S₀ := (Finset.Icc (firstLevel N x L y.1) L).powerset.filter Finset.Nonempty
  have hmaps₀ : ∀ u ∈ S₀, minLevelOrOne u ∈ Finset.Icc (firstLevel N x L y.1) L := by
    intro u hu
    obtain ⟨hsub, hne⟩ := Finset.mem_filter.mp hu
    dsimp only [minLevelOrOne]
    split_ifs
    exact (Finset.mem_powerset.mp hsub) (Finset.min'_mem u hne)
  calc
    (∑ u₁ ∈ Finset.Icc (firstLevel N x L y.1) L,
        ∑ u ∈ S₁.filter (fun u ↦ minLevelOrOne u = u₁),
          ((-1 : ℝ) ^ (u.card + 1)) *
            KernelMultilevel.combinedOp N x χ u (χ L (sitePos N x L y.1 y.2)) z) =
      ∑ u₁ ∈ Finset.Icc (firstLevel N x L y.1) L,
        ∑ u ∈ S₀.filter (fun u ↦ minLevelOrOne u = u₁),
          ((-1 : ℝ) ^ (u.card + 1)) *
            KernelMultilevel.combinedOp N x χ u (χ L (sitePos N x L y.1 y.2)) z := by
      refine Finset.sum_congr rfl fun u₁ hu₁ ↦ ?_
      rw [filter_orderedSubsets_minLevelOrOne hu₀_mem hu₁]
    _ = ∑ u ∈ S₀,
          ((-1 : ℝ) ^ (u.card + 1)) *
            KernelMultilevel.combinedOp N x χ u (χ L (sitePos N x L y.1 y.2)) z :=
      Finset.sum_fiberwise_of_maps_to hmaps₀ _

/-- Unattached corollary of `multilevelApprox_eq_nodal` summing over
`y ∈ levelSiteFinset N x L`. -/
theorem multilevelApprox_eq_nodal_sum {Ω : Type*} [DecidableEq Ω] (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    {L : ℕ} (hL : 1 ≤ L) (hnest : IsNestedSiteFamily N x L)
    (hcard : ∀ k m : Fin (N L), χ L k (x L m) = if k = m then 1 else 0)
    (f : Ω → ℝ) (z : Ω) :
    KernelMultilevel.multilevelApprox N x χ L f z =
      ∑ y ∈ levelSiteFinset N x L,
        if hy : y ∈ levelSiteFinset N x L then
          f y * localizedMultilevelOp N x χ (firstLevel N x L y) L
            (χ L (sitePos N x L y hy)) z
        else 0 := by
  rw [multilevelApprox_eq_nodal N x χ hL hnest hcard f z,
    ← Finset.sum_attach (levelSiteFinset N x L)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · rfl
  · exact absurd y.2 hy

/-! ### 3. Nodal Representation of the Tensor Product Multilevel Operator -/

private theorem tensorMultilevelOp_congr_on_box {d : ℕ} {Ω : Fin d → Type*}
    [∀ j, DecidableEq (Ω j)] (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    {lam : Fin d → ℕ} {L_max : Fin d → ℕ}
    (hlam_le : ∀ j, lam j ≤ L_max j) (hnest : ∀ j, IsNestedSiteFamily (N j) (x j) (L_max j))
    {f₁ f₂ : (∀ j, Ω j) → ℝ}
    (hf : ∀ y ∈ Fintype.piFinset (fun j ↦ levelSiteFinset (N j) (x j) (lam j)), f₁ y = f₂ y)
    (z : ∀ j, Ω j) :
    tensorMultilevelOp N x χ lam f₁ z = tensorMultilevelOp N x χ lam f₂ z := by
  rw [tensorMultilevelOp_def, tensorMultilevelOp_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hu : ∀ j, ((u j).1).Nonempty := fun j ↦ (Finset.mem_filter.mp (u j).2).2
  rw [tensorCombinedOp_of_nonempty N x χ hu, tensorCombinedOp_of_nonempty N x χ hu]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  refine hf _ (Fintype.mem_piFinset.mpr fun j ↦ ?_)
  have hb := orderEmb_mem_Icc_of_mem_orderedSubsets (u j).2 ⟨0, (hu j).card_pos⟩
  exact (hnest j).mono_siteFinset hb.1 hb.2 (hlam_le j)
    (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)

private theorem tensorMultilevelOp_eq_box_nodal {d : ℕ} {Ω : Fin d → Type*}
    [∀ j, DecidableEq (Ω j)] (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    {lam : Fin d → ℕ} {L_max : Fin d → ℕ}
    (hlam_ge : ∀ j, 1 ≤ lam j) (hlam_le : ∀ j, lam j ≤ L_max j)
    (hnest : ∀ j, IsNestedSiteFamily (N j) (x j) (L_max j))
    (hcard : ∀ j, ∀ i ∈ Finset.Icc 1 (L_max j),
      ∀ k m : Fin (N j i), χ j i k (x j i m) = if k = m then 1 else 0)
    (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) :
    tensorMultilevelOp N x χ lam f z =
      ∑ w ∈ Fintype.piFinset (fun j ↦ levelSiteFinset (N j) (x j) (lam j)),
        f w * ∏ j : Fin d,
          (if hyj : w j ∈ levelSiteFinset (N j) (x j) (lam j) then
            localizedMultilevelOp (N j) (x j) (χ j)
              (firstLevel (N j) (x j) (lam j) (w j)) (lam j)
              (χ j (lam j) (sitePos (N j) (x j) (lam j) (w j) hyj)) (z j)
          else 0) := by
  set B := Fintype.piFinset (fun j ↦ levelSiteFinset (N j) (x j) (lam j))
  let f_proj : (∀ j, Ω j) → ℝ := fun y ↦
    ∑ w ∈ B, f w * ∏ j : Fin d, (if y j = w j then 1 else 0)
  have hf_eq : ∀ y ∈ B, f y = f_proj y := by
    intro y hy
    dsimp only [f_proj]
    rw [Finset.sum_eq_single y]
    · simp
    · intro w _ hwy
      have hex : ∃ j : Fin d, y j ≠ w j := by
        by_contra hall
        push Not at hall
        exact hwy (funext fun j ↦ (hall j).symm)
      obtain ⟨j₀, hj₀⟩ := hex
      have hprod : (∏ j : Fin d, (if y j = w j then (1 : ℝ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hj₀)
      rw [hprod, mul_zero]
    · intro hnot
      exact absurd hy hnot
  rw [tensorMultilevelOp_congr_on_box N x χ hlam_le hnest hf_eq z]
  dsimp only [f_proj]
  rw [tensorMultilevelOp_def]
  have hlin :
      (∑ u : ∀ j : Fin d, orderedSubsets (lam j),
        ((-1 : ℝ) ^ (d + ∑ j : Fin d, (u j).1.card)) *
          tensorCombinedOp N x χ (fun j ↦ (u j).1)
            (fun y ↦ ∑ w ∈ B, f w * ∏ j : Fin d, (if y j = w j then 1 else 0)) z) =
      ∑ w ∈ B, f w *
        tensorMultilevelOp N x χ lam (fun y ↦ ∏ j : Fin d, (if y j = w j then 1 else 0)) z := by
    conv_rhs => simp only [tensorMultilevelOp_def]
    simp_rw [tensorCombinedOp_of_nonempty N x χ
      (fun j ↦ (Finset.mem_filter.mp (_ : orderedSubsets (lam j)).2).2)]
    have hstep_u : ∀ u : ∀ j : Fin d, orderedSubsets (lam j),
        ((-1 : ℝ) ^ (d + ∑ j : Fin d, (u j).1.card)) *
          (∑ k : ∀ j : Fin d, (r : Fin (u j).1.card) →
              Fin (N j ((u j).1.orderEmbOfFin rfl r)),
            (∑ w ∈ B, f w * ∏ j : Fin d,
              if x j ((u j).1.orderEmbOfFin rfl ⟨0, (Finset.mem_filter.mp (u j).2).2.card_pos⟩)
                (k j ⟨0, (Finset.mem_filter.mp (u j).2).2.card_pos⟩) = w j then 1 else 0) *
            (∏ j : Fin d, tpmlPathCoeff (x j) (χ j) (u j).1 (k j)) *
            (∏ j : Fin d,
              have hu : (u j).1.Nonempty := (Finset.mem_filter.mp (u j).2).2
              have hlast : (u j).1.card - 1 < (u j).1.card :=
                Nat.sub_lt hu.card_pos zero_lt_one
              χ j ((u j).1.orderEmbOfFin rfl ⟨(u j).1.card - 1, hlast⟩)
                (k j ⟨(u j).1.card - 1, hlast⟩) (z j))) =
        ∑ w ∈ B, f w *
          (((-1 : ℝ) ^ (d + ∑ j : Fin d, (u j).1.card)) *
            ∑ k : ∀ j : Fin d, (r : Fin (u j).1.card) →
                Fin (N j ((u j).1.orderEmbOfFin rfl r)),
              (∏ j : Fin d,
                if x j ((u j).1.orderEmbOfFin rfl ⟨0, (Finset.mem_filter.mp (u j).2).2.card_pos⟩)
                  (k j ⟨0, (Finset.mem_filter.mp (u j).2).2.card_pos⟩) = w j then 1 else 0) *
              (∏ j : Fin d, tpmlPathCoeff (x j) (χ j) (u j).1 (k j)) *
              (∏ j : Fin d,
                have hu : (u j).1.Nonempty := (Finset.mem_filter.mp (u j).2).2
                have hlast : (u j).1.card - 1 < (u j).1.card :=
                  Nat.sub_lt hu.card_pos zero_lt_one
                χ j ((u j).1.orderEmbOfFin rfl ⟨(u j).1.card - 1, hlast⟩)
                  (k j ⟨(u j).1.card - 1, hlast⟩) (z j))) := by
      intro u
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp_rw [hstep_u]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  rw [hlin]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  congr 1
  rw [tensorMultilevelOp_pureTensor N x χ lam (fun j t ↦ if t = w j then 1 else 0) z]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hwj : w j ∈ levelSiteFinset (N j) (x j) (lam j) := (Fintype.mem_piFinset.mp hw) j
  have hlamj_mem : lam j ∈ Finset.Icc 1 (L_max j) :=
    Finset.mem_Icc.mpr ⟨hlam_ge j, hlam_le j⟩
  rw [multilevelApprox_eq_nodal_sum (N j) (x j) (χ j) (hlam_ge j)
    ((hnest j).of_le (hlam_le j)) (hcard j (lam j) hlamj_mem)]
  rw [Finset.sum_eq_single (w j)]
  · split_ifs with h
    · simp
    · exact absurd rfl h
  · intro yj _ hyjw
    split_ifs
    simp
  · intro hnot
    exact absurd hwj hnot

/-- **Nodal representation of the Tensor Product Multilevel (TPML) operator**
(`\label{thrm:NodalRepresentationTPML}`, `main.tex:557-564`, proof `main.tex:871-873`, with the
repaired Smolyak sign `(-1)^{\|\boldsymbol{\beta}\|_1}`): for direction-wise nested site
families up to `L_max j \ge \lambda_{j,\max}` and level-wise cardinal/Lagrange basis functions,
`\mathcal{A}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}(\mathbf{f})(\mathbf{z})` reduces to a
nodal sum over the anisotropic sparse grid
`\mathcal{H}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}`. -/
theorem tpmlApprox_eq_nodal {d : ℕ} [NeZero d] {Ω : Fin d → Type*}
    [∀ j, DecidableEq (Ω j)] (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (ω : Fin d → ℝ) (ℓ : ℝ)
    {L_max : Fin d → ℕ} (hL_max : ∀ j, SparseGrid.anisotropicMaxLevel ω ℓ j ≤ L_max j)
    (hnest : ∀ j, IsNestedSiteFamily (N j) (x j) (L_max j))
    (hcard : ∀ j, ∀ i ∈ Finset.Icc 1 (L_max j),
      ∀ k m : Fin (N j i), χ j i k (x j i m) = if k = m then 1 else 0)
    (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) :
    tpmlApprox N x χ ω ℓ f z =
      ∑ y ∈ (SparseGrid.anisotropicSparseGrid
          (fun j i ↦ levelSiteFinset (N j) (x j) i) ω ℓ).attach,
        f y.1 *
          ∑ lam ∈ (SparseGrid.anisotropicSurface ω ℓ).filter
              (fun lam ↦ ∀ j, firstLevel (N j) (x j) (L_max j) (y.1 j) ≤ lam j),
            ∑ β : Fin d → Fin 2,
              if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
                ((-1 : ℝ) ^ (∑ j : Fin d, (β j : ℕ))) *
                  ∏ j : Fin d,
                    (if hyj : y.1 j ∈ levelSiteFinset (N j) (x j) (lam j) then
                      localizedMultilevelOp (N j) (x j) (χ j)
                        (firstLevel (N j) (x j) (lam j) (y.1 j)) (lam j)
                        (χ j (lam j) (sitePos (N j) (x j) (lam j) (y.1 j) hyj)) (z j)
                    else 0)
              else 0 := by
  rw [tpmlApprox_eq_smolyakCombination]
  set H := SparseGrid.anisotropicSparseGrid
    (fun j i ↦ levelSiteFinset (N j) (x j) i) ω ℓ
  have hL_ge : ∀ j, 1 ≤ L_max j := fun j ↦
    (SparseGrid.one_le_anisotropicMaxLevel ω ℓ j).trans (hL_max j)
  have hH_Lmax : ∀ y ∈ H, ∀ j, y j ∈ levelSiteFinset (N j) (x j) (L_max j) := by
    intro y hy j
    obtain ⟨lam, hlam, hyj⟩ := SparseGrid.mem_anisotropicSparseGrid_iff.mp hy
    exact (hnest j).mono_siteFinset
      (SparseGrid.one_le_of_mem_anisotropicOneIdxSet hlam j)
      ((SparseGrid.le_anisotropicMaxLevel_of_mem hlam j).trans (hL_max j))
      le_rfl (hyj j)
  have hlam_rew :
      (∑ lam ∈ SparseGrid.anisotropicSurface ω ℓ,
        ∑ β : Fin d → Fin 2,
          if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
            ((-1 : ℝ) ^ (∑ j : Fin d, (β j : ℕ))) * tensorMultilevelOp N x χ lam f z
          else 0) =
      ∑ lam ∈ SparseGrid.anisotropicSurface ω ℓ,
        ∑ y ∈ H.attach,
          if ∀ j, firstLevel (N j) (x j) (L_max j) (y.1 j) ≤ lam j then
            f y.1 *
              ∑ β : Fin d → Fin 2,
                if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
                  ((-1 : ℝ) ^ (∑ j : Fin d, (β j : ℕ))) *
                    ∏ j : Fin d,
                      (if hyj : y.1 j ∈ levelSiteFinset (N j) (x j) (lam j) then
                        localizedMultilevelOp (N j) (x j) (χ j)
                          (firstLevel (N j) (x j) (lam j) (y.1 j)) (lam j)
                          (χ j (lam j) (sitePos (N j) (x j) (lam j) (y.1 j) hyj)) (z j)
                      else 0)
                else 0
          else 0 := by
    refine Finset.sum_congr rfl fun lam hlam ↦ ?_
    have hlam_one : lam ∈ SparseGrid.anisotropicOneIdxSet ω ℓ :=
      SparseGrid.anisotropicSurface_subset ω ℓ hlam
    have hlam_ge : ∀ j, 1 ≤ lam j := SparseGrid.one_le_of_mem_anisotropicOneIdxSet hlam_one
    have hlam_le : ∀ j, lam j ≤ L_max j := fun j ↦
      (SparseGrid.le_anisotropicMaxLevel_of_mem hlam_one j).trans (hL_max j)
    have hB_sub : Fintype.piFinset (fun j ↦ levelSiteFinset (N j) (x j) (lam j)) ⊆ H := by
      intro w hw
      exact SparseGrid.mem_anisotropicSparseGrid_iff.mpr
        ⟨lam, hlam_one, Fintype.mem_piFinset.mp hw⟩
    rw [tensorMultilevelOp_eq_box_nodal N x χ hlam_ge hlam_le hnest hcard f z]
    let g_box : (∀ j, Ω j) → ℝ := fun w ↦
      f w * ∏ j : Fin d,
        (if hyj : w j ∈ levelSiteFinset (N j) (x j) (lam j) then
          localizedMultilevelOp (N j) (x j) (χ j)
            (firstLevel (N j) (x j) (lam j) (w j)) (lam j)
            (χ j (lam j) (sitePos (N j) (x j) (lam j) (w j) hyj)) (z j)
        else 0)
    have hsum_box :
        (∑ w ∈ Fintype.piFinset (fun j ↦ levelSiteFinset (N j) (x j) (lam j)), g_box w) =
          ∑ y ∈ H.attach,
            if ∀ j, firstLevel (N j) (x j) (L_max j) (y.1 j) ≤ lam j then g_box y.1 else 0 := by
      rw [sum_subset_attach hB_sub g_box]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hiff : (∀ j, firstLevel (N j) (x j) (L_max j) (y.1 j) ≤ lam j) ↔
          y.1 ∈ Fintype.piFinset (fun j ↦ levelSiteFinset (N j) (x j) (lam j)) := by
        rw [Fintype.mem_piFinset]
        refine forall_congr' fun j ↦ ?_
        exact firstLevel_le_iff (N j) (x j) (hL_ge j) (hnest j) (hH_Lmax y.1 y.2 j)
          (Finset.mem_Icc.mpr ⟨hlam_ge j, hlam_le j⟩)
      by_cases hcond : ∀ j, firstLevel (N j) (x j) (L_max j) (y.1 j) ≤ lam j
      · have hyB := hiff.mp hcond
        simp [hcond, hyB]
      · have hyB : y.1 ∉ Fintype.piFinset (fun j ↦ levelSiteFinset (N j) (x j) (lam j)) :=
          fun h ↦ hcond (hiff.mpr h)
        simp [hcond, hyB]
    rw [hsum_box]
    have hswap_β :
        (∑ β : Fin d → Fin 2,
          if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
            ((-1 : ℝ) ^ (∑ j : Fin d, (β j : ℕ))) *
              ∑ y ∈ H.attach,
                if ∀ j, firstLevel (N j) (x j) (L_max j) (y.1 j) ≤ lam j then g_box y.1 else 0
          else 0) =
        ∑ β : Fin d → Fin 2, ∑ y ∈ H.attach,
          if ∀ j, firstLevel (N j) (x j) (L_max j) (y.1 j) ≤ lam j then
            if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
              ((-1 : ℝ) ^ (∑ j : Fin d, (β j : ℕ))) * g_box y.1
            else 0
          else 0 := by
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      split_ifs with hmem
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs
        · rfl
        · rw [mul_zero]
      · simp
    rw [hswap_β, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hcond
    · dsimp only [g_box]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      split_ifs
      · ring
      · rw [mul_zero]
    · simp
  rw [hlam_rew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  split_ifs
  · rfl
  · rw [mul_zero]

/-- Specialization of `tpmlApprox_eq_nodal` at `L_max = SparseGrid.anisotropicMaxLevel ω ℓ`
(`main.tex:145-147`, `557-564`). -/
theorem tpmlApprox_eq_nodal_maxLevel {d : ℕ} [NeZero d] {Ω : Fin d → Type*}
    [∀ j, DecidableEq (Ω j)] (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (ω : Fin d → ℝ) (ℓ : ℝ)
    (hnest : ∀ j, IsNestedSiteFamily (N j) (x j) (SparseGrid.anisotropicMaxLevel ω ℓ j))
    (hcard : ∀ j, ∀ i ∈ Finset.Icc 1 (SparseGrid.anisotropicMaxLevel ω ℓ j),
      ∀ k m : Fin (N j i), χ j i k (x j i m) = if k = m then 1 else 0)
    (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) :
    tpmlApprox N x χ ω ℓ f z =
      ∑ y ∈ (SparseGrid.anisotropicSparseGrid
          (fun j i ↦ levelSiteFinset (N j) (x j) i) ω ℓ).attach,
        f y.1 *
          ∑ lam ∈ (SparseGrid.anisotropicSurface ω ℓ).filter
              (fun lam ↦ ∀ j, firstLevel (N j) (x j)
                (SparseGrid.anisotropicMaxLevel ω ℓ j) (y.1 j) ≤ lam j),
            ∑ β : Fin d → Fin 2,
              if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
                ((-1 : ℝ) ^ (∑ j : Fin d, (β j : ℕ))) *
                  ∏ j : Fin d,
                    (if hyj : y.1 j ∈ levelSiteFinset (N j) (x j) (lam j) then
                      localizedMultilevelOp (N j) (x j) (χ j)
                        (firstLevel (N j) (x j) (lam j) (y.1 j)) (lam j)
                        (χ j (lam j) (sitePos (N j) (x j) (lam j) (y.1 j) hyj)) (z j)
                    else 0)
              else 0 :=
  tpmlApprox_eq_nodal N x χ ω ℓ (fun _ ↦ le_rfl) hnest hcard f z

/-- Literal nodal right-hand side as printed in `\label{thrm:NodalRepresentationTPML}`
(`main.tex:561`) with the sign exponent `\|\boldsymbol{\beta}\|_1 + d` (preserved for
`README.md#formalization-notes` verification). -/
noncomputable def tpmlNodalLiteral {d : ℕ} [NeZero d] {Ω : Fin d → Type*}
    [∀ j, DecidableEq (Ω j)] (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (ω : Fin d → ℝ) (ℓ : ℝ) (L_max : Fin d → ℕ)
    (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) : ℝ :=
  ∑ y ∈ (SparseGrid.anisotropicSparseGrid
      (fun j i ↦ levelSiteFinset (N j) (x j) i) ω ℓ).attach,
    f y.1 *
      ∑ lam ∈ (SparseGrid.anisotropicSurface ω ℓ).filter
          (fun lam ↦ ∀ j, firstLevel (N j) (x j) (L_max j) (y.1 j) ≤ lam j),
        ∑ β : Fin d → Fin 2,
          if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
            ((-1 : ℝ) ^ ((∑ j : Fin d, (β j : ℕ)) + d)) *
              ∏ j : Fin d,
                (if hyj : y.1 j ∈ levelSiteFinset (N j) (x j) (lam j) then
                  localizedMultilevelOp (N j) (x j) (χ j)
                    (firstLevel (N j) (x j) (lam j) (y.1 j)) (lam j)
                    (χ j (lam j) (sitePos (N j) (x j) (lam j) (y.1 j) hyj)) (z j)
                else 0)
          else 0

/-- Under the hypotheses of `tpmlApprox_eq_nodal`, `tpmlNodalLiteral` differs from
`tpmlApprox N x χ ω ℓ f z` by the overall sign factor `(-1)^d`. -/
theorem tpmlNodalLiteral_eq_neg_one_pow_mul {d : ℕ} [NeZero d] {Ω : Fin d → Type*}
    [∀ j, DecidableEq (Ω j)] (N : Fin d → ℕ → ℕ)
    (x : ∀ j i, Fin (N j i) → Ω j) (χ : ∀ j i, Fin (N j i) → Ω j → ℝ)
    (ω : Fin d → ℝ) (ℓ : ℝ)
    {L_max : Fin d → ℕ} (hL_max : ∀ j, SparseGrid.anisotropicMaxLevel ω ℓ j ≤ L_max j)
    (hnest : ∀ j, IsNestedSiteFamily (N j) (x j) (L_max j))
    (hcard : ∀ j, ∀ i ∈ Finset.Icc 1 (L_max j),
      ∀ k m : Fin (N j i), χ j i k (x j i m) = if k = m then 1 else 0)
    (f : (∀ j, Ω j) → ℝ) (z : ∀ j, Ω j) :
    tpmlNodalLiteral N x χ ω ℓ L_max f z =
      ((-1 : ℝ) ^ d) * tpmlApprox N x χ ω ℓ f z := by
  rw [tpmlNodalLiteral, tpmlApprox_eq_nodal N x χ ω ℓ hL_max hnest hcard f z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  split_ifs
  · rw [pow_add]
    ring
  · rw [mul_zero]

end Papers.arxiv_2502_03881
