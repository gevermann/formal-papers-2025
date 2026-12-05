module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ol'ga V. Sipacheva, Mikhail G. Tkachenko,
   "The completeness of free Boolean topological groups", arXiv:2507.12289,
   https://arxiv.org/abs/2507.12289v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.Group.FreeBoolean
public import PaperLib.Topology.Algebra.Group.WeilCompleteness
public import PaperLib.Topology.UniformSpace.DieudonneComplete

import Mathlib.Topology.UrysohnsLemma

/-!
# Graev Extension of Pseudometrics to Free Boolean Groups

This module formalizes the Graev prenorm $N_\varrho$ and Graev invariant pseudometric extension
$\widehat{\varrho}$ on the abstract free Boolean group $B_a(X)$ and on Graev's free Boolean
topological group $B(X, e)$ (`FreeBooleanTopologicalGroup X e`), together with the reduced
representation lemma, continuity of $\widehat{\varrho}$, coincidence of the restricted group
uniformity with the universal uniformity, maximality of $\widehat{\varrho}$, and the Graev
pseudometric neighborhood basis at the identity.

## Main declarations

- `graevPrenorm`, `graevExtension`, `topGraevPrenorm`, `topGraevExtension`: Graev prenorm and
  invariant pseudometric extension on `GraevFreeBooleanGroup X e` and
  `FreeBooleanTopologicalGroup X e`.
- `exists_pairwiseDistinct_representation_eq_graevPrenorm`: reduced minimum-weight representation
  for nonzero elements of `GraevFreeBooleanGroup X e`.
- `graevExtension_of`, `isContinuousPremetric_topGraevExtension`: extension property and joint
  continuity of the Graev extension.
- `comap_leftUniformSpace_of_eq_fineUniformSpace`, `isEmbedding_of_of_completelyRegularSpace`:
  coincidence of the restricted group uniformity on `X` with `TopologicalSpace.fineUniformSpace X`.
- `graevExtension_le_of_isInvariant_isPseudometric`: maximality of the Graev extension among
  invariant pseudometrics extending `ϱ`.
- `hasBasis_nhds_zero_graevBall`, `t2Space_freeBooleanTopologicalGroup`: Graev pseudometric
  neighborhood base at `0` and Hausdorffness for Tychonoff spaces.

## Source correspondence

In `Boolean-free3.tex` (`arXiv:2507.12289v1`):

- Section 2, `\eqref{eq:r1}`–`\eqref{eq:sum2}`: `graevPrenorm`,
  `graevExtension`, `topGraevPrenorm`, `topGraevExtension`.
- Lemma 2.2: `exists_pairwiseDistinct_representation_eq_graevPrenorm`.
- Theorem 2.3: `graevExtension_of`, `topGraevExtension_of`,
  `isContinuousPremetric_topGraevExtension`.
- Lemma 2.4: `comap_leftUniformSpace_of_eq_fineUniformSpace`,
  `isEmbedding_of_of_completelyRegularSpace`.
- Lemma 2.5: `graevExtension_le_of_isInvariant_isPseudometric`,
  `topGraevExtension_le_of_isInvariant_isPseudometric`.
- Theorem 2.6: `hasBasis_nhds_zero_graevBall`,
  `t2Space_freeBooleanTopologicalGroup`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_12289

public section

noncomputable section

open Filter Set Topology
open scoped List Uniformity

universe u

section AlgebraicGraev

variable {X : Type u} {e : X}

/-- The element of `GraevFreeBooleanGroup X e` represented by a list of pairs `(xᵢ, yᵢ)` in `X`
via `∑ i, (of X e xᵢ + of X e yᵢ)`. -/
@[expose] def pairReprSum (X : Type u) (e : X) (L : List (X × X)) : GraevFreeBooleanGroup X e :=
  (L.map fun p ↦ GraevFreeBooleanGroup.of X e p.1 + GraevFreeBooleanGroup.of X e p.2).sum

/-- The `ϱ`-weight `∑ i, ϱ xᵢ yᵢ` of a list of pairs `(xᵢ, yᵢ)` in `X`. -/
@[expose] def pairSum (ϱ : X → X → ℝ) (L : List (X × X)) : ℝ :=
  (L.map fun p ↦ ϱ p.1 p.2).sum

@[simp]
lemma pairReprSum_nil (X : Type u) (e : X) : pairReprSum X e [] = 0 := rfl

@[simp]
lemma pairReprSum_cons (X : Type u) (e : X) (p : X × X) (L : List (X × X)) :
    pairReprSum X e (p :: L) =
      GraevFreeBooleanGroup.of X e p.1 + GraevFreeBooleanGroup.of X e p.2 + pairReprSum X e L :=
  rfl

@[simp]
lemma pairReprSum_append (X : Type u) (e : X) (L₁ L₂ : List (X × X)) :
    pairReprSum X e (L₁ ++ L₂) = pairReprSum X e L₁ + pairReprSum X e L₂ := by
  simp [pairReprSum, List.map_append, List.sum_append]

@[simp]
lemma pairSum_nil (ϱ : X → X → ℝ) : pairSum ϱ [] = 0 := rfl

@[simp]
lemma pairSum_cons (ϱ : X → X → ℝ) (p : X × X) (L : List (X × X)) :
    pairSum ϱ (p :: L) = ϱ p.1 p.2 + pairSum ϱ L := rfl

@[simp]
lemma pairSum_append (ϱ : X → X → ℝ) (L₁ L₂ : List (X × X)) :
    pairSum ϱ (L₁ ++ L₂) = pairSum ϱ L₁ + pairSum ϱ L₂ := by
  simp [pairSum, List.map_append, List.sum_append]

/-- The **Graev prenorm** $N_\varrho(h)$ on `GraevFreeBooleanGroup X e`: the infimum of
$\sum_{i=1}^n \varrho(x_i, y_i)$ over all representations $h = \sum_{i=1}^n (x_i + y_i)$ with
$x_i, y_i \in X$. -/
@[expose] def graevPrenorm (ϱ : X → X → ℝ) (h : GraevFreeBooleanGroup X e) : ℝ :=
  sInf {r : ℝ | ∃ L : List (X × X), pairReprSum X e L = h ∧ pairSum ϱ L = r}

/-- Definitional unfolding of `graevPrenorm`. -/
lemma graevPrenorm_def (ϱ : X → X → ℝ) (h : GraevFreeBooleanGroup X e) :
    graevPrenorm ϱ h =
      sInf {r : ℝ | ∃ L : List (X × X), pairReprSum X e L = h ∧ pairSum ϱ L = r} := rfl

/-- The **Graev extension** $\widehat{\varrho}(g, h) = N_\varrho(g + h)$ of a pseudometric
$\varrho$ on $X$ to `GraevFreeBooleanGroup X e`. -/
@[expose] def graevExtension (ϱ : X → X → ℝ) (g h : GraevFreeBooleanGroup X e) : ℝ :=
  graevPrenorm ϱ (g + h)

/-- Definitional unfolding of `graevExtension`. -/
lemma graevExtension_def (ϱ : X → X → ℝ) (g h : GraevFreeBooleanGroup X e) :
    graevExtension ϱ g h = graevPrenorm ϱ (g + h) := rfl

private lemma pairSum_nonneg {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ)
    (L : List (X × X)) : 0 ≤ pairSum ϱ L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [pairSum_cons]
    exact add_nonneg (hϱ.isQuasiPseudometric.isPremetric.nonneg p.1 p.2) ih

private lemma exists_pairReprSum_eq (h : GraevFreeBooleanGroup X e) :
    ∃ L : List (X × X), pairReprSum X e L = h := by
  refine ⟨(GraevFreeBooleanGroup.support h).toList.map (fun x ↦ (x, e)), ?_⟩
  have hsum : ∀ l : List X,
      pairReprSum X e (l.map fun x ↦ (x, e)) =
        (l.map (GraevFreeBooleanGroup.of X e)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => simp [ih]
  rw [hsum, Finset.sum_map_toList, GraevFreeBooleanGroup.sum_support_of]

private lemma graevReprSet_nonempty (ϱ : X → X → ℝ) (h : GraevFreeBooleanGroup X e) :
    {r : ℝ | ∃ L : List (X × X), pairReprSum X e L = h ∧ pairSum ϱ L = r}.Nonempty :=
  let ⟨L, hL⟩ := exists_pairReprSum_eq h
  ⟨pairSum ϱ L, L, hL, rfl⟩

private lemma graevReprSet_bddBelow {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ)
    (h : GraevFreeBooleanGroup X e) :
    BddBelow {r : ℝ | ∃ L : List (X × X), pairReprSum X e L = h ∧ pairSum ϱ L = r} :=
  ⟨0, by rintro r ⟨L, _, rfl⟩; exact pairSum_nonneg hϱ L⟩

/-- The Graev prenorm is everywhere nonnegative. -/
theorem graevPrenorm_nonneg {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ)
    (h : GraevFreeBooleanGroup X e) : 0 ≤ graevPrenorm ϱ h :=
  Real.sInf_nonneg fun _ ⟨L, _, hL⟩ ↦ hL ▸ pairSum_nonneg hϱ L

/-- The Graev prenorm of `h` is bounded above by the `ϱ`-weight of any representation of `h`. -/
theorem graevPrenorm_le_pairSum {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ)
    {L : List (X × X)} {h : GraevFreeBooleanGroup X e} (hL : pairReprSum X e L = h) :
    graevPrenorm ϱ h ≤ pairSum ϱ L :=
  csInf_le (graevReprSet_bddBelow hϱ h) ⟨L, hL, rfl⟩

/-- The Graev prenorm vanishes at `0`. -/
theorem graevPrenorm_zero {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ) :
    graevPrenorm ϱ (0 : GraevFreeBooleanGroup X e) = 0 :=
  le_antisymm ((graevPrenorm_le_pairSum hϱ (pairReprSum_nil X e)).trans_eq (pairSum_nil ϱ))
    (graevPrenorm_nonneg hϱ 0)

/-- Subadditivity of the Graev prenorm: $N_\varrho(g + h) \le N_\varrho(g) + N_\varrho(h)$. -/
theorem graevPrenorm_add_le {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ)
    (g h : GraevFreeBooleanGroup X e) :
    graevPrenorm ϱ (g + h) ≤ graevPrenorm ϱ g + graevPrenorm ϱ h := by
  have h1 : ∀ r₁ ∈ {r : ℝ | ∃ L : List (X × X), pairReprSum X e L = g ∧ pairSum ϱ L = r},
      graevPrenorm ϱ (g + h) - r₁ ≤ graevPrenorm ϱ h := by
    rintro _ ⟨L₁, hL₁, rfl⟩
    refine le_csInf (graevReprSet_nonempty ϱ h) ?_
    rintro _ ⟨L₂, hL₂, rfl⟩
    rw [sub_le_iff_le_add']
    exact (graevPrenorm_le_pairSum hϱ
      (by simp [hL₁, hL₂] : pairReprSum X e (L₁ ++ L₂) = g + h)).trans_eq
      (pairSum_append ϱ L₁ L₂)
  have h2 : ∀ r₁ ∈ {r : ℝ | ∃ L : List (X × X), pairReprSum X e L = g ∧ pairSum ϱ L = r},
      graevPrenorm ϱ (g + h) - graevPrenorm ϱ h ≤ r₁ := fun r₁ hr₁ ↦ by
    linarith [h1 r₁ hr₁]
  have h3 := le_csInf (graevReprSet_nonempty ϱ g) h2
  rw [← graevPrenorm_def] at h3
  linarith

/-- The Graev extension $\widehat{\varrho}$ is a pseudometric on `GraevFreeBooleanGroup X e`. -/
theorem isPseudometric_graevExtension {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ) :
    QuasiUniformity.IsPseudometric (graevExtension ϱ (e := e)) := by
  rw [QuasiUniformity.isPseudometric_iff]
  refine ⟨⟨⟨fun g h ↦ graevPrenorm_nonneg hϱ (g + h),
      fun g ↦ by simp [graevExtension, IsBooleanAddGroup.add_self, graevPrenorm_zero hϱ]⟩,
    fun g k h ↦ ?_⟩,
    fun g h ↦ by simp [graevExtension, add_comm]⟩
  have hgh : g + h = (g + k) + (k + h) := by
    rw [add_assoc, ← add_assoc k k h, IsBooleanAddGroup.add_self, zero_add]
  simp only [graevExtension, hgh]
  exact graevPrenorm_add_le hϱ (g + k) (k + h)

/-- The Graev extension $\widehat{\varrho}$ is left-invariant on `GraevFreeBooleanGroup X e`. -/
theorem isLeftInvariantDist_graevExtension (ϱ : X → X → ℝ) :
    TopologicalAddGroup.IsLeftInvariantDist (graevExtension ϱ (e := e)) := fun g h z ↦ by
  simp only [graevExtension]
  congr 1
  rw [add_comm z g, add_assoc, IsBooleanAddGroup.add_cancel_left]

/-- The Graev extension $\widehat{\varrho}$ is right-invariant on `GraevFreeBooleanGroup X e`. -/
theorem isRightInvariantDist_graevExtension (ϱ : X → X → ℝ) :
    TopologicalAddGroup.IsRightInvariantDist (graevExtension ϱ (e := e)) := fun g h z ↦ by
  simp only [graevExtension]
  congr 1
  rw [add_assoc, add_comm h z, ← add_assoc z z h, IsBooleanAddGroup.add_self, zero_add]

@[simp]
lemma graevExtension_zero_right (ϱ : X → X → ℝ) (g : GraevFreeBooleanGroup X e) :
    graevExtension ϱ g 0 = graevPrenorm ϱ g := by
  simp [graevExtension]

/-! ### Reduced Pair Representations (Lemma 2.2) -/

private def endpoints (L : List (X × X)) : List X :=
  L.flatMap fun p ↦ [p.1, p.2]

private lemma endpoints_nil : endpoints ([] : List (X × X)) = [] := rfl

private lemma endpoints_cons (p : X × X) (L : List (X × X)) :
    endpoints (p :: L) = p.1 :: p.2 :: endpoints L := rfl

private lemma endpoints_append (L₁ L₂ : List (X × X)) :
    endpoints (L₁ ++ L₂) = endpoints L₁ ++ endpoints L₂ := by
  simp [endpoints, List.flatMap_append]

private lemma length_endpoints (L : List (X × X)) : (endpoints L).length = 2 * L.length := by
  induction L with
  | nil => simp [endpoints]
  | cons p L ih => simp [endpoints_cons, ih]; omega

private lemma mem_endpoints_iff {L : List (X × X)} {x : X} :
    x ∈ endpoints L ↔ ∃ p ∈ L, x = p.1 ∨ x = p.2 := by
  simp [endpoints, List.mem_flatMap]

private lemma not_nodup_endpoints_cases (L : List (X × X)) (hnd : ¬ (endpoints L).Nodup) :
    (∃ L₁ a L₂, L = L₁ ++ (a, a) :: L₂) ∨
      (∃ L₁ p₁ L₂ p₂ L₃, L = L₁ ++ p₁ :: L₂ ++ p₂ :: L₃ ∧
        (p₁.1 = p₂.1 ∨ p₁.1 = p₂.2 ∨ p₁.2 = p₂.1 ∨ p₁.2 = p₂.2)) := by
  induction L with
  | nil => exact absurd List.nodup_nil hnd
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    by_cases hab : a = b
    · subst hab
      exact Or.inl ⟨[], a, L, rfl⟩
    · by_cases haL' : a ∈ endpoints L
      · obtain ⟨q, hqL, hq⟩ := mem_endpoints_iff.mp haL'
        obtain ⟨L₂, L₃, rfl⟩ := List.append_of_mem hqL
        exact Or.inr ⟨[], (a, b), L₂, q, L₃, rfl,
          hq.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inl h))⟩
      · by_cases hbL' : b ∈ endpoints L
        · obtain ⟨q, hqL, hq⟩ := mem_endpoints_iff.mp hbL'
          obtain ⟨L₂, L₃, rfl⟩ := List.append_of_mem hqL
          exact Or.inr ⟨[], (a, b), L₂, q, L₃, rfl,
            hq.elim (fun h ↦ Or.inr (Or.inr (Or.inl h))) (fun h ↦ Or.inr (Or.inr (Or.inr h)))⟩
        · have hL' : ¬ (endpoints L).Nodup := fun hL ↦ hnd <| by
            simp only [endpoints_cons, List.nodup_cons, List.mem_cons, not_or]
            exact ⟨⟨hab, haL'⟩, hbL', hL⟩
          rcases ih hL' with ⟨L₁, c, L₂, rfl⟩ | ⟨L₁, p₁, L₂, p₂, L₃, rfl, hshare⟩
          · exact Or.inl ⟨(a, b) :: L₁, c, L₂, rfl⟩
          · exact Or.inr ⟨(a, b) :: L₁, p₁, L₂, p₂, L₃, rfl, hshare⟩

private lemma pairReprSum_merge (X : Type u) (e : X) (z t₁ t₂ : X) :
    (GraevFreeBooleanGroup.of X e z + GraevFreeBooleanGroup.of X e t₁) +
      (GraevFreeBooleanGroup.of X e z + GraevFreeBooleanGroup.of X e t₂) =
      GraevFreeBooleanGroup.of X e t₁ + GraevFreeBooleanGroup.of X e t₂ := by
  calc (GraevFreeBooleanGroup.of X e z + GraevFreeBooleanGroup.of X e t₁) +
        (GraevFreeBooleanGroup.of X e z + GraevFreeBooleanGroup.of X e t₂)
      = GraevFreeBooleanGroup.of X e z +
          (GraevFreeBooleanGroup.of X e z +
            (GraevFreeBooleanGroup.of X e t₁ + GraevFreeBooleanGroup.of X e t₂)) := by
        rw [add_assoc, add_left_comm (GraevFreeBooleanGroup.of X e t₁)]
    _ = GraevFreeBooleanGroup.of X e t₁ + GraevFreeBooleanGroup.of X e t₂ :=
        IsBooleanAddGroup.add_cancel_left _ _

private lemma pairSum_merge_le {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ)
    (z t₁ t₂ : X) :
    ϱ t₁ t₂ ≤ ϱ z t₁ + ϱ z t₂ := by
  rw [hϱ.symm z t₁]
  exact hϱ.isQuasiPseudometric.triangle t₁ z t₂

private lemma exists_reduced_list {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ) :
    ∀ (n : ℕ) (L : List (X × X)), L.length = n →
      ∃ L' : List (X × X), (endpoints L').Nodup ∧ pairReprSum X e L' = pairReprSum X e L ∧
        pairSum ϱ L' ≤ pairSum ϱ L ∧ ∀ x ∈ endpoints L', x ∈ endpoints L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hlen
    by_cases hnd : (endpoints L).Nodup
    · exact ⟨L, hnd, rfl, le_rfl, fun _ hx ↦ hx⟩
    · rcases not_nodup_endpoints_cases L hnd with
        ⟨L₁, a, L₂, rfl⟩ | ⟨L₁, p₁, L₂, p₂, L₃, rfl, hshare⟩
      · let L' := L₁ ++ L₂
        have hlen' : L'.length < n := by simp [L', ← hlen]
        obtain ⟨L'', hnd'', hsum'', hwt'', hsub''⟩ := ih L'.length hlen' L' rfl
        refine ⟨L'', hnd'', hsum''.trans ?_, hwt''.trans_eq ?_, fun x hx ↦ ?_⟩
        · simp [L', IsBooleanAddGroup.add_self]
        · simp [L', hϱ.isQuasiPseudometric.isPremetric.self a]
        · have hx' := hsub'' x hx
          simp only [L', endpoints_append, endpoints_cons, List.mem_append, List.mem_cons] at hx' ⊢
          tauto
      · have hex_step : ∃ z t₁ t₂ : X,
            pairReprSum X e [p₁] = pairReprSum X e [(z, t₁)] ∧
            pairReprSum X e [p₂] = pairReprSum X e [(z, t₂)] ∧
            pairSum ϱ [p₁] = pairSum ϱ [(z, t₁)] ∧
            pairSum ϱ [p₂] = pairSum ϱ [(z, t₂)] ∧
            {t₁, t₂} ⊆ ({p₁.1, p₁.2, p₂.1, p₂.2} : Set X) := by
          rcases hshare with h | h | h | h
          · exact ⟨p₁.1, p₁.2, p₂.2, rfl, by rw [h], rfl, by rw [h],
              by intro x hx; simp at hx ⊢; tauto⟩
          · exact ⟨p₁.1, p₁.2, p₂.1, rfl,
              by simp [pairReprSum, add_comm, h], rfl, by simp [pairSum, hϱ.symm, h],
              by intro x hx; simp at hx ⊢; tauto⟩
          · exact ⟨p₁.2, p₁.1, p₂.2,
              by simp [pairReprSum, add_comm, h], by rw [h], by simp [pairSum, hϱ.symm, h],
              by simp [pairSum, h], by intro x hx; simp at hx ⊢; tauto⟩
          · exact ⟨p₁.2, p₁.1, p₂.1,
              by simp [pairReprSum, add_comm, h], by simp [pairReprSum, add_comm, h],
              by simp [pairSum, hϱ.symm, h], by simp [pairSum, hϱ.symm, h],
              by intro x hx; simp at hx ⊢; tauto⟩
        obtain ⟨z, t₁, t₂, hp1_sum, hp2_sum, hp1_wt, hp2_wt, hsub_pts⟩ := hex_step
        let L' := L₁ ++ (t₁, t₂) :: (L₂ ++ L₃)
        have hlen' : L'.length < n := by simp [L', ← hlen]
        obtain ⟨L'', hnd'', hsum'', hwt'', hsub''⟩ := ih L'.length hlen' L' rfl
        refine ⟨L'', hnd'', hsum''.trans ?_, hwt''.trans ?_, fun x hx ↦ ?_⟩
        · have hp1' : GraevFreeBooleanGroup.of X e p₁.1 + GraevFreeBooleanGroup.of X e p₁.2 =
              GraevFreeBooleanGroup.of X e z + GraevFreeBooleanGroup.of X e t₁ := by
            simpa [pairReprSum] using hp1_sum
          have hp2' : GraevFreeBooleanGroup.of X e p₂.1 + GraevFreeBooleanGroup.of X e p₂.2 =
              GraevFreeBooleanGroup.of X e z + GraevFreeBooleanGroup.of X e t₂ := by
            simpa [pairReprSum] using hp2_sum
          simp only [L', pairReprSum_append, pairReprSum_cons, hp1', hp2']
          rw [← pairReprSum_merge (X := X) (e := e) z t₁ t₂]
          ac_rfl
        · have hp1' : ϱ p₁.1 p₁.2 = ϱ z t₁ := by simpa [pairSum] using hp1_wt
          have hp2' : ϱ p₂.1 p₂.2 = ϱ z t₂ := by simpa [pairSum] using hp2_wt
          simp only [L', pairSum_append, pairSum_cons, hp1', hp2']
          linarith [pairSum_merge_le hϱ z t₁ t₂]
        · have hx' := hsub'' x hx
          simp only [L', endpoints_append, endpoints_cons, List.mem_append, List.mem_cons] at hx' ⊢
          have hmem_t1 : t₁ ∈ ({p₁.1, p₁.2, p₂.1, p₂.2} : Set X) := hsub_pts (Or.inl rfl)
          have hmem_t2 : t₂ ∈ ({p₁.1, p₁.2, p₂.1, p₂.2} : Set X) := hsub_pts (Or.inr rfl)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_t1 hmem_t2
          rcases hx' with h1 | rfl | rfl | h4 | h5
          · exact Or.inl (Or.inl h1)
          · rcases hmem_t1 with rfl | rfl | rfl | rfl <;> simp
          · rcases hmem_t2 with rfl | rfl | rfl | rfl <;> simp
          · exact Or.inl (Or.inr (Or.inr (Or.inr h4)))
          · exact Or.inr (Or.inr (Or.inr h5))

private lemma pairReprSum_eq_sum_toFinset [DecidableEq X] {L : List (X × X)}
    (hnd : (endpoints L).Nodup) :
    pairReprSum X e L =
      ∑ x ∈ (endpoints L).toFinset, GraevFreeBooleanGroup.of X e x := by
  induction L with
  | nil => simp [endpoints_nil]
  | cons p L ih =>
    simp only [endpoints_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨hp12, hp1L⟩, hp2L, hL⟩
    have h12 : p.1 ≠ p.2 := hp12
    have h1 : p.1 ∉ (endpoints L).toFinset := List.mem_toFinset.not.mpr hp1L
    have h2 : p.2 ∉ (endpoints L).toFinset := List.mem_toFinset.not.mpr hp2L
    simp only [pairReprSum_cons, endpoints_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simp [h12, h1]), Finset.sum_insert h2, ih hL, add_assoc]

private lemma support_pairReprSum_of_nodup [DecidableEq X] {L : List (X × X)}
    (hnd : (endpoints L).Nodup) :
    GraevFreeBooleanGroup.support (pairReprSum X e L) = (endpoints L).toFinset.erase e := by
  rw [pairReprSum_eq_sum_toFinset hnd]
  have hsum : ∑ x ∈ (endpoints L).toFinset, GraevFreeBooleanGroup.of X e x =
      ∑ x ∈ (endpoints L).toFinset.erase e, GraevFreeBooleanGroup.of X e x := by
    by_cases he : e ∈ (endpoints L).toFinset
    · rw [← Finset.add_sum_erase _ _ he, GraevFreeBooleanGroup.of_basepoint, zero_add]
    · rw [Finset.erase_eq_of_notMem he]
  rw [hsum, GraevFreeBooleanGroup.eq_support_of_sum_of (Finset.notMem_erase e _)]

private lemma endpoints_subset_insert_support [DecidableEq X] {L : List (X × X)}
    (hnd : (endpoints L).Nodup) :
    (endpoints L).toFinset ⊆ insert e (GraevFreeBooleanGroup.support (pairReprSum X e L)) := by
  rw [support_pairReprSum_of_nodup hnd]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_erase]
  tauto

private lemma move_basepoint_to_end {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ)
    (L : List (X × X)) (he : e ∈ endpoints L) :
    ∃ (L₀ : List (X × X)) (u : X),
      pairReprSum X e (L₀ ++ [(u, e)]) = pairReprSum X e L ∧
      pairSum ϱ (L₀ ++ [(u, e)]) = pairSum ϱ L ∧
      endpoints (L₀ ++ [(u, e)]) ~ endpoints L := by
  obtain ⟨p, hpL, hp⟩ := mem_endpoints_iff.mp he
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hpL
  rcases hp with hp1 | hp2
  · refine ⟨L₁ ++ L₂, p.2, ?_, ?_, ?_⟩
    · simp only [pairReprSum_append, pairReprSum_cons, pairReprSum_nil, add_zero, ← hp1]
      ac_rfl
    · simp only [pairSum_append, pairSum_cons, pairSum_nil, add_zero, ← hp1]
      rw [hϱ.symm p.2 e]; ring
    · simp only [endpoints_append, endpoints_cons, endpoints_nil, ← hp1, List.append_assoc]
      exact List.Perm.append_left _
        (List.perm_append_comm.trans
          (List.Perm.append_right _ (List.Perm.swap e p.2 [])))
  · refine ⟨L₁ ++ L₂, p.1, ?_, ?_, ?_⟩
    · simp only [pairReprSum_append, pairReprSum_cons, pairReprSum_nil, add_zero, ← hp2]
      ac_rfl
    · simp only [pairSum_append, pairSum_cons, pairSum_nil, add_zero, ← hp2]
      ring
    · simp only [endpoints_append, endpoints_cons, endpoints_nil, ← hp2, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm

/-- **Lemma 2.2**: For any pseudometric $\varrho$ on a set $X$ with
basepoint $e \in X$ and any nonzero element $h \in B_a(X) \setminus \{0\}$ with support of size $n$,
there exists a reduced representation $h = \sum_{i=0}^{k-1} (u_i + v_i)$ with pairwise distinct
$u_0, v_0, \dots, u_{k-1}, v_{k-1} \in X$ attaining the infimum $\widehat{\varrho}(h, 0) =
\sum_{i=0}^{k-1} \varrho(u_i, v_i)$. Moreover:
- if $n$ is even, then $2k = n$ and $\{u_0, v_0, \dots, u_{k-1}, v_{k-1}\} = \mathrm{support}(h)$;
- if $n$ is odd, then $2k = n + 1$, $v_{k-1} = e$, and $\{u_0, v_0, \dots, u_{k-1}, v_{k-1}\} =
  \mathrm{support}(h) \cup \{e\}$. -/
theorem exists_pairwiseDistinct_representation_eq_graevPrenorm
    {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ)
    {h : GraevFreeBooleanGroup X e} (hh : h ≠ 0) :
    ∃ (k : ℕ) (u v : Fin k → X),
      1 ≤ k ∧
      Function.Injective (Sum.elim u v) ∧
      (∑ i : Fin k, (GraevFreeBooleanGroup.of X e (u i) + GraevFreeBooleanGroup.of X e (v i))) =
        h ∧
      graevPrenorm ϱ h = ∑ i : Fin k, ϱ (u i) (v i) ∧
      (Even (GraevFreeBooleanGroup.support h).card →
        2 * k = (GraevFreeBooleanGroup.support h).card ∧
        Set.range (Sum.elim u v) = (GraevFreeBooleanGroup.support h : Set X)) ∧
      (Odd (GraevFreeBooleanGroup.support h).card →
        ∃ hk : 0 < k,
          2 * k = (GraevFreeBooleanGroup.support h).card + 1 ∧
          v ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = e ∧
          Set.range (Sum.elim u v) = insert e (GraevFreeBooleanGroup.support h : Set X)) := by
  classical
  let A : Finset X := insert e (GraevFreeBooleanGroup.support h)
  let Cand := {L : List (A × A) //
    L.length ≤ A.card ∧
    (endpoints (L.map fun p ↦ (p.1.1, p.2.1))).Nodup ∧
    pairReprSum X e (L.map fun p ↦ (p.1.1, p.2.1)) = h}
  have hCand_finite : Finite Cand := by
    have hsub : Finite {L : List (A × A) // L.length ≤ A.card} := by
      refine Finite.of_injective
        (fun L : {L : List (A × A) // L.length ≤ A.card} ↦
          (fun i : Fin (A.card + 1) ↦ L.1[i.1]?)) ?_
      intro ⟨L₁, h1⟩ ⟨L₂, h2⟩ heq
      ext1
      refine List.ext_getElem? fun i ↦ ?_
      by_cases hi : i < A.card + 1
      · exact congrFun heq ⟨i, hi⟩
      · dsimp only
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    exact Finite.of_injective
      (fun c : Cand ↦ (⟨c.1, c.2.1⟩ : {L : List (A × A) // L.length ≤ A.card}))
      fun c₁ c₂ heq ↦ by cases c₁; cases c₂; cases heq; rfl
  have hex_cand : ∀ L : List (X × X), pairReprSum X e L = h →
      ∃ c : Cand, pairSum ϱ (c.1.map fun p ↦ (p.1.1, p.2.1)) ≤ pairSum ϱ L := by
    intro L hL
    obtain ⟨L', hnd', hsum', hwt', _⟩ := exists_reduced_list hϱ L.length L rfl
    have hsum_h : pairReprSum X e L' = h := hsum'.trans hL
    have hsubA : ∀ x ∈ endpoints L', x ∈ A := by
      intro x hx
      have hx' : x ∈ (endpoints L').toFinset := List.mem_toFinset.mpr hx
      have hsub := endpoints_subset_insert_support (X := X) (e := e) hnd'
      rw [hsum_h] at hsub
      exact hsub hx'
    have hlenA : L'.length ≤ A.card := by
      have hcard_eq : (endpoints L').toFinset.card = 2 * L'.length := by
        rw [List.toFinset_card_of_nodup hnd', length_endpoints]
      have hsub := endpoints_subset_insert_support (X := X) (e := e) hnd'
      rw [hsum_h] at hsub
      have hle : (endpoints L').toFinset.card ≤ A.card := Finset.card_le_card hsub
      omega
    have hmem_pairs : ∀ p ∈ L', p.1 ∈ A ∧ p.2 ∈ A := fun p hp ↦
      ⟨hsubA p.1 (mem_endpoints_iff.mpr ⟨p, hp, Or.inl rfl⟩),
       hsubA p.2 (mem_endpoints_iff.mpr ⟨p, hp, Or.inr rfl⟩)⟩
    let L_A : List (A × A) := L'.pmap (fun p hp ↦ (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)) hmem_pairs
    have hmap : L_A.map (fun p ↦ (p.1.1, p.2.1)) = L' := by
      simp [L_A, List.map_pmap]
    refine ⟨⟨L_A, by simpa [L_A] using hlenA, by simpa [hmap] using hnd',
      by simpa [hmap] using hsum_h⟩, ?_⟩
    simpa [hmap] using hwt'
  have hCand_nonempty : Nonempty Cand :=
    let ⟨L, hL⟩ := exists_pairReprSum_eq h
    let ⟨c, _⟩ := hex_cand L hL
    ⟨c⟩
  let wt : Cand → ℝ := fun c ↦ pairSum ϱ (c.1.map fun p ↦ (p.1.1, p.2.1))
  obtain ⟨c₀, hc₀⟩ := Finite.exists_min wt
  let L₀ : List (X × X) := c₀.1.map fun p ↦ (p.1.1, p.2.1)
  have hnd₀ : (endpoints L₀).Nodup := c₀.2.2.1
  have hsum₀ : pairReprSum X e L₀ = h := c₀.2.2.2
  have hmin₀ : graevPrenorm ϱ h = pairSum ϱ L₀ := by
    refine le_antisymm (graevPrenorm_le_pairSum hϱ hsum₀) ?_
    refine le_csInf (graevReprSet_nonempty ϱ h) ?_
    rintro _ ⟨L, hL, rfl⟩
    obtain ⟨c, hc⟩ := hex_cand L hL
    exact (hc₀ c).trans hc
  have hsupp_eq : (endpoints L₀).toFinset.erase e = GraevFreeBooleanGroup.support h := by
    rw [← support_pairReprSum_of_nodup hnd₀, hsum₀]
  have hL₀_ne : L₀ ≠ [] := by
    intro hnil
    apply hh
    rw [← hsum₀, hnil, pairReprSum_nil]
  have hbuild : ∀ (L : List (X × X)),
      (endpoints L).Nodup → pairReprSum X e L = h → pairSum ϱ L = graevPrenorm ϱ h →
      (e ∈ endpoints L → ∃ L₁ u, L = L₁ ++ [(u, e)]) →
      ∃ (k : ℕ) (u v : Fin k → X),
        1 ≤ k ∧ Function.Injective (Sum.elim u v) ∧
        (∑ i : Fin k, (GraevFreeBooleanGroup.of X e (u i) + GraevFreeBooleanGroup.of X e (v i))) =
          h ∧
        graevPrenorm ϱ h = ∑ i : Fin k, ϱ (u i) (v i) ∧
        (Even (GraevFreeBooleanGroup.support h).card →
          2 * k = (GraevFreeBooleanGroup.support h).card ∧
          Set.range (Sum.elim u v) = (GraevFreeBooleanGroup.support h : Set X)) ∧
        (Odd (GraevFreeBooleanGroup.support h).card →
          ∃ hk : 0 < k,
            2 * k = (GraevFreeBooleanGroup.support h).card + 1 ∧
            v ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = e ∧
            Set.range (Sum.elim u v) = insert e (GraevFreeBooleanGroup.support h : Set X)) := by
    intro L hnd hsum hwt hend_e
    have hL_ne : L ≠ [] := fun hnil ↦ hh (by rw [← hsum, hnil, pairReprSum_nil])
    let k : ℕ := L.length
    have hk_pos : 0 < k := List.length_pos_of_ne_nil hL_ne
    let u : Fin k → X := fun i ↦ (L.get i).1
    let v : Fin k → X := fun i ↦ (L.get i).2
    have hidx : ∀ (i : Fin k) (b : Bool),
        (endpoints L).get
            ⟨2 * i.1 + if b then 1 else 0,
              by rw [length_endpoints]; cases b <;> simp <;> omega⟩ =
          Sum.elim u v (if b then Sum.inr i else Sum.inl i) := by
      intro i b
      have hlen_ep : ∀ (M : List (X × X)) (j : ℕ) (hj : j < M.length) (c : Bool),
          (endpoints M).get
              ⟨2 * j + if c then 1 else 0,
                by rw [length_endpoints]; cases c <;> simp <;> omega⟩ =
            if c then (M.get ⟨j, hj⟩).2 else (M.get ⟨j, hj⟩).1 := by
        intro M
        induction M with
        | nil => intro j hj; cases hj
        | cons p M ihM =>
          intro j hj c
          cases j with
          | zero => cases c <;> rfl
          | succ j =>
            simp only [endpoints_cons]
            have hidx_eq : 2 * (j + 1) + (if c then 1 else 0) =
                (2 * j + if c then 1 else 0) + 2 := by omega
            simp only [hidx_eq, List.get_eq_getElem, List.getElem_cons_succ]
            exact ihM j (Nat.lt_of_succ_lt_succ hj) c
      have hres := hlen_ep L i.1 i.2 b
      cases b <;> simpa [u, v] using hres
    have hinj : Function.Injective (Sum.elim u v) := by
      intro s₁ s₂ heq
      let idx : Fin k ⊕ Fin k → Fin (endpoints L).length
        | Sum.inl i => ⟨2 * i.1, by rw [length_endpoints]; omega⟩
        | Sum.inr i => ⟨2 * i.1 + 1, by rw [length_endpoints]; omega⟩
      have hget : (endpoints L).get (idx s₁) = (endpoints L).get (idx s₂) := by
        cases s₁ with
        | inl i₁ =>
          cases s₂ with
          | inl i₂ =>
            have h1 := hidx i₁ false; have h2 := hidx i₂ false
            exact h1.trans (heq.trans h2.symm)
          | inr i₂ =>
            have h1 := hidx i₁ false; have h2 := hidx i₂ true
            exact h1.trans (heq.trans h2.symm)
        | inr i₁ =>
          cases s₂ with
          | inl i₂ =>
            have h1 := hidx i₁ true; have h2 := hidx i₂ false
            exact h1.trans (heq.trans h2.symm)
          | inr i₂ =>
            have h1 := hidx i₁ true; have h2 := hidx i₂ true
            exact h1.trans (heq.trans h2.symm)
      have hidx_eq : idx s₁ = idx s₂ := (List.nodup_iff_injective_get.mp hnd) hget
      cases s₁ with
      | inl i₁ =>
        cases s₂ with
        | inl i₂ =>
          have : 2 * i₁.1 = 2 * i₂.1 := congrArg Fin.val hidx_eq
          exact congrArg Sum.inl (Fin.ext (by omega))
        | inr i₂ =>
          have : 2 * i₁.1 = 2 * i₂.1 + 1 := congrArg Fin.val hidx_eq
          omega
      | inr i₁ =>
        cases s₂ with
        | inl i₂ =>
          have : 2 * i₁.1 + 1 = 2 * i₂.1 := congrArg Fin.val hidx_eq
          omega
        | inr i₂ =>
          have : 2 * i₁.1 + 1 = 2 * i₂.1 + 1 := congrArg Fin.val hidx_eq
          exact congrArg Sum.inr (Fin.ext (by omega))
    have hrange : Set.range (Sum.elim u v) = ((endpoints L).toFinset : Set X) := by
      ext x
      simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Finset.mem_coe,
        List.mem_toFinset, mem_endpoints_iff]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨L.get i, List.get_mem L i, Or.inl rfl⟩
        · exact ⟨L.get i, List.get_mem L i, Or.inr rfl⟩
      · rintro ⟨p, hpL, hxp | hxp⟩
        · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hpL
          exact Or.inl ⟨i, hxp.symm⟩
        · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hpL
          exact Or.inr ⟨i, hxp.symm⟩
    have hfin_sum :
        (∑ i : Fin k, (GraevFreeBooleanGroup.of X e (u i) + GraevFreeBooleanGroup.of X e (v i))) =
          h := by
      rw [← hsum, pairReprSum, ← List.sum_ofFn]
      congr 1
      apply List.ext_get (by simp [k])
      intro i hi₁ hi₂
      simp [u, v]
    have hfin_wt : graevPrenorm ϱ h = ∑ i : Fin k, ϱ (u i) (v i) := by
      rw [← hwt, pairSum, ← List.sum_ofFn]
      congr 1
      apply List.ext_get (by simp [k])
      intro i hi₁ hi₂
      simp [u, v]
    have hsupp_L : (endpoints L).toFinset.erase e = GraevFreeBooleanGroup.support h := by
      rw [← support_pairReprSum_of_nodup hnd, hsum]
    have hcard_ep : (endpoints L).toFinset.card = 2 * k := by
      rw [List.toFinset_card_of_nodup hnd, length_endpoints]
    refine ⟨k, u, v, hk_pos, hinj, hfin_sum, hfin_wt, ?_, ?_⟩
    · intro heven
      have he_notMem : e ∉ (endpoints L).toFinset := by
        intro he_mem
        have hcard_erase := Finset.card_erase_of_mem he_mem
        rw [hsupp_L, hcard_ep] at hcard_erase
        rcases heven with ⟨m, hm⟩
        omega
      have hset_eq : (endpoints L).toFinset = GraevFreeBooleanGroup.support h := by
        rw [← hsupp_L, Finset.erase_eq_of_notMem he_notMem]
      refine ⟨?_, ?_⟩
      · rw [← hset_eq, hcard_ep]
      · rw [hrange, hset_eq]
    · intro hodd
      have he_mem : e ∈ (endpoints L).toFinset := by
        by_contra he_notMem
        have hset_eq : (endpoints L).toFinset = GraevFreeBooleanGroup.support h := by
          rw [← hsupp_L, Finset.erase_eq_of_notMem he_notMem]
        have h2k : 2 * k = (GraevFreeBooleanGroup.support h).card := by rw [← hset_eq, hcard_ep]
        rcases hodd with ⟨m, hm⟩
        omega
      have hcard_erase := Finset.card_erase_of_mem he_mem
      rw [hsupp_L, hcard_ep] at hcard_erase
      obtain ⟨L₁, w, hL_eq⟩ := hend_e (List.mem_toFinset.mp he_mem)
      have hv_last : v ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ = e := by
        have hlen_L₁ : L₁.length = k - 1 := by
          have : k = L₁.length + 1 := by simp [k, hL_eq]
          omega
        simp only [v, List.get_eq_getElem]
        have hidx_eq : k - 1 = L₁.length := hlen_L₁.symm
        simp only [hL_eq, hidx_eq, List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
      have hset_eq : (endpoints L).toFinset = insert e (GraevFreeBooleanGroup.support h) := by
        rw [← hsupp_L, Finset.insert_erase he_mem]
      refine ⟨hk_pos, by omega, hv_last, ?_⟩
      rw [hrange, hset_eq, Finset.coe_insert]
  by_cases he₀ : e ∈ endpoints L₀
  · obtain ⟨L₁, w, hsum₁, hwt₁, hperm₁⟩ := move_basepoint_to_end hϱ L₀ he₀
    exact hbuild (L₁ ++ [(w, e)]) (hperm₁.nodup_iff.mpr hnd₀) (hsum₁.trans hsum₀)
      (hwt₁.trans hmin₀.symm) fun _ ↦ ⟨L₁, w, rfl⟩
  · exact hbuild L₀ hnd₀ hsum₀ hmin₀.symm fun h ↦ absurd h he₀

/-! ### Extension Property and Maximality (Theorem 2.3 part 1 & Lemma 2.5) -/

/-- **Theorem 2.3 (part 1)**: For any pseudometric $\varrho$ on $X$, the Graev
extension $\widehat{\varrho}$ extends $\varrho$: $\widehat{\varrho}(\mathrm{of}(x), \mathrm{of}(y))
= \varrho(x, y)$ for all $x, y \in X$. -/
theorem graevExtension_of {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ) (x y : X) :
    graevExtension ϱ (GraevFreeBooleanGroup.of X e x) (GraevFreeBooleanGroup.of X e y) =
      ϱ x y := by
  classical
  by_cases hxy : x = y
  · subst hxy
    simp [graevExtension, IsBooleanAddGroup.add_self, graevPrenorm_zero hϱ,
      hϱ.isQuasiPseudometric.isPremetric.self]
  · have hne : GraevFreeBooleanGroup.of X e x + GraevFreeBooleanGroup.of X e y ≠ 0 := by
      intro h0
      have hadd := congrArg (fun g ↦ g + GraevFreeBooleanGroup.of X e y) h0
      simp only [IsBooleanAddGroup.add_cancel_right, zero_add] at hadd
      exact hxy (GraevFreeBooleanGroup.of_injective X e hadd)
    have hle :
        graevPrenorm ϱ (GraevFreeBooleanGroup.of X e x + GraevFreeBooleanGroup.of X e y) ≤
          ϱ x y :=
      (graevPrenorm_le_pairSum hϱ (L := [(x, y)]) (by simp)).trans_eq (by simp)
    obtain ⟨k, u, v, _, _, hsum, hwt, heven, hodd⟩ :=
      exists_pairwiseDistinct_representation_eq_graevPrenorm hϱ hne
    rw [graevExtension, hwt]
    refine le_antisymm (by simpa [graevExtension, hwt] using hle) ?_
    rcases eq_or_ne x e with hxe | hxe
    · rw [hxe] at hsum hne heven hodd ⊢
      simp only [GraevFreeBooleanGroup.of_basepoint, zero_add] at hsum hne heven hodd ⊢
      have hy_ne : y ≠ e := hxe ▸ Ne.symm hxy
      have hsupp : GraevFreeBooleanGroup.support (GraevFreeBooleanGroup.of X e y) = {y} :=
        GraevFreeBooleanGroup.support_of_ne hy_ne
      rw [hsupp, Finset.card_singleton] at heven hodd
      obtain ⟨hk, h2k, hv_end, _⟩ := hodd (by decide : Odd 1)
      have hk1 : k = 1 := by omega
      subst hk1
      have hv0 : v 0 = e := hv_end
      have hu0 : u 0 = y := by
        have hsum0 : GraevFreeBooleanGroup.of X e (u 0) = GraevFreeBooleanGroup.of X e y := by
          simpa [hv0] using hsum
        exact GraevFreeBooleanGroup.of_injective X e hsum0
      simp [hu0, hv0, hϱ.symm]
    · rcases eq_or_ne y e with hye | hye
      · rw [hye] at hsum hne heven hodd ⊢
        simp only [GraevFreeBooleanGroup.of_basepoint, add_zero] at hsum hne heven hodd ⊢
        have hsupp : GraevFreeBooleanGroup.support (GraevFreeBooleanGroup.of X e x) = {x} :=
          GraevFreeBooleanGroup.support_of_ne hxe
        rw [hsupp, Finset.card_singleton] at heven hodd
        obtain ⟨hk, h2k, hv_end, _⟩ := hodd (by decide : Odd 1)
        have hk1 : k = 1 := by omega
        subst hk1
        have hv0 : v 0 = e := hv_end
        have hu0 : u 0 = x := by
          have hsum0 : GraevFreeBooleanGroup.of X e (u 0) = GraevFreeBooleanGroup.of X e x := by
            simpa [hv0] using hsum
          exact GraevFreeBooleanGroup.of_injective X e hsum0
        simp [hu0, hv0]
      · have hsupp :
            GraevFreeBooleanGroup.support
              (GraevFreeBooleanGroup.of X e x + GraevFreeBooleanGroup.of X e y) = {x, y} := by
          have he_not : e ∉ ({x, y} : Finset X) := by simp [Ne.symm hxe, Ne.symm hye]
          have hsum_xy : ∑ z ∈ ({x, y} : Finset X), GraevFreeBooleanGroup.of X e z =
              GraevFreeBooleanGroup.of X e x + GraevFreeBooleanGroup.of X e y :=
            Finset.sum_pair hxy
          rw [← hsum_xy, GraevFreeBooleanGroup.eq_support_of_sum_of he_not]
        have hcard2 :
            (GraevFreeBooleanGroup.support
              (GraevFreeBooleanGroup.of X e x + GraevFreeBooleanGroup.of X e y)).card = 2 := by
          rw [hsupp, Finset.card_pair hxy]
        obtain ⟨h2k, hrange⟩ := heven (hcard2 ▸ (by decide : Even 2))
        have hk1 : k = 1 := by omega
        subst hk1
        rw [hsupp, Finset.coe_pair] at hrange
        have hu_mem : u 0 ∈ ({x, y} : Set X) := hrange ▸ ⟨Sum.inl 0, rfl⟩
        have hv_mem : v 0 ∈ ({x, y} : Set X) := hrange ▸ ⟨Sum.inr 0, rfl⟩
        have huv_ne : u 0 ≠ v 0 := by
          intro h_eq
          have hsum0 :
              GraevFreeBooleanGroup.of X e (u 0) + GraevFreeBooleanGroup.of X e (v 0) = 0 := by
            rw [h_eq, IsBooleanAddGroup.add_self]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
          exact hne (hsum.symm.trans hsum0)
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        rcases hu_mem with hu_eq | hu_eq <;> rcases hv_mem with hv_eq | hv_eq
        · exact absurd (hu_eq.trans hv_eq.symm) huv_ne
        · rw [hu_eq, hv_eq]
        · rw [hu_eq, hv_eq, hϱ.symm]
        · exact absurd (hu_eq.trans hv_eq.symm) huv_ne

/-- **Lemma 2.5**: The Graev extension $\widehat{\varrho}$ of a pseudometric
$\varrho$ on $X$ to $B_a(X)$ is the maximum invariant pseudometric on $B_a(X)$ extending
$\varrho$. -/
theorem graevExtension_le_of_isInvariant_isPseudometric
    {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ)
    {d : GraevFreeBooleanGroup X e → GraevFreeBooleanGroup X e → ℝ}
    (hd_ps : QuasiUniformity.IsPseudometric d)
    (hd_inv : TopologicalAddGroup.IsLeftInvariantDist d)
    (hd_ext : ∀ x y : X,
      d (GraevFreeBooleanGroup.of X e x) (GraevFreeBooleanGroup.of X e y) = ϱ x y)
    (g h : GraevFreeBooleanGroup X e) :
    d g h ≤ graevExtension ϱ g h := by
  have hd_zero : d g h = d (g + h) 0 := by
    calc d g h = d (g + g) (g + h) := (hd_inv g h g).symm
      _ = d 0 (g + h) := by rw [IsBooleanAddGroup.add_self]
      _ = d (g + h) 0 := hd_ps.symm 0 (g + h)
  rw [hd_zero, graevExtension]
  refine le_csInf (graevReprSet_nonempty ϱ (g + h)) ?_
  rintro _ ⟨L, hL, rfl⟩
  rw [← hL]
  have hall : ∀ M : List (X × X), d (pairReprSum X e M) 0 ≤ pairSum ϱ M := by
    intro M
    induction M with
    | nil => simp [hd_ps.isQuasiPseudometric.isPremetric.self]
    | cons p M ih =>
      simp only [pairReprSum_cons, pairSum_cons]
      have hstep :
          d (GraevFreeBooleanGroup.of X e p.1 + GraevFreeBooleanGroup.of X e p.2) 0 =
            ϱ p.1 p.2 := by
        calc d (GraevFreeBooleanGroup.of X e p.1 + GraevFreeBooleanGroup.of X e p.2) 0
            = d (GraevFreeBooleanGroup.of X e p.1 +
                  (GraevFreeBooleanGroup.of X e p.1 + GraevFreeBooleanGroup.of X e p.2))
                (GraevFreeBooleanGroup.of X e p.1 + 0) :=
              (hd_inv _ _ (GraevFreeBooleanGroup.of X e p.1)).symm
          _ = d (GraevFreeBooleanGroup.of X e p.2) (GraevFreeBooleanGroup.of X e p.1) := by
              rw [IsBooleanAddGroup.add_cancel_left, add_zero]
          _ = ϱ p.2 p.1 := hd_ext p.2 p.1
          _ = ϱ p.1 p.2 := hϱ.symm p.2 p.1
      have htri := hd_ps.isQuasiPseudometric.triangle
        (GraevFreeBooleanGroup.of X e p.1 + GraevFreeBooleanGroup.of X e p.2 + pairReprSum X e M)
        (pairReprSum X e M) 0
      have hleft :
          d (GraevFreeBooleanGroup.of X e p.1 + GraevFreeBooleanGroup.of X e p.2 +
              pairReprSum X e M)
            (pairReprSum X e M) =
            d (GraevFreeBooleanGroup.of X e p.1 + GraevFreeBooleanGroup.of X e p.2) 0 := by
        calc d (GraevFreeBooleanGroup.of X e p.1 + GraevFreeBooleanGroup.of X e p.2 +
                pairReprSum X e M)
              (pairReprSum X e M)
            = d (pairReprSum X e M +
                  (GraevFreeBooleanGroup.of X e p.1 + GraevFreeBooleanGroup.of X e p.2))
                (pairReprSum X e M + 0) := by
              rw [add_comm, add_zero]
          _ = d (GraevFreeBooleanGroup.of X e p.1 + GraevFreeBooleanGroup.of X e p.2) 0 :=
              hd_inv _ _ (pairReprSum X e M)
      linarith
  exact hall L

end AlgebraicGraev

/-! ### Topological Graev Extension, Universal Uniformity & Neighborhood Base -/

section TopologicalGraev

variable {X : Type u} [TopologicalSpace X] {e : X}

/-- The Graev prenorm on `FreeBooleanTopologicalGroup X e`. -/
@[expose] def topGraevPrenorm (ϱ : X → X → ℝ) (g : FreeBooleanTopologicalGroup X e) : ℝ :=
  graevPrenorm ϱ (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g)

/-- Definitional unfolding of `topGraevPrenorm`. -/
lemma topGraevPrenorm_def (ϱ : X → X → ℝ) (g : FreeBooleanTopologicalGroup X e) :
    topGraevPrenorm ϱ g =
      graevPrenorm ϱ (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g) := rfl

/-- The Graev extension $\widehat{\varrho}$ of a pseudometric $\varrho$ on $X$ to
`FreeBooleanTopologicalGroup X e`. -/
@[expose] def topGraevExtension (ϱ : X → X → ℝ) (g h : FreeBooleanTopologicalGroup X e) : ℝ :=
  graevExtension ϱ
    (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g)
    (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup h)

/-- Definitional unfolding of `topGraevExtension`. -/
lemma topGraevExtension_def (ϱ : X → X → ℝ) (g h : FreeBooleanTopologicalGroup X e) :
    topGraevExtension ϱ g h =
      graevExtension ϱ
        (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g)
        (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup h) := rfl

@[simp]
lemma topGraevExtension_zero_right (ϱ : X → X → ℝ) (g : FreeBooleanTopologicalGroup X e) :
    topGraevExtension ϱ g 0 = topGraevPrenorm ϱ g := by
  simp [topGraevExtension, topGraevPrenorm]

/-- `topGraevExtension ϱ` is a pseudometric on `FreeBooleanTopologicalGroup X e`. -/
theorem isPseudometric_topGraevExtension {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ) :
    QuasiUniformity.IsPseudometric (topGraevExtension ϱ (e := e)) := by
  have hps := isPseudometric_graevExtension (e := e) hϱ
  rw [QuasiUniformity.isPseudometric_iff] at hps ⊢
  exact ⟨⟨⟨fun g h ↦ hps.1.1.1 _ _, fun g ↦ hps.1.1.2 _⟩, fun g k h ↦ hps.1.2 _ _ _⟩,
    fun g h ↦ hps.2 _ _⟩

/-- `topGraevExtension ϱ` is left-invariant on `FreeBooleanTopologicalGroup X e`. -/
theorem isLeftInvariantDist_topGraevExtension (ϱ : X → X → ℝ) :
    TopologicalAddGroup.IsLeftInvariantDist (topGraevExtension ϱ (e := e)) := fun g h z ↦ by
  simp only [topGraevExtension, map_add]
  exact isLeftInvariantDist_graevExtension ϱ _ _ _

/-- `topGraevExtension ϱ` extends `ϱ` along `FreeBooleanTopologicalGroup.of X e`. -/
theorem topGraevExtension_of {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ) (x y : X) :
    topGraevExtension ϱ (FreeBooleanTopologicalGroup.of X e x)
      (FreeBooleanTopologicalGroup.of X e y) = ϱ x y :=
  graevExtension_of hϱ x y

/-- **Theorem 2.3 (part 2)**: If $\varrho$ is a continuous pseudometric on $X$,
then its Graev extension $\widehat{\varrho}$ is a continuous pseudometric on
`FreeBooleanTopologicalGroup X e`. -/
theorem isContinuousPremetric_topGraevExtension {ϱ : X → X → ℝ}
    (hϱ : QuasiUniformity.IsPseudometric ϱ) (hϱ_cont : QuasiUniformity.IsContinuousPremetric ϱ) :
    QuasiUniformity.IsContinuousPremetric (topGraevExtension ϱ (e := e)) := by
  let P : PseudoMetricSpace (FreeBooleanTopologicalGroup X e) :=
    TopologicalSpace.pseudoMetricSpaceOfIsPseudometric (isPseudometric_topGraevExtension hϱ)
  have htopGrp : @IsTopologicalAddGroup (FreeBooleanTopologicalGroup X e)
      P.toUniformSpace.toTopologicalSpace _ := by
    let _ : PseudoMetricSpace (FreeBooleanTopologicalGroup X e) := P
    let _ : TopologicalSpace (FreeBooleanTopologicalGroup X e) :=
      P.toUniformSpace.toTopologicalSpace
    refine { continuous_add := ?_, continuous_neg := ?_ }
    · rw [Metric.continuous_iff]
      rintro ⟨a₀, b₀⟩ ε hε
      refine ⟨ε / 2, half_pos hε, fun ⟨a, b⟩ hab ↦ ?_⟩
      have ha : dist a a₀ < ε / 2 := (le_max_left _ _).trans_lt hab
      have hb : dist b b₀ < ε / 2 := (le_max_right _ _).trans_lt hab
      have htri : dist (a + b) (a₀ + b₀) ≤ dist a a₀ + dist b b₀ := by
        calc dist (a + b) (a₀ + b₀) ≤ dist (a + b) (a₀ + b) + dist (a₀ + b) (a₀ + b₀) :=
              dist_triangle _ _ _
          _ = dist a a₀ + dist b b₀ := by
              congr 1
              · rw [add_comm a b, add_comm a₀ b]
                exact isLeftInvariantDist_topGraevExtension (e := e) ϱ a a₀ b
              · exact isLeftInvariantDist_topGraevExtension (e := e) ϱ b b₀ a₀
      linarith
    · rw [Metric.continuous_iff]
      intro a₀ ε hε
      refine ⟨ε, hε, fun a ha ↦ ?_⟩
      simpa [IsBooleanAddGroup.neg_eq_self] using ha
  have hof_cont : @Continuous X (FreeBooleanTopologicalGroup X e) _
      P.toUniformSpace.toTopologicalSpace (FreeBooleanTopologicalGroup.of X e) := by
    let _ : PseudoMetricSpace (FreeBooleanTopologicalGroup X e) := P
    let _ : TopologicalSpace (FreeBooleanTopologicalGroup X e) :=
      P.toUniformSpace.toTopologicalSpace
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    have hUopen : IsOpen {y : X | ϱ x y < ε} :=
      (QuasiUniformity.hasOpenBalls_iff.mp
        (hϱ.isContinuousPremetric_iff_hasOpenBalls.mp hϱ_cont)) x ε hε
    have hUx : x ∈ {y : X | ϱ x y < ε} := by
      simpa [hϱ.isQuasiPseudometric.isPremetric.self x] using hε
    refine Filter.mem_of_superset (hUopen.mem_nhds hUx) fun y hy ↦ ?_
    change ϱ x y < ε at hy
    rw [hϱ.symm] at hy
    simpa [Metric.mem_ball, P, topGraevExtension_of hϱ] using hy
  have hle : FreeBooleanTopologicalGroup.instTopologicalSpace ≤
      P.toUniformSpace.toTopologicalSpace :=
    FreeBooleanTopologicalGroup.topologicalSpace_le _ htopGrp hof_cont
  exact (TopologicalSpace.isContinuousPremetric_iff_le_pseudoMetricSpaceOfIsPseudometric
    (isPseudometric_topGraevExtension hϱ)).mpr hle

end TopologicalGraev

/-- **Lemma 2.4**: The restriction of the group uniformity of
`FreeBooleanTopologicalGroup X e` to $X$ along `FreeBooleanTopologicalGroup.of X e` coincides with
the universal (fine) uniformity `TopologicalSpace.fineUniformSpace X`. -/
theorem comap_leftUniformSpace_of_eq_fineUniformSpace (X : Type u) [TopologicalSpace X] (e : X) :
    (IsTopologicalAddGroup.leftUniformSpace (FreeBooleanTopologicalGroup X e)).comap
      (FreeBooleanTopologicalGroup.of X e) = TopologicalSpace.fineUniformSpace X := by
  refine le_antisymm ?_ ?_
  · rw [UniformSpace.le_def]
    intro U hU
    obtain ⟨ϱ, hϱ_ps, hϱ_cont, hsub⟩ :=
      TopologicalSpace.mem_uniformity_fineUniformSpace_iff_exists_continuous_pseudometric.mp hU
    obtain ⟨_, _, hunif⟩ :=
      TopologicalAddGroup.mem_uniformity_left_of_isLeftInvariant_continuous_pseudometric
        (isPseudometric_topGraevExtension (e := e) hϱ_ps)
        (isContinuousPremetric_topGraevExtension (e := e) hϱ_ps hϱ_cont)
        (isLeftInvariantDist_topGraevExtension (e := e) ϱ) zero_lt_one
    rw [uniformity_comap, Filter.mem_comap]
    refine ⟨{p : FreeBooleanTopologicalGroup X e × FreeBooleanTopologicalGroup X e |
      topGraevExtension ϱ p.1 p.2 < 1}, hunif, fun ⟨x, y⟩ hxy ↦ ?_⟩
    apply hsub
    simpa [topGraevExtension_of hϱ_ps] using hxy
  · refine TopologicalSpace.fineUniformSpace_le_of_le _ ?_
    rw [UniformSpace.toTopologicalSpace_comap, ← continuous_iff_le_induced]
    exact FreeBooleanTopologicalGroup.continuous_of

/-- For every completely regular (in particular, Tychonoff) space $X$,
`FreeBooleanTopologicalGroup.of X e : X → FreeBooleanTopologicalGroup X e` is a topological
embedding. -/
theorem isEmbedding_of_of_completelyRegularSpace (X : Type u) [TopologicalSpace X]
    [CompletelyRegularSpace X] (e : X) :
    IsEmbedding (FreeBooleanTopologicalGroup.of X e) where
  eq_induced := by
    have hunif :
        (IsTopologicalAddGroup.leftUniformSpace
          (FreeBooleanTopologicalGroup X e)).toTopologicalSpace =
          FreeBooleanTopologicalGroup.instTopologicalSpace := by
      refine TopologicalSpace.ext_nhds fun g ↦ ?_
      rw [@UniformSpace.nhds_eq_comap_uniformity _
        (IsTopologicalAddGroup.leftUniformSpace (FreeBooleanTopologicalGroup X e))]
    calc ‹TopologicalSpace X›
        = (TopologicalSpace.fineUniformSpace X).toTopologicalSpace :=
            (TopologicalSpace.fineUniformSpace_toTopologicalSpace_eq X).symm
      _ = ((IsTopologicalAddGroup.leftUniformSpace
            (FreeBooleanTopologicalGroup X e)).comap
            (FreeBooleanTopologicalGroup.of X e)).toTopologicalSpace := by
            rw [comap_leftUniformSpace_of_eq_fineUniformSpace]
      _ = TopologicalSpace.induced (FreeBooleanTopologicalGroup.of X e)
            (IsTopologicalAddGroup.leftUniformSpace
              (FreeBooleanTopologicalGroup X e)).toTopologicalSpace :=
            UniformSpace.toTopologicalSpace_comap
      _ = TopologicalSpace.induced (FreeBooleanTopologicalGroup.of X e)
            FreeBooleanTopologicalGroup.instTopologicalSpace :=
            congrArg _ hunif
  injective := FreeBooleanTopologicalGroup.of_injective X e

/-- **Lemma 2.5 (topological form)**: Any continuous invariant pseudometric $d$
on `FreeBooleanTopologicalGroup X e` is bounded above by the Graev extension of its restriction
to $X$. -/
theorem topGraevExtension_le_of_isInvariant_isPseudometric
    {X : Type u} [TopologicalSpace X] {e : X}
    {d : FreeBooleanTopologicalGroup X e → FreeBooleanTopologicalGroup X e → ℝ}
    (hd_ps : QuasiUniformity.IsPseudometric d)
    (hd_inv : TopologicalAddGroup.IsLeftInvariantDist d)
    (g h : FreeBooleanTopologicalGroup X e) :
    d g h ≤ topGraevExtension
      (fun x y ↦ d (FreeBooleanTopologicalGroup.of X e x) (FreeBooleanTopologicalGroup.of X e y))
      g h := by
  let ϱ : X → X → ℝ :=
    fun x y ↦ d (FreeBooleanTopologicalGroup.of X e x) (FreeBooleanTopologicalGroup.of X e y)
  have hϱ_ps : QuasiUniformity.IsPseudometric ϱ := by
    rw [QuasiUniformity.isPseudometric_iff] at hd_ps ⊢
    exact ⟨⟨⟨fun x y ↦ hd_ps.1.1.1 _ _, fun x ↦ hd_ps.1.1.2 _⟩, fun x y z ↦ hd_ps.1.2 _ _ _⟩,
      fun x y ↦ hd_ps.2 _ _⟩
  let d' : GraevFreeBooleanGroup X e → GraevFreeBooleanGroup X e → ℝ :=
    fun a b ↦ d (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup.symm a)
      (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup.symm b)
  have hd'_ps : QuasiUniformity.IsPseudometric d' := by
    rw [QuasiUniformity.isPseudometric_iff] at hd_ps ⊢
    exact ⟨⟨⟨fun a b ↦ hd_ps.1.1.1 _ _, fun a ↦ hd_ps.1.1.2 _⟩, fun a b c ↦ hd_ps.1.2 _ _ _⟩,
      fun a b ↦ hd_ps.2 _ _⟩
  have hd'_inv : TopologicalAddGroup.IsLeftInvariantDist d' := fun a b z ↦ by
    simpa [d', map_add] using hd_inv
      (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup.symm a)
      (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup.symm b)
      (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup.symm z)
  exact graevExtension_le_of_isInvariant_isPseudometric hϱ_ps hd'_ps hd'_inv
    (fun _ _ ↦ rfl) _ _

/-- **Theorem 2.6**: The open balls
$V_\varrho = \{g \in B(X, e) : \widehat{\varrho}(g, 0) < 1\}$, as $\varrho$ ranges over all
continuous pseudometrics on $X$, form a neighborhood basis at $0$ in
`FreeBooleanTopologicalGroup X e`. -/
theorem hasBasis_nhds_zero_graevBall (X : Type u) [TopologicalSpace X] (e : X) :
    (𝓝 (0 : FreeBooleanTopologicalGroup X e)).HasBasis
      (fun ϱ : X → X → ℝ ↦
        QuasiUniformity.IsPseudometric ϱ ∧ QuasiUniformity.IsContinuousPremetric ϱ)
      (fun ϱ ↦ {g : FreeBooleanTopologicalGroup X e | topGraevExtension ϱ g 0 < 1}) := by
  refine ⟨fun U ↦ ?_⟩
  constructor
  · intro hU
    obtain ⟨d, hd_ps, hd_cont, hd_inv, hd_sub⟩ :=
      TopologicalAddGroup.exists_continuous_leftInvariant_pseudometric_ball_subset hU
    let ϱ : X → X → ℝ :=
      fun x y ↦ d (FreeBooleanTopologicalGroup.of X e x) (FreeBooleanTopologicalGroup.of X e y)
    have hϱ_ps : QuasiUniformity.IsPseudometric ϱ := by
      rw [QuasiUniformity.isPseudometric_iff] at hd_ps ⊢
      exact ⟨⟨⟨fun x y ↦ hd_ps.1.1.1 _ _, fun x ↦ hd_ps.1.1.2 _⟩, fun x y z ↦ hd_ps.1.2 _ _ _⟩,
        fun x y ↦ hd_ps.2 _ _⟩
    have hϱ_cont : QuasiUniformity.IsContinuousPremetric ϱ :=
      QuasiUniformity.isContinuousPremetric_iff.mpr <|
        (QuasiUniformity.isContinuousPremetric_iff.mp hd_cont).comp
          (FreeBooleanTopologicalGroup.continuous_of.prodMap
            FreeBooleanTopologicalGroup.continuous_of)
    refine ⟨ϱ, ⟨hϱ_ps, hϱ_cont⟩, fun g hg ↦ hd_sub ?_⟩
    exact (topGraevExtension_le_of_isInvariant_isPseudometric hd_ps hd_inv g 0).trans_lt hg
  · rintro ⟨ϱ, ⟨hϱ_ps, hϱ_cont⟩, hsub⟩
    obtain ⟨_, hnhds, _⟩ :=
      TopologicalAddGroup.mem_uniformity_left_of_isLeftInvariant_continuous_pseudometric
        (isPseudometric_topGraevExtension (e := e) hϱ_ps)
        (isContinuousPremetric_topGraevExtension (e := e) hϱ_ps hϱ_cont)
        (isLeftInvariantDist_topGraevExtension (e := e) ϱ) zero_lt_one
    exact Filter.mem_of_superset hnhds hsub

/-- Every free Boolean topological group on a Tychonoff space is Hausdorff. -/
theorem t2Space_freeBooleanTopologicalGroup (X : Type u) [TopologicalSpace X]
    [T35Space X] (e : X) : T2Space (FreeBooleanTopologicalGroup X e) := by
  classical
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun g hg ↦ ?_
  obtain ⟨x₀, hx₀⟩ := FreeBooleanTopologicalGroup.support_nonempty_iff.mpr hg
  have hx₀_ne : x₀ ≠ e := FreeBooleanTopologicalGroup.ne_basepoint_of_mem_support hx₀
  let K : Set X := ↑(insert e ((FreeBooleanTopologicalGroup.support g).erase x₀))
  have hx₀_notMem : x₀ ∉ K := by simp [K, hx₀_ne]
  have hK_closed : IsClosed K := (Finset.finite_toSet _).isClosed
  obtain ⟨f, hf_cont, hf_zero, hf_one⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen x₀ Kᶜ hK_closed.isOpen_compl hx₀_notMem
  let ϱ : X → X → ℝ := fun x y ↦ |(f x : ℝ) - (f y : ℝ)|
  have hϱ_ps : QuasiUniformity.IsPseudometric ϱ := by
    rw [QuasiUniformity.isPseudometric_iff]
    exact ⟨⟨⟨fun _ _ ↦ abs_nonneg _, fun _ ↦ by simp [ϱ]⟩,
      fun _ _ _ ↦ abs_sub_le _ _ _⟩, fun _ _ ↦ abs_sub_comm _ _⟩
  have hϱ_cont : QuasiUniformity.IsContinuousPremetric ϱ :=
    QuasiUniformity.isContinuousPremetric_iff.mpr
      (((continuous_subtype_val.comp hf_cont).comp continuous_fst).sub
        ((continuous_subtype_val.comp hf_cont).comp continuous_snd)).abs
  have hpos : 0 < topGraevExtension ϱ g 0 := by
    obtain ⟨k, u, v, _, hinj, _, hwt, heven, hodd⟩ :=
      exists_pairwiseDistinct_representation_eq_graevPrenorm (e := e) hϱ_ps
        (show FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g ≠ 0 from hg)
    have hsupp_eq :
        GraevFreeBooleanGroup.support
          (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g) =
          FreeBooleanTopologicalGroup.support g := rfl
    have hrange_sub :
        Set.range (Sum.elim u v) ⊆ insert e (FreeBooleanTopologicalGroup.support g : Set X) := by
      by_cases hev : Even (FreeBooleanTopologicalGroup.support g).card
      · obtain ⟨_, hr⟩ := heven (by simpa [hsupp_eq] using hev)
        rw [hr]; exact Set.subset_insert _ _
      · obtain ⟨_, _, _, hr⟩ := hodd (by simpa [hsupp_eq] using Nat.not_even_iff_odd.mp hev)
        rw [hr, hsupp_eq]
    have hmem_range : x₀ ∈ Set.range (Sum.elim u v) := by
      by_cases hev : Even (FreeBooleanTopologicalGroup.support g).card
      · obtain ⟨_, hr⟩ := heven (by simpa [hsupp_eq] using hev)
        rw [hr]; exact hx₀
      · obtain ⟨_, _, _, hr⟩ := hodd (by simpa [hsupp_eq] using Nat.not_even_iff_odd.mp hev)
        rw [hr, hsupp_eq]; exact Set.mem_insert_of_mem e hx₀
    have hval_one : ∀ y ∈ Set.range (Sum.elim u v), y ≠ x₀ → ϱ x₀ y = 1 := by
      intro y hy hyx
      have hyK : y ∈ K := by
        have hy' := hrange_sub hy
        simp only [Set.mem_insert_iff, Finset.mem_coe] at hy'
        simp only [K, Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
          Finset.mem_coe, Set.mem_singleton_iff]
        rcases hy' with rfl | hyg
        · exact Or.inl rfl
        · exact Or.inr ⟨hyg, hyx⟩
      simp [ϱ, hf_zero, hf_one (by simpa using hyK)]
    have hsum_pos : 0 < ∑ i : Fin k, ϱ (u i) (v i) := by
      rcases hmem_range with ⟨i₀ | i₀, hi₀⟩
      · simp only [Sum.elim_inl] at hi₀
        have hne_uv : u i₀ ≠ v i₀ := fun heq ↦
          Sum.inl_ne_inr (hinj (heq : Sum.elim u v (Sum.inl i₀) = Sum.elim u v (Sum.inr i₀)))
        have hterm : ϱ (u i₀) (v i₀) = 1 := by
          rw [hi₀]; exact hval_one (v i₀) ⟨Sum.inr i₀, rfl⟩ (hi₀ ▸ hne_uv.symm)
        exact (zero_lt_one.trans_eq hterm.symm).trans_le
          (Finset.single_le_sum (fun i _ ↦ hϱ_ps.isQuasiPseudometric.isPremetric.nonneg _ _)
            (Finset.mem_univ i₀))
      · simp only [Sum.elim_inr] at hi₀
        have hne_uv : u i₀ ≠ v i₀ := fun heq ↦
          Sum.inl_ne_inr (hinj (heq : Sum.elim u v (Sum.inl i₀) = Sum.elim u v (Sum.inr i₀)))
        have hterm : ϱ (u i₀) (v i₀) = 1 := by
          rw [hϱ_ps.symm, hi₀]; exact hval_one (u i₀) ⟨Sum.inl i₀, rfl⟩ (hi₀ ▸ hne_uv)
        exact (zero_lt_one.trans_eq hterm.symm).trans_le
          (Finset.single_le_sum (fun i _ ↦ hϱ_ps.isQuasiPseudometric.isPremetric.nonneg _ _)
            (Finset.mem_univ i₀))
    simpa [topGraevExtension, graevExtension, hwt] using hsum_pos
  let c : ℝ := 2 / topGraevExtension ϱ g 0
  have hc : 0 < c := div_pos zero_lt_two hpos
  let ϱ' : X → X → ℝ := fun x y ↦ c * ϱ x y
  have hϱ'_ps : QuasiUniformity.IsPseudometric ϱ' := by
    rw [QuasiUniformity.isPseudometric_iff]
    exact ⟨⟨⟨fun x y ↦ mul_nonneg hc.le (hϱ_ps.isQuasiPseudometric.isPremetric.nonneg x y),
        fun x ↦ by simp [ϱ', hϱ_ps.isQuasiPseudometric.isPremetric.self x]⟩,
      fun x y z ↦ by
        simp only [ϱ', ← mul_add]
        exact mul_le_mul_of_nonneg_left (hϱ_ps.isQuasiPseudometric.triangle x y z) hc.le⟩,
      fun x y ↦ by simp [ϱ', hϱ_ps.symm]⟩
  have hϱ'_cont : QuasiUniformity.IsContinuousPremetric ϱ' :=
    QuasiUniformity.isContinuousPremetric_iff.mpr
      (continuous_const.mul (QuasiUniformity.isContinuousPremetric_iff.mp hϱ_cont))
  have hball_mem : {w : FreeBooleanTopologicalGroup X e | topGraevExtension ϱ' w 0 < 1} ∈
      𝓝 (0 : FreeBooleanTopologicalGroup X e) :=
    (hasBasis_nhds_zero_graevBall X e).mem_of_mem ⟨hϱ'_ps, hϱ'_cont⟩
  have hnotMem : g ∉ {w : FreeBooleanTopologicalGroup X e | topGraevExtension ϱ' w 0 < 1} := by
    simp only [Set.mem_ofPred_eq, not_lt]
    have hpairSum_mul : ∀ L : List (X × X), pairSum (fun x y ↦ c * ϱ x y) L = c * pairSum ϱ L := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL => simp [pairSum_cons, ihL, mul_add]
    have hscale : topGraevExtension ϱ' g 0 = c * topGraevExtension ϱ g 0 := by
      simp only [topGraevExtension, graevExtension, map_zero, add_zero, graevPrenorm_def, ϱ']
      have hset :
          {r : ℝ | ∃ L : List (X × X),
            pairReprSum X e L = FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g ∧
            pairSum (fun x y ↦ c * ϱ x y) L = r} =
          (fun r ↦ c * r) ''
            {r : ℝ | ∃ L : List (X × X),
              pairReprSum X e L = FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g ∧
              pairSum ϱ L = r} := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨L, hL, rfl⟩
          exact ⟨pairSum ϱ L, ⟨L, hL, rfl⟩, (hpairSum_mul L).symm⟩
        · rintro ⟨r₀, ⟨L, hL, rfl⟩, rfl⟩
          exact ⟨L, hL, hpairSum_mul L⟩
      rw [hset]
      refine le_antisymm ?_ ?_
      · refine (div_le_iff₀' hc).mp (le_csInf (graevReprSet_nonempty ϱ _) fun r hr ↦ ?_)
        refine (div_le_iff₀' hc).mpr (csInf_le ⟨0, ?_⟩ ⟨r, hr, rfl⟩)
        rintro _ ⟨r₀, ⟨L, _, rfl⟩, rfl⟩
        exact mul_nonneg hc.le (pairSum_nonneg hϱ_ps L)
      · refine le_csInf ((graevReprSet_nonempty ϱ _).image _) ?_
        rintro _ ⟨r, hr, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le (graevReprSet_bddBelow hϱ_ps _) hr) hc.le
    rw [hscale]
    have hprod : c * topGraevExtension ϱ g 0 = 2 := div_mul_cancel₀ 2 hpos.ne'
    linarith
  exact ⟨{w : FreeBooleanTopologicalGroup X e | topGraevExtension ϱ' w 0 < 1}, hball_mem, hnotMem⟩

end

end

end Papers.arxiv_2507_12289
