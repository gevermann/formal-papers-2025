module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory Idowu, "A Topological Proof of the
   Archimedean Axiom for Archimedean Copulas", arXiv:2501.01769,
   https://arxiv.org/abs/2501.01769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Multivariate.Basic
public import PaperLib.Probability.Copula.Multivariate.Calculus
public import PaperLib.Statistics.Dependence.Copula.Basic
public import Mathlib.Data.EReal.Operations

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# $H$-Volumes, Multivariate CDFs, and Copulas on $\bar{\mathbb{R}}^d$

This module formalizes Section 2, Definitions 1–3 of Victory Idowu, *A Topological Proof of the
Archimedean Axiom for Archimedean Copulas* (`arXiv:2501.01769v1`), on canonical `Mathlib` and
`PaperLib` carriers (`unitInterval`, `EReal`, `ProbabilityTheory.Copula`,
`ProbabilityTheory.MultivariateCopula`).

## Main declarations

* `Papers.arxiv_2501_01769.vertexSign`, `Papers.arxiv_2501_01769.boxVertices`,
  `Papers.arxiv_2501_01769.hVolume`, `Papers.arxiv_2501_01769.hVolume_eq_vertex_sum`,
  `Papers.arxiv_2501_01769.hVolume_eq_zero_of_eq`, `Papers.arxiv_2501_01769.hVolume_two_eq`:
  the $H$-volume $V_H([\mathbf{a}, \mathbf{b}])$ for $H : \bar{\mathbb{R}}^d \to \mathbb{R}$, its
  vertex-sign formula on nondegenerate boxes, and its identification with
  `ProbabilityTheory.hyperrectVol` and `Copula.rectVol`.
* `Papers.arxiv_2501_01769.unitToEReal`, `Papers.arxiv_2501_01769.erealToUnit`,
  `Papers.arxiv_2501_01769.IsMultivariateCdf`,
  `Papers.arxiv_2501_01769.IsMultivariateCdf.mono_update`,
  `Papers.arxiv_2501_01769.IsUnivariateCdf`, `Papers.arxiv_2501_01769.sklarCdf`:
  extended-real cumulative distribution functions, coordinatewise monotonicity, and Sklar
  compositions $F(\mathbf{x}) = C(F_1(x_1), \dots, F_d(x_d))$ for general (including
  non-continuous) univariate marginals.
* `Papers.arxiv_2501_01769.multivariateCopulaERealExtend`,
  `Papers.arxiv_2501_01769.copulaERealExtend`,
  `Papers.arxiv_2501_01769.isMultivariateCopula_restrict_of_isMultivariateCdf`,
  `Papers.arxiv_2501_01769.hVolume_copulaERealExtend_origin`:
  canonical clamped extensions of copulas to $\bar{\mathbb{R}}^d$, restriction of uniform-marginal
  extended-real CDFs to `[0, 1]^d`, and the box identity $V_C([0, u] \times [0, v]) = C(u, v)$.

## Source correspondence

* Section 2, Definition 1 (`main.tex:46-59`): `vertexSign`, `boxVertices`, `hVolume`,
  `hVolume_eq_vertex_sum`, `hVolume_eq_zero_of_eq`, `hVolume_two_eq`,
  `hVolume_copulaERealExtend_rect`.
* Section 2, Definition 2 (`main.tex:62-70`): `IsMultivariateCdf`,
  `IsMultivariateCdf.mono_update`, `IsUnivariateCdf`, `sklarCdf`, `isMultivariateCdf_sklarCdf`,
  `isMultivariateCdf_multivariateCopulaERealExtend`.
* Section 2, Definition 3 (`main.tex:73-77`): `multivariateCopulaERealExtend`,
  `copulaERealExtend`, `multivariateCopulaERealExtend_marginal`,
  `isMultivariateCopula_restrict_of_isMultivariateCdf`, `hVolume_copulaERealExtend_origin`.

## Formalization Notes

Definition 2 (`main.tex:65, 67`) writes `0` in place of `-∞` for the coordinatewise grounding
condition of general CDFs on $\bar{\mathbb{R}}^d$ and omits the varying slot `t` in
right-continuity; see `README.md#formalization-notes` and
`Papers/arxiv_2501_01769/Counterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_01769

open Filter Function ProbabilityTheory Set Topology

/-! ### 1. $H$-Volume on $\bar{\mathbb{R}}^d = [-\infty, +\infty]^d$ -/

/-- Vertex sign `sign(c)`: `+1` when the number of lower-endpoint coordinates `c k = a k` is even,
`-1` when it is odd. -/
@[nolint defsWithUnderscore]
def vertexSign {d : ℕ} (a c : Fin d → EReal) : ℝ :=
  if Even (Finset.univ.filter fun k : Fin d ↦ c k = a k).card then 1 else -1

/-- Definitional unfolding of `vertexSign`. -/
theorem vertexSign_def {d : ℕ} (a c : Fin d → EReal) :
    vertexSign a c =
      if Even (Finset.univ.filter fun k : Fin d ↦ c k = a k).card then 1 else -1 := (rfl)

/-- The finite set of box vertices `fun i ↦ if i ∈ S then a i else b i` of `[a, b]`. -/
@[nolint defsWithUnderscore]
def boxVertices {d : ℕ} (a b : Fin d → EReal) : Finset (Fin d → EReal) :=
  @Finset.image (Finset (Fin d)) (Fin d → EReal) (Classical.decEq _)
    (fun S : Finset (Fin d) ↦ fun i ↦ if i ∈ S then a i else b i) Finset.univ

@[simp] theorem mem_boxVertices {d : ℕ} {a b c : Fin d → EReal} :
    c ∈ boxVertices a b ↔
      ∃ S : Finset (Fin d), (fun i ↦ if i ∈ S then a i else b i) = c := by
  unfold boxVertices
  exact @Finset.mem_image _ _ (Classical.decEq _) _ Finset.univ c |>.trans
    ⟨fun ⟨S, _, hS⟩ ↦ ⟨S, hS⟩, fun ⟨S, hS⟩ ↦ ⟨S, Finset.mem_univ S, hS⟩⟩

/-- The `d`-dimensional $H$-volume `V_H([a, b])` of a box `[a, b]` in `EReal^d`. -/
@[nolint defsWithUnderscore]
def hVolume {d : ℕ} (H : (Fin d → EReal) → ℝ) (a b : Fin d → EReal) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card * H (fun i ↦ if i ∈ S then a i else b i)

/-- Definitional unfolding of `hVolume`. -/
theorem hVolume_def {d : ℕ} (H : (Fin d → EReal) → ℝ) (a b : Fin d → EReal) :
    hVolume H a b =
      ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card * H (fun i ↦ if i ∈ S then a i else b i) := (rfl)

/-- For a nondegenerate box (`∀ i, a i < b i`), `hVolume H a b` equals the signed sum over
`boxVertices a b`. -/
theorem hVolume_eq_vertex_sum {d : ℕ} (H : (Fin d → EReal) → ℝ) {a b : Fin d → EReal}
    (hab : ∀ i, a i < b i) :
    hVolume H a b = ∑ c ∈ boxVertices a b, vertexSign a c * H c := by
  rw [hVolume_def]
  let f : Finset (Fin d) → Fin d → EReal := fun S i ↦ if i ∈ S then a i else b i
  refine Finset.sum_bij (fun S _ ↦ f S) (fun S _ ↦ mem_boxVertices.mpr ⟨S, rfl⟩) ?_ ?_ ?_
  · intro S₁ _ S₂ _ hS
    ext i
    have hi := congrFun hS i
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;>
      simp [f, h1, h2, (hab i).ne, (hab i).ne'] at hi ⊢
  · intro c hc
    obtain ⟨S, rfl⟩ := mem_boxVertices.mp hc
    exact ⟨S, Finset.mem_univ S, rfl⟩
  · intro S _
    have hfilt : (Finset.univ.filter fun k : Fin d ↦ f S k = a k) = S := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      by_cases hk : k ∈ S <;> simp [hk, (hab k).ne']
    have hsign : (-1 : ℝ) ^ S.card = vertexSign a (f S) := by
      rw [vertexSign_def, hfilt]
      rcases Nat.even_or_odd S.card with h | h
      · rw [ite_eq_left h, h.neg_one_pow]
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h), h.neg_one_pow]
    rw [hsign]

private lemma sum_finset_split_paper {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid G]
    (k : ι) (f : Finset ι → G) :
    ∑ S : Finset ι, f S = ∑ T ∈ (Finset.univ.erase k).powerset, (f T + f (insert k T)) := by
  conv_lhs =>
    rw [← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ k),
      Finset.sum_powerset_insert (Finset.notMem_erase k _), ← Finset.sum_add_distrib]

/-- Degenerate box vanishing: if `a k = b k` for some coordinate `k`, then `hVolume H a b = 0`. -/
theorem hVolume_eq_zero_of_eq {d : ℕ} (H : (Fin d → EReal) → ℝ) {a b : Fin d → EReal}
    {k : Fin d} (hk : a k = b k) : hVolume H a b = 0 := by
  rw [hVolume_def, sum_finset_split_paper k]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  have hkT := Finset.notMem_of_mem_powerset_of_notMem hT (Finset.notMem_erase k _)
  have hvert : (fun i ↦ if i ∈ insert k T then a i else b i) =
      (fun i ↦ if i ∈ T then a i else b i) := by
    ext i
    rcases eq_or_ne i k with rfl | hik
    · simp [hk]
    · simp [hik]
  rw [Finset.card_insert_of_notMem hkT, pow_succ, hvert]
  ring

/-- Explicit two-dimensional expansion of `hVolume`. -/
theorem hVolume_two_eq (H : (Fin 2 → EReal) → ℝ) (a b : Fin 2 → EReal) :
    hVolume H a b =
      H ![b 0, b 1] - H ![b 0, a 1] - H ![a 0, b 1] + H ![a 0, a 1] := by
  rw [hVolume_def, sum_finset_split_paper (0 : Fin 2)]
  have herase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  have hpow : ({1} : Finset (Fin 2)).powerset = {∅, {1}} := by decide
  rw [herase, hpow, Finset.sum_pair (by decide)]
  let v : Finset (Fin 2) → Fin 2 → EReal := fun S i ↦ if i ∈ S then a i else b i
  have hv (S : Finset (Fin 2)) : v S = ![v S 0, v S 1] := by ext i; fin_cases i <;> rfl
  have hv0 : v ∅ = ![b 0, b 1] := by rw [hv]; simp [v]
  have hv1 : v (insert 0 ∅) = ![a 0, b 1] := by rw [hv]; simp [v]
  have hv2 : v {1} = ![b 0, a 1] := by rw [hv]; simp [v]
  have hv3 : v (insert 0 {1}) = ![a 0, a 1] := by rw [hv]; simp [v]
  have hc3 : (insert (0 : Fin 2) ({1} : Finset (Fin 2))).card = 2 := by decide
  change (-1 : ℝ) ^ (∅ : Finset (Fin 2)).card * H (v ∅) +
      (-1 : ℝ) ^ (insert 0 (∅ : Finset (Fin 2))).card * H (v (insert 0 ∅)) +
      ((-1 : ℝ) ^ ({1} : Finset (Fin 2)).card * H (v {1}) +
      (-1 : ℝ) ^ (insert 0 ({1} : Finset (Fin 2))).card * H (v (insert 0 {1}))) = _
  rw [Finset.card_empty, show (insert (0 : Fin 2) (∅ : Finset (Fin 2))).card = 1 from rfl,
    Finset.card_singleton, hc3, hv0, hv1, hv2, hv3]
  ring

/-! ### 2. Embeddings Between `[0, 1]` and $\bar{\mathbb{R}}$ and Copula Extensions -/

/-- Canonical order-preserving embedding of `unitInterval` into `EReal`. -/
@[nolint defsWithUnderscore]
def unitToEReal (u : unitInterval) : EReal := ((u : ℝ) : EReal)

/-- Definitional unfolding of `unitToEReal`. -/
theorem unitToEReal_def (u : unitInterval) : unitToEReal u = ((u : ℝ) : EReal) := (rfl)

@[simp, grind =] theorem unitToEReal_zero : unitToEReal 0 = 0 := by simp [unitToEReal_def]

@[simp, grind =] theorem unitToEReal_one : unitToEReal 1 = 1 := by simp [unitToEReal_def]

@[simp, grind =] theorem unitToEReal_le_unitToEReal {u v : unitInterval} :
    unitToEReal u ≤ unitToEReal v ↔ u ≤ v := by
  simp [unitToEReal_def]

@[simp, grind =] theorem unitToEReal_lt_unitToEReal {u v : unitInterval} :
    unitToEReal u < unitToEReal v ↔ u < v := by
  simp [unitToEReal_def]

/-- Order-preserving continuous clamp from `EReal = [-∞, +∞]` onto `unitInterval = [0, 1]`. -/
@[nolint defsWithUnderscore]
def erealToUnit (x : EReal) : unitInterval :=
  ⟨(max (0 : EReal) (min x 1)).toReal,
    ⟨EReal.toReal_nonneg (le_max_left _ _),
     by
       have hbot : max (0 : EReal) (min x 1) ≠ ⊥ :=
         (lt_of_lt_of_le (by simp : (⊥ : EReal) < 0) (le_max_left _ _)).ne'
       have hle : max (0 : EReal) (min x 1) ≤ (1 : EReal) :=
         max_le (by norm_num) (min_le_right _ _)
       simpa [EReal.toReal_one] using
         EReal.toReal_le_toReal hle hbot (by decide : (1 : EReal) ≠ ⊤)⟩⟩

/-- Definitional unfolding of `erealToUnit`. -/
theorem erealToUnit_def (x : EReal) :
    (erealToUnit x : ℝ) = (max (0 : EReal) (min x 1)).toReal := (rfl)

@[simp, grind =] theorem erealToUnit_bot : erealToUnit ⊥ = 0 := by
  ext; simp [erealToUnit_def]

@[simp, grind =] theorem erealToUnit_top : erealToUnit ⊤ = 1 := by
  ext; simp [erealToUnit_def]

@[simp, grind =] theorem erealToUnit_zero : erealToUnit 0 = 0 := by
  ext
  change (max (0 : EReal) (min 0 1)).toReal = 0
  rw [min_eq_left (by norm_num), max_self, EReal.toReal_zero]

@[simp, grind =] theorem erealToUnit_one : erealToUnit 1 = 1 := by
  ext
  change (max (0 : EReal) (min (1 : EReal) 1)).toReal = 1
  rw [min_self, max_eq_right (by norm_num), EReal.toReal_one]

@[simp, grind =] theorem erealToUnit_coe (r : ℝ) :
    erealToUnit (r : EReal) = Set.projIcc 0 1 zero_le_one r := by
  ext
  rw [erealToUnit_def]
  rcases le_total r 0 with hr0 | hr0
  · have hr0' : (r : EReal) ≤ 0 := EReal.coe_le_coe_iff.mpr hr0
    have hmin : min (r : EReal) 1 = (r : EReal) := min_eq_left (hr0'.trans (by norm_num))
    rw [hmin, max_eq_left hr0', EReal.toReal_zero, Set.projIcc_of_le_left zero_le_one hr0]
  · rcases le_total r 1 with hr1 | hr1
    · have hr0' : (0 : EReal) ≤ (r : EReal) := EReal.coe_le_coe_iff.mpr hr0
      have hr1' : (r : EReal) ≤ 1 := EReal.coe_le_coe_iff.mpr hr1
      rw [min_eq_left hr1', max_eq_right hr0', EReal.toReal_coe,
        Set.projIcc_of_mem zero_le_one ⟨hr0, hr1⟩]
    · have hr1' : (1 : EReal) ≤ (r : EReal) := EReal.coe_le_coe_iff.mpr hr1
      rw [min_eq_right hr1', max_eq_right (by norm_num : (0 : EReal) ≤ 1), EReal.toReal_one,
        Set.projIcc_of_right_le zero_le_one hr1]

@[simp, grind =] theorem erealToUnit_unitToEReal (u : unitInterval) :
    erealToUnit (unitToEReal u) = u := by
  ext
  rw [unitToEReal_def, erealToUnit_coe, Set.projIcc_val]

/-- Nonpositive inputs in `EReal` clamp to `0` under `erealToUnit`. -/
theorem erealToUnit_of_nonpos {x : EReal} (hx : x ≤ 0) : erealToUnit x = 0 := by
  ext
  rw [erealToUnit_def, min_eq_left (hx.trans (by norm_num)), max_eq_left hx, EReal.toReal_zero]
  rfl

/-- Inputs `≥ 1` in `EReal` clamp to `1` under `erealToUnit`. -/
theorem erealToUnit_of_one_le {x : EReal} (hx : 1 ≤ x) : erealToUnit x = 1 := by
  ext
  rw [erealToUnit_def, min_eq_right hx, max_eq_right (by norm_num : (0 : EReal) ≤ 1),
    EReal.toReal_one]
  rfl

/-- Monotonicity of `erealToUnit`. -/
theorem monotone_erealToUnit : Monotone erealToUnit := by
  intro x y hxy
  change (max (0 : EReal) (min x 1)).toReal ≤ (max (0 : EReal) (min y 1)).toReal
  have h1 : max (0 : EReal) (min x 1) ≤ max (0 : EReal) (min y 1) :=
    max_le_max le_rfl (min_le_min hxy le_rfl)
  have htop : max (0 : EReal) (min y 1) ≠ ⊤ :=
    (lt_of_le_of_lt (max_le (by norm_num) (min_le_right _ _)) (by decide : (1 : EReal) < ⊤)).ne
  have hbot : max (0 : EReal) (min x 1) ≠ ⊥ :=
    (lt_of_lt_of_le (by simp : (⊥ : EReal) < 0) (le_max_left _ _)).ne'
  exact EReal.toReal_le_toReal h1 hbot htop

/-- Continuity of `erealToUnit : EReal → unitInterval`. -/
theorem continuous_erealToUnit : Continuous erealToUnit := by
  refine Continuous.subtype_mk ?_ _
  let g : EReal → EReal := fun x ↦ max 0 (min x 1)
  have hg_cont : Continuous g := continuous_const.max (continuous_id.min continuous_const)
  have hg_mem : ∀ x : EReal, g x ∈ ({⊥, ⊤}ᶜ : Set EReal) := fun x ↦ by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_⟩
    · exact (lt_of_lt_of_le (by simp : (⊥ : EReal) < 0) (le_max_left _ _)).ne'
    · exact (lt_of_le_of_lt (max_le (by norm_num) (min_le_right _ _))
        (by decide : (1 : EReal) < ⊤)).ne
  exact EReal.continuousOn_toReal.comp_continuous hg_cont hg_mem

/-- Canonical extension of a multivariate copula `C : MultivariateCopula d` to `Fin d → EReal`. -/
@[nolint defsWithUnderscore]
def multivariateCopulaERealExtend {d : ℕ} (C : MultivariateCopula d) (x : Fin d → EReal) : ℝ :=
  C (fun i ↦ erealToUnit (x i))

/-- Definitional unfolding of `multivariateCopulaERealExtend`. -/
theorem multivariateCopulaERealExtend_def {d : ℕ} (C : MultivariateCopula d)
    (x : Fin d → EReal) :
    multivariateCopulaERealExtend C x = C (fun i ↦ erealToUnit (x i)) := (rfl)

@[simp] theorem multivariateCopulaERealExtend_unit {d : ℕ} (C : MultivariateCopula d)
    (u : Fin d → unitInterval) :
    multivariateCopulaERealExtend C (fun i ↦ unitToEReal (u i)) = C u := by
  simp [multivariateCopulaERealExtend_def]

/-- `hVolume` of `multivariateCopulaERealExtend C` on `[a, b] ⊆ [0, 1]^d` equals
`hyperrectVol C a b`. -/
theorem hVolume_multivariateCopulaERealExtend {d : ℕ} (C : MultivariateCopula d)
    (a b : Fin d → unitInterval) :
    hVolume (multivariateCopulaERealExtend C) (fun i ↦ unitToEReal (a i))
        (fun i ↦ unitToEReal (b i)) = hyperrectVol C a b := by
  rw [hVolume_def, hyperrectVol_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 2
  rw [multivariateCopulaERealExtend_def]
  congr 1
  ext i
  by_cases hi : i ∈ S <;> simp [hi, boxVertex_apply]

/-- Canonical extension of a bivariate copula `C : Copula` to `Fin 2 → EReal`. -/
@[nolint defsWithUnderscore]
def copulaERealExtend (C : Copula) (x : Fin 2 → EReal) : ℝ :=
  C (erealToUnit (x 0)) (erealToUnit (x 1))

/-- Definitional unfolding of `copulaERealExtend`. -/
theorem copulaERealExtend_def (C : Copula) (x : Fin 2 → EReal) :
    copulaERealExtend C x = C (erealToUnit (x 0)) (erealToUnit (x 1)) := (rfl)

@[simp, grind =] theorem copulaERealExtend_unit (C : Copula) (u v : unitInterval) :
    copulaERealExtend C ![unitToEReal u, unitToEReal v] = C u v := by
  simp [copulaERealExtend_def]

/-- Fundamental box identity `V_C([0, u] × [0, v]) = C(u, v)` for any bivariate copula `C`. -/
theorem hVolume_copulaERealExtend_origin (C : Copula) (u v : unitInterval) :
    hVolume (copulaERealExtend C) ![0, 0] ![unitToEReal u, unitToEReal v] = C u v := by
  rw [hVolume_two_eq]
  simp [copulaERealExtend_def]

/-- Rectangular $H$-volume formula
`V_C([u₁, u₂] × [v₁, v₂]) = C(u₂, v₂) - C(u₂, v₁) - C(u₁, v₂) + C(u₁, v₁)`. -/
theorem hVolume_copulaERealExtend_rect (C : Copula) (u₁ u₂ v₁ v₂ : unitInterval) :
    hVolume (copulaERealExtend C) ![unitToEReal u₁, unitToEReal v₁]
        ![unitToEReal u₂, unitToEReal v₂] = C.rectVol u₁ u₂ v₁ v₂ := by
  rw [hVolume_two_eq, Copula.rectVol_def]
  simp [copulaERealExtend_def]

/-! ### 3. $d$-Dimensional CDFs, Sklar Compositions, and Restriction to Copulas -/

/-- A `d`-dimensional cumulative distribution function `F : (Fin d → EReal) → ℝ` on
$\bar{\mathbb{R}}^d = [-\infty, +\infty]^d$: values in `[0, 1]`, groundedness when any coordinate
is `⊥` ($-\infty$), normalization `F(⊤, ..., ⊤) = 1`, coordinatewise right-continuity on `ℝ`, and
nonnegative $H$-volume on all extended-real boxes `[a, b]` with `a ≤ b`. -/
@[nolint defsWithUnderscore]
def IsMultivariateCdf (d : ℕ) (F : (Fin d → EReal) → ℝ) : Prop :=
  (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x : Fin d → EReal, (∃ j : Fin d, x j = ⊥) → F x = 0) ∧
    (F (fun _ ↦ ⊤) = 1) ∧
    (∀ (j : Fin d) (x : Fin d → EReal) (t : ℝ),
      ContinuousWithinAt (fun s : ℝ ↦ F (Function.update x j (s : EReal))) (Set.Ici t) t) ∧
    (∀ ⦃a b : Fin d → EReal⦄, a ≤ b → 0 ≤ hVolume F a b)

@[simp, grind =] theorem isMultivariateCdf_iff {d : ℕ} {F : (Fin d → EReal) → ℝ} :
    IsMultivariateCdf d F ↔
      (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x : Fin d → EReal, (∃ j : Fin d, x j = ⊥) → F x = 0) ∧
        (F (fun _ ↦ ⊤) = 1) ∧
        (∀ (j : Fin d) (x : Fin d → EReal) (t : ℝ),
          ContinuousWithinAt (fun s : ℝ ↦ F (Function.update x j (s : EReal))) (Set.Ici t) t) ∧
        (∀ ⦃a b : Fin d → EReal⦄, a ≤ b → 0 ≤ hVolume F a b) := Iff.rfl

/-- Coordinatewise monotonicity of any `d`-dimensional CDF `F` along each coordinate `j`. -/
theorem IsMultivariateCdf.mono_update {d : ℕ} {F : (Fin d → EReal) → ℝ}
    (hF : IsMultivariateCdf d F) (x : Fin d → EReal) (j : Fin d) {t₁ t₂ : EReal}
    (ht : t₁ ≤ t₂) :
    F (Function.update x j t₁) ≤ F (Function.update x j t₂) := by
  by_cases hbot : ∃ k : Fin d, k ≠ j ∧ x k = ⊥
  · obtain ⟨k, hkj, hk⟩ := hbot
    have h1 : F (Function.update x j t₁) = 0 :=
      hF.2.1 _ ⟨k, by simp [hkj, hk]⟩
    have h2 : F (Function.update x j t₂) = 0 :=
      hF.2.1 _ ⟨k, by simp [hkj, hk]⟩
    rw [h1, h2]
  · let a : Fin d → EReal := Function.update (fun _ ↦ ⊥) j t₁
    let b : Fin d → EReal := Function.update x j t₂
    have hab : a ≤ b := fun i ↦ by
      rcases eq_or_ne i j with rfl | hij
      · simpa [a, b] using ht
      · simp [a, hij]
    have hnn : 0 ≤ hVolume F a b := hF.2.2.2.2 hab
    rw [hVolume_def, sum_finset_split_paper j] at hnn
    have hsingle :
        ∑ T ∈ (Finset.univ.erase j).powerset,
          ((-1 : ℝ) ^ T.card * F (fun i ↦ if i ∈ T then a i else b i) +
            (-1 : ℝ) ^ (insert j T).card *
              F (fun i ↦ if i ∈ insert j T then a i else b i)) =
          F (Function.update x j t₂) - F (Function.update x j t₁) := by
      rw [Finset.sum_eq_single ∅]
      · have hb : (fun i ↦ if i ∈ (∅ : Finset (Fin d)) then a i else b i) =
            Function.update x j t₂ := by
          ext i; simp [b]
        have ha : (fun i ↦ if i ∈ insert j (∅ : Finset (Fin d)) then a i else b i) =
            Function.update x j t₁ := by
          ext i
          rcases eq_or_ne i j with rfl | hij <;> simp [a, b, *]
        rw [Finset.card_empty, show (insert j (∅ : Finset (Fin d))).card = 1 from rfl, hb, ha]
        ring
      · intro T hT hne
        obtain ⟨k, hkT⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hkj : k ≠ j :=
          Finset.ne_of_mem_erase (Finset.mem_of_subset (Finset.mem_powerset.mp hT) hkT)
        have hF1 : F (fun i ↦ if i ∈ T then a i else b i) = 0 :=
          hF.2.1 _ ⟨k, by simp [hkT, a, hkj]⟩
        have hF2 : F (fun i ↦ if i ∈ insert j T then a i else b i) = 0 :=
          hF.2.1 _ ⟨k, by simp [hkT, a, hkj]⟩
        rw [hF1, hF2]
        ring
      · intro hemp
        exact absurd (Finset.empty_mem_powerset _) hemp
    linarith

/-- Univariate `[0, 1]`-valued cumulative distribution function `G : EReal → unitInterval`,
allowing arbitrary jump discontinuities from the left. -/
@[nolint defsWithUnderscore]
def IsUnivariateCdf (G : EReal → unitInterval) : Prop :=
  G ⊥ = 0 ∧ G ⊤ = 1 ∧ Monotone G ∧
    ∀ t : ℝ, ContinuousWithinAt (fun s : ℝ ↦ (G (s : EReal) : ℝ)) (Set.Ici t) t

@[simp, grind =] theorem isUnivariateCdf_iff {G : EReal → unitInterval} :
    IsUnivariateCdf G ↔
      G ⊥ = 0 ∧ G ⊤ = 1 ∧ Monotone G ∧
        ∀ t : ℝ, ContinuousWithinAt (fun s : ℝ ↦ (G (s : EReal) : ℝ)) (Set.Ici t) t := Iff.rfl

/-- The uniform `[0, 1]` clamp `erealToUnit` is a univariate CDF on `EReal`. -/
theorem isUnivariateCdf_erealToUnit : IsUnivariateCdf erealToUnit :=
  ⟨erealToUnit_bot, erealToUnit_top, monotone_erealToUnit, fun _ ↦
    (continuous_subtype_val.comp (continuous_erealToUnit.comp
      continuous_coe_real_ereal)).continuousWithinAt⟩

/-- Sklar composition `F(x) = C(G_1(x_1), ..., G_d(x_d))` of a `d`-copula `C` with univariate
marginals `G : Fin d → EReal → unitInterval`. -/
@[nolint defsWithUnderscore]
def sklarCdf {d : ℕ} (C : MultivariateCopula d) (G : Fin d → EReal → unitInterval)
    (x : Fin d → EReal) : ℝ :=
  C (fun i ↦ G i (x i))

/-- Definitional unfolding of `sklarCdf`. -/
theorem sklarCdf_def {d : ℕ} (C : MultivariateCopula d) (G : Fin d → EReal → unitInterval)
    (x : Fin d → EReal) :
    sklarCdf C G x = C (fun i ↦ G i (x i)) := (rfl)

/-- `hVolume` of `sklarCdf C G` on `[a, b]` equals `hyperrectVol C` on the marginal-transformed box
`[G(a), G(b)]`. -/
theorem hVolume_sklarCdf {d : ℕ} (C : MultivariateCopula d) (G : Fin d → EReal → unitInterval)
    (a b : Fin d → EReal) :
    hVolume (sklarCdf C G) a b =
      hyperrectVol C (fun i ↦ G i (a i)) (fun i ↦ G i (b i)) := by
  rw [hVolume_def, hyperrectVol_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 2
  rw [sklarCdf_def]
  congr 1
  ext i
  by_cases hi : i ∈ S <;> simp [hi, boxVertex_apply]

/-- For every `d`-copula `C` (`d ≥ 1`) and any (possibly non-continuous) univariate CDFs `G_i`,
the Sklar composition `sklarCdf C G` is a valid `d`-dimensional CDF on `EReal^d`. -/
theorem isMultivariateCdf_sklarCdf {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    {G : Fin d → EReal → unitInterval} (hG : ∀ i, IsUnivariateCdf (G i)) :
    IsMultivariateCdf d (sklarCdf C G) := by
  refine ⟨fun x ↦ C.mem_Icc _, fun x ⟨j, hj⟩ ↦ ?_, ?_, fun j x t ↦ ?_, fun a b hab ↦ ?_⟩
  · exact C.map_eq_zero_of_apply_eq_zero (i := j) (by rw [hj, (hG j).1])
  · rw [sklarCdf_def]
    have h1 : (fun i : Fin d ↦ G i ⊤) = (1 : Fin d → unitInterval) :=
      funext fun i ↦ (hG i).2.1
    rw [h1]
    exact C.map_one
  · have hcomp : (fun s : ℝ ↦ sklarCdf C G (Function.update x j (s : EReal))) =
        C ∘ (fun s : ℝ ↦ Function.update (fun i ↦ G i (x i)) j (G j (s : EReal))) := by
      ext s
      simp only [sklarCdf_def, Function.comp_apply]
      congr 1
      ext i
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    rw [hcomp]
    refine C.continuous.continuousAt.comp_continuousWithinAt ?_
    rw [ContinuousWithinAt, tendsto_pi_nhds]
    intro i
    rcases eq_or_ne i j with rfl | hij
    · simp only [Function.update_self]
      exact tendsto_subtype_rng.mpr ((hG i).2.2.2 t)
    · simp only [Function.update_of_ne hij]
      exact tendsto_const_nhds
  · rw [hVolume_sklarCdf]
    exact C.hyperrectVol_nonneg fun i ↦ (hG i).2.2.1 (hab i)

/-- Every `d`-copula (`d ≥ 1`) extends via `multivariateCopulaERealExtend` to a `d`-dimensional
CDF with `Uniform(0, 1)` marginals. -/
theorem isMultivariateCdf_multivariateCopulaERealExtend {d : ℕ} [NeZero d]
    (C : MultivariateCopula d) :
    IsMultivariateCdf d (multivariateCopulaERealExtend C) :=
  isMultivariateCdf_sklarCdf C fun _ ↦ isUnivariateCdf_erealToUnit

/-- The `Uniform(0, 1)` marginal identity for `multivariateCopulaERealExtend C`. -/
theorem multivariateCopulaERealExtend_marginal {d : ℕ} (C : MultivariateCopula d)
    (j : Fin d) (t : EReal) :
    multivariateCopulaERealExtend C (Function.update (fun _ ↦ ⊤) j t) = (erealToUnit t : ℝ) := by
  rw [multivariateCopulaERealExtend_def]
  have hupd : (fun i ↦ erealToUnit (Function.update (fun _ ↦ (⊤ : EReal)) j t i)) =
      Function.update (1 : Fin d → unitInterval) j (erealToUnit t) := by
    ext i
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  rw [hupd, C.uniform_margin]

/-- For any `x : Fin d → EReal`, `multivariateCopulaERealExtend C x` vanishes whenever some
coordinate satisfies `x j ≤ 0`. -/
theorem multivariateCopulaERealExtend_eq_zero_of_nonpos {d : ℕ} (C : MultivariateCopula d)
    {x : Fin d → EReal} {j : Fin d} (hj : x j ≤ 0) :
    multivariateCopulaERealExtend C x = 0 :=
  C.map_eq_zero_of_apply_eq_zero (i := j) (erealToUnit_of_nonpos hj)

private lemma sub_update_one_le_of_ne {d : ℕ} {F : (Fin d → EReal) → ℝ}
    (hF : IsMultivariateCdf d F) (x : Fin d → EReal) {m k : Fin d} (hkm : k ≠ m) :
    F (Function.update x m ⊤) - F (Function.update x m 1) ≤
      F (Function.update (Function.update x k ⊤) m ⊤) -
        F (Function.update (Function.update x k ⊤) m 1) := by
  let a : Fin d → EReal := fun r ↦ if r = m then 1 else if r = k then x k else ⊥
  let b : Fin d → EReal := fun r ↦ if r = m then ⊤ else if r = k then ⊤ else x r
  have hab : a ≤ b := fun r ↦ by
    dsimp [a, b]
    rcases eq_or_ne r m with rfl | hrm
    · simp
    · rcases eq_or_ne r k with rfl | hrk <;> simp [*]
  have hnn : 0 ≤ hVolume F a b := hF.2.2.2.2 hab
  let v : Finset (Fin d) → Fin d → EReal := fun S r ↦ if r ∈ S then a r else b r
  have hsub : hVolume F a b =
      ∑ S ∈ ({m, k} : Finset (Fin d)).powerset, (-1 : ℝ) ^ S.card * F (v S) := by
    rw [hVolume_def]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro S _ hSnot
    rw [Finset.mem_powerset] at hSnot
    obtain ⟨r, hrS, hr_not⟩ := Finset.not_subset.mp hSnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr_not
    have hF0 : F (v S) = 0 := hF.2.1 _ ⟨r, by simp [v, a, hrS, hr_not.1, hr_not.2]⟩
    rw [hF0, mul_zero]
  have hmk : m ∉ ({k} : Finset (Fin d)) := by simp [hkm.symm]
  have hk_emp : k ∉ (∅ : Finset (Fin d)) := Finset.notMem_empty k
  have hk_set : insert k (∅ : Finset (Fin d)) = {k} := by ext; simp
  have hm_set : insert m (∅ : Finset (Fin d)) = {m} := by ext; simp
  have hpow :
      ∑ S ∈ ({m, k} : Finset (Fin d)).powerset, (-1 : ℝ) ^ S.card * F (v S) =
        F (v ∅) - F (v {m}) - F (v {k}) + F (v {m, k}) := by
    rw [Finset.sum_powerset_insert hmk, ← hk_set, Finset.sum_powerset_insert hk_emp,
      Finset.sum_powerset_insert hk_emp, Finset.powerset_empty, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
    have hc_mk : (insert m ({k} : Finset (Fin d))).card = 2 := Finset.card_pair hkm.symm
    rw [hk_set, hm_set, Finset.card_empty, Finset.card_singleton, Finset.card_singleton, hc_mk]
    ring
  let y : Fin d → EReal := Function.update x k ⊤
  have hv_emp : v ∅ = Function.update y m ⊤ := by
    ext r
    rcases eq_or_ne r m with rfl | hrm
    · simp [v, b]
    · rcases eq_or_ne r k with rfl | hrk <;> simp [v, b, y, *]
  have hv_m : v {m} = Function.update y m 1 := by
    ext r
    rcases eq_or_ne r m with rfl | hrm
    · simp [v, a]
    · rcases eq_or_ne r k with rfl | hrk <;> simp [v, b, y, *]
  have hv_k : v {k} = Function.update x m ⊤ := by
    ext r
    rcases eq_or_ne r m with rfl | hrm
    · simp [v, b, hkm.symm]
    · rcases eq_or_ne r k with rfl | hrk <;> simp [v, a, b, *]
  have hv_mk : v {m, k} = Function.update x m 1 := by
    ext r
    rcases eq_or_ne r m with rfl | hrm
    · simp [v, a]
    · rcases eq_or_ne r k with rfl | hrk <;> simp [v, a, b, *]
  rw [hsub, hpow, hv_emp, hv_m, hv_k, hv_mk] at hnn
  linarith

private lemma update_top_eq_update_one {d : ℕ} {F : (Fin d → EReal) → ℝ}
    (hF : IsMultivariateCdf d F) {m : Fin d}
    (hm1 : F (Function.update (fun _ ↦ ⊤) m 1) = 1) (x : Fin d → EReal) :
    F (Function.update x m ⊤) = F (Function.update x m 1) := by
  have hge : F (Function.update x m 1) ≤ F (Function.update x m ⊤) :=
    hF.mono_update x m le_top
  have hdom : ∀ S : Finset (Fin d),
      F (Function.update x m ⊤) - F (Function.update x m 1) ≤
        F (Function.update (fun r ↦ if r ∈ S then ⊤ else x r) m ⊤) -
          F (Function.update (fun r ↦ if r ∈ S then ⊤ else x r) m 1) := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert k T hkT ih =>
      rcases eq_or_ne k m with rfl | hkm
      · have htop :
            Function.update (fun r ↦ if r ∈ insert k T then ⊤ else x r) k ⊤ =
              Function.update (fun r ↦ if r ∈ T then ⊤ else x r) k ⊤ := by
          ext r
          rcases eq_or_ne r k with rfl | hrk
          · simp
          · simp [hrk]
        have hone :
            Function.update (fun r ↦ if r ∈ insert k T then ⊤ else x r) k 1 =
              Function.update (fun r ↦ if r ∈ T then ⊤ else x r) k 1 := by
          ext r
          rcases eq_or_ne r k with rfl | hrk
          · simp
          · simp [hrk]
        rwa [htop, hone]
      · refine ih.trans ?_
        let base : Fin d → EReal := fun r ↦ if r ∈ T then ⊤ else x r
        have hupd : (fun r ↦ if r ∈ insert k T then ⊤ else x r) = Function.update base k ⊤ := by
          ext r
          rcases eq_or_ne r k with rfl | hrk
          · simp
          · simp [base, hrk]
        rw [hupd]
        exact sub_update_one_le_of_ne hF base hkm
  have hfull := hdom Finset.univ
  have huniv_top :
      Function.update (fun r : Fin d ↦ if r ∈ Finset.univ then (⊤ : EReal) else x r) m ⊤ =
        (fun _ ↦ ⊤) := by
    ext r
    rcases eq_or_ne r m with rfl | hrm <;> simp [*]
  have huniv_one :
      Function.update (fun r : Fin d ↦ if r ∈ Finset.univ then (⊤ : EReal) else x r) m 1 =
        Function.update (fun _ ↦ ⊤) m 1 := by
    ext r
    rcases eq_or_ne r m with rfl | hrm <;> simp [*]
  rw [huniv_top, huniv_one, hF.2.2.1, hm1, sub_self] at hfull
  linarith

/-- Converse restriction theorem: if `F : (Fin d → EReal) → ℝ` is a `d`-dimensional CDF whose
univariate marginals `t ↦ F(⊤, ..., t, ..., ⊤)` agree with `Uniform(0, 1)` on `[0, 1]`, then its
restriction `u ↦ F (unitToEReal ∘ u)` satisfies `ProbabilityTheory.IsMultivariateCopula d`. -/
theorem isMultivariateCopula_restrict_of_isMultivariateCdf {d : ℕ}
    {F : (Fin d → EReal) → ℝ} (hF : IsMultivariateCdf d F)
    (hmarg : ∀ (i : Fin d) (t : unitInterval),
      F (Function.update (fun _ ↦ ⊤) i (unitToEReal t)) = t) :
    IsMultivariateCopula d (fun u : Fin d → unitInterval ↦ F (fun k ↦ unitToEReal (u k))) := by
  rw [isMultivariateCopula_iff]
  refine ⟨fun u ⟨i, hi⟩ ↦ ?_, fun i t ↦ ?_, fun a b hab ↦ ?_⟩
  · have hnn : 0 ≤ F (fun k ↦ unitToEReal (u k)) := (hF.1 _).1
    have hle : F (fun k ↦ unitToEReal (u k)) ≤ F (Function.update (fun _ ↦ ⊤) i 0) := by
      have hdom : ∀ S : Finset (Fin d),
          F (fun k ↦ unitToEReal (u k)) ≤
            F (fun k ↦ if k = i then 0 else if k ∈ S then ⊤ else unitToEReal (u k)) := by
        intro S
        induction S using Finset.induction with
        | empty =>
          have heq : (fun k ↦ if k = i then (0 : EReal) else unitToEReal (u k)) =
              (fun k ↦ unitToEReal (u k)) := by
            ext k
            rcases eq_or_ne k i with rfl | hki
            · simp [hi]
            · simp [hki]
          simp [heq]
        | @insert m T hmT ih =>
          rcases eq_or_ne m i with rfl | hmi
          · have heq :
                (fun k ↦ if k = m then (0 : EReal) else if k ∈ insert m T then ⊤
                  else unitToEReal (u k)) =
                (fun k ↦ if k = m then 0 else if k ∈ T then ⊤ else unitToEReal (u k)) := by
              ext k
              rcases eq_or_ne k m with rfl | hkm
              · simp
              · simp [hkm]
            rwa [heq]
          · refine ih.trans ?_
            let base : Fin d → EReal :=
              fun k ↦ if k = i then 0 else if k ∈ T then ⊤ else unitToEReal (u k)
            have h1 : base = Function.update base m (unitToEReal (u m)) := by
              ext k
              rcases eq_or_ne k m with rfl | hkm
              · simp [base, hmi, hmT]
              · simp [hkm]
            have h2 : (fun k ↦ if k = i then (0 : EReal) else if k ∈ insert m T then ⊤
                else unitToEReal (u k)) = Function.update base m ⊤ := by
              ext k
              rcases eq_or_ne k m with rfl | hkm
              · simp [hmi]
              · simp [base, hkm]
            change F base ≤ _
            rw [h2]
            conv_lhs => rw [h1]
            exact hF.mono_update base m le_top
      have hfull := hdom Finset.univ
      have huniv : (fun k : Fin d ↦ if k = i then (0 : EReal) else if k ∈ Finset.univ then ⊤
          else unitToEReal (u k)) = Function.update (fun _ ↦ ⊤) i 0 := by
        ext k
        rcases eq_or_ne k i with rfl | hki <;> simp [*]
      rwa [huniv] at hfull
    have h0 : F (Function.update (fun _ ↦ ⊤) i 0) = 0 := by
      simpa using hmarg i 0
    linarith
  · have hreplace : ∀ S : Finset (Fin d),
        F (fun k ↦ if k = i then unitToEReal t else if k ∈ S then 1 else ⊤) =
          F (Function.update (fun _ ↦ ⊤) i (unitToEReal t)) := by
      intro S
      induction S using Finset.induction with
      | empty =>
        congr 1
        ext k
        rcases eq_or_ne k i with rfl | hki <;> simp [*]
      | @insert m T hmT ih =>
        rcases eq_or_ne m i with rfl | hmi
        · have heq :
              (fun k ↦ if k = m then unitToEReal t else if k ∈ insert m T then (1 : EReal)
                else ⊤) =
              (fun k ↦ if k = m then unitToEReal t else if k ∈ T then 1 else ⊤) := by
            ext k
            rcases eq_or_ne k m with rfl | hkm
            · simp
            · simp [hkm]
          rwa [heq]
        · let base : Fin d → EReal :=
            fun k ↦ if k = i then unitToEReal t else if k ∈ T then 1 else ⊤
          have h1 :
              (fun k ↦ if k = i then unitToEReal t else if k ∈ insert m T then (1 : EReal)
                else ⊤) = Function.update base m 1 := by
            ext k
            rcases eq_or_ne k m with rfl | hkm
            · simp [hmi]
            · simp [base, hkm]
          have h2 : base = Function.update base m ⊤ := by
            ext k
            rcases eq_or_ne k m with rfl | hkm
            · simp [base, hmi, hmT]
            · simp [hkm]
          have hm1 : F (Function.update (fun _ ↦ ⊤) m 1) = 1 := by
            simpa using hmarg m 1
          rw [h1, ← update_top_eq_update_one hF hm1 base, ← h2]
          exact ih
    have huniv :
        (fun k : Fin d ↦ unitToEReal (Function.update (1 : Fin d → unitInterval) i t k)) =
          (fun k : Fin d ↦ if k = i then unitToEReal t else if k ∈ Finset.univ then 1 else ⊤) := by
      ext k
      rcases eq_or_ne k i with rfl | hki <;> simp [*]
    rw [huniv, hreplace Finset.univ, hmarg i t]
  · rw [hyperrectVol_def]
    have heq :
        (∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
          F (fun k ↦ unitToEReal (boxVertex a b S k))) =
          hVolume F (fun k ↦ unitToEReal (a k)) (fun k ↦ unitToEReal (b k)) := by
      rw [hVolume_def]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      congr 2
      ext k
      by_cases hk : k ∈ S <;> simp [hk, boxVertex_apply]
    rw [heq]
    exact hF.2.2.2.2 fun k ↦ unitToEReal_le_unitToEReal.mpr (hab k)

end Papers.arxiv_2501_01769
