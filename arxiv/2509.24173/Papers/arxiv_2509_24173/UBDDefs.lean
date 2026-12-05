module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24173.BlockDesignDefs
public import Papers.arxiv_2509_24173.Defs
public import Papers.arxiv_2509_24173.ExtremalULDP
public import Papers.arxiv_2509_24173.SaddleClosedForm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Utility-Optimized Block Design (uBD) Mechanisms and Layer Marginals

This module formalizes the utility-optimized block design (uBD) mechanism of Definition 9
(`def:uBDMech`) together with its layer-wise and coordinate-membership output marginals from
Appendix D-A of Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun Nam, and Si-Hyeon Lee, *"Fundamental
Limit of Discrete Distribution Estimation under Utility-Optimized Local Differential Privacy"*
(`arXiv:2509.24173v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_24173.IsUBDFamily`, `Papers.arxiv_2509_24173.protOutLayerIdx`,
  `Papers.arxiv_2509_24173.uBDGamma`, `Papers.arxiv_2509_24173.uBDMech`:
  layer-wise block-design family predicate (requiring designs on active layers $t_j \neq 0$),
  layer-index map on `ProtOut v`, extremal parameter `uBDGamma`, and the $(w, v, \epsilon, t)$-uBD
  mechanism `uBDMech`.
- `Papers.arxiv_2509_24173.isExtremalULDPGamma_uBDGamma`,
  `Papers.arxiv_2509_24173.isMechanism_uBDMech`,
  `Papers.arxiv_2509_24173.isULDPMechanism_uBDMech`,
  `Papers.arxiv_2509_24173.sum_uBDGamma_layer`, `Papers.arxiv_2509_24173.sum_uBDGamma_eq`,
  `Papers.arxiv_2509_24173.one_sub_sum_uBDGamma_eq`,
  `Papers.arxiv_2509_24173.uBDGamma_pos_iff`,
  `Papers.arxiv_2509_24173.isUBDFamily_completeBlockDesign`:
  verification of `IsExtremalULDPGamma`, row-stochasticity and $(v, \epsilon)$-ULDP validity,
  total protected/invertible mass formulas, support positivity, and universal existence via
  complete block designs.
- `Papers.arxiv_2509_24173.protOutLayer`, `Papers.arxiv_2509_24173.protOutLayerHit`,
  `Papers.arxiv_2509_24173.protOutLayerMiss`,
  `Papers.arxiv_2509_24173.sum_uBDMech_layer_of_lt`,
  `Papers.arxiv_2509_24173.sum_uBDMech_layer_of_le`,
  `Papers.arxiv_2509_24173.outputMarginal_uBDMech_layer`,
  `Papers.arxiv_2509_24173.sum_uBDMech_layerHit_self`,
  `Papers.arxiv_2509_24173.sum_uBDMech_layerHit_ne`,
  `Papers.arxiv_2509_24173.sum_uBDMech_layerHit_nonSens`,
  `Papers.arxiv_2509_24173.sum_uBDMech_layerMiss_self`,
  `Papers.arxiv_2509_24173.sum_uBDMech_layerMiss_ne`,
  `Papers.arxiv_2509_24173.sum_uBDMech_layerMiss_nonSens`,
  `Papers.arxiv_2509_24173.outputMarginal_uBDMech_inr`,
  `Papers.arxiv_2509_24173.sum_outputMarginal_uBDMech_inr`:
  exact layer-wise and coordinate-membership conditional sums and output marginals.

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.24173v1`):

- Section VI-A, Definition 9 (`\label{def:uBDMech}`, lines 750–763): `IsUBDFamily`,
  `protOutLayerIdx`, `uBDGamma`, `uBDMech`, `isExtremalULDPGamma_uBDGamma`,
  `isMechanism_uBDMech`, `isULDPMechanism_uBDMech`, `sum_uBDGamma_eq`,
  `one_sub_sum_uBDGamma_eq`, `uBDGamma_pos_iff`, `isUBDFamily_completeBlockDesign`.
- Appendix D-A, lines 1218–1299 (eqs. `\label{eq:probInvElem}`): `protOutLayer`,
  `protOutLayerHit`, `protOutLayerMiss`, `sum_uBDMech_layer_of_lt`, `sum_uBDMech_layer_of_le`,
  `outputMarginal_uBDMech_layer`, `sum_uBDMech_layerHit_self`, `sum_uBDMech_layerHit_ne`,
  `sum_uBDMech_layerHit_nonSens`, `sum_uBDMech_layerMiss_self`, `sum_uBDMech_layerMiss_ne`,
  `sum_uBDMech_layerMiss_nonSens`, `outputMarginal_uBDMech_inr`,
  `sum_outputMarginal_uBDMech_inr`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_24173

open scoped BigOperators Finset

/-! ### Section 1: Definition 9 (`def:uBDMech`) and Layer Indexing -/

/-- Layer-wise block design family condition for a uBD mechanism: for every layer `j : Fin v`
with active mixture weight `t j ≠ 0`, `1 ≤ b j` and `(Fin v, E j)` is a
`(v, b j, r j, j.1 + 1, lam j)`-block design. -/
def IsUBDFamily (v : ℕ) (t : Fin v → ℝ) (E : Fin v → Finset (Finset (Fin v)))
    (b r lam : Fin v → ℕ) : Prop :=
  ∀ j : Fin v, t j ≠ 0 → 1 ≤ b j ∧ IsBlockDesign v (b j) (r j) (j.1 + 1) (lam j) (E j)

/-- Definitional unfolding of `IsUBDFamily`. -/
lemma isUBDFamily_def (v : ℕ) (t : Fin v → ℝ) (E : Fin v → Finset (Finset (Fin v)))
    (b r lam : Fin v → ℕ) :
    IsUBDFamily v t E b r lam =
      (∀ j : Fin v, t j ≠ 0 →
        1 ≤ b j ∧ IsBlockDesign v (b j) (r j) (j.1 + 1) (lam j) (E j)) := by rfl

/-- Characterization of `IsUBDFamily`. -/
@[simp, grind =]
lemma isUBDFamily_iff {v : ℕ} {t : Fin v → ℝ} {E : Fin v → Finset (Finset (Fin v))}
    {b r lam : Fin v → ℕ} :
    IsUBDFamily v t E b r lam ↔
      ∀ j : Fin v, t j ≠ 0 → 1 ≤ b j ∧ IsBlockDesign v (b j) (r j) (j.1 + 1) (lam j) (E j) := by
  rfl

/-- Zero-based layer index `|y| - 1 ∈ Fin v` of a protected output `y : ProtOut v`. -/
def protOutLayerIdx {v : ℕ} (y : ProtOut v) : Fin v :=
  ⟨y.1.card - 1, by
    have h1 := y.2.card_pos; have h2 := y.1.card_le_univ; simp at h2; omega⟩

/-- Definitional unfolding of `protOutLayerIdx`. -/
lemma protOutLayerIdx_def {v : ℕ} (y : ProtOut v) :
    protOutLayerIdx y = ⟨y.1.card - 1, by
      have h1 := y.2.card_pos; have h2 := y.1.card_le_univ; simp at h2; omega⟩ := by rfl

/-- Underlying natural-number value of `protOutLayerIdx y`. -/
@[simp, grind =]
lemma protOutLayerIdx_val {v : ℕ} (y : ProtOut v) :
    (protOutLayerIdx y).1 = y.1.card - 1 := by rfl

/-- Adding `1` to `(protOutLayerIdx y).1` recovers the subset cardinality `y.1.card`. -/
lemma protOutLayerIdx_succ {v : ℕ} (y : ProtOut v) :
    (protOutLayerIdx y).1 + 1 = y.1.card := by
  have h1 := y.2.card_pos
  rw [protOutLayerIdx_val]
  omega

/-- Equality `protOutLayerIdx y = j` holds iff `y.1.card = j.1 + 1`. -/
lemma protOutLayerIdx_eq_iff {v : ℕ} {y : ProtOut v} {j : Fin v} :
    protOutLayerIdx y = j ↔ y.1.card = j.1 + 1 := by
  have h1 := y.2.card_pos
  rw [Fin.ext_iff, protOutLayerIdx_val]
  omega

/-- Extremal ULDP parameter $\gamma : \mathcal{Y}_{\mathrm{P}} \to \mathbb{R}_{\ge 0}$ of a uBD
mechanism: $\gamma(y) = t_k \cdot \frac{\mathbbm{1}(y \in \mathcal{E}_k)}{r_k(e^\epsilon - 1) +
b_k}$ for $|y| = k = j + 1$. -/
noncomputable def uBDGamma (v : ℕ) (E : Fin v → Finset (Finset (Fin v))) (b r : Fin v → ℕ)
    (ε : ℝ) (t : Fin v → ℝ) (y : ProtOut v) : ℝ :=
  let j := protOutLayerIdx y
  if y.1 ∈ E j then t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ)) else 0

/-- Definitional unfolding of `uBDGamma`. -/
lemma uBDGamma_def (v : ℕ) (E : Fin v → Finset (Finset (Fin v))) (b r : Fin v → ℕ)
    (ε : ℝ) (t : Fin v → ℝ) :
    uBDGamma v E b r ε t = fun y ↦
      if y.1 ∈ E (protOutLayerIdx y) then
        t (protOutLayerIdx y) /
          ((r (protOutLayerIdx y) : ℝ) * (Real.exp ε - 1) + (b (protOutLayerIdx y) : ℝ))
      else 0 := by rfl

/-- Pointwise evaluation of `uBDGamma`. -/
@[simp, grind =]
lemma uBDGamma_apply (v : ℕ) (E : Fin v → Finset (Finset (Fin v))) (b r : Fin v → ℕ)
    (ε : ℝ) (t : Fin v → ℝ) (y : ProtOut v) :
    uBDGamma v E b r ε t y =
      if y.1 ∈ E (protOutLayerIdx y) then
        t (protOutLayerIdx y) /
          ((r (protOutLayerIdx y) : ℝ) * (Real.exp ε - 1) + (b (protOutLayerIdx y) : ℝ))
      else 0 := by rfl

/-- The $(w, v, \epsilon, t)$-uBD mechanism (Definition 9) defined as the extremal
$(v, \epsilon)$-ULDP mechanism induced by `uBDGamma v E b r ε t`. -/
noncomputable def uBDMech (w v : ℕ) (E : Fin v → Finset (Finset (Fin v))) (b r : Fin v → ℕ)
    (ε : ℝ) (t : Fin v → ℝ) : Fin w → ExtremalOut w v → ℝ :=
  extremalULDPMech w v ε (uBDGamma v E b r ε t)

/-- Definitional unfolding of `uBDMech`. -/
lemma uBDMech_def (w v : ℕ) (E : Fin v → Finset (Finset (Fin v))) (b r : Fin v → ℕ)
    (ε : ℝ) (t : Fin v → ℝ) :
    uBDMech w v E b r ε t = extremalULDPMech w v ε (uBDGamma v E b r ε t) := by rfl

/-- Evaluation of `uBDMech` on any output. -/
@[simp, grind =]
lemma uBDMech_apply (w v : ℕ) (E : Fin v → Finset (Finset (Fin v))) (b r : Fin v → ℕ)
    (ε : ℝ) (t : Fin v → ℝ) (x : Fin w) (yOut : ExtremalOut w v) :
    uBDMech w v E b r ε t x yOut = extremalULDPMech w v ε (uBDGamma v E b r ε t) x yOut := by rfl

/-- Evaluation of `uBDMech` on a protected output `Sum.inl y`. -/
lemma uBDMech_apply_inl (w v : ℕ) (E : Fin v → Finset (Finset (Fin v))) (b r : Fin v → ℕ)
    (ε : ℝ) (t : Fin v → ℝ) (x : Fin w) (y : ProtOut v) :
    uBDMech w v E b r ε t x (Sum.inl y) =
      if h : x.1 < v then
        if ⟨x.1, h⟩ ∈ y.1 then uBDGamma v E b r ε t y * Real.exp ε else uBDGamma v E b r ε t y
      else uBDGamma v E b r ε t y := by
  rw [uBDMech_apply, extremalULDPMech_apply_inl]

/-- Evaluation of `uBDMech` on an invertible output `Sum.inr x₀`. -/
lemma uBDMech_apply_inr (w v : ℕ) (E : Fin v → Finset (Finset (Fin v))) (b r : Fin v → ℕ)
    (ε : ℝ) (t : Fin v → ℝ) (x : Fin w) (x₀ : InvOut w v) :
    uBDMech w v E b r ε t x (Sum.inr x₀) =
      if x = x₀.1 then 1 - ∑ y' : ProtOut v, uBDGamma v E b r ε t y' else 0 := by
  rw [uBDMech_apply, extremalULDPMech_apply_inr]

/-! ### Section 2: Protected Layers and Double-Counting Helpers -/

/-- Protected output layer $\mathcal{Y}_{\mathrm{P}}^{(k)} = \{y \in \mathcal{Y}_{\mathrm{P}} :
|y| = k\}$ for $k = j + 1$. -/
def protOutLayer (v : ℕ) (j : Fin v) : Finset (ProtOut v) :=
  Finset.univ.filter (fun y ↦ y.1.card = j.1 + 1)

/-- Definitional unfolding of `protOutLayer`. -/
lemma protOutLayer_def (v : ℕ) (j : Fin v) :
    protOutLayer v j = Finset.univ.filter (fun y ↦ y.1.card = j.1 + 1) := by rfl

/-- Membership characterization for `protOutLayer`. -/
@[simp, grind =]
lemma mem_protOutLayer_iff {v : ℕ} {j : Fin v} {y : ProtOut v} :
    y ∈ protOutLayer v j ↔ y.1.card = j.1 + 1 := by
  simp [protOutLayer]

/-- Protected outputs in layer $k = j + 1$ containing $x \in [v]$:
$\mathcal{Y}_{\mathrm{P}}^{(k, x)} = \{y \in \mathcal{Y}_{\mathrm{P}}^{(k)} : x \in y\}$. -/
def protOutLayerHit (v : ℕ) (j : Fin v) (x : Fin v) : Finset (ProtOut v) :=
  (protOutLayer v j).filter (fun y ↦ x ∈ y.1)

/-- Definitional unfolding of `protOutLayerHit`. -/
lemma protOutLayerHit_def (v : ℕ) (j : Fin v) (x : Fin v) :
    protOutLayerHit v j x = (protOutLayer v j).filter (fun y ↦ x ∈ y.1) := by rfl

/-- Membership characterization for `protOutLayerHit`. -/
@[simp, grind =]
lemma mem_protOutLayerHit_iff {v : ℕ} {j : Fin v} {x : Fin v} {y : ProtOut v} :
    y ∈ protOutLayerHit v j x ↔ y.1.card = j.1 + 1 ∧ x ∈ y.1 := by
  simp [protOutLayerHit]

/-- Protected outputs in layer $k = j + 1$ omitting $x \in [v]$:
$\mathcal{Y}_{\mathrm{P}}^{(k, \neg x)} = \mathcal{Y}_{\mathrm{P}}^{(k)} \setminus
\mathcal{Y}_{\mathrm{P}}^{(k, x)}$. -/
def protOutLayerMiss (v : ℕ) (j : Fin v) (x : Fin v) : Finset (ProtOut v) :=
  (protOutLayer v j).filter (fun y ↦ x ∉ y.1)

/-- Definitional unfolding of `protOutLayerMiss`. -/
lemma protOutLayerMiss_def (v : ℕ) (j : Fin v) (x : Fin v) :
    protOutLayerMiss v j x = (protOutLayer v j).filter (fun y ↦ x ∉ y.1) := by rfl

/-- Membership characterization for `protOutLayerMiss`. -/
@[simp, grind =]
lemma mem_protOutLayerMiss_iff {v : ℕ} {j : Fin v} {x : Fin v} {y : ProtOut v} :
    y ∈ protOutLayerMiss v j x ↔ y.1.card = j.1 + 1 ∧ x ∉ y.1 := by
  simp [protOutLayerMiss]

/-- `protOutLayerHit v j x` and `protOutLayerMiss v j x` are disjoint. -/
lemma disjoint_protOutLayerHit_protOutLayerMiss (v : ℕ) (j : Fin v) (x : Fin v) :
    Disjoint (protOutLayerHit v j x) (protOutLayerMiss v j x) :=
  Finset.disjoint_left.mpr fun _ hy1 hy2 ↦
    (mem_protOutLayerMiss_iff.mp hy2).2 (mem_protOutLayerHit_iff.mp hy1).2

/-- `protOutLayerHit v j x` and `protOutLayerMiss v j x` partition `protOutLayer v j`. -/
@[simp, grind =]
lemma protOutLayerHit_union_protOutLayerMiss (v : ℕ) (j : Fin v) (x : Fin v) :
    protOutLayerHit v j x ∪ protOutLayerMiss v j x = protOutLayer v j := by
  ext y
  simp only [Finset.mem_union, mem_protOutLayerHit_iff, mem_protOutLayerMiss_iff,
    mem_protOutLayer_iff]
  tauto

/-- Splitting a sum over `protOutLayer v j` into hit and miss subsets for `x : Fin v`. -/
lemma sum_protOutLayerHit_add_miss {M : Type*} [AddCommMonoid M] (v : ℕ) (j : Fin v)
    (x : Fin v) (f : ProtOut v → M) :
    (∑ y ∈ protOutLayerHit v j x, f y) + (∑ y ∈ protOutLayerMiss v j x, f y) =
      ∑ y ∈ protOutLayer v j, f y := by
  rw [← Finset.sum_union (disjoint_protOutLayerHit_protOutLayerMiss v j x),
    protOutLayerHit_union_protOutLayerMiss]

/-- Partitioning a sum over `ProtOut v` by layer index `j : Fin v`. -/
lemma sum_protOut_eq_sum_protOutLayer {M : Type*} [AddCommMonoid M] (v : ℕ)
    (f : ProtOut v → M) :
    ∑ y : ProtOut v, f y = ∑ j : Fin v, ∑ y ∈ protOutLayer v j, f y := by
  simp_rw [protOutLayer_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff : ∀ j : Fin v, (y.1.card = j.1 + 1) ↔ j = protOutLayerIdx y := fun j ↦ by
    rw [← protOutLayerIdx_eq_iff, eq_comm]
  simp_rw [hiff]
  simp

private lemma uBDBlockDenom_pos {v b r k lam : ℕ} {E : Finset (Finset (Fin v))}
    (hBD : IsBlockDesign v b r k lam E) (hv : 1 ≤ v) (hb : 1 ≤ b) (hk : 1 ≤ k) (ε : ℝ) :
    0 < (r : ℝ) * (Real.exp ε - 1) + (b : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (hBD.one_le_replication hb hk)
  have hexp : 0 < (r : ℝ) * Real.exp ε := mul_pos hr_pos (Real.exp_pos ε)
  have hdiff : (0 : ℝ) ≤ (b : ℝ) - (r : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (hBD.replication_le_blocks hv))
  linarith

private lemma uBDLayerDenom_pos {v : ℕ} (j : Fin v) (ε : ℝ) :
    0 < (j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ) := by
  have hle : (j.1 + 1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast j.2
  have hexp : 0 < (j.1 + 1 : ℝ) * Real.exp ε := by positivity
  linarith

private lemma sum_protOutLayer_of_mem_eq {v b r lam : ℕ} {j : Fin v}
    {E : Finset (Finset (Fin v))} (hBD : IsBlockDesign v b r (j.1 + 1) lam E)
    (f : Finset (Fin v) → ℝ) :
    ∑ y ∈ protOutLayer v j, (if y.1 ∈ E then f y.1 else 0) = ∑ e ∈ E, f e := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun y _ ↦ y.1)
    (fun _ hy ↦ (Finset.mem_filter.mp hy).2)
    (fun _ _ _ _ heq ↦ Subtype.ext heq) ?_ (fun _ _ ↦ rfl)
  intro e he
  have hcard : e.card = j.1 + 1 := hBD.card_block_eq he
  exact ⟨⟨e, Finset.card_pos.mp (by omega)⟩,
    Finset.mem_filter.mpr ⟨mem_protOutLayer_iff.mpr hcard, he⟩, rfl⟩

private lemma uBDBlockDenom_ne_zero {v b r lam : ℕ} {j : Fin v} {E : Finset (Finset (Fin v))}
    (hBD : IsBlockDesign v b r (j.1 + 1) lam E) (hb : 1 ≤ b) (ε : ℝ) :
    (r : ℝ) * (Real.exp ε - 1) + (b : ℝ) ≠ 0 :=
  (uBDBlockDenom_pos hBD (Nat.zero_lt_of_lt j.2) hb (Nat.succ_pos _) ε).ne'

private lemma sum_protOutLayerHit_of_mem_eq {v b r lam : ℕ} {j : Fin v}
    {E : Finset (Finset (Fin v))} (hBD : IsBlockDesign v b r (j.1 + 1) lam E)
    (x : Fin v) (f : Finset (Fin v) → ℝ) :
    ∑ y ∈ protOutLayerHit v j x, (if y.1 ∈ E then f y.1 else 0) =
      ∑ e ∈ E.filter (x ∈ ·), f e := by
  rw [protOutLayerHit_def, Finset.sum_filter]
  have hcongr : ∀ y ∈ protOutLayer v j,
      (if x ∈ y.1 then if y.1 ∈ E then f y.1 else 0 else 0) =
        if y.1 ∈ E then if x ∈ y.1 then f y.1 else 0 else 0 := fun y _ ↦ by
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl hcongr,
    sum_protOutLayer_of_mem_eq hBD (fun e ↦ if x ∈ e then f e else 0), Finset.sum_filter]

private lemma uBD_blocks_div_eq {v b r lam : ℕ} {j : Fin v} {E : Finset (Finset (Fin v))}
    (hBD : IsBlockDesign v b r (j.1 + 1) lam E) (hb : 1 ≤ b) (ε c : ℝ) :
    c * (b : ℝ) / ((r : ℝ) * (Real.exp ε - 1) + (b : ℝ)) =
      c * (v : ℝ) / ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
  have hbk : (b : ℝ) * (j.1 + 1 : ℝ) = (v : ℝ) * (r : ℝ) := by
    exact_mod_cast hBD.blocks_mul_blockSize_eq
  rw [div_eq_div_iff (uBDBlockDenom_ne_zero hBD hb ε) (uBDLayerDenom_pos j ε).ne']
  linear_combination c * (Real.exp ε - 1) * hbk

private lemma uBD_rep_div_eq {v b r lam : ℕ} {j : Fin v} {E : Finset (Finset (Fin v))}
    (hBD : IsBlockDesign v b r (j.1 + 1) lam E) (hb : 1 ≤ b) (ε c : ℝ) :
    c * (r : ℝ) / ((r : ℝ) * (Real.exp ε - 1) + (b : ℝ)) =
      c * (j.1 + 1 : ℝ) / ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
  have hbk : (b : ℝ) * (j.1 + 1 : ℝ) = (v : ℝ) * (r : ℝ) := by
    exact_mod_cast hBD.blocks_mul_blockSize_eq
  rw [div_eq_div_iff (uBDBlockDenom_ne_zero hBD hb ε) (uBDLayerDenom_pos j ε).ne']
  linear_combination -c * hbk

private lemma v_sub_one_ne_zero {v : ℕ} (hv2 : 2 ≤ v) : (v : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hv2
  linarith

private lemma uBD_pair_div_eq {v b r lam : ℕ} {j : Fin v} {E : Finset (Finset (Fin v))}
    (hBD : IsBlockDesign v b r (j.1 + 1) lam E) (hb : 1 ≤ b) (hv2 : 2 ≤ v) (ε c : ℝ) :
    c * ((r : ℝ) + (lam : ℝ) * (Real.exp ε - 1)) / ((r : ℝ) * (Real.exp ε - 1) + (b : ℝ)) =
      c * ((j.1 + 1 : ℝ) * ((j.1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ))) /
        (((v : ℝ) - 1) * ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ))) := by
  have hv1 : 1 ≤ v := by omega
  have hbk : (b : ℝ) * (j.1 + 1 : ℝ) = (v : ℝ) * (r : ℝ) := by
    exact_mod_cast hBD.blocks_mul_blockSize_eq
  have hrlam : (r : ℝ) * (j.1 : ℝ) = (lam : ℝ) * ((v : ℝ) - 1) := by
    simpa [Nat.cast_sub hv1] using congrArg (Nat.cast (R := ℝ)) (hBD.replication_mul_pred_eq hv1)
  have hnum_rel : ((v : ℝ) - 1) * ((r : ℝ) + (lam : ℝ) * (Real.exp ε - 1)) =
      (r : ℝ) * ((j.1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
    linear_combination -(Real.exp ε - 1) * hrlam
  have hden_rel : (j.1 + 1 : ℝ) * ((r : ℝ) * (Real.exp ε - 1) + (b : ℝ)) =
      (r : ℝ) * ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
    linear_combination hbk
  rw [div_eq_div_iff (uBDBlockDenom_ne_zero hBD hb ε)
    (mul_ne_zero (v_sub_one_ne_zero hv2) (uBDLayerDenom_pos j ε).ne')]
  linear_combination
    c * ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) * hnum_rel -
      c * ((j.1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) * hden_rel

private lemma uBDGamma_eq_on_layer {v : ℕ} (E : Fin v → Finset (Finset (Fin v)))
    (b r : Fin v → ℕ) (ε : ℝ) (t : Fin v → ℝ) {j : Fin v} {y : ProtOut v}
    (hy : y ∈ protOutLayer v j) :
    uBDGamma v E b r ε t y =
      if y.1 ∈ E j then t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ)) else 0 := by
  rw [uBDGamma_apply, protOutLayerIdx_eq_iff.mpr (mem_protOutLayer_iff.mp hy)]

/-! ### Section 3: Verification of Definition 9 and Complete-Design Existence -/

/-- Under `IsUBDFamily`, `uBDGamma` satisfies `IsExtremalULDPGamma` for any $\epsilon \in
\mathbb{R}$ whenever $1 \le v$ and $t \in \Delta_v$. -/
theorem isExtremalULDPGamma_uBDGamma {w v : ℕ} (hv : 1 ≤ v) (ε : ℝ)
    {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) :
    IsExtremalULDPGamma w v ε (uBDGamma v E b r ε t) := by
  rw [isExtremalULDPGamma_iff]
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [uBDGamma_apply]
    split_ifs
    · by_cases htj : t (protOutLayerIdx y) = 0
      · simp [htj]
      · obtain ⟨hb, hBD⟩ := hFam (protOutLayerIdx y) htj
        exact div_nonneg (ht.nonneg _) (uBDBlockDenom_pos hBD hv hb (Nat.succ_pos _) ε).le
    · exact le_rfl
  · rw [sum_protOut_eq_sum_protOutLayer]
    have hlayer : ∀ j : Fin v,
        ∑ y ∈ protOutLayer v j, uBDGamma v E b r ε t y *
            (1 + (Real.exp ε - 1) * if x ∈ y.1 then 1 else 0) = t j := by
      intro j
      have hterm : ∀ y ∈ protOutLayer v j,
          uBDGamma v E b r ε t y * (1 + (Real.exp ε - 1) * if x ∈ y.1 then 1 else 0) =
            if y.1 ∈ E j then
              (t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ))) *
                (1 + (Real.exp ε - 1) * if x ∈ y.1 then 1 else 0)
            else 0 := fun y hy ↦ by
        rw [uBDGamma_eq_on_layer E b r ε t hy]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm]
      by_cases htj : t j = 0
      · simp [htj]
      · obtain ⟨hb, hBD⟩ := hFam j htj
        rw [sum_protOutLayer_of_mem_eq hBD
          (fun e ↦ (t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ))) *
            (1 + (Real.exp ε - 1) * if x ∈ e then 1 else 0)),
          ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hBD.card_eq, nsmul_eq_mul,
          mul_one, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
          hBD.card_filter_mem_eq x, nsmul_eq_mul, mul_one,
          show (b j : ℝ) + (Real.exp ε - 1) * (r j : ℝ) =
            (r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ) from by ring,
          div_mul_cancel₀ _ (uBDBlockDenom_ne_zero hBD hb ε)]
    simp_rw [hlayer]
    exact ht.sum_eq_one

/-- Every $(w, v, \epsilon, t)$-uBD mechanism is a valid privacy mechanism when $1 \le v < w$,
$\epsilon > 0$, $t \in \Delta_v$, and `IsUBDFamily v t E b r lam`. -/
theorem isMechanism_uBDMech {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε)
    {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) :
    IsMechanism (uBDMech w v E b r ε t) :=
  (isMechanism_extremalULDPMech_iff hv hvw hε.le).mpr
    (isExtremalULDPGamma_uBDGamma hv ε ht hFam)

/-- Every $(w, v, \epsilon, t)$-uBD mechanism is a $(v, \epsilon)$-ULDP mechanism when
$1 \le v < w$, $\epsilon > 0$, $t \in \Delta_v$, and `IsUBDFamily v t E b r lam`. -/
theorem isULDPMechanism_uBDMech {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε)
    {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) :
    IsULDPMechanism w v ε (uBDMech w v E b r ε t) :=
  isULDPMechanism_extremalULDPMech hv hvw hε.le (isExtremalULDPGamma_uBDGamma hv ε ht hFam)

/-- Layer-wise sum of `uBDGamma` over `protOutLayer v j`:
$\sum_{|y| = j + 1} \gamma(y) = t_j \frac{v}{(j + 1)e^\epsilon + v - (j + 1)}$. -/
theorem sum_uBDGamma_layer {v : ℕ} {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (ε : ℝ) {t : Fin v → ℝ} (hFam : IsUBDFamily v t E b r lam) (j : Fin v) :
    ∑ y ∈ protOutLayer v j, uBDGamma v E b r ε t y =
      t j * (v : ℝ) / ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
  have hterm : ∀ y ∈ protOutLayer v j, uBDGamma v E b r ε t y =
      if y.1 ∈ E j then t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ)) else 0 :=
    fun y hy ↦ uBDGamma_eq_on_layer E b r ε t hy
  rw [Finset.sum_congr rfl hterm]
  by_cases htj : t j = 0
  · simp [htj]
  · obtain ⟨hb, hBD⟩ := hFam j htj
    rw [sum_protOutLayer_of_mem_eq hBD
      (fun _ ↦ t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ))),
      Finset.sum_const, hBD.card_eq, nsmul_eq_mul, mul_comm (b j : ℝ), div_mul_eq_mul_div]
    exact uBD_blocks_div_eq hBD hb ε (t j)

/-- Total sum of `uBDGamma` over all protected outputs `ProtOut v`. -/
theorem sum_uBDGamma_eq {v : ℕ} {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (ε : ℝ) {t : Fin v → ℝ} (hFam : IsUBDFamily v t E b r lam) :
    ∑ y : ProtOut v, uBDGamma v E b r ε t y =
      ∑ j : Fin v, t j * (v : ℝ) / ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
  rw [sum_protOut_eq_sum_protOutLayer]
  exact Finset.sum_congr rfl fun j _ ↦ sum_uBDGamma_layer ε hFam j

/-- Invertible output probability $1 - \sum_{y \in \mathcal{Y}_{\mathrm{P}}} \gamma(y)$ of a uBD
mechanism when $t \in \Delta_v$. -/
theorem one_sub_sum_uBDGamma_eq {v : ℕ} {E : Fin v → Finset (Finset (Fin v))}
    {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (hFam : IsUBDFamily v t E b r lam) :
    1 - ∑ y : ProtOut v, uBDGamma v E b r ε t y =
      ∑ j : Fin v,
        t j * ((j.1 + 1 : ℝ) * (Real.exp ε - 1)) /
          ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
  rw [sum_uBDGamma_eq ε hFam]
  conv_lhs => arg 1; rw [← ht.sum_eq_one]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hden2 : (j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ) ≠ 0 :=
    (uBDLayerDenom_pos j ε).ne'
  rw [eq_div_iff hden2, sub_mul, div_mul_cancel₀ _ hden2]
  ring

/-- Positivity characterization for `uBDGamma`: for any $\epsilon \in \mathbb{R}$,
$t \in \Delta_v$, and `IsUBDFamily v t E b r lam`, $0 < \gamma(y)$ iff
`y.1 ∈ E (protOutLayerIdx y)` and `0 < t (protOutLayerIdx y)`. -/
theorem uBDGamma_pos_iff {v : ℕ} {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (ε : ℝ) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (hFam : IsUBDFamily v t E b r lam) (y : ProtOut v) :
    0 < uBDGamma v E b r ε t y ↔
      y.1 ∈ E (protOutLayerIdx y) ∧ 0 < t (protOutLayerIdx y) := by
  rw [uBDGamma_apply]
  split_ifs with hy
  · constructor
    · intro hpos
      have hne : t (protOutLayerIdx y) ≠ 0 := by intro h0; simp [h0] at hpos
      exact ⟨hy, lt_of_le_of_ne (ht.nonneg _) hne.symm⟩
    · rintro ⟨_, htj⟩
      obtain ⟨hb, hBD⟩ := hFam (protOutLayerIdx y) htj.ne'
      exact div_pos htj
        (uBDBlockDenom_pos hBD (Nat.zero_lt_of_lt (protOutLayerIdx y).2) hb (Nat.succ_pos _) ε)
  · simp [hy]

/-- Universal existence of a uBD block-design family: for every `v : ℕ` and every `t : Fin v → ℝ`,
the complete block designs `completeBlockDesign v (j.1 + 1)` satisfy `IsUBDFamily`. -/
theorem isUBDFamily_completeBlockDesign (v : ℕ) (t : Fin v → ℝ) :
    IsUBDFamily v t
      (fun j ↦ completeBlockDesign v (j.1 + 1))
      (fun j ↦ completeBDBlocks v (j.1 + 1))
      (fun j ↦ completeBDRep v (j.1 + 1))
      (fun j ↦ completeBDLambda v (j.1 + 1)) := fun j _ ↦
  ⟨one_le_completeBDBlocks j.2, isBlockDesign_completeBlockDesign (Nat.succ_pos _) j.2⟩

/-! ### Section 4: Layer-Wise and Coordinate-Membership Marginals (Appendix D-A) -/

/-- Layer sum $\sum_{y \in \mathcal{Y}_{\mathrm{P}}^{(k)}} Q(y \mid x') = t_k$ for any sensitive
input $x' \in \mathcal{X}_{\mathrm{S}}$ (`x'.1 < v`). -/
theorem sum_uBDMech_layer_of_lt {w v : ℕ} {E : Fin v → Finset (Finset (Fin v))}
    {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ} (hFam : IsUBDFamily v t E b r lam)
    (j : Fin v) {x' : Fin w} (hx' : x'.1 < v) :
    ∑ y ∈ protOutLayer v j, uBDMech w v E b r ε t x' (Sum.inl y) = t j := by
  let x₀ : Fin v := ⟨x'.1, hx'⟩
  have hterm : ∀ y ∈ protOutLayer v j, uBDMech w v E b r ε t x' (Sum.inl y) =
      if y.1 ∈ E j then
        (t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ))) *
          (if x₀ ∈ y.1 then Real.exp ε else 1)
      else 0 := fun y hy ↦ by
    rw [uBDMech_apply_inl, uBDGamma_eq_on_layer E b r ε t hy]
    simp only [hx', ↓reduceDIte]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases htj : t j = 0
  · simp [htj]
  · obtain ⟨hb, hBD⟩ := hFam j htj
    rw [sum_protOutLayer_of_mem_eq hBD
      (fun e ↦ (t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ))) *
        (if x₀ ∈ e then Real.exp ε else 1)),
      ← Finset.mul_sum]
    have hsplit : ∀ e : Finset (Fin v),
        (if x₀ ∈ e then Real.exp ε else 1) = 1 + if x₀ ∈ e then Real.exp ε - 1 else 0 :=
      fun e ↦ by split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_const, hBD.card_eq, nsmul_eq_mul, mul_one,
      ← Finset.sum_filter, Finset.sum_const, hBD.card_filter_mem_eq x₀, nsmul_eq_mul,
      show (b j : ℝ) + (r j : ℝ) * (Real.exp ε - 1) =
        (r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ) from add_comm _ _,
      div_mul_cancel₀ _ (uBDBlockDenom_ne_zero hBD hb ε)]

/-- Layer sum $\sum_{y \in \mathcal{Y}_{\mathrm{P}}^{(k)}} Q(y \mid x') = t_k \frac{v}{k
e^\epsilon + v - k}$ for non-sensitive $x' \in \mathcal{X}_{\mathrm{N}}$ (`v ≤ x'.1`). -/
theorem sum_uBDMech_layer_of_le {w v : ℕ} {E : Fin v → Finset (Finset (Fin v))}
    {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ} (hFam : IsUBDFamily v t E b r lam)
    (j : Fin v) {x' : Fin w} (hx' : v ≤ x'.1) :
    ∑ y ∈ protOutLayer v j, uBDMech w v E b r ε t x' (Sum.inl y) =
      t j * (v : ℝ) / ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
  have hnot : ¬ x'.1 < v := Nat.not_lt.mpr hx'
  have hcongr : ∀ y ∈ protOutLayer v j,
      uBDMech w v E b r ε t x' (Sum.inl y) = uBDGamma v E b r ε t y := fun y _ ↦ by simp [hnot]
  rw [Finset.sum_congr rfl hcongr, sum_uBDGamma_layer ε hFam j]

/-- Layer output marginal $\sum_{y \in \mathcal{Y}_{\mathrm{P}}^{(k)}} Q_P(y)$ for any
$P \in \Delta_w$ (`main.tex` line 1298). -/
theorem outputMarginal_uBDMech_layer {w v : ℕ} {E : Fin v → Finset (Finset (Fin v))}
    {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ} (hFam : IsUBDFamily v t E b r lam)
    {P : Fin w → ℝ} (hP : P ∈ probSimplex w) (j : Fin v) :
    ∑ y ∈ protOutLayer v j, outputMarginal (uBDMech w v E b r ε t) P (Sum.inl y) =
      t j * ((j.1 + 1 : ℝ) * (Real.exp ε - 1) * sensitiveMass w v P + (v : ℝ)) /
        ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
  simp_rw [outputMarginal_apply]
  rw [Finset.sum_comm]
  have hsplit : ∀ x : Fin w,
      (∑ y ∈ protOutLayer v j, P x * uBDMech w v E b r ε t x (Sum.inl y)) =
        P x * ∑ y ∈ protOutLayer v j, uBDMech w v E b r ε t x (Sum.inl y) :=
    fun x ↦ (Finset.mul_sum _ _ _).symm
  simp_rw [hsplit]
  have hsens : ∑ x ∈ sensitiveSet w v,
      P x * ∑ y ∈ protOutLayer v j, uBDMech w v E b r ε t x (Sum.inl y) =
      sensitiveMass w v P * t j := by
    rw [sensitiveMass_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [sum_uBDMech_layer_of_lt ε hFam j (mem_sensitiveSet_iff.mp hx)]
  have hns : ∑ x ∈ nonSensitiveSet w v,
      P x * ∑ y ∈ protOutLayer v j, uBDMech w v E b r ε t x (Sum.inl y) =
      nonSensitiveMass w v P *
        (t j * (v : ℝ) / ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ))) := by
    rw [nonSensitiveMass_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [sum_uBDMech_layer_of_le ε hFam j (mem_nonSensitiveSet_iff.mp hx)]
  conv_lhs =>
    rw [← sensitiveSet_union_nonSensitiveSet w v,
      Finset.sum_union (disjoint_sensitiveSet_nonSensitiveSet w v)]
  rw [hsens, hns, eq_sub_of_add_eq' (sensitiveMass_add_nonSensitiveMass_eq_one (v := v) hP)]
  have hden : (j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ) ≠ 0 :=
    (uBDLayerDenom_pos j ε).ne'
  rw [eq_div_iff hden, add_mul, mul_assoc (1 - sensitiveMass w v P), div_mul_cancel₀ _ hden]
  ring

/-- Conditional hit-layer probability $Q(\mathcal{Y}_{\mathrm{P}}^{(k, x)} \mid x) =
t_k \frac{k e^\epsilon}{k e^\epsilon + v - k}$ (`main.tex` line 1238). -/
theorem sum_uBDMech_layerHit_self {w v : ℕ} (hvw : v ≤ w)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ}
    (hFam : IsUBDFamily v t E b r lam) (j : Fin v) (x : Fin v) :
    ∑ y ∈ protOutLayerHit v j x, uBDMech w v E b r ε t (Fin.castLE hvw x) (Sum.inl y) =
      t j * ((j.1 + 1 : ℝ) * Real.exp ε) /
        ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
  have hx' : (Fin.castLE hvw x).1 < v := x.2
  have hterm : ∀ y ∈ protOutLayerHit v j x,
      uBDMech w v E b r ε t (Fin.castLE hvw x) (Sum.inl y) =
        if y.1 ∈ E j then t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ)) * Real.exp ε
        else 0 := fun y hy ↦ by
    rcases Finset.mem_filter.mp hy with ⟨hyL, hyx⟩
    rw [uBDMech_apply_inl, uBDGamma_eq_on_layer E b r ε t hyL]
    simp only [hx', ↓reduceDIte,
      show (⟨(Fin.castLE hvw x).1, hx'⟩ : Fin v) = x from Fin.ext rfl, hyx, ↓reduceIte]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases htj : t j = 0
  · simp [htj]
  · obtain ⟨hb, hBD⟩ := hFam j htj
    rw [sum_protOutLayerHit_of_mem_eq hBD x
      (fun _ ↦ t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ)) * Real.exp ε),
      Finset.sum_const, hBD.card_filter_mem_eq x, nsmul_eq_mul,
      show (r j : ℝ) * (t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ)) * Real.exp ε) =
        (t j * Real.exp ε) * (r j : ℝ) / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ)) from
        by ring,
      uBD_rep_div_eq hBD hb ε (t j * Real.exp ε)]
    ring

/-- Conditional hit-layer probability $Q(\mathcal{Y}_{\mathrm{P}}^{(k, x)} \mid x_1) =
t_k \frac{k((k - 1)e^\epsilon + v - k)}{(v - 1)(k e^\epsilon + v - k)}$ for $x \neq x_1 \in [v]$
(`main.tex` line 1240). -/
theorem sum_uBDMech_layerHit_ne {w v : ℕ} (hvw : v ≤ w)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ}
    (hFam : IsUBDFamily v t E b r lam) (j : Fin v) {x x₁ : Fin v} (hne : x ≠ x₁) :
    ∑ y ∈ protOutLayerHit v j x, uBDMech w v E b r ε t (Fin.castLE hvw x₁) (Sum.inl y) =
      t j * ((j.1 + 1 : ℝ) * ((j.1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ))) /
        (((v : ℝ) - 1) * ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ))) := by
  have hv2 : 2 ≤ v := by have : x.1 ≠ x₁.1 := fun h ↦ hne (Fin.ext h); omega
  have hx' : (Fin.castLE hvw x₁).1 < v := x₁.2
  have hterm : ∀ y ∈ protOutLayerHit v j x,
      uBDMech w v E b r ε t (Fin.castLE hvw x₁) (Sum.inl y) =
        if y.1 ∈ E j then
          (t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ))) *
            (if x₁ ∈ y.1 then Real.exp ε else 1)
        else 0 := fun y hy ↦ by
    have hyL : y ∈ protOutLayer v j := (Finset.mem_filter.mp hy).1
    rw [uBDMech_apply_inl, uBDGamma_eq_on_layer E b r ε t hyL]
    simp only [hx', ↓reduceDIte,
      show (⟨(Fin.castLE hvw x₁).1, hx'⟩ : Fin v) = x₁ from Fin.ext rfl]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases htj : t j = 0
  · simp [htj]
  · obtain ⟨hb, hBD⟩ := hFam j htj
    rw [sum_protOutLayerHit_of_mem_eq hBD x
      (fun e ↦ t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ)) *
        if x₁ ∈ e then Real.exp ε else 1), ← Finset.mul_sum]
    have hsplit : ∀ e : Finset (Fin v),
        (if x₁ ∈ e then Real.exp ε else 1) = 1 + if x₁ ∈ e then Real.exp ε - 1 else 0 :=
      fun e ↦ by split_ifs <;> ring
    simp_rw [hsplit]
    have hfilt_pair : ((E j).filter (x ∈ ·)).filter (x₁ ∈ ·) =
        (E j).filter (fun e ↦ x ∈ e ∧ x₁ ∈ e) := by ext e; simp [and_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_const, hBD.card_filter_mem_eq x, nsmul_eq_mul,
      mul_one, ← Finset.sum_filter, hfilt_pair, Finset.sum_const, hBD.card_filter_pair_eq hne,
      nsmul_eq_mul, div_mul_eq_mul_div]
    exact uBD_pair_div_eq hBD hb hv2 ε (t j)

/-- Conditional hit-layer probability $Q(\mathcal{Y}_{\mathrm{P}}^{(k, x)} \mid x') =
t_k \frac{k}{k e^\epsilon + v - k}$ for any non-sensitive input $x' \in \mathcal{X}_{\mathrm{N}}$
(`v ≤ x'.1`, `main.tex` line 1241). -/
theorem sum_uBDMech_layerHit_nonSens {w v : ℕ} {E : Fin v → Finset (Finset (Fin v))}
    {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ} (hFam : IsUBDFamily v t E b r lam)
    (j : Fin v) (x : Fin v) {x' : Fin w} (hx' : v ≤ x'.1) :
    ∑ y ∈ protOutLayerHit v j x, uBDMech w v E b r ε t x' (Sum.inl y) =
      t j * (j.1 + 1 : ℝ) / ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
  have hnot : ¬ x'.1 < v := Nat.not_lt.mpr hx'
  have hterm : ∀ y ∈ protOutLayerHit v j x,
      uBDMech w v E b r ε t x' (Sum.inl y) =
        if y.1 ∈ E j then t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ)) else 0 :=
    fun y hy ↦ by
      rw [uBDMech_apply_inl, uBDGamma_eq_on_layer E b r ε t (Finset.mem_filter.mp hy).1]
      simp [hnot]
  rw [Finset.sum_congr rfl hterm]
  by_cases htj : t j = 0
  · simp [htj]
  · obtain ⟨hb, hBD⟩ := hFam j htj
    rw [sum_protOutLayerHit_of_mem_eq hBD x
      (fun _ ↦ t j / ((r j : ℝ) * (Real.exp ε - 1) + (b j : ℝ))),
      Finset.sum_const, hBD.card_filter_mem_eq x, nsmul_eq_mul, mul_comm (r j : ℝ),
      div_mul_eq_mul_div]
    exact uBD_rep_div_eq hBD hb ε (t j)

/-- Complement relation between miss-layer and hit-layer conditional probabilities for any
sensitive input `x'.1 < v` (`main.tex` lines 1245–1246). -/
theorem sum_uBDMech_layerMiss_eq_sub_layerHit {w v : ℕ} {E : Fin v → Finset (Finset (Fin v))}
    {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ} (hFam : IsUBDFamily v t E b r lam)
    (j : Fin v) (x : Fin v) {x' : Fin w} (hx' : x'.1 < v) :
    ∑ y ∈ protOutLayerMiss v j x, uBDMech w v E b r ε t x' (Sum.inl y) =
      t j - ∑ y ∈ protOutLayerHit v j x, uBDMech w v E b r ε t x' (Sum.inl y) := by
  have hpart := sum_protOutLayerHit_add_miss v j x
    (fun y ↦ uBDMech w v E b r ε t x' (Sum.inl y))
  rw [sum_uBDMech_layer_of_lt ε hFam j hx'] at hpart
  linarith

/-- Conditional miss-layer probability $Q(\mathcal{Y}_{\mathrm{P}}^{(k, \neg x)} \mid x) =
t_k \frac{v - k}{k e^\epsilon + v - k}$ (`main.tex` line 1245). -/
theorem sum_uBDMech_layerMiss_self {w v : ℕ} (hvw : v ≤ w)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ}
    (hFam : IsUBDFamily v t E b r lam) (j : Fin v) (x : Fin v) :
    ∑ y ∈ protOutLayerMiss v j x, uBDMech w v E b r ε t (Fin.castLE hvw x) (Sum.inl y) =
      t j * ((v : ℝ) - (j.1 + 1 : ℝ)) /
        ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
  have hden2 : (j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ) ≠ 0 :=
    (uBDLayerDenom_pos j ε).ne'
  rw [sum_uBDMech_layerMiss_eq_sub_layerHit ε hFam j x (x' := Fin.castLE hvw x) x.2,
    sum_uBDMech_layerHit_self hvw ε hFam j x, eq_div_iff hden2, sub_mul, div_mul_cancel₀ _ hden2]
  ring

/-- Conditional miss-layer probability $Q(\mathcal{Y}_{\mathrm{P}}^{(k, \neg x)} \mid x_1) =
t_k \frac{(v - k)(k e^\epsilon + v - k - 1)}{(v - 1)(k e^\epsilon + v - k)}$ for
$x \neq x_1 \in [v]$ (`main.tex` line 1246). -/
theorem sum_uBDMech_layerMiss_ne {w v : ℕ} (hvw : v ≤ w)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ}
    (hFam : IsUBDFamily v t E b r lam) (j : Fin v) {x x₁ : Fin v} (hne : x ≠ x₁) :
    ∑ y ∈ protOutLayerMiss v j x, uBDMech w v E b r ε t (Fin.castLE hvw x₁) (Sum.inl y) =
      t j * (((v : ℝ) - (j.1 + 1 : ℝ)) *
          ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ) - 1)) /
        (((v : ℝ) - 1) * ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ))) := by
  have hv2 : 2 ≤ v := by have hx1 : x.1 ≠ x₁.1 := fun h ↦ hne (Fin.ext h); omega
  have hden := mul_ne_zero (v_sub_one_ne_zero hv2) (uBDLayerDenom_pos j ε).ne'
  rw [sum_uBDMech_layerMiss_eq_sub_layerHit ε hFam j x (x' := Fin.castLE hvw x₁) x₁.2,
    sum_uBDMech_layerHit_ne hvw ε hFam j hne, eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
  ring

/-- Conditional miss-layer probability $Q(\mathcal{Y}_{\mathrm{P}}^{(k, \neg x)} \mid x') =
t_k \frac{v - k}{k e^\epsilon + v - k}$ for any non-sensitive input
$x' \in \mathcal{X}_{\mathrm{N}}$ (`v ≤ x'.1`, `main.tex` line 1248). -/
theorem sum_uBDMech_layerMiss_nonSens {w v : ℕ} {E : Fin v → Finset (Finset (Fin v))}
    {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ} (hFam : IsUBDFamily v t E b r lam)
    (j : Fin v) (x : Fin v) {x' : Fin w} (hx' : v ≤ x'.1) :
    ∑ y ∈ protOutLayerMiss v j x, uBDMech w v E b r ε t x' (Sum.inl y) =
      t j * ((v : ℝ) - (j.1 + 1 : ℝ)) /
        ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
  have hpart := sum_protOutLayerHit_add_miss v j x
    (fun y ↦ uBDMech w v E b r ε t x' (Sum.inl y))
  rw [sum_uBDMech_layerHit_nonSens ε hFam j x hx', sum_uBDMech_layer_of_le ε hFam j hx'] at hpart
  have hden2 : (j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ) ≠ 0 :=
    (uBDLayerDenom_pos j ε).ne'
  rw [eq_sub_of_add_eq' hpart, eq_div_iff hden2, sub_mul, div_mul_cancel₀ _ hden2,
    div_mul_cancel₀ _ hden2]
  ring

/-- Marginal probability of an invertible output $x_0 \in \mathcal{Y}_{\mathrm{I}}$ under a uBD
mechanism (`main.tex` line 1268). -/
theorem outputMarginal_uBDMech_inr {w v : ℕ} {E : Fin v → Finset (Finset (Fin v))}
    {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (hFam : IsUBDFamily v t E b r lam) (P : Fin w → ℝ) (x₀ : InvOut w v) :
    outputMarginal (uBDMech w v E b r ε t) P (Sum.inr x₀) =
      P x₀.1 * ∑ j : Fin v,
        t j * ((j.1 + 1 : ℝ) * (Real.exp ε - 1)) /
          ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
  rw [outputMarginal_apply]
  have hterm : ∀ x : Fin w, P x * uBDMech w v E b r ε t x (Sum.inr x₀) =
      if x = x₀.1 then P x₀.1 * (1 - ∑ y' : ProtOut v, uBDGamma v E b r ε t y') else 0 := by
    intro x
    rw [uBDMech_apply_inr]
    split_ifs with h
    · subst h; rfl
    · ring
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [one_sub_sum_uBDGamma_eq ε ht hFam]

/-- Total marginal probability on the invertible output space $\mathcal{Y}_{\mathrm{I}}$ under
a uBD mechanism (`main.tex` line 1293). -/
theorem sum_outputMarginal_uBDMech_inr {w v : ℕ} {E : Fin v → Finset (Finset (Fin v))}
    {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (hFam : IsUBDFamily v t E b r lam) (P : Fin w → ℝ) :
    ∑ x₀ : InvOut w v, outputMarginal (uBDMech w v E b r ε t) P (Sum.inr x₀) =
      nonSensitiveMass w v P * ∑ j : Fin v,
        t j * ((j.1 + 1 : ℝ) * (Real.exp ε - 1)) /
          ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
  simp_rw [outputMarginal_uBDMech_inr ε ht hFam P, ← Finset.sum_mul]
  congr 1
  rw [nonSensitiveMass_def]
  refine Finset.sum_bij (fun x₀ _ ↦ x₀.1)
    (fun x₀ _ ↦ mem_nonSensitiveSet_iff.mpr x₀.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, mem_nonSensitiveSet_iff.mp hx⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

end Papers.arxiv_2509_24173
