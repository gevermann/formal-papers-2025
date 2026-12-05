module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.GromovHyperbolic
public import Papers.arxiv_2502_14813.DeltaClosed

/-!
# Canonical Amalgams of $\delta$-Hyperbolic Metric Spaces

Formalizes Definition 3.11 and Lemma 3.12 of Katrin Tent, *On universal-homogeneous hyperbolic
graphs and
spaces and their isometry groups* (`arXiv:2502.14813`), constructing the canonical amalgam
$B_1 \otimes_A B_2$ along isometric gated subsets and proving preservation of $\delta$-closedness,
Gromov $\delta$-hyperbolicity, finiteness, countability, and rational distances.

## Main declarations

- `CanonicalAmalgam`, `CanonicalAmalgam.inl`, `CanonicalAmalgam.inr`,
  `CanonicalAmalgam.instMetricSpace`, `CanonicalAmalgam.isometry_inl`,
  `CanonicalAmalgam.isometry_inr`, `CanonicalAmalgam.swap`
- `CanonicalAmalgam.isDeltaClosed_range_inl`, `CanonicalAmalgam.isDeltaClosed_range_inr`,
  `CanonicalAmalgam.isDeltaClosed_range_base`, `isDeltaClosed_union_in_canonicalAmalgam`
- `isDeltaHyperbolic_canonicalAmalgam`, `exists_rat_dist_canonicalAmalgam`
- `realUnitAmalgam`, `isDeltaHyperbolic_realUnitAmalgam_zero`, `dist_realUnitAmalgam_two_two`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{def:canonical amalgam}`, `\label{lem:amalgamation}`.

## Formalization Notes

None.
-/

@[expose] public section

open Metric Set

namespace Papers.arxiv_2502_14813

/-! ### Carrier, Inclusions, and Cardinality Properties -/

/-- The quotient-free canonical amalgam $B_1 \otimes_A B_2$ of metric spaces $B_1, B_2$ along
gated subsets $A_1 \subseteq B_1$, $A_2 \subseteq B_2$ identified via $e : A_1 \simeq_i A_2$. -/
inductive CanonicalAmalgam {B₁ B₂ : Type*} [MetricSpace B₁] [MetricSpace B₂]
    {A₁ : Set B₁} {A₂ : Set B₂} (hA₁ : IsGated A₁) (hA₂ : IsGated A₂) (e : A₁ ≃ᵢ A₂) where
  /-- Canonical copy of $B_1$ inside $B_1 \otimes_A B_2$. -/
  | inl (x : B₁)
  /-- Points of $B_2 \setminus A_2$ outside the amalgamated base. -/
  | inrRest (y : {y : B₂ // y ∉ A₂})

namespace CanonicalAmalgam

section Basic

variable {B₁ B₂ : Type*} [MetricSpace B₁] [MetricSpace B₂]
variable {A₁ : Set B₁} {A₂ : Set B₂}
variable (hA₁ : IsGated A₁) (hA₂ : IsGated A₂) (e : A₁ ≃ᵢ A₂)

/-- Canonical inclusion $B_2 \to B_1 \otimes_A B_2$, sending $y \in A_2$ to
`inl (e.symm ⟨y, hy⟩)` and $y \notin A_2$ to `inrRest ⟨y, hy⟩`. -/
noncomputable def inr (y : B₂) : CanonicalAmalgam hA₁ hA₂ e :=
  @dite _ (y ∈ A₂) (Classical.propDecidable _)
    (fun hy ↦ .inl (e.symm ⟨y, hy⟩).1) (fun hy ↦ .inrRest ⟨y, hy⟩)

@[simp] lemma inr_of_mem {y : B₂} (hy : y ∈ A₂) :
    inr hA₁ hA₂ e y = .inl (e.symm ⟨y, hy⟩).1 := by
  simp only [inr, hy, ↓reduceDIte]

@[simp] lemma inr_of_notMem {y : B₂} (hy : y ∉ A₂) :
    inr hA₁ hA₂ e y = .inrRest ⟨y, hy⟩ := by
  simp only [inr, hy, ↓reduceDIte]

/-- The left and right inclusions agree on the amalgamated base via $e$. -/
lemma inl_eq_inr (a : A₁) :
    (inl a.1 : CanonicalAmalgam hA₁ hA₂ e) = inr hA₁ hA₂ e (e a).1 := by
  rw [inr_of_mem hA₁ hA₂ e (e a).2, e.symm_apply_apply]

/-- The left inclusion `inl` is injective. -/
lemma inl_injective : Function.Injective (inl : B₁ → CanonicalAmalgam hA₁ hA₂ e) :=
  fun _ _ h ↦ inl.inj h

/-- The right inclusion `inr` is injective. -/
lemma inr_injective : Function.Injective (inr hA₁ hA₂ e) := by
  intro y₁ y₂ h
  by_cases h₁ : y₁ ∈ A₂ <;> by_cases h₂ : y₂ ∈ A₂
  · simp only [inr_of_mem hA₁ hA₂ e h₁, inr_of_mem hA₁ hA₂ e h₂, inl.injEq] at h
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext h))
  · simp only [inr_of_mem hA₁ hA₂ e h₁, inr_of_notMem hA₁ hA₂ e h₂, reduceCtorEq] at h
  · simp only [inr_of_notMem hA₁ hA₂ e h₁, inr_of_mem hA₁ hA₂ e h₂, reduceCtorEq] at h
  · simp only [inr_of_notMem hA₁ hA₂ e h₁, inr_of_notMem hA₁ hA₂ e h₂, inrRest.injEq] at h
    exact congrArg Subtype.val h

/-- The image of $A_1$ under `inl` coincides with the image of $A_2$ under `inr`. -/
lemma inl_image_eq_inr_image :
    (inl : B₁ → CanonicalAmalgam hA₁ hA₂ e) '' A₁ = inr hA₁ hA₂ e '' A₂ := by
  ext z; constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(e ⟨a, ha⟩).1, (e ⟨a, ha⟩).2, (inl_eq_inr hA₁ hA₂ e ⟨a, ha⟩).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨(e.symm ⟨b, hb⟩).1, (e.symm ⟨b, hb⟩).2, (inr_of_mem hA₁ hA₂ e hb).symm⟩

/-- The intersection of the ranges of `inl` and `inr` is the amalgamated base `inl '' A₁`. -/
lemma range_inl_inter_range_inr :
    Set.range (inl : B₁ → CanonicalAmalgam hA₁ hA₂ e) ∩ Set.range (inr hA₁ hA₂ e) =
      (inl : B₁ → CanonicalAmalgam hA₁ hA₂ e) '' A₁ := by
  ext z; constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    by_cases hyA : y ∈ A₂
    · rw [inr_of_mem hA₁ hA₂ e hyA] at hy
      have hx : x = (e.symm ⟨y, hyA⟩).1 := (inl.inj hy).symm
      exact ⟨x, hx ▸ (e.symm ⟨y, hyA⟩).2, rfl⟩
    · rw [inr_of_notMem hA₁ hA₂ e hyA] at hy; cases hy
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, ⟨(e ⟨a, ha⟩).1, (inl_eq_inr hA₁ hA₂ e ⟨a, ha⟩).symm⟩⟩

/-- The ranges of `inl` and `inr` cover `CanonicalAmalgam hA₁ hA₂ e`. -/
lemma range_inl_union_range_inr :
    Set.range (inl : B₁ → CanonicalAmalgam hA₁ hA₂ e) ∪ Set.range (inr hA₁ hA₂ e) = Set.univ := by
  ext z; simp only [mem_union, mem_range, mem_univ, iff_true]
  cases z with
  | inl x => exact Or.inl ⟨x, rfl⟩
  | inrRest y => exact Or.inr ⟨y.1, inr_of_notMem hA₁ hA₂ e y.2⟩

/-- Explicit equivalence between `CanonicalAmalgam hA₁ hA₂ e` and
`B₁ ⊕ {y : B₂ // y ∉ A₂}`. -/
def equivSum : CanonicalAmalgam hA₁ hA₂ e ≃ B₁ ⊕ {y : B₂ // y ∉ A₂} where
  toFun
    | .inl x => Sum.inl x
    | .inrRest y => Sum.inr y
  invFun
    | Sum.inl x => .inl x
    | Sum.inr y => .inrRest y
  left_inv z := by cases z <;> rfl
  right_inv z := by cases z <;> rfl

/-- `CanonicalAmalgam hA₁ hA₂ e` is nonempty. -/
instance instNonempty : Nonempty (CanonicalAmalgam hA₁ hA₂ e) :=
  ⟨.inl hA₁.nonempty.some⟩

/-- The canonical amalgam of finite metric spaces is finite. -/
instance instFinite [Finite B₁] [Finite B₂] : Finite (CanonicalAmalgam hA₁ hA₂ e) :=
  Finite.of_equiv _ (equivSum hA₁ hA₂ e).symm

/-- The canonical amalgam of countable metric spaces is countable. -/
instance instCountable [Countable B₁] [Countable B₂] : Countable (CanonicalAmalgam hA₁ hA₂ e) :=
  (equivSum hA₁ hA₂ e).countable_iff.mpr inferInstance

/-! ### Amalgam Metric Structure and Isometries -/

/-- Cross-distance formula between $x \in B_1$ and $y \in B_2$ through the gates in $A_1, A_2$:
$d(x, g_{A_1}(x)) + d(e(g_{A_1}(x)), g_{A_2}(y)) + d(g_{A_2}(y), y)$. -/
noncomputable def crossDist (x : B₁) (y : B₂) : ℝ :=
  dist x (gate A₁ hA₁ x) +
    dist (e ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩).1 (gate A₂ hA₂ y) +
    dist (gate A₂ hA₂ y) y

lemma crossDist_def (x : B₁) (y : B₂) :
    crossDist hA₁ hA₂ e x y =
      dist x (gate A₁ hA₁ x) +
        dist (e ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩).1 (gate A₂ hA₂ y) +
        dist (gate A₂ hA₂ y) y := rfl

/-- Equivalent form of `crossDist` collapsing the $B_1$-side through $e^{-1}(g_{A_2}(y))$. -/
lemma crossDist_eq_dist_add_left (x : B₁) (y : B₂) :
    crossDist hA₁ hA₂ e x y =
      dist x (e.symm ⟨gate A₂ hA₂ y, gate_mem A₂ hA₂ y⟩).1 + dist (gate A₂ hA₂ y) y := by
  rw [crossDist_def]
  have h1 : dist (e ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩).1 (gate A₂ hA₂ y) =
      dist (gate A₁ hA₁ x) (e.symm ⟨gate A₂ hA₂ y, gate_mem A₂ hA₂ y⟩).1 := by
    have he := e.dist_eq ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩
      (e.symm ⟨gate A₂ hA₂ y, gate_mem A₂ hA₂ y⟩)
    simpa only [Subtype.dist_eq, e.apply_symm_apply] using he
  rw [h1, ← dist_eq_dist_gate_add A₁ hA₁ x (e.symm ⟨gate A₂ hA₂ y, gate_mem A₂ hA₂ y⟩).2]

/-- Equivalent form of `crossDist` collapsing the $B_2$-side through $e(g_{A_1}(x))$. -/
lemma crossDist_eq_dist_add_right (x : B₁) (y : B₂) :
    crossDist hA₁ hA₂ e x y =
      dist x (gate A₁ hA₁ x) + dist (e ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩).1 y := by
  rw [crossDist_def]
  have h2 := dist_eq_dist_gate_add A₂ hA₂ y (e ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩).2
  rw [dist_comm y (e ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩).1,
    dist_comm y (gate A₂ hA₂ y),
    dist_comm (gate A₂ hA₂ y) (e ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩).1] at h2
  linarith

lemma crossDist_of_mem_right (x : B₁) {y : B₂} (hy : y ∈ A₂) :
    crossDist hA₁ hA₂ e x y = dist x (e.symm ⟨y, hy⟩).1 := by
  rw [crossDist_eq_dist_add_left]
  simp only [gate_of_mem hA₂ hy, dist_self, add_zero]

lemma crossDist_of_mem_left {x : B₁} (hx : x ∈ A₁) (y : B₂) :
    crossDist hA₁ hA₂ e x y = dist (e ⟨x, hx⟩).1 y := by
  rw [crossDist_eq_dist_add_right]
  simp only [gate_of_mem hA₁ hx, dist_self, zero_add]

lemma crossDist_nonneg (x : B₁) (y : B₂) : 0 ≤ crossDist hA₁ hA₂ e x y :=
  add_nonneg (add_nonneg dist_nonneg dist_nonneg) dist_nonneg

/-- Underlying distance function of `CanonicalAmalgam hA₁ hA₂ e`. -/
noncomputable def amalgamDist :
    CanonicalAmalgam hA₁ hA₂ e → CanonicalAmalgam hA₁ hA₂ e → ℝ
  | .inl x₁, .inl x₂ => dist x₁ x₂
  | .inl x, .inrRest y => crossDist hA₁ hA₂ e x y.1
  | .inrRest y, .inl x => crossDist hA₁ hA₂ e x y.1
  | .inrRest y₁, .inrRest y₂ => dist y₁.1 y₂.1

lemma amalgamDist_self (p : CanonicalAmalgam hA₁ hA₂ e) : amalgamDist hA₁ hA₂ e p p = 0 := by
  cases p <;> exact dist_self _

lemma amalgamDist_comm (p q : CanonicalAmalgam hA₁ hA₂ e) :
    amalgamDist hA₁ hA₂ e p q = amalgamDist hA₁ hA₂ e q p := by
  cases p <;> cases q <;> first | exact dist_comm _ _ | rfl

lemma amalgamDist_triangle (p q r : CanonicalAmalgam hA₁ hA₂ e) :
    amalgamDist hA₁ hA₂ e p r ≤
      amalgamDist hA₁ hA₂ e p q + amalgamDist hA₁ hA₂ e q r := by
  cases p with
  | inl x₁ =>
    cases q with
    | inl x₂ =>
      cases r with
      | inl x₃ => exact dist_triangle x₁ x₂ x₃
      | inrRest y₃ =>
        dsimp only [amalgamDist]
        rw [crossDist_eq_dist_add_left, crossDist_eq_dist_add_left]
        linarith [dist_triangle x₁ x₂ (e.symm ⟨gate A₂ hA₂ y₃.1, gate_mem A₂ hA₂ y₃.1⟩).1]
    | inrRest y₂ =>
      cases r with
      | inl x₃ =>
        dsimp only [amalgamDist]
        rw [crossDist_eq_dist_add_left, crossDist_eq_dist_add_left]
        have htri := dist_triangle x₁ (e.symm ⟨gate A₂ hA₂ y₂.1, gate_mem A₂ hA₂ y₂.1⟩).1 x₃
        rw [dist_comm (e.symm ⟨gate A₂ hA₂ y₂.1, gate_mem A₂ hA₂ y₂.1⟩).1 x₃] at htri
        linarith [dist_nonneg (x := gate A₂ hA₂ y₂.1) (y := y₂.1)]
      | inrRest y₃ =>
        dsimp only [amalgamDist]
        rw [crossDist_eq_dist_add_right, crossDist_eq_dist_add_right]
        linarith [dist_triangle (e ⟨gate A₁ hA₁ x₁, gate_mem A₁ hA₁ x₁⟩).1 y₂.1 y₃.1]
  | inrRest y₁ =>
    cases q with
    | inl x₂ =>
      cases r with
      | inl x₃ =>
        dsimp only [amalgamDist]
        rw [crossDist_eq_dist_add_left, crossDist_eq_dist_add_left]
        have htri := dist_triangle x₃ x₂ (e.symm ⟨gate A₂ hA₂ y₁.1, gate_mem A₂ hA₂ y₁.1⟩).1
        rw [dist_comm x₃ x₂] at htri
        linarith
      | inrRest y₃ =>
        dsimp only [amalgamDist]
        rw [crossDist_eq_dist_add_right, crossDist_eq_dist_add_right]
        have htri := dist_triangle y₁.1 (e ⟨gate A₁ hA₁ x₂, gate_mem A₁ hA₁ x₂⟩).1 y₃.1
        rw [dist_comm y₁.1 (e ⟨gate A₁ hA₁ x₂, gate_mem A₁ hA₁ x₂⟩).1] at htri
        linarith [dist_nonneg (x := x₂) (y := gate A₁ hA₁ x₂)]
    | inrRest y₂ =>
      cases r with
      | inl x₃ =>
        dsimp only [amalgamDist]
        rw [crossDist_eq_dist_add_right, crossDist_eq_dist_add_right]
        have htri := dist_triangle (e ⟨gate A₁ hA₁ x₃, gate_mem A₁ hA₁ x₃⟩).1 y₂.1 y₁.1
        rw [dist_comm y₂.1 y₁.1] at htri
        linarith
      | inrRest y₃ => exact dist_triangle y₁.1 y₂.1 y₃.1

lemma eq_of_amalgamDist_eq_zero {p q : CanonicalAmalgam hA₁ hA₂ e}
    (h : amalgamDist hA₁ hA₂ e p q = 0) : p = q := by
  cases p with
  | inl x₁ =>
    cases q with
    | inl x₂ => exact congrArg inl (eq_of_dist_eq_zero h)
    | inrRest y₂ =>
      dsimp only [amalgamDist, crossDist] at h
      have h0 : dist (gate A₂ hA₂ y₂.1) y₂.1 = 0 := by
        linarith [dist_nonneg (x := x₁) (y := gate A₁ hA₁ x₁),
          dist_nonneg (x := (e ⟨gate A₁ hA₁ x₁, gate_mem A₁ hA₁ x₁⟩).1) (y := gate A₂ hA₂ y₂.1),
          dist_nonneg (x := gate A₂ hA₂ y₂.1) (y := y₂.1)]
      exact False.elim (y₂.2 (eq_of_dist_eq_zero h0 ▸ gate_mem A₂ hA₂ y₂.1))
  | inrRest y₁ =>
    cases q with
    | inl x₂ =>
      dsimp only [amalgamDist, crossDist] at h
      have h0 : dist (gate A₂ hA₂ y₁.1) y₁.1 = 0 := by
        linarith [dist_nonneg (x := x₂) (y := gate A₁ hA₁ x₂),
          dist_nonneg (x := (e ⟨gate A₁ hA₁ x₂, gate_mem A₁ hA₁ x₂⟩).1) (y := gate A₂ hA₂ y₁.1),
          dist_nonneg (x := gate A₂ hA₂ y₁.1) (y := y₁.1)]
      exact False.elim (y₁.2 (eq_of_dist_eq_zero h0 ▸ gate_mem A₂ hA₂ y₁.1))
    | inrRest y₂ => exact congrArg inrRest (Subtype.ext (eq_of_dist_eq_zero h))

/-- Canonical metric space structure on `CanonicalAmalgam hA₁ hA₂ e`. -/
noncomputable instance instMetricSpace : MetricSpace (CanonicalAmalgam hA₁ hA₂ e) where
  dist := amalgamDist hA₁ hA₂ e
  dist_self := amalgamDist_self hA₁ hA₂ e
  dist_comm := amalgamDist_comm hA₁ hA₂ e
  dist_triangle := amalgamDist_triangle hA₁ hA₂ e
  eq_of_dist_eq_zero := eq_of_amalgamDist_eq_zero hA₁ hA₂ e

@[simp] lemma dist_inl_inl (x₁ x₂ : B₁) :
    dist (inl x₁ : CanonicalAmalgam hA₁ hA₂ e) (inl x₂) = dist x₁ x₂ := rfl

@[simp] lemma dist_inl_inr (x : B₁) (y : B₂) :
    dist (inl x : CanonicalAmalgam hA₁ hA₂ e) (inr hA₁ hA₂ e y) = crossDist hA₁ hA₂ e x y := by
  by_cases hy : y ∈ A₂
  · rw [inr_of_mem hA₁ hA₂ e hy, dist_inl_inl, crossDist_of_mem_right hA₁ hA₂ e x hy]
  · rw [inr_of_notMem hA₁ hA₂ e hy]; rfl

@[simp] lemma dist_inr_inl (y : B₂) (x : B₁) :
    dist (inr hA₁ hA₂ e y) (inl x : CanonicalAmalgam hA₁ hA₂ e) = crossDist hA₁ hA₂ e x y := by
  rw [dist_comm, dist_inl_inr]

@[simp] lemma dist_inr_inr (y₁ y₂ : B₂) :
    dist (inr hA₁ hA₂ e y₁) (inr hA₁ hA₂ e y₂) = dist y₁ y₂ := by
  by_cases h₁ : y₁ ∈ A₂ <;> by_cases h₂ : y₂ ∈ A₂
  · rw [inr_of_mem hA₁ hA₂ e h₁, inr_of_mem hA₁ hA₂ e h₂, dist_inl_inl]
    simpa only [Subtype.dist_eq] using e.symm.dist_eq ⟨y₁, h₁⟩ ⟨y₂, h₂⟩
  · rw [inr_of_mem hA₁ hA₂ e h₁, dist_inl_inr,
      crossDist_of_mem_left hA₁ hA₂ e (e.symm ⟨y₁, h₁⟩).2 y₂, e.apply_symm_apply]
  · rw [inr_of_mem hA₁ hA₂ e h₂, dist_inr_inl,
      crossDist_of_mem_left hA₁ hA₂ e (e.symm ⟨y₂, h₂⟩).2 y₁, e.apply_symm_apply, dist_comm]
  · rw [inr_of_notMem hA₁ hA₂ e h₁, inr_of_notMem hA₁ hA₂ e h₂]; rfl

/-- The left inclusion `inl : B₁ → CanonicalAmalgam hA₁ hA₂ e` is an isometry. -/
theorem isometry_inl : Isometry (inl : B₁ → CanonicalAmalgam hA₁ hA₂ e) :=
  Isometry.of_dist_eq (dist_inl_inl hA₁ hA₂ e)

/-- The right inclusion `inr : B₂ → CanonicalAmalgam hA₁ hA₂ e` is an isometry. -/
theorem isometry_inr : Isometry (inr hA₁ hA₂ e) :=
  Isometry.of_dist_eq (dist_inr_inr hA₁ hA₂ e)

/-- Symmetry isometric equivalence swapping the two factors of a canonical amalgam. -/
noncomputable def swap :
    CanonicalAmalgam hA₁ hA₂ e ≃ᵢ CanonicalAmalgam hA₂ hA₁ e.symm where
  toFun
    | .inl x => inr hA₂ hA₁ e.symm x
    | .inrRest y => .inl y.1
  invFun
    | .inl y => inr hA₁ hA₂ e y
    | .inrRest x => .inl x.1
  left_inv z := by
    cases z with
    | inl x =>
      by_cases hx : x ∈ A₁
      · simp only [inr_of_mem hA₂ hA₁ e.symm hx, inr_of_mem hA₁ hA₂ e (e ⟨x, hx⟩).2,
          IsometryEquiv.symm_symm, e.symm_apply_apply]
      · simp only [inr_of_notMem hA₂ hA₁ e.symm hx]
    | inrRest y => simp only [inr_of_notMem hA₁ hA₂ e y.2]
  right_inv z := by
    cases z with
    | inl y =>
      by_cases hy : y ∈ A₂
      · simp only [inr_of_mem hA₁ hA₂ e hy, inr_of_mem hA₂ hA₁ e.symm (e.symm ⟨y, hy⟩).2,
          IsometryEquiv.symm_symm, e.apply_symm_apply]
      · simp only [inr_of_notMem hA₁ hA₂ e hy]
    | inrRest x => simp only [inr_of_notMem hA₂ hA₁ e.symm x.2]
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    have hcross : ∀ (x : B₁) (y : B₂), crossDist hA₂ hA₁ e.symm y x = crossDist hA₁ hA₂ e x y := by
      intro x y
      rw [crossDist_def, crossDist_def, dist_comm y (gate A₂ hA₂ y), dist_comm (gate A₁ hA₁ x) x]
      have he := e.dist_eq (e.symm ⟨gate A₂ hA₂ y, gate_mem A₂ hA₂ y⟩)
        ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩
      simp only [Subtype.dist_eq, e.apply_symm_apply] at he
      rw [← he, dist_comm (gate A₂ hA₂ y) (e ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩).1]
      linarith
    cases p with
    | inl x₁ =>
      cases q with
      | inl x₂ => exact dist_inr_inr hA₂ hA₁ e.symm x₁ x₂
      | inrRest y₂ =>
        change dist (inr hA₂ hA₁ e.symm x₁) (inl y₂.1) = crossDist hA₁ hA₂ e x₁ y₂.1
        rw [dist_inr_inl, hcross]
    | inrRest y₁ =>
      cases q with
      | inl x₂ =>
        change dist (inl y₁.1) (inr hA₂ hA₁ e.symm x₂) = crossDist hA₁ hA₂ e x₂ y₁.1
        rw [dist_inl_inr, hcross]
      | inrRest y₂ => exact dist_inl_inl hA₂ hA₁ e.symm y₁.1 y₂.1

@[simp] lemma swap_inl (x : B₁) :
    swap hA₁ hA₂ e (inl x) = inr hA₂ hA₁ e.symm x := rfl

@[simp] lemma swap_inr (y : B₂) :
    swap hA₁ hA₂ e (inr hA₁ hA₂ e y) = inl y := by
  by_cases hy : y ∈ A₂
  · rw [inr_of_mem hA₁ hA₂ e hy, swap_inl, inr_of_mem hA₂ hA₁ e.symm (e.symm ⟨y, hy⟩).2]
    simp only [IsometryEquiv.symm_symm, e.apply_symm_apply]
  · rw [inr_of_notMem hA₁ hA₂ e hy]; rfl

/-! ### Gates and $\delta$-Closed Subsets Inside the Canonical Amalgam -/

/-- The gate of `inr y` in `Set.range inl` is `inr (gate A₂ hA₂ y)`. -/
lemma isGate_range_inl_inr (y : B₂) :
    IsGate (Set.range (inl : B₁ → CanonicalAmalgam hA₁ hA₂ e))
      (inr hA₁ hA₂ e y) (inr hA₁ hA₂ e (gate A₂ hA₂ y)) := by
  refine ⟨⟨(e.symm ⟨gate A₂ hA₂ y, gate_mem A₂ hA₂ y⟩).1,
      (inr_of_mem hA₁ hA₂ e (gate_mem A₂ hA₂ y)).symm⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [dist_inr_inl, crossDist_eq_dist_add_left, dist_inr_inr,
    inr_of_mem hA₁ hA₂ e (gate_mem A₂ hA₂ y), dist_inl_inl, dist_comm y,
    dist_comm (e.symm ⟨gate A₂ hA₂ y, gate_mem A₂ hA₂ y⟩).1 x, add_comm]

/-- The gate of `inl x` in `Set.range inr` is `inl (gate A₁ hA₁ x)`. -/
lemma isGate_range_inr_inl (x : B₁) :
    IsGate (Set.range (inr hA₁ hA₂ e)) (inl x) (inl (gate A₁ hA₁ x)) := by
  refine ⟨⟨(e ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩).1,
      (inl_eq_inr hA₁ hA₂ e ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩).symm⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [dist_inl_inr, crossDist_eq_dist_add_right, dist_inl_inl,
    inl_eq_inr hA₁ hA₂ e ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩, dist_inr_inr]

/-- `Set.range inl` is gated in `CanonicalAmalgam hA₁ hA₂ e`. -/
lemma isGated_range_inl :
    IsGated (Set.range (inl : B₁ → CanonicalAmalgam hA₁ hA₂ e)) := by
  refine ⟨⟨inl hA₁.nonempty.some, hA₁.nonempty.some, rfl⟩, fun z ↦ ?_⟩
  cases z with
  | inl x => exact ⟨inl x, isGate_self_of_mem ⟨x, rfl⟩⟩
  | inrRest y =>
    rw [← inr_of_notMem hA₁ hA₂ e y.2]
    exact ⟨inr hA₁ hA₂ e (gate A₂ hA₂ y.1), isGate_range_inl_inr hA₁ hA₂ e y.1⟩

/-- `Set.range inr` is gated in `CanonicalAmalgam hA₁ hA₂ e`. -/
lemma isGated_range_inr : IsGated (Set.range (inr hA₁ hA₂ e)) := by
  refine ⟨⟨inr hA₁ hA₂ e hA₂.nonempty.some, hA₂.nonempty.some, rfl⟩, fun z ↦ ?_⟩
  cases z with
  | inl x => exact ⟨inl (gate A₁ hA₁ x), isGate_range_inr_inl hA₁ hA₂ e x⟩
  | inrRest y => exact ⟨inrRest y, isGate_self_of_mem ⟨y.1, inr_of_notMem hA₁ hA₂ e y.2⟩⟩

/-- If $A_2$ is $\delta$-closed in $B_2$, then the left factor `Set.range inl` is $\delta$-closed
in `CanonicalAmalgam hA₁ hA₂ e`. -/
theorem isDeltaClosed_range_inl {δ : ℝ} (hA₂_dc : IsDeltaClosed δ A₂) :
    IsDeltaClosed δ (Set.range (inl : B₁ → CanonicalAmalgam hA₁ hA₂ e)) := by
  rw [isDeltaClosed_iff]
  refine ⟨isGated_range_inl hA₁ hA₂ e, fun p₁ p₂ g₁ g₂ hp₁ hp₂ hg₁ hg₂ hgt ↦ ?_⟩
  cases p₁ with
  | inl x => exact False.elim (hp₁ ⟨x, rfl⟩)
  | inrRest y₁ =>
    cases p₂ with
    | inl x => exact False.elim (hp₂ ⟨x, rfl⟩)
    | inrRest y₂ =>
      rw [← inr_of_notMem hA₁ hA₂ e y₁.2] at hg₁ ⊢
      rw [← inr_of_notMem hA₁ hA₂ e y₂.2] at hg₂ ⊢
      have heq₁ : g₁ = inr hA₁ hA₂ e (gate A₂ hA₂ y₁.1) :=
        hg₁.unique (isGate_range_inl_inr hA₁ hA₂ e y₁.1)
      have heq₂ : g₂ = inr hA₁ hA₂ e (gate A₂ hA₂ y₂.1) :=
        hg₂.unique (isGate_range_inl_inr hA₁ hA₂ e y₂.1)
      subst heq₁; subst heq₂
      simp only [dist_inr_inr] at hgt ⊢
      exact hA₂_dc.dist_eq_of_isGate (isGate_gate A₂ hA₂ y₁.1) (isGate_gate A₂ hA₂ y₂.1) hgt

/-- If $A_1$ is $\delta$-closed in $B_1$, then the right factor `Set.range inr` is $\delta$-closed
in `CanonicalAmalgam hA₁ hA₂ e`. -/
theorem isDeltaClosed_range_inr {δ : ℝ} (hA₁_dc : IsDeltaClosed δ A₁) :
    IsDeltaClosed δ (Set.range (inr hA₁ hA₂ e)) := by
  have hL := isDeltaClosed_range_inl hA₂ hA₁ e.symm hA₁_dc
  have himg : (swap hA₁ hA₂ e) ⁻¹' Set.range (inl : B₂ → CanonicalAmalgam hA₂ hA₁ e.symm) =
      Set.range (inr hA₁ hA₂ e) := by
    ext z; simp only [mem_preimage, mem_range]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, (swap hA₁ hA₂ e).injective (by rw [swap_inr, hy])⟩,
      fun ⟨y, hy⟩ ↦ ⟨y, by rw [← hy, swap_inr]⟩⟩
  rw [← himg]
  exact hL.preimage_isometryEquiv (swap hA₁ hA₂ e)

/-- If both $A_1$ and $A_2$ are $\delta$-closed, then the amalgamated base `inl '' A₁` is
$\delta$-closed in `CanonicalAmalgam hA₁ hA₂ e`. -/
theorem isDeltaClosed_range_base {δ : ℝ} (hA₁_dc : IsDeltaClosed δ A₁)
    (hA₂_dc : IsDeltaClosed δ A₂) :
    IsDeltaClosed δ ((inl : B₁ → CanonicalAmalgam hA₁ hA₂ e) '' A₁) := by
  rw [← range_inl_inter_range_inr hA₁ hA₂ e]
  refine (isDeltaClosed_range_inl hA₁ hA₂ e hA₂_dc).inter
    (isDeltaClosed_range_inr hA₁ hA₂ e hA₁_dc) ?_
  rw [range_inl_inter_range_inr]
  exact hA₁.nonempty.image inl

end Basic

end CanonicalAmalgam

/-! ### Unions of $\delta$-Closed Supersets, Hyperbolicity, and Rational Distances -/

section MainTheorems

variable {B₁ B₂ : Type*} [MetricSpace B₁] [MetricSpace B₂]
variable {A₁ : Set B₁} {A₂ : Set B₂}
variable {hA₁ : IsGated A₁} {hA₂ : IsGated A₂} {e : A₁ ≃ᵢ A₂}

/-- If $A_1 \subseteq X_1 \subseteq B_1$ and $A_2 \subseteq X_2 \subseteq B_2$ are
$\delta$-closed, then the union $\mathrm{inl}(X_1) \cup \mathrm{inr}(X_2)$ is $\delta$-closed in
`CanonicalAmalgam hA₁ hA₂ e`. -/
theorem isDeltaClosed_union_in_canonicalAmalgam {δ : ℝ} {X₁ : Set B₁} {X₂ : Set B₂}
    (hAX₁ : A₁ ⊆ X₁) (hX₁ : IsDeltaClosed δ X₁)
    (hAX₂ : A₂ ⊆ X₂) (hX₂ : IsDeltaClosed δ X₂) :
    IsDeltaClosed δ ((CanonicalAmalgam.inl : B₁ → CanonicalAmalgam hA₁ hA₂ e) '' X₁ ∪
      CanonicalAmalgam.inr hA₁ hA₂ e '' X₂) := by
  let U : Set (CanonicalAmalgam hA₁ hA₂ e) :=
    CanonicalAmalgam.inl '' X₁ ∪ CanonicalAmalgam.inr hA₁ hA₂ e '' X₂
  have hgateL : ∀ x : B₁, IsGate U (CanonicalAmalgam.inl x)
      (CanonicalAmalgam.inl (gate X₁ hX₁.isGated x)) := by
    intro x
    refine ⟨Or.inl ⟨gate X₁ hX₁.isGated x, gate_mem X₁ hX₁.isGated x, rfl⟩, fun z hz ↦ ?_⟩
    rcases hz with ⟨x', hx', rfl⟩ | ⟨y', _, rfl⟩
    · simp only [CanonicalAmalgam.dist_inl_inl]
      exact dist_eq_dist_gate_add X₁ hX₁.isGated x hx'
    · simp only [CanonicalAmalgam.dist_inl_inr, CanonicalAmalgam.dist_inl_inl,
        CanonicalAmalgam.crossDist_eq_dist_add_left]
      linarith [dist_eq_dist_gate_add X₁ hX₁.isGated x
        (hAX₁ (e.symm ⟨gate A₂ hA₂ y', gate_mem A₂ hA₂ y'⟩).2)]
  have hgateR : ∀ y : B₂,
      IsGate U (CanonicalAmalgam.inr hA₁ hA₂ e y)
        (CanonicalAmalgam.inr hA₁ hA₂ e (gate X₂ hX₂.isGated y)) := by
    intro y
    refine ⟨Or.inr ⟨gate X₂ hX₂.isGated y, gate_mem X₂ hX₂.isGated y, rfl⟩, fun z hz ↦ ?_⟩
    rcases hz with ⟨x', _, rfl⟩ | ⟨y', hy', rfl⟩
    · simp only [CanonicalAmalgam.dist_inr_inl, CanonicalAmalgam.dist_inr_inr,
        CanonicalAmalgam.crossDist_eq_dist_add_right]
      have h2 := dist_eq_dist_gate_add X₂ hX₂.isGated y
        (hAX₂ (e ⟨gate A₁ hA₁ x', gate_mem A₁ hA₁ x'⟩).2)
      rw [dist_comm y (e ⟨gate A₁ hA₁ x', gate_mem A₁ hA₁ x'⟩).1,
        dist_comm (gate X₂ hX₂.isGated y) (e ⟨gate A₁ hA₁ x', gate_mem A₁ hA₁ x'⟩).1] at h2
      linarith
    · simp only [CanonicalAmalgam.dist_inr_inr]
      exact dist_eq_dist_gate_add X₂ hX₂.isGated y hy'
  have hcross_eq : ∀ (x : B₁) (y : B₂),
      dist (CanonicalAmalgam.inl x : CanonicalAmalgam hA₁ hA₂ e)
          (CanonicalAmalgam.inr hA₁ hA₂ e y) =
        dist (CanonicalAmalgam.inl x : CanonicalAmalgam hA₁ hA₂ e)
          (CanonicalAmalgam.inl (gate X₁ hX₁.isGated x)) +
        dist (CanonicalAmalgam.inl (gate X₁ hX₁.isGated x) : CanonicalAmalgam hA₁ hA₂ e)
          (CanonicalAmalgam.inr hA₁ hA₂ e (gate X₂ hX₂.isGated y)) +
        dist (CanonicalAmalgam.inr hA₁ hA₂ e (gate X₂ hX₂.isGated y))
          (CanonicalAmalgam.inr hA₁ hA₂ e y) := by
    intro x y
    let g := gate X₁ hX₁.isGated x; let h := gate X₂ hX₂.isGated y
    have h1 : CanonicalAmalgam.crossDist hA₁ hA₂ e x y =
        dist x g + CanonicalAmalgam.crossDist hA₁ hA₂ e g y := by
      rw [CanonicalAmalgam.crossDist_eq_dist_add_left, CanonicalAmalgam.crossDist_eq_dist_add_left]
      linarith [dist_eq_dist_gate_add X₁ hX₁.isGated x
        (hAX₁ (e.symm ⟨gate A₂ hA₂ y, gate_mem A₂ hA₂ y⟩).2)]
    have h2 : CanonicalAmalgam.crossDist hA₁ hA₂ e g y =
        CanonicalAmalgam.crossDist hA₁ hA₂ e g h + dist h y := by
      rw [CanonicalAmalgam.crossDist_eq_dist_add_right,
        CanonicalAmalgam.crossDist_eq_dist_add_right]
      have hgy := dist_eq_dist_gate_add X₂ hX₂.isGated y
        (hAX₂ (e ⟨gate A₁ hA₁ g, gate_mem A₁ hA₁ g⟩).2)
      rw [dist_comm y (e ⟨gate A₁ hA₁ g, gate_mem A₁ hA₁ g⟩).1, dist_comm y h,
        dist_comm h (e ⟨gate A₁ hA₁ g, gate_mem A₁ hA₁ g⟩).1] at hgy
      linarith
    simp only [CanonicalAmalgam.dist_inl_inr, CanonicalAmalgam.dist_inl_inl,
      CanonicalAmalgam.dist_inr_inr]
    linarith
  rw [isDeltaClosed_iff]
  refine ⟨⟨(hX₁.nonempty.image CanonicalAmalgam.inl).mono subset_union_left, fun z ↦ ?_⟩,
    fun p₁ p₂ g₁ g₂ _ _ hg₁ hg₂ hgt ↦ ?_⟩
  · cases z with
    | inl x => exact ⟨CanonicalAmalgam.inl (gate X₁ hX₁.isGated x), hgateL x⟩
    | inrRest y =>
      rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y.2]
      exact ⟨CanonicalAmalgam.inr hA₁ hA₂ e (gate X₂ hX₂.isGated y.1), hgateR y.1⟩
  · cases p₁ with
    | inl x₁ =>
      have heq₁ := hg₁.unique (hgateL x₁); subst heq₁
      cases p₂ with
      | inl x₂ =>
        have heq₂ := hg₂.unique (hgateL x₂); subst heq₂
        simp only [CanonicalAmalgam.dist_inl_inl] at hgt ⊢
        exact hX₁.dist_eq_of_gt_delta hgt
      | inrRest y₂ =>
        rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₂.2] at hg₂ ⊢
        have heq₂ := hg₂.unique (hgateR y₂.1); subst heq₂
        exact hcross_eq x₁ y₂.1
    | inrRest y₁ =>
      rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₁.2] at hg₁ ⊢
      have heq₁ := hg₁.unique (hgateR y₁.1); subst heq₁
      cases p₂ with
      | inl x₂ =>
        have heq₂ := hg₂.unique (hgateL x₂); subst heq₂
        have hc := hcross_eq x₂ y₁.1
        rw [dist_comm (CanonicalAmalgam.inl x₂) (CanonicalAmalgam.inr hA₁ hA₂ e y₁.1),
          dist_comm (CanonicalAmalgam.inl x₂) (CanonicalAmalgam.inl (gate X₁ hX₁.isGated x₂)),
          dist_comm (CanonicalAmalgam.inl (gate X₁ hX₁.isGated x₂))
            (CanonicalAmalgam.inr hA₁ hA₂ e (gate X₂ hX₂.isGated y₁.1)),
          dist_comm (CanonicalAmalgam.inr hA₁ hA₂ e (gate X₂ hX₂.isGated y₁.1))
            (CanonicalAmalgam.inr hA₁ hA₂ e y₁.1)] at hc
        linarith
      | inrRest y₂ =>
        rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₂.2] at hg₂ ⊢
        have heq₂ := hg₂.unique (hgateR y₂.1); subst heq₂
        simp only [CanonicalAmalgam.dist_inr_inr] at hgt ⊢
        exact hX₂.dist_eq_of_gt_delta hgt

private lemma four_point_symm_13 {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {a b c d : X}
    (h : dist a c + dist b d ≤ max (dist a b + dist c d) (dist a d + dist b c) + 2 * δ) :
    dist c a + dist b d ≤ max (dist c b + dist a d) (dist c d + dist b a) + 2 * δ := by
  rw [dist_comm c a, dist_comm c b, dist_comm b a, max_comm,
    add_comm (dist b c) (dist a d), add_comm (dist c d) (dist a b)]
  exact h

private lemma four_point_symm_24 {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {a b c d : X}
    (h : dist a c + dist b d ≤ max (dist a b + dist c d) (dist a d + dist b c) + 2 * δ) :
    dist a c + dist d b ≤ max (dist a d + dist c b) (dist a b + dist d c) + 2 * δ := by
  rw [dist_comm d b, dist_comm c b, dist_comm d c, max_comm]
  exact h

private lemma four_point_symm_pairs {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {a b c d : X}
    (h : dist a c + dist b d ≤ max (dist a b + dist c d) (dist a d + dist b c) + 2 * δ) :
    dist b d + dist a c ≤ max (dist b a + dist d c) (dist b c + dist a d) + 2 * δ := by
  rw [add_comm (dist b d), dist_comm b a, dist_comm d c, add_comm (dist b c) (dist a d)]
  exact h

private lemma four_point_three_left {δ : ℝ} (hB₁ : IsDeltaHyperbolic B₁ δ)
    (x₁ x₂ x₃ : B₁) (y : B₂) :
    dist (CanonicalAmalgam.inl x₁ : CanonicalAmalgam hA₁ hA₂ e) (CanonicalAmalgam.inl x₃) +
      dist (CanonicalAmalgam.inl x₂) (CanonicalAmalgam.inr hA₁ hA₂ e y) ≤
      max (dist (CanonicalAmalgam.inl x₁ : CanonicalAmalgam hA₁ hA₂ e) (CanonicalAmalgam.inl x₂) +
            dist (CanonicalAmalgam.inl x₃) (CanonicalAmalgam.inr hA₁ hA₂ e y))
          (dist (CanonicalAmalgam.inl x₁ : CanonicalAmalgam hA₁ hA₂ e)
              (CanonicalAmalgam.inr hA₁ hA₂ e y) +
            dist (CanonicalAmalgam.inl x₂ : CanonicalAmalgam hA₁ hA₂ e)
              (CanonicalAmalgam.inl x₃)) + 2 * δ := by
  simp only [CanonicalAmalgam.dist_inl_inl, CanonicalAmalgam.dist_inl_inr,
    CanonicalAmalgam.crossDist_eq_dist_add_left]
  let a := (e.symm ⟨gate A₂ hA₂ y, gate_mem A₂ hA₂ y⟩).1
  have hfp := hB₁.four_point x₁ x₂ x₃ a
  rcases max_choice (dist x₁ x₂ + dist x₃ a) (dist x₁ a + dist x₂ x₃) with hmax | hmax
  · rw [hmax] at hfp
    linarith [le_max_left (dist x₁ x₂ + (dist x₃ a + dist (gate A₂ hA₂ y) y))
      (dist x₁ a + dist (gate A₂ hA₂ y) y + dist x₂ x₃)]
  · rw [hmax] at hfp
    linarith [le_max_right (dist x₁ x₂ + (dist x₃ a + dist (gate A₂ hA₂ y) y))
      (dist x₁ a + dist (gate A₂ hA₂ y) y + dist x₂ x₃)]

private lemma four_point_two_opp {δ : ℝ} (hB₂ : IsDeltaHyperbolic B₂ δ)
    (x₁ x₃ : B₁) (y₂ y₄ : B₂) :
    dist (CanonicalAmalgam.inl x₁ : CanonicalAmalgam hA₁ hA₂ e) (CanonicalAmalgam.inl x₃) +
      dist (CanonicalAmalgam.inr hA₁ hA₂ e y₂) (CanonicalAmalgam.inr hA₁ hA₂ e y₄) ≤
      max (dist (CanonicalAmalgam.inl x₁ : CanonicalAmalgam hA₁ hA₂ e)
              (CanonicalAmalgam.inr hA₁ hA₂ e y₂) +
            dist (CanonicalAmalgam.inl x₃) (CanonicalAmalgam.inr hA₁ hA₂ e y₄))
          (dist (CanonicalAmalgam.inl x₁ : CanonicalAmalgam hA₁ hA₂ e)
              (CanonicalAmalgam.inr hA₁ hA₂ e y₄) +
            dist (CanonicalAmalgam.inr hA₁ hA₂ e y₂) (CanonicalAmalgam.inl x₃)) + 2 * δ := by
  simp only [CanonicalAmalgam.dist_inl_inl, CanonicalAmalgam.dist_inr_inr,
    CanonicalAmalgam.dist_inl_inr, CanonicalAmalgam.dist_inr_inl, CanonicalAmalgam.crossDist_def]
  let g₁ := gate A₁ hA₁ x₁; let g₃ := gate A₁ hA₁ x₃
  let b₁ := (e ⟨g₁, gate_mem A₁ hA₁ x₁⟩).1; let b₃ := (e ⟨g₃, gate_mem A₁ hA₁ x₃⟩).1
  let h₂ := gate A₂ hA₂ y₂; let h₄ := gate A₂ hA₂ y₄
  have hb₁₃ : dist b₁ b₃ = dist g₁ g₃ := by
    simpa only [Subtype.dist_eq] using e.dist_eq ⟨g₁, gate_mem A₁ hA₁ x₁⟩ ⟨g₃, gate_mem A₁ hA₁ x₃⟩
  have htx : dist x₁ x₃ ≤ dist x₁ g₁ + dist g₁ g₃ + dist g₃ x₃ := dist_triangle4 x₁ g₁ g₃ x₃
  have hty : dist y₂ y₄ ≤ dist y₂ h₂ + dist h₂ h₄ + dist h₄ y₄ := dist_triangle4 y₂ h₂ h₄ y₄
  have hfp := hB₂.four_point b₁ h₂ b₃ h₄
  rw [hb₁₃] at hfp; rw [dist_comm g₃ x₃] at htx; rw [dist_comm y₂ h₂] at hty
  rcases max_choice (dist b₁ h₂ + dist b₃ h₄) (dist b₁ h₄ + dist h₂ b₃) with hmax | hmax
  · rw [hmax] at hfp
    linarith [le_max_left
      (dist x₁ g₁ + dist b₁ h₂ + dist h₂ y₂ + (dist x₃ g₃ + dist b₃ h₄ + dist h₄ y₄))
      (dist x₁ g₁ + dist b₁ h₄ + dist h₄ y₄ + (dist x₃ g₃ + dist b₃ h₂ + dist h₂ y₂))]
  · rw [hmax, dist_comm h₂ b₃] at hfp
    linarith [le_max_right
      (dist x₁ g₁ + dist b₁ h₂ + dist h₂ y₂ + (dist x₃ g₃ + dist b₃ h₄ + dist h₄ y₄))
      (dist x₁ g₁ + dist b₁ h₄ + dist h₄ y₄ + (dist x₃ g₃ + dist b₃ h₂ + dist h₂ y₂))]

private lemma four_point_two_same {δ : ℝ} (hB₂ : IsDeltaHyperbolic B₂ δ)
    (hA₁_dc : IsDeltaClosed δ A₁) (hA₂_dc : IsDeltaClosed δ A₂)
    (x₁ x₂ : B₁) (y₃ y₄ : B₂) :
    dist (CanonicalAmalgam.inl x₁ : CanonicalAmalgam hA₁ hA₂ e)
        (CanonicalAmalgam.inr hA₁ hA₂ e y₃) +
      dist (CanonicalAmalgam.inl x₂) (CanonicalAmalgam.inr hA₁ hA₂ e y₄) ≤
      max (dist (CanonicalAmalgam.inl x₁ : CanonicalAmalgam hA₁ hA₂ e) (CanonicalAmalgam.inl x₂) +
            dist (CanonicalAmalgam.inr hA₁ hA₂ e y₃) (CanonicalAmalgam.inr hA₁ hA₂ e y₄))
          (dist (CanonicalAmalgam.inl x₁ : CanonicalAmalgam hA₁ hA₂ e)
              (CanonicalAmalgam.inr hA₁ hA₂ e y₄) +
            dist (CanonicalAmalgam.inl x₂) (CanonicalAmalgam.inr hA₁ hA₂ e y₃)) + 2 * δ := by
  simp only [CanonicalAmalgam.dist_inl_inl, CanonicalAmalgam.dist_inr_inr,
    CanonicalAmalgam.dist_inl_inr, CanonicalAmalgam.crossDist_def]
  let g₁ := gate A₁ hA₁ x₁; let g₂ := gate A₁ hA₁ x₂
  let b₁ := (e ⟨g₁, gate_mem A₁ hA₁ x₁⟩).1; let b₂ := (e ⟨g₂, gate_mem A₁ hA₁ x₂⟩).1
  let h₃ := gate A₂ hA₂ y₃; let h₄ := gate A₂ hA₂ y₄
  have hb₁₂ : dist b₁ b₂ = dist g₁ g₂ := by
    simpa only [Subtype.dist_eq] using e.dist_eq ⟨g₁, gate_mem A₁ hA₁ x₁⟩ ⟨g₂, gate_mem A₁ hA₁ x₂⟩
  have hmR := le_max_right (dist x₁ x₂ + dist y₃ y₄)
    (dist x₁ g₁ + dist b₁ h₄ + dist h₄ y₄ + (dist x₂ g₂ + dist b₂ h₃ + dist h₃ y₃))
  by_cases hg : dist g₁ g₂ ≤ δ
  · have ht1 := dist_triangle b₁ b₂ h₃; have ht2 := dist_triangle b₂ b₁ h₄
    rw [dist_comm b₂ b₁] at ht2; linarith
  · by_cases hh : dist h₃ h₄ ≤ δ
    · have ht1 := dist_triangle b₁ h₄ h₃; have ht2 := dist_triangle b₂ h₃ h₄
      rw [dist_comm h₄ h₃] at ht1; linarith
    · have hx := hA₁_dc.dist_eq_of_isGate (isGate_gate A₁ hA₁ x₁) (isGate_gate A₁ hA₁ x₂)
        (not_le.mp hg)
      have hy := hA₂_dc.dist_eq_of_isGate (isGate_gate A₂ hA₂ y₃) (isGate_gate A₂ hA₂ y₄)
        (not_le.mp hh)
      rw [dist_comm g₂ x₂] at hx; rw [dist_comm y₃ h₃] at hy
      have hfp := hB₂.four_point b₁ b₂ h₃ h₄
      have hmL := le_max_left (dist x₁ x₂ + dist y₃ y₄)
        (dist x₁ g₁ + dist b₁ h₄ + dist h₄ y₄ + (dist x₂ g₂ + dist b₂ h₃ + dist h₃ y₃))
      rcases max_choice (dist b₁ b₂ + dist h₃ h₄) (dist b₁ h₄ + dist b₂ h₃) with hmax | hmax <;>
        (rw [hmax] at hfp; linarith)

/-- Preservation of Gromov $\delta$-hyperbolicity under canonical amalgamation: if $B_1$ and $B_2$
are Gromov $\delta$-hyperbolic and $A_1 \subseteq B_1$, $A_2 \subseteq B_2$ are $\delta$-closed,
then `CanonicalAmalgam hA₁ hA₂ e` is Gromov $\delta$-hyperbolic. -/
theorem isDeltaHyperbolic_canonicalAmalgam {δ : ℝ}
    (hB₁ : IsDeltaHyperbolic B₁ δ) (hB₂ : IsDeltaHyperbolic B₂ δ)
    (hA₁_dc : IsDeltaClosed δ A₁) (hA₂_dc : IsDeltaClosed δ A₂) :
    IsDeltaHyperbolic (CanonicalAmalgam hA₁ hA₂ e) δ := by
  have hswap : ∀ p₁ p₂ p₃ p₄ : CanonicalAmalgam hA₁ hA₂ e,
      dist (CanonicalAmalgam.swap hA₁ hA₂ e p₁) (CanonicalAmalgam.swap hA₁ hA₂ e p₃) +
        dist (CanonicalAmalgam.swap hA₁ hA₂ e p₂) (CanonicalAmalgam.swap hA₁ hA₂ e p₄) ≤
        max (dist (CanonicalAmalgam.swap hA₁ hA₂ e p₁) (CanonicalAmalgam.swap hA₁ hA₂ e p₂) +
              dist (CanonicalAmalgam.swap hA₁ hA₂ e p₃) (CanonicalAmalgam.swap hA₁ hA₂ e p₄))
            (dist (CanonicalAmalgam.swap hA₁ hA₂ e p₁) (CanonicalAmalgam.swap hA₁ hA₂ e p₄) +
              dist (CanonicalAmalgam.swap hA₁ hA₂ e p₂) (CanonicalAmalgam.swap hA₁ hA₂ e p₃)) +
          2 * δ →
      dist p₁ p₃ + dist p₂ p₄ ≤ max (dist p₁ p₂ + dist p₃ p₄) (dist p₁ p₄ + dist p₂ p₃) + 2 * δ :=
    fun _ _ _ _ h ↦ by simpa only [(CanonicalAmalgam.swap hA₁ hA₂ e).dist_eq] using h
  rw [isDeltaHyperbolic_iff_four_point]
  refine ⟨hB₁.nonneg, fun p₁ p₂ p₃ p₄ ↦ ?_⟩
  cases p₁ with
  | inl x₁ =>
    cases p₂ with
    | inl x₂ =>
      cases p₃ with
      | inl x₃ =>
        cases p₄ with
        | inl x₄ =>
          simpa only [CanonicalAmalgam.dist_inl_inl] using hB₁.four_point x₁ x₂ x₃ x₄
        | inrRest y₄ =>
          rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₄.2]
          exact four_point_three_left hB₁ x₁ x₂ x₃ y₄.1
      | inrRest y₃ =>
        rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₃.2]
        cases p₄ with
        | inl x₄ =>
          exact four_point_symm_pairs (four_point_three_left hB₁ x₂ x₁ x₄ y₃.1)
        | inrRest y₄ =>
          rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₄.2]
          exact four_point_two_same hB₂ hA₁_dc hA₂_dc x₁ x₂ y₃.1 y₄.1
    | inrRest y₂ =>
      rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₂.2]
      cases p₃ with
      | inl x₃ =>
        cases p₄ with
        | inl x₄ =>
          exact four_point_symm_24 (four_point_three_left hB₁ x₁ x₄ x₃ y₂.1)
        | inrRest y₄ =>
          rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₄.2]
          exact four_point_two_opp hB₂ x₁ x₃ y₂.1 y₄.1
      | inrRest y₃ =>
        rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₃.2]
        cases p₄ with
        | inl x₄ =>
          exact four_point_symm_24 (four_point_two_same hB₂ hA₁_dc hA₂_dc x₁ x₄ y₃.1 y₂.1)
        | inrRest y₄ =>
          rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₄.2]
          apply hswap; simp only [CanonicalAmalgam.swap_inl, CanonicalAmalgam.swap_inr]
          exact four_point_symm_13 (four_point_symm_pairs
            (four_point_three_left (hA₁ := hA₂) (hA₂ := hA₁) (e := e.symm)
              hB₂ y₂.1 y₃.1 y₄.1 x₁))
  | inrRest y₁ =>
    rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₁.2]
    cases p₂ with
    | inl x₂ =>
      cases p₃ with
      | inl x₃ =>
        cases p₄ with
        | inl x₄ =>
          exact four_point_symm_13 (four_point_symm_pairs
            (four_point_three_left hB₁ x₂ x₃ x₄ y₁.1))
        | inrRest y₄ =>
          rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₄.2]
          exact four_point_symm_13 (four_point_two_same hB₂ hA₁_dc hA₂_dc x₃ x₂ y₁.1 y₄.1)
      | inrRest y₃ =>
        rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₃.2]
        cases p₄ with
        | inl x₄ =>
          exact four_point_symm_pairs (four_point_two_opp hB₂ x₂ x₄ y₁.1 y₃.1)
        | inrRest y₄ =>
          rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₄.2]
          apply hswap; simp only [CanonicalAmalgam.swap_inl, CanonicalAmalgam.swap_inr]
          exact four_point_symm_24
            (four_point_three_left (hA₁ := hA₂) (hA₂ := hA₁) (e := e.symm)
              hB₂ y₁.1 y₄.1 y₃.1 x₂)
    | inrRest y₂ =>
      rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₂.2]
      cases p₃ with
      | inl x₃ =>
        cases p₄ with
        | inl x₄ =>
          exact four_point_symm_24 (four_point_symm_13
            (four_point_two_same hB₂ hA₁_dc hA₂_dc x₃ x₄ y₁.1 y₂.1))
        | inrRest y₄ =>
          rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₄.2]
          apply hswap; simp only [CanonicalAmalgam.swap_inl, CanonicalAmalgam.swap_inr]
          exact four_point_symm_pairs
            (four_point_three_left (hA₁ := hA₂) (hA₂ := hA₁) (e := e.symm)
              hB₂ y₂.1 y₁.1 y₄.1 x₃)
      | inrRest y₃ =>
        rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₃.2]
        cases p₄ with
        | inl x₄ =>
          apply hswap; simp only [CanonicalAmalgam.swap_inl, CanonicalAmalgam.swap_inr]
          exact four_point_three_left (hA₁ := hA₂) (hA₂ := hA₁) (e := e.symm)
            hB₂ y₁.1 y₂.1 y₃.1 x₄
        | inrRest y₄ =>
          rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₄.2]
          simpa only [CanonicalAmalgam.dist_inr_inr] using hB₂.four_point y₁.1 y₂.1 y₃.1 y₄.1

/-- Rational-distance permanence: if all distances in $B_1$ and $B_2$ are rational, then all
distances in `CanonicalAmalgam hA₁ hA₂ e` are rational. -/
theorem exists_rat_dist_canonicalAmalgam
    (hQ₁ : ∀ x₁ x₂ : B₁, ∃ q : ℚ, dist x₁ x₂ = (q : ℝ))
    (hQ₂ : ∀ y₁ y₂ : B₂, ∃ q : ℚ, dist y₁ y₂ = (q : ℝ))
    (p q : CanonicalAmalgam hA₁ hA₂ e) : ∃ r : ℚ, dist p q = (r : ℝ) := by
  have hcross : ∀ (x : B₁) (y : B₂), ∃ r : ℚ, CanonicalAmalgam.crossDist hA₁ hA₂ e x y = r := by
    intro x y
    obtain ⟨r₁, hr₁⟩ := hQ₁ x (gate A₁ hA₁ x)
    obtain ⟨r₂, hr₂⟩ := hQ₂ (e ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩).1 (gate A₂ hA₂ y)
    obtain ⟨r₃, hr₃⟩ := hQ₂ (gate A₂ hA₂ y) y
    exact ⟨r₁ + r₂ + r₃, by rw [CanonicalAmalgam.crossDist_def, hr₁, hr₂, hr₃]; push_cast; ring⟩
  cases p with
  | inl x₁ =>
    cases q with
    | inl x₂ => exact hQ₁ x₁ x₂
    | inrRest y₂ =>
      rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₂.2, CanonicalAmalgam.dist_inl_inr]
      exact hcross x₁ y₂.1
  | inrRest y₁ =>
    cases q with
    | inl x₂ =>
      rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₁.2, CanonicalAmalgam.dist_inr_inl]
      exact hcross x₂ y₁.1
    | inrRest y₂ =>
      rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₁.2,
        ← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₂.2, CanonicalAmalgam.dist_inr_inr]
      exact hQ₂ y₁.1 y₂.1

end MainTheorems

/-! ### Concrete Nontrivial Amalgam Witness -/

section Witness

/-- Concrete canonical amalgam of two copies of $\mathbb{R}$ glued along the $0$-closed unit
interval $[0, 1]$ via the identity isometry. -/
abbrev realUnitAmalgam :=
  CanonicalAmalgam (isDeltaClosed_Icc_real (a := (0 : ℝ)) (b := 1) (δ := 0)
      (by norm_num) le_rfl).isGated
    (isDeltaClosed_Icc_real (a := (0 : ℝ)) (b := 1) (δ := 0) (by norm_num) le_rfl).isGated
    (IsometryEquiv.refl (Set.Icc (0 : ℝ) 1))

/-- The canonical amalgam of two real lines along $[0, 1]$ is Gromov $0$-hyperbolic. -/
theorem isDeltaHyperbolic_realUnitAmalgam_zero : IsDeltaHyperbolic realUnitAmalgam 0 :=
  isDeltaHyperbolic_canonicalAmalgam isDeltaHyperbolic_real_zero isDeltaHyperbolic_real_zero
    (isDeltaClosed_Icc_real (by norm_num) le_rfl) (isDeltaClosed_Icc_real (by norm_num) le_rfl)

/-- In `realUnitAmalgam`, the two copies of $2 \notin [0, 1]$ lie at distance $2$,
witnessing nontriviality of the amalgam. -/
theorem dist_realUnitAmalgam_two_two :
    dist (CanonicalAmalgam.inl (2 : ℝ) : realUnitAmalgam)
      (CanonicalAmalgam.inr _ _ _ (2 : ℝ)) = 2 := by
  have hIcc := (isDeltaClosed_Icc_real (a := (0 : ℝ)) (b := 1) (δ := 0)
    (by norm_num) le_rfl).isGated
  have hg2 : gate (Set.Icc (0 : ℝ) 1) hIcc 2 = 1 :=
    gate_eq_of_isGate hIcc ⟨⟨by norm_num, le_rfl⟩, fun y hy ↦ by
      simp only [Real.dist_eq, abs_of_pos (sub_pos.mpr (hy.2.trans_lt (by norm_num : (1 : ℝ) < 2))),
        abs_of_pos (by norm_num : (0 : ℝ) < 2 - 1), abs_of_nonneg (sub_nonneg.mpr hy.2)]; ring⟩
  rw [CanonicalAmalgam.dist_inl_inr, CanonicalAmalgam.crossDist_def]
  simp only [hg2]
  change dist (2 : ℝ) 1 + dist (1 : ℝ) 1 + dist (1 : ℝ) 2 = 2
  norm_num [Real.dist_eq]

end Witness

end Papers.arxiv_2502_14813
