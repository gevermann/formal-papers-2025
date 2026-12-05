module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Troy Butler, John Jakeman, Michael Pilosov, Scott Walsh, and Timothy Wildey, "Optimal
Experimental Design Criteria for Data-Consistent Inversion", arXiv:2506.12157 (v1),
https://arxiv.org/abs/2506.12157v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2506_12157.ScalingSkewness
public import Papers.arxiv_2506_12157.SkewnessUpdate
public import Papers.arxiv_2506_12157.DCI

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max

/-!
# OED Problem Formulation and Greedy OED Algorithm (`alg:greedy`)

Formalizes Sections 6–7 of Butler, Jakeman, Pilosov, Walsh, and Wildey (`arXiv:2506.12157v1`)
on top of `ScalingSkewness`, `SkewnessUpdate`, and `DCI`:

* OED formulation (`def:oed`, `eq:qopt`, `eq:utility`): `IsOED`, `exists_isOED_of_finset`,
  `exists_isOED_of_finite`, `scalingUtility`, `skewnessUtility`, equivalence to minimizing
  `expectedScalingEffect` and `expectedSkewness`, and degeneracy when `rank < m` a.e.
* Greedy OED algorithm (`alg:greedy`): `liftQoI`, `greedyDesignSpace`, `greedyQoISpace`,
  `GreedyResult`, `greedyOED`, optimality invariants (`greedyOED_first_isOED`,
  `greedyOED_step_isOED`), stopping guarantee (`greedyOED_stop_spec`), and redundancy exclusion
  (`skewnessUtility_eq_zero_of_duplicate`, `greedyOED_step_distinct_eval`).

Concrete end-to-end witnesses live in `Papers.arxiv_2506_12157.OEDWitnesses`.
-/

public section

namespace Papers.arxiv_2506_12157

open MeasureTheory Set
open scoped Matrix RealInnerProductSpace ENNReal

/-! ### 1. OED Problem Formulation (`def:oed`, `eq:qopt`, `eq:utility`) -/

section OEDFormulation

/-- An experimental design `Qopt ∈ Qspace` is optimal (`def:oed`, Eq. `eq:qopt`) for utility
`U : α → ℝ≥0∞` when it maximizes `U` over `Qspace`. -/
def IsOED {α : Type*} (Qspace : Set α) (U : α → ℝ≥0∞) (Qopt : α) : Prop :=
  Qopt ∈ Qspace ∧ ∀ Q ∈ Qspace, U Q ≤ U Qopt

/-- Definitional expansion of `IsOED`. -/
theorem isOED_def {α : Type*} :
    (IsOED : Set α → (α → ℝ≥0∞) → α → Prop) =
      fun Qspace U Qopt ↦ Qopt ∈ Qspace ∧ ∀ Q ∈ Qspace, U Q ≤ U Qopt := by rfl

/-- Characterization of `IsOED`. -/
@[simp] theorem isOED_iff {α : Type*} (Qspace : Set α) (U : α → ℝ≥0∞) (Qopt : α) :
    IsOED Qspace U Qopt ↔ Qopt ∈ Qspace ∧ ∀ Q ∈ Qspace, U Q ≤ U Qopt := by rfl

theorem IsOED.mem {α : Type*} {Qspace : Set α} {U : α → ℝ≥0∞} {Qopt : α}
    (h : IsOED Qspace U Qopt) : Qopt ∈ Qspace := h.1

theorem IsOED.le {α : Type*} {Qspace : Set α} {U : α → ℝ≥0∞} {Qopt : α}
    (h : IsOED Qspace U Qopt) {Q : α} (hQ : Q ∈ Qspace) : U Q ≤ U Qopt := h.2 Q hQ

/-- Any nonempty finite design set `S : Finset α` admits an optimal design for any `U`. -/
theorem exists_isOED_of_finset {α : Type*} (S : Finset α) (hS : S.Nonempty) (U : α → ℝ≥0∞) :
    ∃ Qopt, IsOED (S : Set α) U Qopt := by
  obtain ⟨Qopt, hmem, hmax⟩ := Finset.exists_max_image S U hS
  exact ⟨Qopt, hmem, fun Q hQ ↦ hmax Q hQ⟩

/-- Any nonempty finite design space `Qspace : Set α` admits an optimal design for any `U`. -/
theorem exists_isOED_of_finite {α : Type*} {Qspace : Set α} (hfin : Qspace.Finite)
    (hne : Qspace.Nonempty) (U : α → ℝ≥0∞) : ∃ Qopt, IsOED Qspace U Qopt := by
  obtain ⟨Qopt, hmem, hmax⟩ := exists_isOED_of_finset hfin.toFinset (by simpa using hne) U
  exact ⟨Qopt, by simpa using hmem, fun Q hQ ↦ hmax Q (by simpa using hQ)⟩

/-- Scaling utility (`eq:utility`): `U(Q) = ESE⁻¹(Q)`. -/
noncomputable def scalingUtility {m n : ℕ} (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ))
    (Q : (Fin n → ℝ) → (Fin m → ℝ)) : ℝ≥0∞ :=
  (expectedScalingEffect μ Λ Q)⁻¹

/-- Definitional expansion of `scalingUtility`. -/
theorem scalingUtility_def {m n : ℕ} :
    (scalingUtility : Measure (Fin n → ℝ) → Set (Fin n → ℝ) →
      ((Fin n → ℝ) → (Fin m → ℝ)) → ℝ≥0∞) =
      fun μ Λ Q ↦ (expectedScalingEffect μ Λ Q)⁻¹ := by rfl

theorem scalingUtility_eq_inv {m n : ℕ} (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ))
    (Q : (Fin n → ℝ) → (Fin m → ℝ)) :
    scalingUtility μ Λ Q = (expectedScalingEffect μ Λ Q)⁻¹ := by rfl

/-- Explicit integral formula for `scalingUtility μ Λ Q`. -/
theorem scalingUtility_eq {m n : ℕ} (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ))
    (Q : (Fin n → ℝ) → (Fin m → ℝ)) :
    scalingUtility μ Λ Q = (μ Λ)⁻¹ * ∫⁻ x in Λ, (qoiLocalScaling Q x)⁻¹ ∂μ :=
  expectedScalingEffect_inv μ Λ Q

/-- Skewness utility (`eq:utility`): `U(Q) = ESK⁻¹(Q)`. -/
noncomputable def skewnessUtility {m n : ℕ} (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ))
    (Q : (Fin n → ℝ) → (Fin m → ℝ)) : ℝ≥0∞ :=
  (expectedSkewness μ Λ Q)⁻¹

/-- Definitional expansion of `skewnessUtility`. -/
theorem skewnessUtility_def {m n : ℕ} :
    (skewnessUtility : Measure (Fin n → ℝ) → Set (Fin n → ℝ) →
      ((Fin n → ℝ) → (Fin m → ℝ)) → ℝ≥0∞) =
      fun μ Λ Q ↦ (expectedSkewness μ Λ Q)⁻¹ := by rfl

theorem skewnessUtility_eq_inv {m n : ℕ} (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ))
    (Q : (Fin n → ℝ) → (Fin m → ℝ)) :
    skewnessUtility μ Λ Q = (expectedSkewness μ Λ Q)⁻¹ := by rfl

/-- Explicit integral formula for `skewnessUtility μ Λ Q`. -/
theorem skewnessUtility_eq {m n : ℕ} (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ))
    (Q : (Fin n → ℝ) → (Fin m → ℝ)) :
    skewnessUtility μ Λ Q = (μ Λ)⁻¹ * ∫⁻ x in Λ, (qoiLocalSkewness Q x)⁻¹ ∂μ :=
  expectedSkewness_inv μ Λ Q

/-- Maximizing `fun Q ↦ (f Q)⁻¹` over `Qspace` is equivalent to minimizing `f` over `Qspace`. -/
theorem isOED_inv_iff {α : Type*} (Qspace : Set α) (f : α → ℝ≥0∞) (Qopt : α) :
    IsOED Qspace (fun Q ↦ (f Q)⁻¹) Qopt ↔ Qopt ∈ Qspace ∧ ∀ Q ∈ Qspace, f Qopt ≤ f Q := by
  simp only [isOED_iff, ENNReal.inv_le_inv]

/-- Maximizing `scalingUtility` is equivalent to minimizing `expectedScalingEffect`. -/
theorem isOED_scalingUtility_iff {m n : ℕ} (Qspace : Set ((Fin n → ℝ) → (Fin m → ℝ)))
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Qopt : (Fin n → ℝ) → (Fin m → ℝ)) :
    IsOED Qspace (scalingUtility μ Λ) Qopt ↔
      Qopt ∈ Qspace ∧ ∀ Q ∈ Qspace, expectedScalingEffect μ Λ Qopt ≤ expectedScalingEffect μ Λ Q :=
  isOED_inv_iff Qspace (expectedScalingEffect μ Λ) Qopt

/-- Maximizing `skewnessUtility` is equivalent to minimizing `expectedSkewness`. -/
theorem isOED_skewnessUtility_iff {m n : ℕ} (Qspace : Set ((Fin n → ℝ) → (Fin m → ℝ)))
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Qopt : (Fin n → ℝ) → (Fin m → ℝ)) :
    IsOED Qspace (skewnessUtility μ Λ) Qopt ↔
      Qopt ∈ Qspace ∧ ∀ Q ∈ Qspace, expectedSkewness μ Λ Qopt ≤ expectedSkewness μ Λ Q :=
  isOED_inv_iff Qspace (expectedSkewness μ Λ) Qopt

/-- If `(qoiJacobian Q x).rank < m` a.e. on `Λ`, then `scalingUtility μ Λ Q = 0`. -/
theorem scalingUtility_eq_zero_of_ae_rank_lt {m n : ℕ} (μ : Measure (Fin n → ℝ))
    (Λ : Set (Fin n → ℝ)) (Q : (Fin n → ℝ) → (Fin m → ℝ))
    (hrank : ∀ᵐ x ∂(μ.restrict Λ), (qoiJacobian Q x).rank < m) :
    scalingUtility μ Λ Q = 0 := by
  have h0 : ∀ᵐ x ∂(μ.restrict Λ), (qoiLocalScaling Q x)⁻¹ = 0 := by
    filter_upwards [hrank] with x hx
    rw [qoiLocalScaling_def, (localScalingEffect_eq_top_iff _).mpr hx, ENNReal.inv_top]
  rw [scalingUtility_eq, lintegral_congr_ae h0, lintegral_zero, mul_zero]

/-- If `(qoiJacobian Q x).rank < m` a.e. on `Λ`, then `skewnessUtility μ Λ Q = 0`. -/
theorem skewnessUtility_eq_zero_of_ae_rank_lt {m n : ℕ} (μ : Measure (Fin n → ℝ))
    (Λ : Set (Fin n → ℝ)) (Q : (Fin n → ℝ) → (Fin m → ℝ))
    (hrank : ∀ᵐ x ∂(μ.restrict Λ), (qoiJacobian Q x).rank < m) :
    skewnessUtility μ Λ Q = 0 := by
  have h0 : ∀ᵐ x ∂(μ.restrict Λ), (qoiLocalSkewness Q x)⁻¹ = 0 := by
    filter_upwards [hrank] with x hx
    rw [qoiLocalSkewness_def, (localSkewness_eq_top_iff _).mpr hx, ENNReal.inv_top]
  rw [skewnessUtility_eq, lintegral_congr_ae h0, lintegral_zero, mul_zero]

end OEDFormulation

/-! ### 2. Greedy OED Algorithm (`alg:greedy`) -/

section GreedyAlgorithm

/-- Assemble a vector of `d` scalar candidate observables into a map `(Fin n → ℝ) → (Fin d → ℝ)`. -/
def liftQoI {α : Type*} {d n : ℕ} (eval : α → (Fin n → ℝ) → ℝ) (xs : Fin d → α) :
    (Fin n → ℝ) → (Fin d → ℝ) :=
  fun x i ↦ eval (xs i) x

/-- Definitional expansion of `liftQoI`. -/
theorem liftQoI_def {α : Type*} {d n : ℕ} (eval : α → (Fin n → ℝ) → ℝ) :
    (liftQoI eval : (Fin d → α) → (Fin n → ℝ) → (Fin d → ℝ)) =
      fun xs x i ↦ eval (xs i) x := by rfl

@[simp] theorem liftQoI_apply {α : Type*} {d n : ℕ} (eval : α → (Fin n → ℝ) → ℝ)
    (xs : Fin d → α) (x : Fin n → ℝ) (i : Fin d) :
    liftQoI eval xs x i = eval (xs i) x := by rfl

/-- Candidate parameter tuples extending `prefixSel` by one element of `Q1`. -/
def greedyDesignSpace {α : Type*} {d : ℕ} (Q1 : Set α) (prefixSel : Fin d → α) :
    Set (Fin (d + 1) → α) :=
  (fun q ↦ Fin.snoc prefixSel q) '' Q1

/-- Definitional expansion of `greedyDesignSpace`. -/
theorem greedyDesignSpace_def {α : Type*} {d : ℕ} (Q1 : Set α) (prefixSel : Fin d → α) :
    greedyDesignSpace Q1 prefixSel = (fun q ↦ Fin.snoc prefixSel q) '' Q1 := by rfl

@[simp] theorem mem_greedyDesignSpace_iff {α : Type*} {d : ℕ} (Q1 : Set α)
    (prefixSel : Fin d → α) (xs : Fin (d + 1) → α) :
    xs ∈ greedyDesignSpace Q1 prefixSel ↔ ∃ q ∈ Q1, Fin.snoc prefixSel q = xs := Iff.rfl

/-- Candidate QoI space `Qspace^{(d+1)}` (`alg:greedy`) extending `prefixSel` over `Q1`. -/
def greedyQoISpace {α : Type*} {d n : ℕ} (eval : α → (Fin n → ℝ) → ℝ) (Q1 : Set α)
    (prefixSel : Fin d → α) : Set ((Fin n → ℝ) → (Fin (d + 1) → ℝ)) :=
  liftQoI eval '' greedyDesignSpace Q1 prefixSel

/-- Definitional expansion of `greedyQoISpace`. -/
theorem greedyQoISpace_def {α : Type*} {d n : ℕ} (eval : α → (Fin n → ℝ) → ℝ) (Q1 : Set α)
    (prefixSel : Fin d → α) :
    greedyQoISpace eval Q1 prefixSel = liftQoI eval '' greedyDesignSpace Q1 prefixSel := by rfl

@[simp] theorem mem_greedyQoISpace_iff {α : Type*} {d n : ℕ} (eval : α → (Fin n → ℝ) → ℝ)
    (Q1 : Set α) (prefixSel : Fin d → α) (Q : (Fin n → ℝ) → (Fin (d + 1) → ℝ)) :
    Q ∈ greedyQoISpace eval Q1 prefixSel ↔ ∃ q ∈ Q1, liftQoI eval (Fin.snoc prefixSel q) = Q := by
  simp only [greedyQoISpace_def, mem_image, mem_greedyDesignSpace_iff]
  exact ⟨fun ⟨xs, ⟨q, hq, hsnoc⟩, heq⟩ ↦ ⟨q, hq, hsnoc ▸ heq⟩,
    fun ⟨q, hq, heq⟩ ↦ ⟨Fin.snoc prefixSel q, ⟨q, hq, rfl⟩, heq⟩⟩

/-- Result of running the greedy OED algorithm (`alg:greedy`). -/
structure GreedyResult (α : Type*) where
  /-- Final dimension of the selected QoI map (`1 ≤ dim ≤ m`). -/
  dim : ℕ
  /-- Selected candidate components `q_0, ..., q_{dim - 1}`. -/
  selection : Fin dim → α
  /-- `true` when stopped early because `ESK⁻¹(Q) < tol` at `dim < m`. -/
  stoppedByTol : Bool

private noncomputable def argmaxFinset {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℝ≥0∞) : α :=
  (Finset.exists_max_image S f hS).choose

private lemma argmaxFinset_mem {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ≥0∞) :
    argmaxFinset S hS f ∈ S :=
  (Finset.exists_max_image S f hS).choose_spec.1

private lemma le_argmaxFinset {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ≥0∞)
    {x : α} (hx : x ∈ S) : f x ≤ f (argmaxFinset S hS f) :=
  (Finset.exists_max_image S f hS).choose_spec.2 x hx

private noncomputable def greedyLoop {α : Type*} {n : ℕ} (m : ℕ) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) :
    (d : ℕ) → (Fin d → α) → GreedyResult α
  | d, xs =>
    let qBest := argmaxFinset Q1 hQ1 fun q ↦ skewnessUtility μ Λ (liftQoI eval (Fin.snoc xs q))
    let next := Fin.snoc xs qBest
    by
      classical
      exact if h : d + 1 < m ∧ tol ≤ skewnessUtility μ Λ (liftQoI eval next) then
        greedyLoop m tol μ Λ Q1 hQ1 eval (d + 1) next
      else
        { dim := d + 1, selection := next, stoppedByTol := decide (d + 1 < m) }
termination_by d => m - d
decreasing_by omega

private noncomputable def greedyInit {α : Type*} {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty) (eval : α → (Fin n → ℝ) → ℝ) :
    α :=
  argmaxFinset Q1 hQ1 fun q ↦ scalingUtility μ Λ (liftQoI eval ![q])

private lemma greedyInit_vec_mem {α : Type*} {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty) (eval : α → (Fin n → ℝ) → ℝ) :
    ∀ i : Fin 1, ![greedyInit μ Λ Q1 hQ1 eval] i ∈ Q1 := fun i ↦ by
  fin_cases i; exact argmaxFinset_mem Q1 hQ1 _

private lemma fin_snoc_comp_castLE {α : Type*} {d : ℕ} (xs : Fin d → α) (q : α)
    (hd : d ≤ d + 1) : (Fin.snoc (α := fun _ ↦ α) xs q) ∘ Fin.castLE hd = xs := by
  ext i; exact Fin.snoc_castSucc (α := fun _ ↦ α) q xs i

/-- Greedy OED algorithm (`alg:greedy`, `OED-SVD-main.tex:1147–1161`).
Selects the first scalar observable maximizing `scalingUtility`, then iteratively appends scalar
components maximizing `skewnessUtility` until reaching dimension `m` or failing `tol ≤ ESK⁻¹`. -/
noncomputable def greedyOED {α : Type*} {n : ℕ} (m : ℕ) (_hm : 1 ≤ m) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) : GreedyResult α :=
  let q₀ := greedyInit μ Λ Q1 hQ1 eval
  if m ≤ 1 then
    { dim := 1, selection := ![q₀], stoppedByTol := false }
  else
    greedyLoop m tol μ Λ Q1 hQ1 eval 1 ![q₀]

private lemma argmax_greedyQoISpace_isOED {α : Type*} {d n : ℕ}
    (U : ((Fin n → ℝ) → (Fin (d + 1) → ℝ)) → ℝ≥0∞) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) (prefixSel : Fin d → α) :
    IsOED (greedyQoISpace eval (Q1 : Set α) prefixSel) U
      (liftQoI eval (Fin.snoc prefixSel
        (argmaxFinset Q1 hQ1 fun q ↦ U (liftQoI eval (Fin.snoc prefixSel q))))) := by
  rw [isOED_iff, mem_greedyQoISpace_iff]
  refine ⟨⟨_, argmaxFinset_mem Q1 hQ1 _, rfl⟩, fun Q hQ ↦ ?_⟩
  obtain ⟨q, hq, rfl⟩ := (mem_greedyQoISpace_iff eval (Q1 : Set α) prefixSel Q).mp hQ
  exact le_argmaxFinset Q1 hQ1 (fun q ↦ U (liftQoI eval (Fin.snoc prefixSel q))) hq

private lemma greedyOED_of_le_one {α : Type*} {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) (hm1 : m ≤ 1) :
    greedyOED m hm tol μ Λ Q1 hQ1 eval =
      { dim := 1, selection := ![greedyInit μ Λ Q1 hQ1 eval], stoppedByTol := false } := by
  rw [greedyOED, ite_eq_left_iff.mpr fun h ↦ absurd hm1 h]

private lemma greedyOED_of_one_lt {α : Type*} {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) (h1m : 1 < m) :
    greedyOED m hm tol μ Λ Q1 hQ1 eval =
      greedyLoop m tol μ Λ Q1 hQ1 eval 1 ![greedyInit μ Λ Q1 hQ1 eval] := by
  rw [greedyOED, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h1m)]

private def GreedyInvariant {α : Type*} {n : ℕ} (m : ℕ) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α)
    (eval : α → (Fin n → ℝ) → ℝ) (d : ℕ) (xs : Fin d → α) (res : GreedyResult α) : Prop :=
  d + 1 ≤ res.dim ∧ res.dim ≤ m ∧
  res.stoppedByTol = decide (res.dim < m) ∧
  (∀ i : Fin res.dim, res.selection i ∈ Q1) ∧
  (∀ (hd : d ≤ res.dim), res.selection ∘ Fin.castLE hd = xs) ∧
  (∀ (k : ℕ) (hk : k < res.dim), d ≤ k →
    IsOED (greedyQoISpace eval (Q1 : Set α) (res.selection ∘ Fin.castLE hk.le))
      (skewnessUtility μ Λ) (liftQoI eval (res.selection ∘ Fin.castLE hk)) ∧
    (k + 1 < res.dim →
      tol ≤ skewnessUtility μ Λ (liftQoI eval (res.selection ∘ Fin.castLE hk)))) ∧
  (res.dim < m → ∀ q ∈ Q1,
    skewnessUtility μ Λ
      (liftQoI eval (Fin.snoc (res.selection ∘ Fin.castLE (Nat.sub_le res.dim 1)) q)) < tol)

private lemma greedyLoop_invariant {α : Type*} {n : ℕ} (m : ℕ) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) (d : ℕ) (hdm : d < m) (xs : Fin d → α)
    (hxs : ∀ i : Fin d, xs i ∈ Q1) :
    GreedyInvariant m tol μ Λ Q1 eval d xs (greedyLoop m tol μ Λ Q1 hQ1 eval d xs) := by
  classical
  have step : ∀ (K : ℕ) (d : ℕ), m - d = K → ∀ (hdm : d < m) (xs : Fin d → α),
      (∀ i : Fin d, xs i ∈ Q1) →
      GreedyInvariant m tol μ Λ Q1 eval d xs (greedyLoop m tol μ Λ Q1 hQ1 eval d xs) := by
    intro K
    induction K using Nat.strong_induction_on with
    | ind K ih =>
      intro d hK hdm xs hxs
      let qBest : α := argmaxFinset Q1 hQ1 fun q ↦
        skewnessUtility μ Λ (liftQoI eval (Fin.snoc xs q))
      let next : Fin (d + 1) → α := Fin.snoc xs qBest
      have hnext_mem : ∀ i : Fin (d + 1), next i ∈ Q1 := Fin.lastCases
        (by simp only [next, Fin.snoc_last]; exact argmaxFinset_mem Q1 hQ1 _)
        (fun j ↦ by simpa only [next, Fin.snoc_castSucc] using hxs j)
      have hoed : IsOED (greedyQoISpace eval (Q1 : Set α) xs) (skewnessUtility μ Λ)
          (liftQoI eval next) :=
        argmax_greedyQoISpace_isOED (skewnessUtility μ Λ) Q1 hQ1 eval xs
      rw [greedyLoop]
      change GreedyInvariant m tol μ Λ Q1 eval d xs
        (if h : d + 1 < m ∧ tol ≤ skewnessUtility μ Λ (liftQoI eval next) then
          greedyLoop m tol μ Λ Q1 hQ1 eval (d + 1) next
        else { dim := d + 1, selection := next, stoppedByTol := decide (d + 1 < m) })
      split_ifs with h
      · have hrec := ih (m - (d + 1)) (by omega) (d + 1) rfl h.1 next hnext_mem
        rcases hrec with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        have hprefix : ∀ (hd : d ≤ (greedyLoop m tol μ Λ Q1 hQ1 eval (d + 1) next).dim),
            (greedyLoop m tol μ Λ Q1 hQ1 eval (d + 1) next).selection ∘ Fin.castLE hd = xs :=
          fun hd ↦ by
            have hnext_eq := h5 (Nat.le_of_succ_le h1)
            ext i
            exact (congrFun hnext_eq i.castSucc).trans
              (Fin.snoc_castSucc (α := fun _ ↦ α) qBest xs i)
        refine ⟨Nat.le_trans (Nat.le_succ _) h1, h2, h3, h4, hprefix, ?_, h7⟩
        intro k hk hdk
        rcases eq_or_lt_of_le hdk with rfl | hdk'
        · rw [hprefix hk.le, h5 hk]; exact ⟨hoed, fun _ ↦ h.2⟩
        · exact h6 k hk hdk'
      · refine ⟨le_rfl, hdm, rfl, hnext_mem, ?_, ?_, ?_⟩
        · intro hd; exact fin_snoc_comp_castLE xs qBest hd
        · intro k hk hdk
          dsimp only at hk
          have hkd : k = d := by omega
          subst hkd
          have hnextk : next ∘ Fin.castLE hk = next := by ext i; rfl
          rw [fin_snoc_comp_castLE xs qBest hk.le, hnextk]
          exact ⟨hoed, fun hlt ↦ absurd hlt (Nat.lt_irrefl _)⟩
        · intro hlt q hq
          have hnot : ¬ tol ≤ skewnessUtility μ Λ (liftQoI eval next) := fun ht ↦ h ⟨hlt, ht⟩
          rw [fin_snoc_comp_castLE xs qBest (Nat.sub_le (d + 1) 1)]
          exact lt_of_le_of_lt (hoed.le ((mem_greedyQoISpace_iff _ _ _ _).mpr ⟨q, hq, rfl⟩))
            (lt_of_not_ge hnot)
  exact step (m - d) d rfl hdm xs hxs

private lemma greedyLoop_init_invariant {α : Type*} {n : ℕ} (m : ℕ) (hm1 : 1 < m) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) :
    GreedyInvariant m tol μ Λ Q1 eval 1 ![greedyInit μ Λ Q1 hQ1 eval]
      (greedyLoop m tol μ Λ Q1 hQ1 eval 1 ![greedyInit μ Λ Q1 hQ1 eval]) :=
  greedyLoop_invariant m tol μ Λ Q1 hQ1 eval 1 hm1 ![greedyInit μ Λ Q1 hQ1 eval]
    (greedyInit_vec_mem μ Λ Q1 hQ1 eval)

/-- `greedyOED` always produces dimension at least `1`. -/
theorem greedyOED_one_le_dim {α : Type*} {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) :
    1 ≤ (greedyOED m hm tol μ Λ Q1 hQ1 eval).dim := by
  by_cases hm1 : m ≤ 1
  · rw [greedyOED_of_le_one m hm tol μ Λ Q1 hQ1 eval hm1]
  · rw [greedyOED_of_one_lt m hm tol μ Λ Q1 hQ1 eval (by omega)]
    exact Nat.le_trans (by decide) (greedyLoop_init_invariant m (by omega) tol μ Λ Q1 hQ1 eval).1

/-- `greedyOED` never exceeds the target dimension `m`. -/
theorem greedyOED_dim_le {α : Type*} {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) :
    (greedyOED m hm tol μ Λ Q1 hQ1 eval).dim ≤ m := by
  by_cases hm1 : m ≤ 1
  · rw [greedyOED_of_le_one m hm tol μ Λ Q1 hQ1 eval hm1]; exact hm
  · rw [greedyOED_of_one_lt m hm tol μ Λ Q1 hQ1 eval (by omega)]
    exact (greedyLoop_init_invariant m (by omega) tol μ Λ Q1 hQ1 eval).2.1

/-- Every component selected by `greedyOED` lies in `Q1`. -/
theorem greedyOED_mem_candidates {α : Type*} {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) :
    ∀ i : Fin (greedyOED m hm tol μ Λ Q1 hQ1 eval).dim,
      (greedyOED m hm tol μ Λ Q1 hQ1 eval).selection i ∈ Q1 := by
  generalize hres : greedyOED m hm tol μ Λ Q1 hQ1 eval = res
  by_cases hm1 : m ≤ 1
  · rw [greedyOED_of_le_one m hm tol μ Λ Q1 hQ1 eval hm1] at hres; subst hres
    intro i; fin_cases i; exact argmaxFinset_mem Q1 hQ1 _
  · rw [greedyOED_of_one_lt m hm tol μ Λ Q1 hQ1 eval (by omega)] at hres; subst hres
    exact (greedyLoop_init_invariant m (by omega) tol μ Λ Q1 hQ1 eval).2.2.2.1

/-- `stoppedByTol = true` iff `greedyOED` stopped strictly before dimension `m`. -/
theorem greedyOED_stoppedByTol_iff {α : Type*} {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) :
    (greedyOED m hm tol μ Λ Q1 hQ1 eval).stoppedByTol = true ↔
      (greedyOED m hm tol μ Λ Q1 hQ1 eval).dim < m := by
  by_cases hm1 : m ≤ 1
  · rw [greedyOED_of_le_one m hm tol μ Λ Q1 hQ1 eval hm1]; simp; omega
  · rw [greedyOED_of_one_lt m hm tol μ Λ Q1 hQ1 eval (by omega)]
    simp [(greedyLoop_init_invariant m (by omega) tol μ Λ Q1 hQ1 eval).2.2.1]

/-- The first component chosen by `greedyOED` is an OED on `Qspace^{(1)}` under `scalingUtility`. -/
theorem greedyOED_first_isOED {α : Type*} {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) :
    let res := greedyOED m hm tol μ Λ Q1 hQ1 eval
    IsOED (greedyQoISpace eval (Q1 : Set α) Fin.elim0) (scalingUtility μ Λ)
      (liftQoI eval ![res.selection ⟨0, greedyOED_one_le_dim m hm tol μ Λ Q1 hQ1 eval⟩]) := by
  let q₀ := greedyInit μ Λ Q1 hQ1 eval
  have hsnoc : Fin.snoc (Fin.elim0 : Fin 0 → α) q₀ = ![q₀] := by ext i; fin_cases i; rfl
  have hoed0 : IsOED (greedyQoISpace eval (Q1 : Set α) Fin.elim0) (scalingUtility μ Λ)
      (liftQoI eval ![q₀]) := by
    rw [← hsnoc, isOED_iff]
    refine ⟨(mem_greedyQoISpace_iff _ _ _ _).mpr ⟨q₀, argmaxFinset_mem Q1 hQ1 _, rfl⟩, ?_⟩
    intro Q hQ
    obtain ⟨q, hq, rfl⟩ := (mem_greedyQoISpace_iff eval (Q1 : Set α) Fin.elim0 Q).mp hQ
    have hsnoc_q : Fin.snoc (Fin.elim0 : Fin 0 → α) q = ![q] := by ext i; fin_cases i; rfl
    rw [hsnoc, hsnoc_q]
    exact le_argmaxFinset Q1 hQ1 (fun q ↦ scalingUtility μ Λ (liftQoI eval ![q])) hq
  dsimp only
  have h0 : ∀ (r : GreedyResult α) (h : 1 ≤ r.dim),
      r = greedyOED m hm tol μ Λ Q1 hQ1 eval → r.selection ⟨0, h⟩ = q₀ := by
    intro r h hr
    by_cases hm1 : m ≤ 1
    · rw [greedyOED_of_le_one m hm tol μ Λ Q1 hQ1 eval hm1] at hr; subst hr; rfl
    · rw [greedyOED_of_one_lt m hm tol μ Λ Q1 hQ1 eval (by omega)] at hr; subst hr
      have hinv := greedyLoop_init_invariant m (by omega) tol μ Λ Q1 hQ1 eval
      exact congrFun (hinv.2.2.2.2.1 (Nat.le_trans (by decide) hinv.1)) 0
  rw [h0 _ _ rfl]
  exact hoed0

/-- Alias of `greedyOED_first_isOED`: the base `1`-dimensional selection of `greedyOED` is an
OED on `Qspace^{(1)}` under `scalingUtility`. -/
theorem greedyOED_base_isOED {α : Type*} {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) :
    let res := greedyOED m hm tol μ Λ Q1 hQ1 eval
    IsOED (greedyQoISpace eval (Q1 : Set α) Fin.elim0) (scalingUtility μ Λ)
      (liftQoI eval ![res.selection ⟨0, greedyOED_one_le_dim m hm tol μ Λ Q1 hQ1 eval⟩]) :=
  greedyOED_first_isOED m hm tol μ Λ Q1 hQ1 eval

/-- Every greedy loop step `1 ≤ d < res.dim` produces a `(d + 1)`-prefix that is `IsOED` on
`Qspace^{(d + 1)}` under `skewnessUtility`, and satisfies `tol ≤ skewnessUtility` whenever
`d + 1 < res.dim`. -/
theorem greedyOED_step_isOED {α : Type*} {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) :
    let res := greedyOED m hm tol μ Λ Q1 hQ1 eval
    ∀ (d : ℕ), 1 ≤ d → ∀ (hd : d < res.dim),
      IsOED (greedyQoISpace eval (Q1 : Set α) (res.selection ∘ Fin.castLE hd.le))
        (skewnessUtility μ Λ) (liftQoI eval (res.selection ∘ Fin.castLE hd)) ∧
      (d + 1 < res.dim →
        tol ≤ skewnessUtility μ Λ (liftQoI eval (res.selection ∘ Fin.castLE hd))) := by
  dsimp only
  generalize hres : greedyOED m hm tol μ Λ Q1 hQ1 eval = res
  intro d hd1 hd
  by_cases hm1 : m ≤ 1
  · rw [greedyOED_of_le_one m hm tol μ Λ Q1 hQ1 eval hm1] at hres; subst hres
    dsimp only at hd; omega
  · rw [greedyOED_of_one_lt m hm tol μ Λ Q1 hQ1 eval (by omega)] at hres; subst hres
    exact (greedyLoop_init_invariant m (by omega) tol μ Λ Q1 hQ1 eval).2.2.2.2.2.1 d hd hd1

private lemma skewnessUtility_comp_cast {α : Type*} {a b n : ℕ} (μ : Measure (Fin n → ℝ))
    (Λ : Set (Fin n → ℝ)) (eval : α → (Fin n → ℝ) → ℝ) (xs : Fin b → α) (h : a = b) :
    skewnessUtility μ Λ (liftQoI eval (xs ∘ Fin.cast h)) =
      skewnessUtility μ Λ (liftQoI eval xs) := by
  subst h; rfl

/-- Stopping guarantee (`alg:greedy`): if `res.dim < m`, then `2 ≤ res.dim` and every candidate
extension of the `(res.dim - 1)`-prefix has `skewnessUtility < tol` (hence `tol⁻¹ < ESK`). -/
theorem greedyOED_stop_spec {α : Type*} {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (tol : ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α) (hQ1 : Q1.Nonempty)
    (eval : α → (Fin n → ℝ) → ℝ) :
    let res := greedyOED m hm tol μ Λ Q1 hQ1 eval
    res.dim < m →
      2 ≤ res.dim ∧
      (∀ q ∈ Q1, skewnessUtility μ Λ
        (liftQoI eval (Fin.snoc (res.selection ∘ Fin.castLE (Nat.sub_le res.dim 1)) q)) < tol) ∧
      skewnessUtility μ Λ (liftQoI eval res.selection) < tol ∧
      tol⁻¹ < expectedSkewness μ Λ (liftQoI eval res.selection) := by
  dsimp only
  generalize hres : greedyOED m hm tol μ Λ Q1 hQ1 eval = res
  intro hlt
  by_cases hm1 : m ≤ 1
  · rw [greedyOED_of_le_one m hm tol μ Λ Q1 hQ1 eval hm1] at hres; subst hres
    dsimp only at hlt; omega
  · rw [greedyOED_of_one_lt m hm tol μ Λ Q1 hQ1 eval (by omega)] at hres; subst hres
    rcases greedyLoop_init_invariant m (by omega) tol μ Λ Q1 hQ1 eval with
      ⟨h2, _, _, hmem, _, _, hfor_imp⟩
    have hfor := hfor_imp hlt
    let loopRes := greedyLoop m tol μ Λ Q1 hQ1 eval 1 ![greedyInit μ Λ Q1 hQ1 eval]
    have h2' : 2 ≤ loopRes.dim := h2
    have hdim_eq : loopRes.dim - 1 + 1 = loopRes.dim := by omega
    let qLast := loopRes.selection ⟨loopRes.dim - 1, by omega⟩
    have hself : Fin.snoc (loopRes.selection ∘ Fin.castLE (Nat.sub_le _ 1)) qLast =
        loopRes.selection ∘ Fin.cast hdim_eq :=
      funext (Fin.lastCases (by rw [Fin.snoc_last]; rfl) (fun j ↦ by rw [Fin.snoc_castSucc]; rfl))
    have hutil_lt : skewnessUtility μ Λ (liftQoI eval loopRes.selection) < tol := by
      have := hfor qLast (hmem _)
      rwa [hself, skewnessUtility_comp_cast] at this
    exact ⟨h2, hfor, hutil_lt, by rwa [← ENNReal.inv_lt_inv, inv_inv]⟩

private lemma jacobian_rank_lt_of_eq_rows {m n : ℕ} {Q : (Fin n → ℝ) → (Fin m → ℝ)}
    {a b : Fin m} (hab : a ≠ b) (heq : ∀ x, Q x a = Q x b) (x : Fin n → ℝ) :
    (qoiJacobian Q x).rank < m := by
  by_contra! hge
  have hle : (qoiJacobian Q x).rank ≤ m := by
    simpa only [Fintype.card_fin] using (qoiJacobian Q x).rank_le_card_height
  have hrank : (qoiJacobian Q x).rank = m := le_antisymm hle hge
  have hrows : rowVec (qoiJacobian Q x) a = rowVec (qoiJacobian Q x) b := by
    ext j
    rw [rowVec_apply, rowVec_apply, qoiJacobian_apply, qoiJacobian_apply]
    by_cases hdiff : DifferentiableAt ℝ Q x
    · let Pa : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj a
      let Pb : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj b
      have hPa : HasFDerivAt (fun y ↦ Q y a) (Pa.comp (fderiv ℝ Q x)) x :=
        Pa.hasFDerivAt.comp x hdiff.hasFDerivAt
      have hPb : HasFDerivAt (fun y ↦ Q y b) (Pb.comp (fderiv ℝ Q x)) x :=
        Pb.hasFDerivAt.comp x hdiff.hasFDerivAt
      have hfun : (fun y ↦ Q y a) = (fun y ↦ Q y b) := funext heq
      have hfd : Pa.comp (fderiv ℝ Q x) = Pb.comp (fderiv ℝ Q x) :=
        hPa.fderiv.symm.trans (by rw [hfun]; exact hPb.fderiv)
      exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) hfd
    · simp [fderiv_zero_of_not_differentiableAt hdiff]
  have hli := (linearIndependent_rowVec_iff_rank_eq (qoiJacobian Q x)).mpr hrank
  exact hab (hli.injective hrows)

/-- If a candidate `q` has the same evaluation map as an already-selected component `xs i`, then
appending `q` produces a rank-deficient Jacobian everywhere and hence `skewnessUtility = 0`. -/
theorem skewnessUtility_eq_zero_of_duplicate {α : Type*} {d n : ℕ} (μ : Measure (Fin n → ℝ))
    (Λ : Set (Fin n → ℝ)) (eval : α → (Fin n → ℝ) → ℝ) (xs : Fin d → α) (q : α)
    (hdup : ∃ i : Fin d, eval (xs i) = eval q) :
    skewnessUtility μ Λ (liftQoI eval (Fin.snoc xs q)) = 0 := by
  obtain ⟨i, hi⟩ := hdup
  refine skewnessUtility_eq_zero_of_ae_rank_lt μ Λ _ (Filter.Eventually.of_forall fun x ↦ ?_)
  refine jacobian_rank_lt_of_eq_rows (Fin.castSucc_ne_last i) (fun y ↦ ?_) x
  simp only [liftQoI_apply, Fin.snoc_castSucc, Fin.snoc_last]
  exact congrFun hi y

/-- Any `greedyOED` prefix (or full selection) with positive `skewnessUtility` has pairwise distinct
evaluation maps (and hence is injective). -/
theorem greedyOED_injective_of_pos {α : Type*} {d n : ℕ} (μ : Measure (Fin n → ℝ))
    (Λ : Set (Fin n → ℝ)) (eval : α → (Fin n → ℝ) → ℝ) (xs : Fin d → α)
    (hpos : 0 < skewnessUtility μ Λ (liftQoI eval xs)) :
    Function.Injective (fun i ↦ eval (xs i)) ∧ Function.Injective xs := by
  have hinj_eval : Function.Injective (fun i ↦ eval (xs i)) := by
    intro a b heq
    by_contra hab
    have h0 := skewnessUtility_eq_zero_of_ae_rank_lt μ Λ (liftQoI eval xs)
      (Filter.Eventually.of_forall fun x ↦
        jacobian_rank_lt_of_eq_rows hab (fun y ↦ by simp only [liftQoI_apply]; exact congrFun heq y)
          x)
    exact (h0 ▸ hpos).false
  exact ⟨hinj_eval, fun a b hab ↦ hinj_eval (congrArg eval hab)⟩

/-- Whenever `0 < tol` and step `d + 1 < res.dim` (or `tol ≤ skewnessUtility` on the
`(d + 1)`-prefix), the newly added component at step `d` has a distinct evaluation map from all
earlier components. -/
theorem greedyOED_step_distinct_eval {α : Type*} {n : ℕ} (m : ℕ) (hm : 1 ≤ m) {tol : ℝ≥0∞}
    (htol : 0 < tol) (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ)) (Q1 : Finset α)
    (hQ1 : Q1.Nonempty) (eval : α → (Fin n → ℝ) → ℝ) :
    let res := greedyOED m hm tol μ Λ Q1 hQ1 eval
    ∀ (d : ℕ), 1 ≤ d → ∀ (hd : d + 1 < res.dim), ∀ (i : Fin d),
      eval (res.selection ⟨i.1, by omega⟩) ≠ eval (res.selection ⟨d, by omega⟩) := by
  intro res d hd1 hd i heq
  have hlt : d < res.dim := by omega
  have hstep := (greedyOED_step_isOED m hm tol μ Λ Q1 hQ1 eval d hd1 hlt).2 hd
  have hpos : 0 < skewnessUtility μ Λ (liftQoI eval (res.selection ∘ Fin.castLE hlt)) :=
    lt_of_lt_of_le htol hstep
  have hinj := (greedyOED_injective_of_pos μ Λ eval _ hpos).1
  have heq' : eval ((res.selection ∘ Fin.castLE hlt) i.castSucc) =
      eval ((res.selection ∘ Fin.castLE hlt) (Fin.last d)) := heq
  exact Fin.castSucc_ne_last i (hinj heq')

end GreedyAlgorithm

end Papers.arxiv_2506_12157
