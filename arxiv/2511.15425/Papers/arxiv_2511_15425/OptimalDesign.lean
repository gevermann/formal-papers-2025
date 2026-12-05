module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Schäfer, Tino Ullrich, "Beyond
   Tchakaloff Quadrature: Positive Functionals, Frames and Widths", arXiv:2511.15425v1,
   https://arxiv.org/abs/2511.15425v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2511_15425.FrameSubsampling
public import Papers.arxiv_2511_15425.MarcinkiewiczZygmund
public import Papers.arxiv_2511_15425.NodeSuitability

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# D-Optimal Design and Joint Trigonometric Non-Vacuity

Formalization of Christoffel functions, reciprocal Christoffel weights, rescaled vector families,
conic and convex Gram hulls, trace and determinant bounds, weighted knots, determinant-maximization
(`D`-optimal design) characterization of discrete scalability, weight recovery and `F^{-1/2}`
operator reduction, the indicator optimization example on `ℕ`, and a joint trigonometric benchmark
on `[0, 1]` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_15425.christoffelFun`, `christoffelWeight`, `christoffelRescale`,
  `outerCone`, `rescaledGramHull`, `norm_sq_christoffelRescale`, `outerCone_christoffelRescale`.
* `Papers.arxiv_2511_15425.one_mem_outerCone_iff_mem_rescaledGramHull`,
  `trace_le_of_mem_rescaledGramHull`, `det_le_one_of_mem_rescaledGramHull`,
  `det_eq_one_iff_eq_one_of_mem_rescaledGramHull`.
* `Papers.arxiv_2511_15425.WeightedKnot`, `knotGramMatrix`, `IsDetMaximizer`,
  `range_knotGramMatrix_eq_rescaledGramHull`, `d_optimal_design_tfae`, `dOptimalWeight`,
  `eq_sum_posDefInvSqrt_dOptimalWeight_of_isDetMaximizer`.
* `Papers.arxiv_2511_15425.dDesignExamplePhi`, `isDetMaximizer_dDesignExamplePhi_iff`,
  `trigSubspace`, `trigFrame`, `trigOptimalKnot`, `trig_joint_benchmark`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15425

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology Function ComplexOrder Matrix MatrixOrder
  InnerProductSpace

/-! ### 1. Christoffel Function, Rescaling, and Outer-Product Hulls -/

section ChristoffelAndHulls
variable {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Christoffel function `γ_n(x) = (1 / n) ∑ k, ‖φ x k‖ ^ 2` associated to `φ : Ω → Fin n → 𝕜`. -/
noncomputable def christoffelFun (φ : Ω → Fin n → 𝕜) (x : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, ‖φ x k‖ ^ 2
theorem christoffelFun_def (φ : Ω → Fin n → 𝕜) :
    christoffelFun φ = fun x ↦ (1 / (n : ℝ)) * ∑ k : Fin n, ‖φ x k‖ ^ 2 :=
  funext fun _ ↦ by rw [christoffelFun]
@[simp, grind =] theorem christoffelFun_apply (φ : Ω → Fin n → 𝕜) (x : Ω) :
    christoffelFun φ x = (1 / (n : ℝ)) * ∑ k : Fin n, ‖φ x k‖ ^ 2 := by rw [christoffelFun]

/-- Nonnegativity of the Christoffel function `christoffelFun φ x`. -/
theorem christoffelFun_nonneg (φ : Ω → Fin n → 𝕜) (x : Ω) : 0 ≤ christoffelFun φ x :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For nonzero dimension `n`, `(n : ℝ) * christoffelFun φ x` equals `∑ k, ‖φ x k‖ ^ 2`. -/
theorem mul_christoffelFun [NeZero n] (φ : Ω → Fin n → 𝕜) (x : Ω) :
    (n : ℝ) * christoffelFun φ x = ∑ k : Fin n, ‖φ x k‖ ^ 2 := by
  rw [christoffelFun_apply, ← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)),
    one_mul]

/-- For nonzero dimension `n`, `christoffelFun φ x = 0` holds if and only if `φ x = 0`. -/
theorem christoffelFun_eq_zero_iff [NeZero n] (φ : Ω → Fin n → 𝕜) (x : Ω) :
    christoffelFun φ x = 0 ↔ φ x = 0 := by
  rw [christoffelFun_apply, mul_eq_zero,
    or_iff_right (one_div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))),
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg ‖φ x k‖)]; simp [funext_iff]

/-- Reciprocal Christoffel weight `ω_n(x) = 1 / γ_n(x)` when `γ_n(x) ≠ 0`, and `0` otherwise. -/
noncomputable def christoffelWeight (φ : Ω → Fin n → 𝕜) (x : Ω) : ℝ :=
  if christoffelFun φ x = 0 then 0 else 1 / christoffelFun φ x
theorem christoffelWeight_def (φ : Ω → Fin n → 𝕜) :
    christoffelWeight φ = fun x ↦ if christoffelFun φ x = 0 then 0 else 1 / christoffelFun φ x :=
  funext fun _ ↦ by rw [christoffelWeight]
@[simp, grind =] theorem christoffelWeight_apply (φ : Ω → Fin n → 𝕜) (x : Ω) :
    christoffelWeight φ x = if christoffelFun φ x = 0 then 0 else 1 / christoffelFun φ x := by
  rw [christoffelWeight]

/-- Nonnegativity of the reciprocal Christoffel weight `christoffelWeight φ x`. -/
theorem christoffelWeight_nonneg (φ : Ω → Fin n → 𝕜) (x : Ω) : 0 ≤ christoffelWeight φ x := by
  rw [christoffelWeight_apply]; split_ifs
  exacts [le_rfl, one_div_nonneg.mpr (christoffelFun_nonneg φ x)]

/-- `christoffelWeight φ x = 0` holds if and only if `christoffelFun φ x = 0`. -/
theorem christoffelWeight_eq_zero_iff (φ : Ω → Fin n → 𝕜) (x : Ω) :
    christoffelWeight φ x = 0 ↔ christoffelFun φ x = 0 := by
  rw [christoffelWeight_apply]; split_ifs with h
  exacts [iff_of_true rfl h, iff_of_false (one_div_ne_zero h) h]

/-- Strict positivity of `christoffelWeight φ x` holds iff `christoffelFun φ x ≠ 0`. -/
theorem christoffelWeight_pos_iff (φ : Ω → Fin n → 𝕜) (x : Ω) :
    0 < christoffelWeight φ x ↔ christoffelFun φ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (christoffelWeight_nonneg φ x), ne_comm, Ne,
    christoffelWeight_eq_zero_iff]

/-- Product identity `γ_n(x) * ω_n(x) = 1` when `γ_n(x) ≠ 0`, and `0` otherwise. -/
theorem christoffelFun_mul_christoffelWeight (φ : Ω → Fin n → 𝕜) (x : Ω) :
    christoffelFun φ x * christoffelWeight φ x = if christoffelFun φ x = 0 then 0 else 1 := by
  rw [christoffelWeight_apply]; split_ifs with h; exacts [mul_zero _, mul_one_div_cancel h]

/-- Christoffel-rescaled family `ψ(x) = √(ω_n(x)) • φ(x)` in `Fin n → 𝕜`. -/
noncomputable def christoffelRescale (φ : Ω → Fin n → 𝕜) (x : Ω) : Fin n → 𝕜 :=
  (Real.sqrt (christoffelWeight φ x) : 𝕜) • φ x
theorem christoffelRescale_def (φ : Ω → Fin n → 𝕜) :
    christoffelRescale φ = fun x ↦ (Real.sqrt (christoffelWeight φ x) : 𝕜) • φ x :=
  funext fun _ ↦ by rw [christoffelRescale]
/-- Pointwise vector formula for `christoffelRescale φ x`. -/
theorem christoffelRescale_eq (φ : Ω → Fin n → 𝕜) (x : Ω) :
    christoffelRescale φ x = (Real.sqrt (christoffelWeight φ x) : 𝕜) • φ x := by
  rw [christoffelRescale]
@[simp, grind =] theorem christoffelRescale_apply (φ : Ω → Fin n → 𝕜) (x : Ω) (k : Fin n) :
    christoffelRescale φ x k = (Real.sqrt (christoffelWeight φ x) : 𝕜) * φ x k := by
  rw [christoffelRescale, Pi.smul_apply, smul_eq_mul]

/-- Rank-one outer product identity `ψ(x) ψ(x)^* = ω_n(x) • (φ(x) φ(x)^*)`. -/
theorem rankOneOuter_christoffelRescale (φ : Ω → Fin n → 𝕜) (x : Ω) :
    rankOneOuter (christoffelRescale φ x) = christoffelWeight φ x • rankOneOuter (φ x) := by
  rw [christoffelRescale_eq, rankOneOuter_real_smul, Real.sq_sqrt (christoffelWeight_nonneg φ x)]

/-- Inverse scaling identity `γ_n(x) • (ψ(x) ψ(x)^*) = φ(x) φ(x)^*` valid for all `n : ℕ`. -/
theorem christoffelFun_smul_rankOneOuter_christoffelRescale (φ : Ω → Fin n → 𝕜) (x : Ω) :
    christoffelFun φ x • rankOneOuter (christoffelRescale φ x) = rankOneOuter (φ x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · ext k; exact k.elim0
  have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  rw [rankOneOuter_christoffelRescale, smul_smul, christoffelFun_mul_christoffelWeight]
  split_ifs with h0; · rw [zero_smul, (christoffelFun_eq_zero_iff φ x).mp h0]; ext k l; simp
  rw [one_smul]

/-- Conic hull `C_φ = cone {φ(x) φ(x)^* : x ∈ Ω}` of the rank-one outer products of `φ`. -/
noncomputable def outerCone (φ : Ω → Fin n → 𝕜) : Set (Matrix (Fin n) (Fin n) 𝕜) :=
  coneHull (Set.range fun x : Ω ↦ rankOneOuter (φ x))
theorem outerCone_def (φ : Ω → Fin n → 𝕜) :
    outerCone φ = coneHull (Set.range fun x : Ω ↦ rankOneOuter (φ x)) := by rw [outerCone]
@[simp, grind =] theorem mem_outerCone_iff (φ : Ω → Fin n → 𝕜) {A : Matrix (Fin n) (Fin n) 𝕜} :
    A ∈ outerCone φ ↔ A ∈ coneHull (Set.range fun x : Ω ↦ rankOneOuter (φ x)) := by rw [outerCone]

/-- Convex hull `Δ_ψ = conv {ψ(x) ψ(x)^* : x ∈ Ω}` of Christoffel-rescaled outer products. -/
noncomputable def rescaledGramHull (φ : Ω → Fin n → 𝕜) : Set (Matrix (Fin n) (Fin n) 𝕜) :=
  convexHull ℝ (Set.range fun x : Ω ↦ rankOneOuter (christoffelRescale φ x))
theorem rescaledGramHull_def (φ : Ω → Fin n → 𝕜) : rescaledGramHull φ =
    convexHull ℝ (Set.range fun x : Ω ↦ rankOneOuter (christoffelRescale φ x)) := by
  rw [rescaledGramHull]
@[simp, grind =] theorem mem_rescaledGramHull_iff (φ : Ω → Fin n → 𝕜)
    {A : Matrix (Fin n) (Fin n) 𝕜} : A ∈ rescaledGramHull φ ↔
      A ∈ convexHull ℝ (Set.range fun x : Ω ↦ rankOneOuter (christoffelRescale φ x)) := by
  rw [rescaledGramHull]

/-- Pointwise squared-norm factorization `∑ k, ‖ψ(x)_k‖^2 = (∑ k, ‖φ(x)_k‖^2) * ω_n(x)`. -/
theorem norm_sq_christoffelRescale_eq_mul (φ : Ω → Fin n → 𝕜) (x : Ω) :
    ∑ k : Fin n, ‖christoffelRescale φ x k‖ ^ 2 =
      (∑ k : Fin n, ‖φ x k‖ ^ 2) * christoffelWeight φ x := by
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (by rw [← Finset.mul_sum, mul_comm])
  rw [christoffelRescale_apply, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (christoffelWeight_nonneg φ x)]

/-- For nonzero `n`, `∑ k, ‖ψ(x)_k‖^2` equals `n` when `ω_n(x) ≠ 0` and `0` otherwise. -/
theorem norm_sq_christoffelRescale [NeZero n] (φ : Ω → Fin n → 𝕜) (x : Ω) :
    ∑ k : Fin n, ‖christoffelRescale φ x k‖ ^ 2 =
      if christoffelWeight φ x ≠ 0 then (n : ℝ) else 0 := by
  rw [norm_sq_christoffelRescale_eq_mul, ← mul_christoffelFun φ x, mul_assoc,
    christoffelFun_mul_christoffelWeight]; split_ifs with h1 h2 h2
  exacts [absurd ((christoffelWeight_eq_zero_iff φ x).mpr h1) h2, mul_zero _, mul_one _,
    absurd ((christoffelWeight_eq_zero_iff φ x).mp (not_not.mp h2)) h1]

/-- Conic hull invariance `C_ψ = C_φ` under Christoffel rescaling. -/
theorem outerCone_christoffelRescale (φ : Ω → Fin n → 𝕜) :
    outerCone (christoffelRescale φ) = outerCone φ := by
  ext A; simp only [mem_outerCone_iff, mem_coneHull_iff]
  constructor <;> refine fun hA ↦ Submodule.span_le.mpr ?_ hA <;> rintro _ ⟨x, rfl⟩ <;> dsimp only
  · rw [rankOneOuter_christoffelRescale]
    exact Submodule.smul_mem _ (⟨christoffelWeight φ x, christoffelWeight_nonneg φ x⟩ : ℝ≥0)
      (Submodule.subset_span ⟨x, rfl⟩)
  · rw [← christoffelFun_smul_rankOneOuter_christoffelRescale φ x]
    exact Submodule.smul_mem _ (⟨christoffelFun φ x, christoffelFun_nonneg φ x⟩ : ℝ≥0)
      (Submodule.subset_span ⟨x, rfl⟩)

/-- Real linear span invariance of rank-one outer products under Christoffel rescaling. -/
theorem real_span_rankOneOuter_christoffelRescale (φ : Ω → Fin n → 𝕜) :
    Submodule.span ℝ (Set.range fun x : Ω ↦ rankOneOuter (christoffelRescale φ x)) =
      Submodule.span ℝ (Set.range fun x : Ω ↦ rankOneOuter (φ x)) := by
  apply le_antisymm <;> refine Submodule.span_le.mpr ?_ <;> rintro _ ⟨x, rfl⟩ <;> dsimp only
  · rw [rankOneOuter_christoffelRescale]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  · rw [← christoffelFun_smul_rankOneOuter_christoffelRescale φ x]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- Scalar linear span invariance of rank-one outer products under Christoffel rescaling. -/
theorem span_rankOneOuter_christoffelRescale (φ : Ω → Fin n → 𝕜) :
    Submodule.span 𝕜 (Set.range fun x : Ω ↦ rankOneOuter (christoffelRescale φ x)) =
      Submodule.span 𝕜 (Set.range fun x : Ω ↦ rankOneOuter (φ x)) := by
  apply le_antisymm <;> refine Submodule.span_le.mpr ?_ <;> rintro _ ⟨x, rfl⟩ <;> dsimp only
  · rw [rankOneOuter_christoffelRescale, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  · rw [← christoffelFun_smul_rankOneOuter_christoffelRescale φ x,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

end ChristoffelAndHulls

/-! ### 2. Trace and Determinant Inequalities on the Rescaled Gram Hull -/

section TraceAndDetBounds
private lemma convexHull_subset_coneHull {E : Type*} [AddCommGroup E] [Module ℝ E] (M : Set E) :
    convexHull ℝ M ⊆ coneHull M := by
  intro y hy; obtain ⟨N, _, w, v, hw0, _, hv, rfl⟩ := mem_convexHull_iff_exists_sum_fin.mp hy
  rw [mem_coneHull_iff]; change ∑ j : Fin N, (⟨w j, hw0 j⟩ : ℝ≥0) • v j ∈ PointedCone.hull ℝ M
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (hv j))

private lemma posSemidef_real_smul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • B).PosSemidef := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact hB.smul (RCLike.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩)

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma ofReal_prod_eq {ι 𝕜 : Type*} [RCLike 𝕜] (s : Finset ι) (f : ι → ℝ) :
    ((∏ i ∈ s, f i : ℝ) : 𝕜) = ∏ i ∈ s, (f i : 𝕜) := by simp [← RCLike.algebraMap_eq_ofReal]
variable {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- For nonzero `n`, `I_n ∈ outerCone φ` holds if and only if `I_n ∈ rescaledGramHull φ`. -/
theorem one_mem_outerCone_iff_mem_rescaledGramHull [NeZero n] (φ : Ω → Fin n → 𝕜) :
    (1 : Matrix (Fin n) (Fin n) 𝕜) ∈ outerCone φ ↔
      (1 : Matrix (Fin n) (Fin n) 𝕜) ∈ rescaledGramHull φ := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  constructor
  · intro h1
    have hne : (Set.range fun x : Ω ↦ rankOneOuter (φ x)).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [mem_outerCone_iff, hempty, mem_coneHull_iff] at h1
      have h0 : (1 : Matrix (Fin n) (Fin n) 𝕜) ∈ Submodule.span ℝ (∅ : Set _) :=
        PointedCone.hull_le_span ℝ _ h1
      rw [Submodule.span_empty, Submodule.mem_bot] at h0
      simpa using congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ M ⟨0, hn_pos⟩ ⟨0, hn_pos⟩) h0
    obtain ⟨M, _, β, v, hβ, hv, hv_sum⟩ := (mem_coneHull_iff_exists_sum_fin hne).mp h1
    choose x hx using hv; have hx' : ∀ j, rankOneOuter (φ (x j)) = v j := hx
    let α : Fin M → ℝ := fun j ↦ β j * christoffelFun φ (x j)
    have hα_nonneg : ∀ j, 0 ≤ α j := fun j ↦ mul_nonneg (hβ j) (christoffelFun_nonneg φ (x j))
    have hsum_psi : ∑ j : Fin M, α j • rankOneOuter (christoffelRescale φ (x j)) = 1 :=
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_smul, christoffelFun_smul_rankOneOuter_christoffelRescale, hx' j]).trans hv_sum
    have hsum_α : ∑ j : Fin M, α j = 1 := by
      have htr := congrArg Matrix.trace hv_sum
      rw [Matrix.trace_one, Fintype.card_fin, Matrix.trace_sum, ← RCLike.ofReal_natCast n] at htr
      have htr_lhs : (∑ j : Fin M, (β j • v j).trace) = (((n : ℝ) * ∑ j : Fin M, α j : ℝ) : 𝕜) := by
        calc (∑ j : Fin M, (β j • v j).trace)
            = ∑ j : Fin M, ((β j * ((n : ℝ) * christoffelFun φ (x j)) : ℝ) : 𝕜) :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [← hx' j, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, trace_rankOneOuter,
                  mul_christoffelFun φ (x j)]; push_cast; rfl
          _ = (((n : ℝ) * ∑ j : Fin M, α j : ℝ) : 𝕜) := by
              rw [Finset.mul_sum]; dsimp [α]; push_cast
              exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [htr_lhs] at htr
      exact mul_left_cancel₀ hn_real (by simpa using RCLike.ofReal_injective htr)
    exact mem_convexHull_of_exists_fintype α (fun j ↦ rankOneOuter (christoffelRescale φ (x j)))
      hα_nonneg hsum_α (fun j ↦ ⟨x j, rfl⟩) hsum_psi
  · intro h1; rw [← outerCone_christoffelRescale φ, outerCone_def]
    exact convexHull_subset_coneHull _ h1

/-- Every `A ∈ rescaledGramHull φ` is positive semidefinite and satisfies `Tr(A) ≤ n`. -/
theorem trace_le_of_mem_rescaledGramHull {φ : Ω → Fin n → 𝕜} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A ∈ rescaledGramHull φ) :
    A.PosSemidef ∧ RCLike.im A.trace = 0 ∧ RCLike.re A.trace ≤ n ∧ A.trace ≤ (n : 𝕜) := by
  obtain ⟨M, _, α, v, hα0, hα1, hv, rfl⟩ := mem_convexHull_iff_exists_sum_fin.mp hA
  choose x hx using hv; have hx' : ∀ j, rankOneOuter (christoffelRescale φ (x j)) = v j := hx
  have hpsd : (∑ j : Fin M, α j • v j).PosSemidef := by
    classical
    refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h1 h2 ↦ h1.add h2)
      Matrix.PosSemidef.zero fun j _ ↦ ?_
    rw [← hx' j]; exact posSemidef_real_smul (posSemidef_rankOneOuter _) (hα0 j)
  let t : Fin M → ℝ := fun j ↦ ∑ k : Fin n, ‖christoffelRescale φ (x j) k‖ ^ 2
  have htr_eq : (∑ j : Fin M, α j • v j).trace = ((∑ j : Fin M, α j * t j : ℝ) : 𝕜) := by
    rw [Matrix.trace_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (by push_cast; rfl)
    rw [← hx' j, Matrix.trace_smul, trace_rankOneOuter, RCLike.real_smul_eq_coe_mul]
    dsimp [t]; push_cast; rfl
  have ht_le : ∀ j : Fin M, t j ≤ n := fun j ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [t]
    have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
    dsimp [t]; rw [norm_sq_christoffelRescale]; split_ifs; exacts [le_rfl, Nat.cast_nonneg n]
  have hsum_le : ∑ j : Fin M, α j * t j ≤ n :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ht_le j) (hα0 j)).trans_eq <| by
      rw [← Finset.sum_mul, hα1, one_mul]
  rw [htr_eq]; refine ⟨hpsd, RCLike.ofReal_im _, by simpa using hsum_le, ?_⟩
  rw [RCLike.le_iff_re_im]; exact ⟨by simpa using hsum_le, by simp⟩

/-- AM–GM chain `(det A)^{1/n} ≤ (1 / n) Tr(A) ≤ 1` for nonzero `n` and `A ∈ rescaledGramHull φ`. -/
theorem rpow_det_le_div_trace_le_one [NeZero n] {φ : Ω → Fin n → 𝕜}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A ∈ rescaledGramHull φ) :
    RCLike.im A.det = 0 ∧ 0 ≤ RCLike.re A.det ∧
      (RCLike.re A.det) ^ (1 / (n : ℝ)) ≤ (1 / (n : ℝ)) * RCLike.re A.trace ∧
      (1 / (n : ℝ)) * RCLike.re A.trace ≤ 1 := by
  obtain ⟨hpsd, -, htr_le, -⟩ := trace_le_of_mem_rescaledGramHull hA
  let hHerm := hpsd.1; let lam : Fin n → ℝ := hHerm.eigenvalues
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := hpsd.eigenvalues_nonneg
  have hdet_eq : A.det = ((∏ i : Fin n, lam i : ℝ) : 𝕜) :=
    hHerm.det_eq_prod_eigenvalues.trans (ofReal_prod_eq Finset.univ lam).symm
  have htr_eq : RCLike.re A.trace = ∑ i : Fin n, lam i := by
    have hcast : (∑ i : Fin n, (lam i : 𝕜)) = ((∑ i : Fin n, lam i : ℝ) : 𝕜) := by
      simp [← RCLike.algebraMap_eq_ofReal]
    rw [hHerm.trace_eq_sum_eigenvalues, hcast, RCLike.ofReal_re]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hw_sum : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hn_pos.ne']
  have hamgm : (∏ i : Fin n, lam i) ^ (1 / (n : ℝ)) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, lam i := by
    rw [finset_prod_rpow_nonneg Finset.univ lam (fun i _ ↦ hlam_nn i), Finset.mul_sum]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ 1 / (n : ℝ)) lam
      (fun _ _ ↦ by positivity) hw_sum (fun i _ ↦ hlam_nn i)
  have hdiv_le : (1 / (n : ℝ)) * RCLike.re A.trace ≤ 1 :=
    (mul_le_mul_of_nonneg_left htr_le (one_div_nonneg.mpr hn_pos.le)).trans_eq
      (one_div_mul_cancel hn_pos.ne')
  rw [hdet_eq, RCLike.ofReal_im, RCLike.ofReal_re]
  exact ⟨rfl, Finset.prod_nonneg fun i _ ↦ hlam_nn i, htr_eq.symm ▸ hamgm, hdiv_le⟩

/-- Determinant bound `0 ≤ det(A) ≤ 1` for nonzero `n` and every `A ∈ rescaledGramHull φ`. -/
theorem det_le_one_of_mem_rescaledGramHull [NeZero n] {φ : Ω → Fin n → 𝕜}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A ∈ rescaledGramHull φ) :
    RCLike.im A.det = 0 ∧ 0 ≤ RCLike.re A.det ∧ RCLike.re A.det ≤ 1 ∧ A.det ≤ 1 := by
  obtain ⟨him, hre_nn, hamgm, hdiv_le⟩ := rpow_det_le_div_trace_le_one hA
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hpow : ((RCLike.re A.det) ^ (1 / (n : ℝ))) ^ n ≤ 1 ^ n :=
    pow_le_pow_left₀ (Real.rpow_nonneg hre_nn _) (hamgm.trans hdiv_le) n
  rw [← Real.rpow_natCast, ← Real.rpow_mul hre_nn, one_div_mul_cancel hn_ne,
    Real.rpow_one, one_pow] at hpow
  refine ⟨him, hre_nn, hpow, ?_⟩
  rw [RCLike.le_iff_re_im]; exact ⟨by simpa using hpow, by simp [him]⟩

/-- Real-part determinant rigidity: for `A ∈ rescaledGramHull φ`, `re(det A) = 1 ↔ I_n = A`. -/
theorem re_det_eq_one_iff_eq_one_of_mem_rescaledGramHull {φ : Ω → Fin n → 𝕜}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A ∈ rescaledGramHull φ) :
    RCLike.re A.det = 1 ↔ (1 : Matrix (Fin n) (Fin n) 𝕜) = A := by
  refine ⟨fun hdet1 ↦ ?_, fun h1 ↦ by rw [← h1, Matrix.det_one, RCLike.one_re]⟩
  obtain ⟨hpsd, -, htr_le, -⟩ := trace_le_of_mem_rescaledGramHull hA
  let hHerm := hpsd.1; let lam : Fin n → ℝ := hHerm.eigenvalues
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := hpsd.eigenvalues_nonneg
  have hprod : ∏ i : Fin n, lam i = 1 := by
    have hd := hHerm.det_eq_prod_eigenvalues.trans (ofReal_prod_eq Finset.univ lam).symm
    rwa [hd, RCLike.ofReal_re] at hdet1
  have hsum_le : ∑ i : Fin n, lam i ≤ n := by
    have hcast : (∑ i : Fin n, (lam i : 𝕜)) = ((∑ i : Fin n, lam i : ℝ) : 𝕜) := by
      simp [← RCLike.algebraMap_eq_ofReal]
    rwa [hHerm.trace_eq_sum_eigenvalues, hcast, RCLike.ofReal_re] at htr_le
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i ↦ lt_of_le_of_ne (hlam_nn i) fun h0 ↦ by
    have hp0 : ∏ j : Fin n, lam j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0.symm; linarith
  have hlam_one : ∀ i : Fin n, lam i = 1 := fun i₀ ↦ by
    by_contra hne
    have hlog_sum : ∑ i : Fin n, Real.log (lam i) = 0 := by
      rw [← Real.log_prod (fun i _ ↦ (hlam_pos i).ne'), hprod, Real.log_one]
    have hlt := Finset.sum_lt_sum (fun i _ ↦ Real.log_le_sub_one_of_pos (hlam_pos i))
      ⟨i₀, Finset.mem_univ i₀, Real.log_lt_sub_one_of_pos (hlam_pos i₀) hne⟩
    have hsub_le : ∑ i : Fin n, (lam i - 1) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith
    linarith
  symm
  calc A = (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜) *
        Matrix.diagonal (RCLike.ofReal ∘ lam) *
        (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜)ᴴ := hHerm.spectral_theorem
    _ = (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜) * 1 *
        (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
        congr 2; ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, hlam_one]
    _ = 1 := by
        rw [mul_one, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star, Unitary.coe_mul_star_self]

/-- Determinant rigidity: for `A ∈ rescaledGramHull φ`, `det A = 1` holds iff `I_n = A`. -/
theorem det_eq_one_iff_eq_one_of_mem_rescaledGramHull {φ : Ω → Fin n → 𝕜}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A ∈ rescaledGramHull φ) :
    A.det = 1 ↔ (1 : Matrix (Fin n) (Fin n) 𝕜) = A :=
  ⟨fun hdet ↦ (re_det_eq_one_iff_eq_one_of_mem_rescaledGramHull hA).mp
    (by rw [hdet, RCLike.one_re]), fun h1 ↦ by rw [← h1, Matrix.det_one]⟩

end TraceAndDetBounds

/-! ### 3. Weighted Knots, D-Optimal Design, Weight Recovery, and Operator Reduction -/

section DOptimalDesign

/-- `N`-point weighted knots `{(x_j, α_j)}_{j=1}^N` in `Ω × ℝ_{>0}` whose weights sum to `1`. -/
@[ext] structure WeightedKnot (Ω : Type*) (N : ℕ) where
  /-- Sample points in `Ω`. -/
  x : Fin N → Ω
  /-- Strictly positive convex weights. -/
  α : Fin N → ℝ
  /-- Strict positivity of each weight `α j`. -/
  α_pos : ∀ j : Fin N, 0 < α j
  /-- Normalization `∑ j, α j = 1`. -/
  sum_α : ∑ j : Fin N, α j = 1

/-- Nonnegativity of every knot weight `κ.α j`. -/
theorem WeightedKnot.α_nonneg {Ω : Type*} {N : ℕ} (κ : WeightedKnot Ω N) (j : Fin N) :
    0 ≤ κ.α j := (κ.α_pos j).le

/-- Any inhabited `WeightedKnot Ω N` forces `0 < N`. -/
theorem WeightedKnot.pos_N {Ω : Type*} {N : ℕ} (κ : WeightedKnot Ω N) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos; · have h0 := κ.sum_α; simp at h0
  exact hpos

private noncomputable def conjInvSqrtEquiv {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) :
    Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜 where
  toFun X := posDefInvSqrt hF * X * posDefInvSqrt hF
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp
  invFun Y := posDefSqrt hF * Y * posDefSqrt hF
  left_inv X := by
    simp only [← Matrix.mul_assoc, posDefSqrt_mul_posDefInvSqrt, Matrix.one_mul]
    rw [Matrix.mul_assoc, posDefInvSqrt_mul_posDefSqrt, Matrix.mul_one]
  right_inv Y := by
    simp only [← Matrix.mul_assoc, posDefInvSqrt_mul_posDefSqrt, Matrix.one_mul]
    rw [Matrix.mul_assoc, posDefSqrt_mul_posDefInvSqrt, Matrix.mul_one]

section WithContext
variable {Ω 𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}

/-- Rescaled discrete Gram matrix `A_κ = ∑ j, α_j ψ(x_j) ψ(x_j)^*` of a weighted knot `κ`. -/
noncomputable def knotGramMatrix (φ : Ω → Fin n → 𝕜) (κ : WeightedKnot Ω N) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  ∑ j : Fin N, κ.α j • rankOneOuter (christoffelRescale φ (κ.x j))
theorem knotGramMatrix_def (φ : Ω → Fin n → 𝕜) (κ : WeightedKnot Ω N) :
    knotGramMatrix φ κ = ∑ j : Fin N, κ.α j • rankOneOuter (christoffelRescale φ (κ.x j)) := by
  rw [knotGramMatrix]
@[simp, grind =] theorem knotGramMatrix_apply (φ : Ω → Fin n → 𝕜) (κ : WeightedKnot Ω N)
    (k l : Fin n) : knotGramMatrix φ κ k l = ∑ j : Fin N, (κ.α j : 𝕜) *
      (christoffelRescale φ (κ.x j) k * star (christoffelRescale φ (κ.x j) l)) := by
  rw [knotGramMatrix]; simp [Matrix.sum_apply, RCLike.real_smul_eq_coe_mul]

/-- Every knot Gram matrix `knotGramMatrix φ κ` belongs to `rescaledGramHull φ`. -/
theorem knotGramMatrix_mem_rescaledGramHull (φ : Ω → Fin n → 𝕜) (κ : WeightedKnot Ω N) :
    knotGramMatrix φ κ ∈ rescaledGramHull φ :=
  mem_convexHull_of_exists_fintype κ.α (fun j ↦ rankOneOuter (christoffelRescale φ (κ.x j)))
    κ.α_nonneg κ.sum_α (fun j ↦ ⟨κ.x j, rfl⟩) rfl

/-- Carathéodory exhaustion of `rescaledGramHull φ` for `N ≥ dim_ℝ span_ℝ {ψ(x) ψ(x)^*} + 1`. -/
theorem range_knotGramMatrix_eq_rescaledGramHull (φ : Ω → Fin n → 𝕜)
    (hN : Module.finrank ℝ
      (Submodule.span ℝ (Set.range fun x : Ω ↦ rankOneOuter (christoffelRescale φ x))) + 1 ≤ N) :
    Set.range (knotGramMatrix φ (N := N)) = rescaledGramHull φ := by
  refine Set.Subset.antisymm (by rintro _ ⟨κ, rfl⟩; exact knotGramMatrix_mem_rescaledGramHull φ κ)
    fun A hA ↦ ?_
  obtain ⟨x, α, hα_pos, hα_sum, hsum⟩ := exists_pos_convex_sum_eq_of_mem_convexHull
    (fun x : Ω ↦ rankOneOuter (christoffelRescale φ x)) hA hN
  exact ⟨⟨x, α, hα_pos, hα_sum⟩, hsum⟩

/-- A weighted knot configuration `κStar` maximizes `det(A_κ)` over `WeightedKnot Ω N`. -/
def IsDetMaximizer (φ : Ω → Fin n → 𝕜) (κStar : WeightedKnot Ω N) : Prop :=
  ∀ κ : WeightedKnot Ω N,
    RCLike.re (knotGramMatrix φ κ).det ≤ RCLike.re (knotGramMatrix φ κStar).det
theorem isDetMaximizer_def (φ : Ω → Fin n → 𝕜) (κStar : WeightedKnot Ω N) :
    IsDetMaximizer φ κStar ↔ ∀ κ : WeightedKnot Ω N,
      RCLike.re (knotGramMatrix φ κ).det ≤ RCLike.re (knotGramMatrix φ κStar).det := by
  rw [IsDetMaximizer]
@[simp, grind =] theorem isDetMaximizer_iff (φ : Ω → Fin n → 𝕜) (κStar : WeightedKnot Ω N) :
    IsDetMaximizer φ κStar ↔ ∀ κ : WeightedKnot Ω N,
      RCLike.re (knotGramMatrix φ κ).det ≤ RCLike.re (knotGramMatrix φ κStar).det :=
  isDetMaximizer_def φ κStar

/-- Equivalence of `IsDetMaximizer` with scalar-order maximization for nonzero `n`. -/
theorem isDetMaximizer_iff_det_le [NeZero n] (φ : Ω → Fin n → 𝕜) (κStar : WeightedKnot Ω N) :
    IsDetMaximizer φ κStar ↔
      ∀ κ : WeightedKnot Ω N, (knotGramMatrix φ κ).det ≤ (knotGramMatrix φ κStar).det := by
  rw [isDetMaximizer_iff]; refine forall_congr' fun κ ↦ ?_
  have him1 := (det_le_one_of_mem_rescaledGramHull (knotGramMatrix_mem_rescaledGramHull φ κ)).1
  have him2 := (det_le_one_of_mem_rescaledGramHull (knotGramMatrix_mem_rescaledGramHull φ κStar)).1
  conv_rhs => rw [RCLike.le_iff_re_im, him1, him2]
  exact (and_iff_left rfl).symm

/-- **D-optimal design theorem**: for nonzero `n` and any `φ : Ω → Fin n → 𝕜`, `I_n ∈ outerCone φ`,
`I_n ∈ rescaledGramHull φ`, and existence plus identity rigidity of `N`-node determinant maximizers
for all `N ≥ dim_𝕜 span_𝕜 {φ(x) φ(x)^* : x ∈ Ω} + 1` are equivalent. -/
theorem d_optimal_design_tfae [NeZero n] (φ : Ω → Fin n → 𝕜) :
    List.TFAE [(1 : Matrix (Fin n) (Fin n) 𝕜) ∈ outerCone φ,
      (1 : Matrix (Fin n) (Fin n) 𝕜) ∈ rescaledGramHull φ,
      ∀ M : ℕ,
        Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range fun x : Ω ↦ rankOneOuter (φ x))) + 1 ≤ M →
        (∃ κStar : WeightedKnot Ω M, IsDetMaximizer φ κStar ∧ knotGramMatrix φ κStar = 1) ∧
        ∀ κ : WeightedKnot Ω M, IsDetMaximizer φ κ → knotGramMatrix φ κ = 1] := by
  tfae_have 1 ↔ 2 := one_mem_outerCone_iff_mem_rescaledGramHull φ
  tfae_have 2 → 3 := by
    intro h2 M hM
    have hdim : Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun x : Ω ↦ rankOneOuter (christoffelRescale φ x))) =
        Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range fun x : Ω ↦ rankOneOuter (φ x))) := by
      rw [finrank_real_span_rankOneOuter_eq (christoffelRescale φ),
        span_rankOneOuter_christoffelRescale φ]
    have hmem_range : (1 : Matrix (Fin n) (Fin n) 𝕜) ∈ Set.range (knotGramMatrix φ (N := M)) := by
      rwa [range_knotGramMatrix_eq_rescaledGramHull φ (hdim.symm ▸ hM)]
    obtain ⟨κStar, hκStar_eq⟩ := hmem_range
    have hκStar_max : IsDetMaximizer φ κStar := fun κ ↦ by
      rw [hκStar_eq, Matrix.det_one, RCLike.one_re]
      exact (det_le_one_of_mem_rescaledGramHull (knotGramMatrix_mem_rescaledGramHull φ κ)).2.2.1
    refine ⟨⟨κStar, hκStar_max, hκStar_eq⟩, fun κ hκ_max ↦ ?_⟩
    have hge1 : 1 ≤ RCLike.re (knotGramMatrix φ κ).det := by
      have h := hκ_max κStar; rwa [hκStar_eq, Matrix.det_one, RCLike.one_re] at h
    have hle1 : RCLike.re (knotGramMatrix φ κ).det ≤ 1 :=
      (det_le_one_of_mem_rescaledGramHull (knotGramMatrix_mem_rescaledGramHull φ κ)).2.2.1
    exact ((re_det_eq_one_iff_eq_one_of_mem_rescaledGramHull
      (knotGramMatrix_mem_rescaledGramHull φ κ)).mp (le_antisymm hle1 hge1)).symm
  tfae_have 3 → 2 := by
    intro h3; obtain ⟨⟨κStar, -, hκStar_eq⟩, -⟩ := h3 _ le_rfl
    rw [← hκStar_eq]; exact knotGramMatrix_mem_rescaledGramHull φ κStar
  tfae_finish

/-- Recovered quadrature/frame weight `μ_j = α_j * ω_n(x_j)` associated to `φ` and `κ`. -/
noncomputable def dOptimalWeight (φ : Ω → Fin n → 𝕜) (κ : WeightedKnot Ω N) (j : Fin N) : ℝ :=
  κ.α j * christoffelWeight φ (κ.x j)
theorem dOptimalWeight_def (φ : Ω → Fin n → 𝕜) (κ : WeightedKnot Ω N) :
    dOptimalWeight φ κ = fun j ↦ κ.α j * christoffelWeight φ (κ.x j) :=
  funext fun _ ↦ by rw [dOptimalWeight]
@[simp, grind =] theorem dOptimalWeight_apply (φ : Ω → Fin n → 𝕜) (κ : WeightedKnot Ω N)
    (j : Fin N) : dOptimalWeight φ κ j = κ.α j * christoffelWeight φ (κ.x j) := by
  rw [dOptimalWeight]

/-- Nonnegativity of every recovered weight `dOptimalWeight φ κ j`. -/
theorem dOptimalWeight_nonneg (φ : Ω → Fin n → 𝕜) (κ : WeightedKnot Ω N) (j : Fin N) :
    0 ≤ dOptimalWeight φ κ j :=
  mul_nonneg (κ.α_nonneg j) (christoffelWeight_nonneg φ (κ.x j))

/-- Rewriting `knotGramMatrix φ κ` as the `dOptimalWeight`-sum of unrescaled outer products. -/
theorem sum_dOptimalWeight_rankOneOuter (φ : Ω → Fin n → 𝕜) (κ : WeightedKnot Ω N) :
    ∑ j : Fin N, dOptimalWeight φ κ j • rankOneOuter (φ (κ.x j)) = knotGramMatrix φ κ := by
  rw [knotGramMatrix_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [dOptimalWeight_apply, rankOneOuter_christoffelRescale, smul_smul]

/-- Weight recovery for `D`-optimal design when `knotGramMatrix φ κStar = I_n`. -/
theorem eq_one_sum_dOptimalWeight_of_knotGramMatrix_eq_one {φ : Ω → Fin n → 𝕜}
    {κStar : WeightedKnot Ω N} (hκ : knotGramMatrix φ κStar = 1) :
    (∀ j : Fin N, 0 ≤ dOptimalWeight φ κStar j) ∧
      (1 : Matrix (Fin n) (Fin n) 𝕜) =
        ∑ j : Fin N, dOptimalWeight φ κStar j • rankOneOuter (φ (κStar.x j)) :=
  ⟨dOptimalWeight_nonneg φ κStar, (sum_dOptimalWeight_rankOneOuter φ κStar).trans hκ |>.symm⟩

/-- Strictly positive filtered node-weight extraction from `knotGramMatrix φ κStar = I_n`. -/
theorem exists_pos_weights_eq_one_of_knotGramMatrix_eq_one {φ : Ω → Fin n → 𝕜}
    {κStar : WeightedKnot Ω N} (hκ : knotGramMatrix φ κStar = 1) :
    ∃ (M : ℕ) (_ : M ≤ N) (y : Fin M → Ω) (μ : Fin M → ℝ),
      (∀ i : Fin M, 0 < μ i) ∧
        (1 : Matrix (Fin n) (Fin n) 𝕜) = ∑ i : Fin M, μ i • rankOneOuter (φ (y i)) := by
  classical
  let s : Finset (Fin N) := Finset.univ.filter fun j ↦ 0 < dOptimalWeight φ κStar j
  let e : Fin s.card ≃ {j // j ∈ s} := s.equivFin.symm
  refine ⟨s.card, (Finset.card_le_univ s).trans_eq (Fintype.card_fin N),
    fun i ↦ κStar.x (e i).1, fun i ↦ dOptimalWeight φ κStar (e i).1,
    fun i ↦ (Finset.mem_filter.mp (e i).2).2, ?_⟩
  let term : Fin N → Matrix (Fin n) (Fin n) 𝕜 :=
    fun j ↦ dOptimalWeight φ κStar j • rankOneOuter (φ (κStar.x j))
  have hsum : ∑ i : Fin s.card, term (e i).1 = ∑ j : Fin N, term j :=
    (Equiv.sum_comp e fun p : {j // j ∈ s} ↦ term p.1).trans <|
      (Finset.sum_coe_sort s term).trans <|
        Finset.sum_subset (Finset.subset_univ s) fun j _ hjs ↦ by
          have hw0 : dOptimalWeight φ κStar j = 0 :=
            le_antisymm (not_lt.mp fun hlt ↦ hjs (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩))
              (dOptimalWeight_nonneg φ κStar j)
          dsimp [term]; rw [hw0, zero_smul]
  exact (hsum.trans ((sum_dOptimalWeight_rankOneOuter φ κStar).trans hκ)).symm

private lemma conjInvSqrtEquiv_image_range {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef)
    (φTilde : Ω → Fin n → 𝕜) :
    conjInvSqrtEquiv hF '' (Set.range fun x : Ω ↦ rankOneOuter (φTilde x)) =
      Set.range fun x : Ω ↦ rankOneOuter (posDefInvSqrt hF *ᵥ φTilde x) := by
  rw [← Set.range_comp]; ext A
  simp [Function.comp_def, conjInvSqrtEquiv,
    hermitian_mul_rankOneOuter_mul (isHermitian_posDefInvSqrt hF)]

/-- Cone reduction via `F^{-1/2}` for any positive definite matrix `F`. -/
theorem mem_outerCone_iff_one_mem_outerCone_posDefInvSqrt {F : Matrix (Fin n) (Fin n) 𝕜}
    (hF : F.PosDef) (φTilde : Ω → Fin n → 𝕜) :
    F ∈ outerCone φTilde ↔
      (1 : Matrix (Fin n) (Fin n) 𝕜) ∈ outerCone (fun x ↦ posDefInvSqrt hF *ᵥ φTilde x) := by
  let eR := (conjInvSqrtEquiv hF).restrictScalars ℝ
  have heF : eR F = 1 := posDefInvSqrt_mul_self_mul_posDefInvSqrt hF
  let S₁ := Set.range fun x : Ω ↦ rankOneOuter (φTilde x)
  let S₂ := Set.range fun x : Ω ↦ rankOneOuter (posDefInvSqrt hF *ᵥ φTilde x)
  have himg : (eR : Matrix _ _ 𝕜 → Matrix _ _ 𝕜) '' S₁ = S₂ :=
    conjInvSqrtEquiv_image_range hF φTilde
  simp only [mem_outerCone_iff, mem_coneHull_iff]; constructor
  · intro hmem
    have hle : PointedCone.hull ℝ S₁ ≤ PointedCone.comap eR.toLinearMap (PointedCone.hull ℝ S₂) :=
      Submodule.span_le.mpr fun z hz ↦ Submodule.subset_span (himg ▸ ⟨z, hz, rfl⟩)
    simpa [heF] using hle hmem
  · intro hmem
    have hsymm_img : (eR.symm : Matrix _ _ 𝕜 → Matrix _ _ 𝕜) '' S₂ = S₁ := by
      rw [← himg]; ext X; simp
    have hle : PointedCone.hull ℝ S₂ ≤
        PointedCone.comap eR.symm.toLinearMap (PointedCone.hull ℝ S₁) :=
      Submodule.span_le.mpr fun z hz ↦ Submodule.subset_span (hsymm_img ▸ ⟨z, hz, rfl⟩)
    have hsymm1 : eR.symm 1 = F := by rw [← heF, LinearEquiv.symm_apply_apply]
    simpa [hsymm1] using hle hmem

/-- Span dimension invariance under `F^{-1/2}` transformation of `φTilde`. -/
theorem finrank_span_rankOneOuter_posDefInvSqrt {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef)
    (φTilde : Ω → Fin n → 𝕜) :
    Module.finrank 𝕜
      (Submodule.span 𝕜 (Set.range fun x : Ω ↦ rankOneOuter (posDefInvSqrt hF *ᵥ φTilde x))) =
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range fun x : Ω ↦ rankOneOuter (φTilde x))) := by
  have hmap : (Submodule.span 𝕜 (Set.range fun x : Ω ↦ rankOneOuter (φTilde x))).map
      (conjInvSqrtEquiv hF).toLinearMap =
      Submodule.span 𝕜 (Set.range fun x : Ω ↦ rankOneOuter (posDefInvSqrt hF *ᵥ φTilde x)) := by
    rw [LinearMap.map_span]; simp only [LinearEquiv.coe_coe, conjInvSqrtEquiv_image_range]
  rw [← hmap, (conjInvSqrtEquiv hF).finrank_map_eq]

/-- Recovery of `F = ∑ j, μ_j φ̃(x_j) φ̃(x_j)^*` from `I_n = ∑ j, μ_j φ(x_j) φ(x_j)^*`. -/
theorem eq_sum_rankOneOuter_of_posDefInvSqrt_eq_one {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef)
    (φTilde : Ω → Fin n → 𝕜) (x : Fin N → Ω) (μ : Fin N → ℝ)
    (h1 : (1 : Matrix (Fin n) (Fin n) 𝕜) =
      ∑ j : Fin N, μ j • rankOneOuter (posDefInvSqrt hF *ᵥ φTilde (x j))) :
    F = ∑ j : Fin N, μ j • rankOneOuter (φTilde (x j)) := by
  let eR := (conjInvSqrtEquiv hF).restrictScalars ℝ
  calc F = eR.symm (∑ j : Fin N, μ j • rankOneOuter (posDefInvSqrt hF *ᵥ φTilde (x j))) := by
        rw [← h1]; exact (posDefSqrt_mul_one_mul_posDefSqrt hF).symm
    _ = ∑ j : Fin N, μ j • eR.symm (rankOneOuter (posDefInvSqrt hF *ᵥ φTilde (x j))) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ eR.symm.map_smul (μ j) _
    _ = ∑ j : Fin N, μ j • rankOneOuter (φTilde (x j)) := Finset.sum_congr rfl fun j _ ↦ by
        congr 1
        change posDefSqrt hF * rankOneOuter (posDefInvSqrt hF *ᵥ φTilde (x j)) * posDefSqrt hF = _
        rw [hermitian_mul_rankOneOuter_mul (isHermitian_posDefSqrt hF), Matrix.mulVec_mulVec,
          posDefSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]

/-- `D`-optimal operator realization via `F^{-1/2}` reduction for `F ∈ outerCone φTilde`. -/
theorem eq_sum_posDefInvSqrt_dOptimalWeight_of_isDetMaximizer [NeZero n]
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) (φTilde : Ω → Fin n → 𝕜)
    (hF_mem : F ∈ outerCone φTilde)
    (hN : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range fun x : Ω ↦ rankOneOuter (φTilde x))) + 1 ≤
      N) :
    let φ : Ω → Fin n → 𝕜 := fun x ↦ posDefInvSqrt hF *ᵥ φTilde x
    (∃ κStar : WeightedKnot Ω N, IsDetMaximizer φ κStar ∧ knotGramMatrix φ κStar = 1) ∧
      ∀ κ : WeightedKnot Ω N, IsDetMaximizer φ κ →
        (∀ j : Fin N, 0 ≤ dOptimalWeight φ κ j) ∧
          F = ∑ j : Fin N, dOptimalWeight φ κ j • rankOneOuter (φTilde (κ.x j)) := by
  let φ : Ω → Fin n → 𝕜 := fun x ↦ posDefInvSqrt hF *ᵥ φTilde x
  have h1_cone := (mem_outerCone_iff_one_mem_outerCone_posDefInvSqrt hF φTilde).mp hF_mem
  have hN_φ : Module.finrank 𝕜
      (Submodule.span 𝕜 (Set.range fun x : Ω ↦ rankOneOuter (φ x))) + 1 ≤ N := by
    rwa [finrank_span_rankOneOuter_posDefInvSqrt hF φTilde]
  have h13 := (d_optimal_design_tfae φ).out 1 3
  obtain ⟨hex, huniq⟩ := h13.mp h1_cone N hN_φ; refine ⟨hex, fun κ hκ_max ↦ ?_⟩
  obtain ⟨hnn, hsum1⟩ := eq_one_sum_dOptimalWeight_of_knotGramMatrix_eq_one (huniq κ hκ_max)
  exact ⟨hnn, eq_sum_rankOneOuter_of_posDefInvSqrt_eq_one hF φTilde κ.x (dOptimalWeight φ κ) hsum1⟩

end WithContext
end DOptimalDesign

/-! ### 4. Indicator-Function Optimization Example on `ℕ` -/

section IndicatorExample
/-- Single-spike indicator family `φ₁ : ℕ → Fin 1 → ℝ` equal to `1` at `x₀` and `0` elsewhere. -/
def dDesignExamplePhi (x₀ : ℕ) (x : ℕ) : Fin 1 → ℝ := fun _ ↦ if x = x₀ then 1 else 0
theorem dDesignExamplePhi_def (x₀ : ℕ) :
    dDesignExamplePhi x₀ = fun x _ ↦ if x = x₀ then 1 else 0 :=
  funext fun _ ↦ funext fun _ ↦ by rw [dDesignExamplePhi]
@[simp, grind =] theorem dDesignExamplePhi_apply (x₀ x : ℕ) (k : Fin 1) :
    dDesignExamplePhi x₀ x k = if x = x₀ then 1 else 0 := by rw [dDesignExamplePhi]

/-- For `φ₁ = dDesignExamplePhi x₀`, `christoffelFun φ₁ x = φ₁ x 0`. -/
theorem christoffelFun_dDesignExamplePhi (x₀ x : ℕ) :
    christoffelFun (dDesignExamplePhi x₀) x = dDesignExamplePhi x₀ x 0 := by
  rw [christoffelFun_apply, Fintype.sum_unique, Fin.default_eq_zero, dDesignExamplePhi_apply]
  split_ifs <;> norm_num

/-- For `φ₁ = dDesignExamplePhi x₀`, `christoffelWeight φ₁ x = φ₁ x 0`. -/
theorem christoffelWeight_dDesignExamplePhi (x₀ x : ℕ) :
    christoffelWeight (dDesignExamplePhi x₀) x = dDesignExamplePhi x₀ x 0 := by
  rw [christoffelWeight_apply, christoffelFun_dDesignExamplePhi, dDesignExamplePhi_apply]
  split_ifs <;> norm_num at *

/-- For `φ₁ = dDesignExamplePhi x₀`, Christoffel rescaling leaves `φ₁` unchanged (`ψ = φ₁`). -/
theorem christoffelRescale_dDesignExamplePhi (x₀ : ℕ) :
    christoffelRescale (dDesignExamplePhi x₀) = dDesignExamplePhi x₀ := by
  ext x k; rw [christoffelRescale_apply, christoffelWeight_dDesignExamplePhi,
    dDesignExamplePhi_apply, dDesignExamplePhi_apply]; split_ifs <;> simp

/-- In the single-spike indicator example, `A ∈ outerCone φ₁ ↔ 0 ≤ A 0 0` (`C_{φ₁} = [0, ∞)`). -/
theorem mem_outerCone_dDesignExamplePhi_iff (x₀ : ℕ) (A : Matrix (Fin 1) (Fin 1) ℝ) :
    A ∈ outerCone (dDesignExamplePhi x₀) ↔ 0 ≤ A 0 0 := by
  have hne : (Set.range fun x : ℕ ↦ rankOneOuter (dDesignExamplePhi x₀ x)).Nonempty :=
    ⟨rankOneOuter (dDesignExamplePhi x₀ x₀), x₀, rfl⟩
  rw [mem_outerCone_iff, mem_coneHull_iff_exists_sum_fin hne]; constructor
  · rintro ⟨N, _, w, v, hw, hv, rfl⟩; rw [Matrix.sum_apply]; refine Finset.sum_nonneg fun j _ ↦ ?_
    obtain ⟨x, hx⟩ := hv j; dsimp only at hx
    rw [← hx, Matrix.smul_apply, rankOneOuter_apply, smul_eq_mul]
    refine mul_nonneg (hw j) ?_; rw [dDesignExamplePhi_apply]; split_ifs <;> norm_num
  · intro hA; refine ⟨1, Nat.zero_lt_one, fun _ ↦ A 0 0,
      fun _ ↦ rankOneOuter (dDesignExamplePhi x₀ x₀), fun _ ↦ hA, fun _ ↦ ⟨x₀, rfl⟩, ?_⟩
    ext i j; fin_cases i; fin_cases j; simp

/-- In the single-spike indicator example, `A ∈ rescaledGramHull φ₁ ↔ A 0 0 ∈ [0, 1]`. -/
theorem mem_rescaledGramHull_dDesignExamplePhi_iff (x₀ : ℕ) (A : Matrix (Fin 1) (Fin 1) ℝ) :
    A ∈ rescaledGramHull (dDesignExamplePhi x₀) ↔ A 0 0 ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · intro hA; obtain ⟨hpsd, -, htr_le, -⟩ := trace_le_of_mem_rescaledGramHull hA
    have htr_eq : A.trace = A 0 0 := by simp [Matrix.trace, Matrix.diag]
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (fun _ ↦ (1 : ℝ))
    exact ⟨by simpa [dotProduct, Matrix.mulVec] using hq, by simpa [htr_eq] using htr_le⟩
  · rintro ⟨h0, h1⟩; rw [mem_rescaledGramHull_iff, christoffelRescale_dDesignExamplePhi]
    let w : Fin 2 → ℝ := ![A 0 0, 1 - A 0 0]; let y : Fin 2 → ℕ := ![x₀, x₀ + 1]
    refine mem_convexHull_of_exists_fintype w (fun j ↦ rankOneOuter (dDesignExamplePhi x₀ (y j)))
      (Fin.forall_fin_two.mpr ⟨by simpa [w] using h0, by simp [w]; linarith⟩)
      (by simp [w, Fin.sum_univ_two]) (fun j ↦ ⟨y j, rfl⟩) ?_
    ext i k; fin_cases i; fin_cases k; simp [w, y, Fin.sum_univ_two]

/-- For `N = 2` knots `κ : WeightedKnot ℕ 2`, `det(A_κ)` equals `∑ j : Fin 2, α_j φ₁(x_j)`. -/
theorem det_knotGramMatrix_dDesignExamplePhi (x₀ : ℕ) (κ : WeightedKnot ℕ 2) :
    (knotGramMatrix (dDesignExamplePhi x₀) κ).det =
      ∑ j : Fin 2, κ.α j * dDesignExamplePhi x₀ (κ.x j) 0 := by
  rw [Matrix.det_unique, Fin.default_eq_zero, knotGramMatrix_apply,
    christoffelRescale_dDesignExamplePhi]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.ofReal_real_eq_id, id_eq, star_trivial, dDesignExamplePhi_apply]
  split_ifs <;> ring

/-- For `N = 2`, `κ` maximizes `det(A_κ)` iff both sample nodes hit the support point `x₀`. -/
theorem isDetMaximizer_dDesignExamplePhi_iff (x₀ : ℕ) (κ : WeightedKnot ℕ 2) :
    IsDetMaximizer (dDesignExamplePhi x₀) κ ↔ ∀ j : Fin 2, κ.x j = x₀ := by
  have hval_le : ∀ x : ℕ, dDesignExamplePhi x₀ x 0 ≤ 1 := fun x ↦ by
    rw [dDesignExamplePhi_apply]; split_ifs <;> norm_num
  have hdet_le_one : ∀ κ' : WeightedKnot ℕ 2,
      (knotGramMatrix (dDesignExamplePhi x₀) κ').det ≤ 1 := fun κ' ↦ by
    rw [det_knotGramMatrix_dDesignExamplePhi]
    exact (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hval_le _) (κ'.α_nonneg j)).trans
      (by simpa using κ'.sum_α.le)
  rw [isDetMaximizer_iff]; constructor
  · intro hmax j₀
    let κ₀ : WeightedKnot ℕ 2 :=
      ⟨fun _ ↦ x₀, fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
    have hκ₀_det : (knotGramMatrix (dDesignExamplePhi x₀) κ₀).det = 1 := by
      rw [det_knotGramMatrix_dDesignExamplePhi, Fin.sum_univ_two]; simp [κ₀]; norm_num
    have hge1 : 1 ≤ (knotGramMatrix (dDesignExamplePhi x₀) κ).det := by
      have hm := hmax κ₀; simp only [RCLike.re_to_real] at hm; rwa [hκ₀_det] at hm
    by_contra hne
    have hlt_j₀ : κ.α j₀ * dDesignExamplePhi x₀ (κ.x j₀) 0 < κ.α j₀ * 1 := by
      rw [dDesignExamplePhi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero, mul_one]
      exact κ.α_pos j₀
    have hlt_sum := Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hval_le _)
      (κ.α_nonneg j)) ⟨j₀, Finset.mem_univ j₀, hlt_j₀⟩
    rw [det_knotGramMatrix_dDesignExamplePhi] at hge1
    have hsum1 : ∑ j : Fin 2, κ.α j * 1 = 1 := by simpa using κ.sum_α
    linarith
  · intro hall κ'
    have hκ_det : (knotGramMatrix (dDesignExamplePhi x₀) κ).det = 1 := by
      rw [det_knotGramMatrix_dDesignExamplePhi]
      have h1 : ∀ j : Fin 2, dDesignExamplePhi x₀ (κ.x j) 0 = 1 := fun j ↦ by simp [hall j]
      simp_rw [h1, mul_one]; exact κ.sum_α
    simp only [RCLike.re_to_real]; rw [hκ_det]; exact hdet_le_one κ'

end IndicatorExample

/-! ### 5. Joint Non-Vacuity Benchmark on a Complex Trigonometric System over `[0, 1]` -/

section JointTrigonometricBenchmark
private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

/-- Two-element complex trigonometric basis `{1, x ↦ exp(2πi x)}` on `unitInterval = [0, 1]`. -/
noncomputable def trigBasisFun : Fin 2 → unitInterval → ℂ
  | 0, _ => 1 | 1, ω => Complex.exp (2 * Real.pi * Complex.I * (ω.1 : ℂ))
@[simp, grind =] theorem trigBasisFun_zero (ω : unitInterval) : trigBasisFun 0 ω = 1 := by
  rw [trigBasisFun]
@[simp, grind =] theorem trigBasisFun_one (ω : unitInterval) :
    trigBasisFun 1 ω = Complex.exp (2 * Real.pi * Complex.I * (ω.1 : ℂ)) := by rw [trigBasisFun]

private lemma trigBasisFun_one_eq_mul_I (ω : unitInterval) :
    trigBasisFun 1 ω = Complex.exp (((2 * Real.pi * ω.1 : ℝ) : ℂ) * Complex.I) := by
  rw [trigBasisFun_one]; congr 1; push_cast; ring
private lemma trigBasisFun_one_quarters :
    trigBasisFun 1 ⟨0, by norm_num⟩ = 1 ∧ trigBasisFun 1 ⟨1 / 4, by norm_num⟩ = Complex.I ∧
      trigBasisFun 1 ⟨1 / 2, by norm_num⟩ = -1 ∧
      trigBasisFun 1 ⟨3 / 4, by norm_num⟩ = -Complex.I := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [trigBasisFun_one_eq_mul_I]
    have h : (2 * Real.pi * (1 / 4 : ℝ)) = Real.pi / 2 := by ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  · rw [trigBasisFun_one]
    have h : (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_pi_mul_I]
  · rw [trigBasisFun_one]
    have h : (2 : ℂ) * Real.pi * Complex.I * ((3 / 4 : ℝ) : ℂ) =
        ((Real.pi : ℂ) + ((Real.pi / 2 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [h, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

/-- Complex two-dimensional trigonometric subspace `span_ℂ {1, exp(2πi x)}` on `[0, 1]`. -/
noncomputable def trigSubspace : Submodule ℂ (unitInterval → ℂ) :=
  Submodule.span ℂ (Set.range trigBasisFun)
theorem trigSubspace_def : trigSubspace = Submodule.span ℂ (Set.range trigBasisFun) := by
  rw [trigSubspace]

/-- Continuous frame map `ω ↦ (1, exp(2πi ω))` from `[0, 1]` into `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def trigFrame (ω : unitInterval) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun k : Fin 2 ↦ trigBasisFun k ω)
theorem trigFrame_def :
    trigFrame = fun ω : unitInterval ↦ WithLp.toLp 2 (fun k : Fin 2 ↦ trigBasisFun k ω) :=
  funext fun _ ↦ by rw [trigFrame]
@[simp, grind =] theorem trigFrame_apply (ω : unitInterval) (k : Fin 2) :
    trigFrame ω k = trigBasisFun k ω := by rw [trigFrame]

/-- Finite-dimensionality of `trigSubspace` over `ℂ`. -/
instance instFiniteDimensionalTrigSubspace : FiniteDimensional ℂ trigSubspace := by
  rw [trigSubspace_def]; exact FiniteDimensional.span_of_finite ℂ (Set.finite_range trigBasisFun)

private lemma linearIndependent_trigBasisFun : LinearIndependent ℂ trigBasisFun := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  obtain ⟨vq0, -, vq2, -⟩ := trigBasisFun_one_quarters
  have h0 := congr_fun hc ⟨0, by norm_num⟩; have h1 := congr_fun hc ⟨1 / 2, by norm_num⟩
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    trigBasisFun_zero, mul_one, vq0, vq2, mul_neg_one] at h0 h1
  exact Fin.forall_fin_two.mpr ⟨by linear_combination (h0 + h1) / 2,
    by linear_combination (h0 - h1) / 2⟩

/-- `trigSubspace` has complex dimension `2`. -/
theorem finrank_trigSubspace : Module.finrank ℂ trigSubspace = 2 := by
  rw [trigSubspace_def, finrank_span_eq_card linearIndependent_trigBasisFun, Fintype.card_fin]

private noncomputable def trigRealBasis : Fin 3 → unitInterval → ℝ
  | 0, _ => 1 | 1, ω => Real.cos (2 * Real.pi * ω.1) | 2, ω => Real.sin (2 * Real.pi * ω.1)
private lemma reSubspace_trigSubspace_eq :
    reSubspace trigSubspace = Submodule.span ℝ (Set.range trigRealBasis) := by
  apply le_antisymm
  · intro g hg; obtain ⟨f, hf, rfl⟩ := mem_reSubspace_iff.mp hg; rw [trigSubspace_def] at hf
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
    have hg_eq : reFun (∑ k : Fin 2, c k • trigBasisFun k) = (c 0).re • trigRealBasis 0 +
        (c 1).re • trigRealBasis 1 + (-(c 1).im) • trigRealBasis 2 := by
      ext ω; simp only [Fin.sum_univ_two, reFun_apply, RCLike.re_to_complex, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, trigBasisFun_zero, trigBasisFun_one_eq_mul_I, mul_one,
        trigRealBasis]
      rw [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]; ring
    rw [hg_eq]; exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩; revert i; refine forall_fin_three ?_ ?_ ?_
    · refine mem_reSubspace_iff.mpr ⟨trigBasisFun 0, ?_, by ext ω; simp [trigRealBasis]⟩
      rw [trigSubspace_def]; exact Submodule.subset_span ⟨0, rfl⟩
    · refine mem_reSubspace_iff.mpr ⟨trigBasisFun 1, ?_, ?_⟩
      · rw [trigSubspace_def]; exact Submodule.subset_span ⟨1, rfl⟩
      · ext ω; rw [reFun_apply, RCLike.re_to_complex, trigBasisFun_one_eq_mul_I,
          Complex.exp_ofReal_mul_I_re, trigRealBasis]
    · refine mem_reSubspace_iff.mpr ⟨(-Complex.I) • trigBasisFun 1, ?_, ?_⟩
      · rw [trigSubspace_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · ext ω; rw [reFun_apply, RCLike.re_to_complex, Pi.smul_apply, smul_eq_mul,
          trigBasisFun_one_eq_mul_I, neg_mul, Complex.neg_re, Complex.I_mul_re,
          Complex.exp_ofReal_mul_I_im, neg_neg, trigRealBasis]

/-- `trigSubspace` has effective real dimension `3`, strictly exceeding `dim_ℂ trigSubspace = 2`. -/
theorem effDim_trigSubspace : effDim trigSubspace = 3 := by
  rw [effDim_def, reSubspace_trigSubspace_eq]
  have hli : LinearIndependent ℝ trigRealBasis := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have h0 := congr_fun ha ⟨0, by norm_num⟩; have h1 := congr_fun ha ⟨1 / 2, by norm_num⟩
    have h2 := congr_fun ha ⟨1 / 4, by norm_num⟩
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      trigRealBasis, mul_one] at h0 h1 h2
    have h0' : a 0 + a 1 = 0 := by simpa using h0
    have h1' : a 0 - a 1 = 0 := by
      have hp : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
      rw [hp, Real.cos_pi, Real.sin_pi] at h1; linarith
    have h2' : a 0 + a 2 = 0 := by
      have hp : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
      rw [hp, Real.cos_pi_div_two, Real.sin_pi_div_two] at h2; linarith
    exact forall_fin_three (by linarith) (by linarith) (by linarith)
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- `trigSubspace` is not closed under complex conjugation. -/
theorem conjSubspace_trigSubspace_ne : conjSubspace trigSubspace ≠ trigSubspace := fun heq ↦ by
  have hdim := (effDim_eq_finrank_iff_conjSubspace_eq trigSubspace).mpr heq
  rw [effDim_trigSubspace, finrank_trigSubspace] at hdim; omega

private lemma continuous_trigBasisFun : ∀ k : Fin 2, Continuous (trigBasisFun k) :=
  Fin.forall_fin_two.mpr ⟨continuous_const, Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val))⟩
private lemma norm_trigBasisFun : ∀ (k : Fin 2) (ω : unitInterval), ‖trigBasisFun k ω‖ = 1 :=
  Fin.forall_fin_two.mpr ⟨fun _ ↦ by simp, fun ω ↦ by
    rw [trigBasisFun_one_eq_mul_I, Complex.norm_exp_ofReal_mul_I]⟩

/-- Every function in `trigSubspace` belongs to `L_p([0, 1], volume; ℂ)` for all `p : ℝ≥0∞`. -/
theorem memLp_of_mem_trigSubspace {p : ℝ≥0∞} {f : unitInterval → ℂ} (hf : f ∈ trigSubspace) :
    MemLp f p (volume : Measure unitInterval) := by
  rw [trigSubspace_def] at hf
  refine Submodule.span_induction ?_ MemLp.zero
    (fun _ _ _ _ h1 h2 ↦ h1.add h2) (fun c _ _ h1 ↦ h1.const_smul c) hf
  rintro _ ⟨k, rfl⟩; exact MemLp.of_bound (continuous_trigBasisFun k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ (norm_trigBasisFun k ω).le)

/-- Every function in `trigSubspace` is Lebesgue-integrable on `[0, 1]`. -/
theorem integrable_of_mem_trigSubspace {f : unitInterval → ℂ} (hf : f ∈ trigSubspace) :
    Integrable f (volume : Measure unitInterval) :=
  memLp_one_iff_integrable.mp (memLp_of_mem_trigSubspace hf)

private lemma integral_trigBasisFun_one : (∫ ω : unitInterval, trigBasisFun 1 ω ∂volume) = 0 := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc_ne : c ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  simp_rw [trigBasisFun_one]; change (∫ ω : unitInterval, Complex.exp (c * (ω.1 : ℂ)) ∂volume) = 0
  rw [unitInterval.volume_def,
    integral_subtype_comap measurableSet_Icc (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    integral_exp_mul_complex hc_ne]; simp [c, Complex.exp_two_pi_mul_I]
private lemma orthonormal_trigBasisFun : ∀ k l : Fin 2,
    (∫ ω : unitInterval, trigBasisFun k ω * star (trigBasisFun l ω) ∂volume) =
      if k = l then 1 else 0 :=
  Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by simp [probReal_univ], by
      simp only [Fin.zero_ne_one, ↓reduceIte, trigBasisFun_zero, one_mul, Complex.star_def]
      rw [integral_conj, integral_trigBasisFun_one, map_zero]⟩,
    Fin.forall_fin_two.mpr ⟨by
      simp only [Ne.symm Fin.zero_ne_one, ↓reduceIte, trigBasisFun_zero, star_one, mul_one]
      exact integral_trigBasisFun_one, by
      simp only [↓reduceIte]
      have hnorm : ∀ ω : unitInterval, trigBasisFun 1 ω * star (trigBasisFun 1 ω) = 1 := fun ω ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          norm_trigBasisFun 1 ω, one_pow, Complex.ofReal_one]
      simp_rw [hnorm]; simp [probReal_univ]⟩⟩

/-- Measurability of the continuous trigonometric frame `trigFrame`. -/
theorem measurable_trigFrame : Measurable trigFrame :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp
    (continuous_pi fun k ↦ continuous_trigBasisFun k)).measurable

/-- `trigFrame` forms a continuous Parseval frame on `([0, 1], volume)` in `ℂ²`. -/
theorem isParsevalMuFrame_trigFrame :
    IsParsevalMuFrame (𝕜 := ℂ) (volume : Measure unitInterval) trigFrame :=
  (orthonormal_iff_isParsevalMuFrame volume trigFrame measurable_trigFrame).mp
    ⟨fun k ↦ memLp_of_mem_trigSubspace (by
        rw [trigSubspace_def]; exact Submodule.subset_span ⟨k, rfl⟩), orthonormal_trigBasisFun⟩

/-- For `trigFrame`, `γ_2 ≡ 1`, `ω_2 ≡ 1`, and `ψ = φ`. -/
theorem christoffel_trigFrame :
    (∀ ω : unitInterval, christoffelFun (fun x k ↦ trigFrame x k) ω = 1) ∧
    (∀ ω : unitInterval, christoffelWeight (fun x k ↦ trigFrame x k) ω = 1) ∧
    christoffelRescale (fun x k ↦ trigFrame x k) = fun x k ↦ trigFrame x k := by
  have hfun : ∀ ω : unitInterval, christoffelFun (fun x k ↦ trigFrame x k) ω = 1 := fun ω ↦ by
    rw [christoffelFun_apply, Fin.sum_univ_two, trigFrame_apply, trigFrame_apply,
      norm_trigBasisFun, norm_trigBasisFun]; norm_num
  have hw : ∀ ω : unitInterval, christoffelWeight (fun x k ↦ trigFrame x k) ω = 1 := fun ω ↦ by
    rw [christoffelWeight_apply, hfun ω]; norm_num
  refine ⟨hfun, hw, ?_⟩; ext ω k
  rw [christoffelRescale_apply, hw ω, Real.sqrt_one, RCLike.ofReal_one, one_mul]

/-- The `ℂ`-span of rank-one outer products of `trigFrame` has dimension `3`. -/
theorem finrank_span_rankOneOuter_trigFrame :
    Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun ω : unitInterval ↦ rankOneOuter (fun k ↦ trigFrame ω k))) =
      3 := by
  have hfun_eq : (fun ω : unitInterval ↦ rankOneOuter (fun k ↦ trigFrame ω k)) =
      (fun ω : unitInterval ↦ rankOneOuter (fun k ↦ trigBasisFun k ω)) := by ext ω i j; simp
  rw [hfun_eq, finrank_span_rankOneOuter_eq_finrank_span_prod trigBasisFun]
  let g : Fin 3 → unitInterval → ℂ
    | 0, _ => 1 | 1, ω => trigBasisFun 1 ω | 2, ω => star (trigBasisFun 1 ω)
  have hset : {f : unitInterval → ℂ | ∃ k l : Fin 2,
      f = fun ω ↦ trigBasisFun k ω * star (trigBasisFun l ω)} = Set.range g := by
    ext f; simp only [Set.mem_ofPred, Set.mem_range]; constructor
    · rintro ⟨k, l, rfl⟩; revert k l
      refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨⟨0, by ext ω; simp [g]⟩,
        ⟨2, by ext ω; simp [g]⟩⟩, Fin.forall_fin_two.mpr ⟨⟨1, by ext ω; simp [g]⟩, ⟨0, ?_⟩⟩⟩
      ext ω; simp only [g]; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_trigBasisFun 1 ω, one_pow, Complex.ofReal_one]
    · rintro ⟨i, rfl⟩; revert i
      exact forall_fin_three ⟨0, 0, by ext ω; simp [g]⟩ ⟨1, 0, by ext ω; simp [g]⟩
        ⟨0, 1, by ext ω; simp [g]⟩
  rw [hset]
  have hli : LinearIndependent ℂ g := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    obtain ⟨vq0, vq1, vq2, -⟩ := trigBasisFun_one_quarters
    have h0 := congr_fun hc ⟨0, by norm_num⟩; have h1 := congr_fun hc ⟨1 / 2, by norm_num⟩
    have h2 := congr_fun hc ⟨1 / 4, by norm_num⟩
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      g, mul_one, vq0, vq1, vq2, mul_neg, Complex.star_def, map_one, map_neg,
      Complex.conj_I] at h0 h1 h2
    have hc0 : c 0 = 0 := by linear_combination (h0 + h1) / 2
    have hc12 : c 1 + c 2 = 0 := by linear_combination (h0 - h1) / 2
    have hc12_sub : c 1 - c 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination h2 - hc0 : (c 1 - c 2) * Complex.I = 0)).resolve_right
        Complex.I_ne_zero
    exact forall_fin_three hc0 (by linear_combination (hc12 + hc12_sub) / 2)
      (by linear_combination (hc12 - hc12_sub) / 2)
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- Explicit `4`-node equispaced weighted knot `{(j / 4, 1 / 4)}_{j=0}^3` on `[0, 1]`. -/
noncomputable def trigOptimalKnot : WeightedKnot unitInterval 4 where
  x := ![⟨0, by norm_num⟩, ⟨1 / 4, by norm_num⟩, ⟨1 / 2, by norm_num⟩, ⟨3 / 4, by norm_num⟩]
  α := fun _ ↦ 1 / 4
  α_pos := fun _ ↦ by norm_num
  sum_α := by rw [Fin.sum_univ_four]; norm_num

/-- Lebesgue integral linear functional `f ↦ ∫ x ∈ [0, 1], f(x) dx` on `trigSubspace`. -/
noncomputable def trigIntegralFunctional : trigSubspace →ₗ[ℂ] ℂ where
  toFun f := ∫ ω : unitInterval, (f : unitInterval → ℂ) ω ∂volume
  map_add' f g :=
    integral_add (integrable_of_mem_trigSubspace f.2) (integrable_of_mem_trigSubspace g.2)
  map_smul' c f := integral_smul c (f : unitInterval → ℂ)

private lemma trigOptimalKnot_gram_eq_one :
    knotGramMatrix (fun x k ↦ trigFrame x k) trigOptimalKnot = 1 := by
  obtain ⟨vq0, vq1, vq2, vq3⟩ := trigBasisFun_one_quarters
  have hα : ∀ j : Fin 4, trigOptimalKnot.α j = 1 / 4 := fun _ ↦ rfl
  have hx : trigOptimalKnot.x 0 = ⟨0, by norm_num⟩ ∧ trigOptimalKnot.x 1 = ⟨1 / 4, by norm_num⟩ ∧
      trigOptimalKnot.x 2 = ⟨1 / 2, by norm_num⟩ ∧ trigOptimalKnot.x 3 = ⟨3 / 4, by norm_num⟩ :=
    ⟨rfl, rfl, rfl, rfl⟩
  ext k l; revert k l
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [knotGramMatrix_apply, christoffel_trigFrame.2.2, Fin.sum_univ_four]; simp [hα]; norm_num
  · rw [knotGramMatrix_apply, christoffel_trigFrame.2.2, Fin.sum_univ_four]
    simp only [hα, trigFrame_apply, trigBasisFun_zero, one_mul, hx, vq0, vq1, vq2, vq3,
      Complex.star_def, map_one, Complex.conj_I, map_neg, Matrix.one_apply_ne Fin.zero_ne_one]
    push_cast; ring
  · rw [knotGramMatrix_apply, christoffel_trigFrame.2.2, Fin.sum_univ_four]
    simp only [hα, trigFrame_apply, trigBasisFun_zero, star_one, mul_one, hx, vq0, vq1, vq2, vq3,
      Matrix.one_apply_ne (Ne.symm Fin.zero_ne_one)]; push_cast; ring
  · rw [knotGramMatrix_apply, christoffel_trigFrame.2.2, Fin.sum_univ_four]
    simp only [hα, trigFrame_apply, hx, vq0, vq1, vq2, vq3, Complex.star_def, map_one,
      Complex.conj_I, map_neg, Matrix.one_apply_eq]; push_cast; norm_num [Complex.I_mul_I]

/-- **Joint intended-domain non-vacuity benchmark** on `trigSubspace = span_ℂ {1, exp(2πi x)}` over
`([0, 1], volume)` (`dim_ℂ = 2`, `effDim = 3`), simultaneously instantiating Tchakaloff quadrature,
positive-functional discretization, `L⁴` Marcinkiewicz–Zygmund equalities, Parseval frames, and
`D`-optimal design at `trigOptimalKnot`. -/
theorem trig_joint_benchmark :
    Module.finrank ℂ trigSubspace = 2 ∧ effDim trigSubspace = 3 ∧
    (∃ (x : Fin (effDim trigSubspace) → unitInterval) (w : Fin (effDim trigSubspace) → ℝ),
      (∀ j, 0 ≤ w j) ∧
      ∀ f ∈ trigSubspace, ∫ ω, f ω ∂(volume : Measure unitInterval) = ∑ j, (w j : ℂ) * f (x j)) ∧
    (trigIntegralFunctional ≠ 0 ∧ IsPositivelyDiscretizable trigIntegralFunctional ∧
      ∃ S : Set unitInterval, S.Nonempty ∧
        kerNonneg (reRestrictLinearMap S trigSubspace) ⊆
          kerNonneg (reFunctionalVec trigIntegralFunctional) ∧
        kerNonneg (reRestrictLinearMap S trigSubspace) ∩
            (LinearMap.ker (reFunctional trigIntegralFunctional) : Set trigSubspace) ⊆
          (LinearMap.ker (reRestrictLinearMap S trigSubspace) : Set trigSubspace)) ∧
    (let W := homogSubspace trigSubspace 2; let N := Module.finrank ℂ (sesqProdSubspace W)
      N ≤ 9 ∧ ∃ (x : Fin N → unitInterval) (w : Fin N → ℝ), (∀ j, 0 ≤ w j) ∧
        ∀ f ∈ trigSubspace,
          ∫ ω, ‖f ω‖ ^ 4 ∂(volume : Measure unitInterval) = ∑ j, w j * ‖f (x j)‖ ^ 4) ∧
    IsParsevalMuFrame (𝕜 := ℂ) (volume : Measure unitInterval) trigFrame ∧
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ rescaledGramHull (fun x k ↦ trigFrame x k) ∧
    IsDetMaximizer (fun x k ↦ trigFrame x k) trigOptimalKnot ∧
    knotGramMatrix (fun x k ↦ trigFrame x k) trigOptimalKnot = 1 := by
  have hq := exists_tchakaloff_quadrature (volume : Measure unitInterval) trigSubspace
    (fun _ hf ↦ integrable_of_mem_trigSubspace hf)
  have hL_ne : trigIntegralFunctional ≠ 0 := fun h0 ↦ by
    have h1_mem : trigBasisFun 0 ∈ trigSubspace := by
      rw [trigSubspace_def]; exact Submodule.subset_span ⟨0, rfl⟩
    have hval : trigIntegralFunctional ⟨trigBasisFun 0, h1_mem⟩ = 1 := by
      simp [trigIntegralFunctional, probReal_univ]
    rw [h0, LinearMap.zero_apply] at hval; exact one_ne_zero hval.symm
  have hL_disc : IsPositivelyDiscretizable trigIntegralFunctional := by
    obtain ⟨x, w, hw, hqx⟩ := hq; exact (isPositivelyDiscretizable_iff trigIntegralFunctional).mpr
      ⟨effDim trigSubspace, x, w, hw, fun f ↦ hqx f.1 f.2⟩
  have hmz4 := exists_even_lp_mz (volume : Measure unitInterval) (p := 4) ⟨2, rfl⟩ (by omega)
    trigSubspace (fun _ hf ↦ memLp_of_mem_trigSubspace hf)
  have hpars := isParsevalMuFrame_trigFrame; have h21 := (parseval_muFrame_tfae trigFrame).out 2 1
  have hgram1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ rescaledGramHull (fun x k ↦ trigFrame x k) :=
    (one_mem_outerCone_iff_mem_rescaledGramHull _).mp
      (h21.mp ⟨inferInstance, volume, hpars.memLp, hpars⟩)
  have hmax : IsDetMaximizer (fun x k ↦ trigFrame x k) trigOptimalKnot := fun κ ↦ by
    rw [trigOptimalKnot_gram_eq_one, Matrix.det_one, RCLike.one_re]
    exact (det_le_one_of_mem_rescaledGramHull (knotGramMatrix_mem_rescaledGramHull _ κ)).2.2.1
  exact ⟨finrank_trigSubspace, effDim_trigSubspace, hq,
    ⟨hL_ne, hL_disc, (isPositivelyDiscretizable_iff_exists_set hL_ne).mp hL_disc⟩,
    ⟨by simpa [finrank_trigSubspace] using hmz4.1, hmz4.2⟩, hpars, hgram1, hmax,
    trigOptimalKnot_gram_eq_one⟩

end JointTrigonometricBenchmark
end Papers.arxiv_2511_15425
