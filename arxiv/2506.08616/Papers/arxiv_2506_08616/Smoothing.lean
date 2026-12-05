module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Fageot, Peva Blanchard, Gilles
   Bareilles, Lê-Nguyên Hoang, "Generalizing while preserving monotonicity in comparison-based
   preference learning models", arXiv:2506.08616, https://arxiv.org/abs/2506.08616. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08616.LinearGBT

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong

/-!
# Smoothened Losses, Empirical Hessians, and Woodbury Identity for Linear GBT

Foundational analytic and matrix identities supporting differential monotonicity analysis of
Linear Generalized Bradley–Terry (GBT) models under standard Lean axioms:

1. **Dataset operation identities and literal-sign-flip counterexample**:
   invariance under `exchangeSample` and `shuffleDataset`, exact loss increments under
   `appendDataset` and `updateDataset`, and `not_isMonotoneModel_literalSignFlip_gbt`.
2. **Operation-indexed smoothened loss on `[0, ∞)` and convex dataset interpolation**:
   `opPerturbationLoss`, `smoothenedOpLoss`, endpoint identities `smoothenedOpLoss_zero` and
   `smoothenedOpLoss_one`, global `(1 / σ²)`-strong convexity on `[0, ∞)`, unique minimizer
   `betaStarOpSmooth`, score path `thetaStarOpSmooth`, gradient `smoothenedOpGrad`, and agreement
   with two-dataset convex interpolation (`smoothenedLoss`, `betaStarSmooth`, `thetaStarSmooth`).
3. **Empirical Hessian and Woodbury / chaining identity**:
   `empiricalHessian`, `opPerturbationHessian`, Laplacian closure properties, and
   `woodbury_chaining`.

## Main declarations

- `gbtLoss_exchangeSample`, `gbtLoss_shuffleDataset`, `linearGBT_exchangeSample`,
  `linearGBT_shuffleDataset`, `not_isMonotoneModel_literalSignFlip_gbt`,
  `gbtLoss_appendDataset`, `gbtLoss_updateDataset`.
- `opPerturbationLoss`, `smoothenedOpLoss`, `smoothenedOpLoss_zero`, `smoothenedOpLoss_one`,
  `strongConvexOn_univ_smoothenedOpLoss_of_posSemidef`, `strongConvexOn_univ_smoothenedOpLoss`,
  `existsUnique_isMinOn_smoothenedOpLoss`, `opPerturbationGrad`, `smoothenedOpGrad`,
  `hasGradientAt_smoothenedOpLoss`, `isMinOn_smoothenedOpLoss_iff_smoothenedOpGrad_eq_zero`,
  `betaStarOpSmooth`, `thetaStarOpSmooth`, `betaStarOpSmooth_zero`, `betaStarOpSmooth_one`,
  `thetaStarOpSmooth_zero`, `thetaStarOpSmooth_one`, `smoothenedOpGrad_betaStarOpSmooth`,
  `eq_betaStarOpSmooth_of_smoothenedOpGrad_eq_zero`.
- `smoothenedLoss`, `strongConvexOn_univ_smoothenedLoss`, `existsUnique_isMinOn_smoothenedLoss`,
  `smoothenedGrad`, `betaStarSmooth`, `thetaStarSmooth`.
- `empiricalHessian`, `isLaplacian_empiricalHessian`, `opPerturbationHessian`,
  `isLaplacian_opPerturbationHessian`, `woodbury_chaining`.

## Source correspondence

- `monotonicity.tex` (line 30):
  `not_isMonotoneModel_literalSignFlip_gbt`.
- `heat.tex` (lines 16–58, 74–85, 101–103):
  `gbtLoss_exchangeSample`, `gbtLoss_shuffleDataset`, `gbtLoss_appendDataset`,
  `gbtLoss_updateDataset`, `opPerturbationLoss`, `smoothenedOpLoss`, `smoothenedOpLoss_zero`,
  `smoothenedOpLoss_one`, `betaStarOpSmooth`, `thetaStarOpSmooth`, `empiricalHessian`.
- `app_differential.tex` (lines 6–36, 76–89):
  `smoothenedOpGrad`, `opPerturbationHessian`, `woodbury_chaining`.

## Formalization Notes

- In `monotonicity.tex` (line 30, `arXiv:2506.08616`),
  `exchange_n(D)` is written literally as `(a_n, b_n, -r_n)` rather than `(b_n, a_n, -r_n)`;
  this literal sign flip violates invariance and monotonicity of GBT
  (`not_isMonotoneModel_literalSignFlip_gbt`), whereas `exchangeSample` is invariant.
-/

@[expose] public section

open Matrix Real Set Filter
open scoped ComplexOrder Topology ContDiff RealInnerProductSpace

namespace Papers.arxiv_2506_08616

/-! ### 1. Dataset operation identities and smoothened losses -/

section DatasetOpIdentities

variable {Alt Feat : Type*} [Fintype Alt] [Fintype Feat] {R : Set ℝ}

omit [Fintype Alt] in
private lemma empiricalPairLoss_exchangeSample (hR : IsSymmetricAroundZero R) (f : RootLaw R)
    (n : ℕ) (D : Dataset Alt R) (θ : Alt → ℝ) :
    empiricalPairLoss f (exchangeSample hR n D) θ = empiricalPairLoss f D θ := by
  rw [empiricalPairLoss_def, empiricalPairLoss_def]
  refine sum_map_exchangeSample_eq hR
    (fun s ↦ f.phi (θ s.fst - θ s.snd) - s.val * (θ s.fst - θ s.snd)) ?_ n D
  intro s
  simp only [CompSample.flip_fst, CompSample.flip_snd, CompSample.flip_val]
  have hneg : θ s.snd - θ s.fst = -(θ s.fst - θ s.snd) := by ring
  rw [hneg, f.phi_neg]
  ring

omit [Fintype Alt] in
private lemma empiricalPairLoss_shuffleDataset (f : RootLaw R) (N : ℕ)
    (permN : Equiv.Perm (Fin N)) (D : Dataset Alt R) (θ : Alt → ℝ) :
    empiricalPairLoss f (shuffleDataset N permN D) θ = empiricalPairLoss f D θ := by
  rw [empiricalPairLoss_def, empiricalPairLoss_def]
  exact sum_map_shuffleDataset_eq _ N permN D

/-- Loss invariance under `exchangeSample`. -/
theorem gbtLoss_exchangeSample (hR : IsSymmetricAroundZero R) (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (n : ℕ) (D : Dataset Alt R)
    (β : EuclideanSpace ℝ Feat) :
    gbtLoss f σ x L (exchangeSample hR n D) β = gbtLoss f σ x L D β := by
  rw [gbtLoss_def, gbtLoss_def, empiricalPairLoss_exchangeSample]

/-- Loss invariance under `shuffleDataset`. -/
theorem gbtLoss_shuffleDataset (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (N : ℕ) (permN : Equiv.Perm (Fin N)) (D : Dataset Alt R)
    (β : EuclideanSpace ℝ Feat) :
    gbtLoss f σ x L (shuffleDataset N permN D) β = gbtLoss f σ x L D β := by
  rw [gbtLoss_def, gbtLoss_def, empiricalPairLoss_shuffleDataset]

/-- Parameter minimizer invariance under `exchangeSample`. -/
theorem betaStar_exchangeSample (hR : IsSymmetricAroundZero R) (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (n : ℕ) (D : Dataset Alt R) :
    betaStar f σ x L (exchangeSample hR n D) = betaStar f σ x L D := by
  have hloss : gbtLoss f σ x L (exchangeSample hR n D) = gbtLoss f σ x L D :=
    funext (gbtLoss_exchangeSample hR f σ x L n D)
  exact betaStar_congr_loss hloss

/-- Parameter minimizer invariance under `shuffleDataset`. -/
theorem betaStar_shuffleDataset (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (N : ℕ) (permN : Equiv.Perm (Fin N)) (D : Dataset Alt R) :
    betaStar f σ x L (shuffleDataset N permN D) = betaStar f σ x L D := by
  have hloss : gbtLoss f σ x L (shuffleDataset N permN D) = gbtLoss f σ x L D :=
    funext (gbtLoss_shuffleDataset f σ x L N permN D)
  exact betaStar_congr_loss hloss

/-- Score invariance of `linearGBT` under `exchangeSample`. -/
theorem linearGBT_exchangeSample (hR : IsSymmetricAroundZero R) (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (n : ℕ) (D : Dataset Alt R) :
    linearGBT f σ x L (exchangeSample hR n D) = linearGBT f σ x L D := by
  rw [linearGBT_def, linearGBT_def, betaStar_exchangeSample]

/-- Score invariance of `linearGBT` under `shuffleDataset`. -/
theorem linearGBT_shuffleDataset (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (N : ℕ) (permN : Equiv.Perm (Fin N)) (D : Dataset Alt R) :
    linearGBT f σ x L (shuffleDataset N permN D) = linearGBT f σ x L D := by
  rw [linearGBT_def, linearGBT_def, betaStar_shuffleDataset]

/-- **Counterexample to GBT invariance under literal sign flip**: replacing `exchangeSample`
(`(b, a, -r)`) by `literalSignFlip` (`(a, b, -r)`) makes classical GBT non-invariant and
non-monotone even for `Alt = Fin 2`, `σ = 1`, `f = gaussianRootLaw`, `R = Set.univ`, and
`D = [(0, 1, 1)]`:
`classicalGBT gaussianRootLaw 1 (literalSignFlip ... 0 D) 0 ≠ classicalGBT gaussianRootLaw 1 D 0`.
-/
theorem not_isMonotoneModel_literalSignFlip_gbt :
    let hR := isSymmetricAroundZero_univ
    let D : Dataset (Fin 2) Set.univ := [CompSample.ofTriple 0 1 1 (by decide) (Set.mem_univ 1)]
    classicalGBT gaussianRootLaw 1 (literalSignFlip hR 0 D) 0 ≠
      classicalGBT gaussianRootLaw 1 D 0 := by
  intro hR D
  have hβ₁ : betaStar gaussianRootLaw 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 D =
      !₂[(1 / 3 : ℝ), -(1 / 3 : ℝ)] := by
    refine (eq_betaStar_of_gbtGrad_eq_zero gaussianRootLaw one_pos (1 : Matrix (Fin 2) (Fin 2) ℝ)
      Matrix.PosSemidef.zero D ?_).symm
    ext d; fin_cases d
    · simp only [gbtGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_pow, div_one,
        one_mul, Matrix.zero_mul, Matrix.zero_mulVec, Pi.zero_apply, add_zero, D, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, gaussianRootLaw_phiDeriv, linearScore_one,
        PiLp.zero_apply, Matrix.one_apply]
      change (1 / 3 : ℝ) + ((1 / 3 - -(1 / 3)) - 1) * (1 - 0) = 0
      norm_num
    · simp only [gbtGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_pow, div_one,
        one_mul, Matrix.zero_mul, Matrix.zero_mulVec, Pi.zero_apply, add_zero, D, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, gaussianRootLaw_phiDeriv, linearScore_one,
        PiLp.zero_apply, Matrix.one_apply]
      change -(1 / 3 : ℝ) + ((1 / 3 - -(1 / 3)) - 1) * (0 - 1) = 0
      norm_num
  have hβ₂ : betaStar gaussianRootLaw 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      (literalSignFlip hR 0 D) = !₂[-(1 / 3 : ℝ), (1 / 3 : ℝ)] := by
    refine (eq_betaStar_of_gbtGrad_eq_zero gaussianRootLaw one_pos (1 : Matrix (Fin 2) (Fin 2) ℝ)
      Matrix.PosSemidef.zero (literalSignFlip hR 0 D) ?_).symm
    ext d; fin_cases d
    · simp only [gbtGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_pow, div_one,
        one_mul, Matrix.zero_mul, Matrix.zero_mulVec, Pi.zero_apply, add_zero, D,
        literalSignFlip_def, List.length_singleton, Nat.zero_lt_one, ↓reduceDIte,
        List.set_cons_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        CompSample.negVal_fst, CompSample.negVal_snd, CompSample.negVal_val,
        gaussianRootLaw_phiDeriv, linearScore_one, PiLp.zero_apply, Matrix.one_apply]
      change -(1 / 3 : ℝ) + ((-(1 / 3) - 1 / 3) - -1) * (1 - 0) = 0
      norm_num
    · simp only [gbtGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_pow, div_one,
        one_mul, Matrix.zero_mul, Matrix.zero_mulVec, Pi.zero_apply, add_zero, D,
        literalSignFlip_def, List.length_singleton, Nat.zero_lt_one, ↓reduceDIte,
        List.set_cons_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        CompSample.negVal_fst, CompSample.negVal_snd, CompSample.negVal_val,
        gaussianRootLaw_phiDeriv, linearScore_one, PiLp.zero_apply, Matrix.one_apply]
      change (1 / 3 : ℝ) + ((-(1 / 3) - 1 / 3) - -1) * (0 - 1) = 0
      norm_num
  rw [classicalGBT_eq_betaStar, classicalGBT_eq_betaStar, hβ₁, hβ₂]
  norm_num

/-- Loss identity for appending sample `s` to dataset `D`. -/
theorem gbtLoss_appendDataset (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (s : CompSample Alt R) (D : Dataset Alt R)
    (β : EuclideanSpace ℝ Feat) :
    gbtLoss f σ x L (appendDataset s D) β = gbtLoss f σ x L D β +
      (f.phi (linearScore x β s.fst - linearScore x β s.snd) -
        s.val * (linearScore x β s.fst - linearScore x β s.snd)) := by
  simp only [gbtLoss_def, empiricalPairLoss_def, appendDataset_def, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
  ring

omit [Fintype Alt] in
private lemma empiricalPairLoss_updateDataset (f : RootLaw R) (D : Dataset Alt R) {n : ℕ}
    (hn : n < D.length) (r : ℝ) (hr : r ∈ R) (θ : Alt → ℝ) :
    empiricalPairLoss f (updateDataset n r hr D) θ =
      empiricalPairLoss f D θ - (r - D[n].val) * (θ D[n].fst - θ D[n].snd) := by
  rw [empiricalPairLoss_def, empiricalPairLoss_def, updateDataset_def, dite_eq_left hn,
    List.map_set]
  have hn_map : n < (D.map fun s ↦ f.phi (θ s.fst - θ s.snd) -
      s.val * (θ s.fst - θ s.snd)).length := by simpa using hn
  have hsum_split : ∀ (l : List ℝ) (k : ℕ) (hk : k < l.length) (v : ℝ),
      (l.set k v).sum = l.sum + (v - l[k]) := by
    intro l k hk v
    induction l generalizing k with
    | nil => simp at hk
    | cons a l ih =>
      cases k with
      | zero => simp [List.sum_cons]; ring
      | succ k =>
        simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
        rw [ih k (by simpa using hk)]
        ring
  rw [hsum_split _ n hn_map]
  simp only [List.getElem_map, CompSample.withVal_fst, CompSample.withVal_snd,
    CompSample.withVal_val]
  ring

/-- Loss identity for updating index `n < D.length` of `D` to `r ∈ R`. -/
theorem gbtLoss_updateDataset (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) {n : ℕ} (hn : n < D.length)
    (r : ℝ) (hr : r ∈ R) (β : EuclideanSpace ℝ Feat) :
    gbtLoss f σ x L (updateDataset n r hr D) β = gbtLoss f σ x L D β -
      (r - D[n].val) * (linearScore x β D[n].fst - linearScore x β D[n].snd) := by
  rw [gbtLoss_def, gbtLoss_def, empiricalPairLoss_updateDataset f D hn r hr, add_sub_assoc]

end DatasetOpIdentities

section SmoothenedLoss

variable {Alt Feat : Type*} [Fintype Alt] [Fintype Feat] {R : Set ℝ}

/-- Convex interpolation `ℒ_t(β) = (1 - t) ℒ(β | D₀) + t ℒ(β | D₁)` between two datasets `D₀`
and `D₁`. -/
noncomputable def smoothenedLoss (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) (t : ℝ)
    (β : EuclideanSpace ℝ Feat) : ℝ :=
  (1 - t) * gbtLoss f σ x L D₀ β + t * gbtLoss f σ x L D₁ β

/-- Definitional expansion of `smoothenedLoss`. -/
theorem smoothenedLoss_def (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) (t : ℝ)
    (β : EuclideanSpace ℝ Feat) :
    smoothenedLoss f σ x L D₀ D₁ t β =
      (1 - t) * gbtLoss f σ x L D₀ β + t * gbtLoss f σ x L D₁ β := rfl

/-- At `t = 0`, `smoothenedLoss` reduces to `gbtLoss f σ x L D₀`. -/
@[simp, grind =] theorem smoothenedLoss_zero (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R)
    (β : EuclideanSpace ℝ Feat) :
    smoothenedLoss f σ x L D₀ D₁ 0 β = gbtLoss f σ x L D₀ β := by
  simp [smoothenedLoss_def]

/-- At `t = 1`, `smoothenedLoss` reduces to `gbtLoss f σ x L D₁`. -/
@[simp, grind =] theorem smoothenedLoss_one (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R)
    (β : EuclideanSpace ℝ Feat) :
    smoothenedLoss f σ x L D₀ D₁ 1 β = gbtLoss f σ x L D₁ β := by
  simp [smoothenedLoss_def]

/-- Continuity of `smoothenedLoss f σ x L D₀ D₁ t` in `β`. -/
@[fun_prop]
theorem continuous_smoothenedLoss (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) (t : ℝ) :
    Continuous (smoothenedLoss f σ x L D₀ D₁ t) := by
  unfold smoothenedLoss
  exact (continuous_const.mul (continuous_gbtLoss f σ x L D₀)).add
    (continuous_const.mul (continuous_gbtLoss f σ x L D₁))

/-- Global `(1 / σ²)`-strong convexity of `smoothenedLoss f σ x L D₀ D₁ t` for every `t ∈ [0, 1]`
when `L.PosSemidef`. -/
theorem strongConvexOn_univ_smoothenedLoss_of_posSemidef (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef)
    (D₀ D₁ : Dataset Alt R) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    StrongConvexOn Set.univ (1 / σ ^ 2) (smoothenedLoss f σ x L D₀ D₁ t) := by
  rw [strongConvexOn_iff_convex]
  have hc₀ := strongConvexOn_iff_convex.mp
    (strongConvexOn_univ_gbtLoss_of_posSemidef f σ x hL D₀)
  have hc₁ := strongConvexOn_iff_convex.mp
    (strongConvexOn_univ_gbtLoss_of_posSemidef f σ x hL D₁)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have heq : (fun β : EuclideanSpace ℝ Feat ↦
      smoothenedLoss f σ x L D₀ D₁ t β - (1 / σ ^ 2) / 2 * ‖β‖ ^ 2) =
      (1 - t) • (fun β ↦ gbtLoss f σ x L D₀ β - (1 / σ ^ 2) / 2 * ‖β‖ ^ 2) +
        t • (fun β ↦ gbtLoss f σ x L D₁ β - (1 / σ ^ 2) / 2 * ‖β‖ ^ 2) := by
    ext β; simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, smoothenedLoss_def]; ring
  rw [heq]
  exact (hc₀.smul h1t).add (hc₁.smul ht₀)

/-- Global `(1 / σ²)`-strong convexity of `smoothenedLoss f σ x L D₀ D₁ t` for `t ∈ [0, 1]`
and any Laplacian `L`. -/
theorem strongConvexOn_univ_smoothenedLoss [DecidableEq Alt] (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D₀ D₁ : Dataset Alt R) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    StrongConvexOn Set.univ (1 / σ ^ 2) (smoothenedLoss f σ x L D₀ D₁ t) :=
  strongConvexOn_univ_smoothenedLoss_of_posSemidef f σ x hL.posSemidef D₀ D₁ ht₀ ht₁

/-- Gradient vector `∇_β ℒ_t(β | D₀, D₁)` of `smoothenedLoss`. -/
noncomputable def smoothenedGrad (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) (t : ℝ)
    (β : EuclideanSpace ℝ Feat) : EuclideanSpace ℝ Feat :=
  (1 - t) • gbtGrad f σ x L D₀ β + t • gbtGrad f σ x L D₁ β

/-- Definitional expansion of `smoothenedGrad`. -/
theorem smoothenedGrad_def (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) (t : ℝ)
    (β : EuclideanSpace ℝ Feat) :
    smoothenedGrad f σ x L D₀ D₁ t β =
      (1 - t) • gbtGrad f σ x L D₀ β + t • gbtGrad f σ x L D₁ β := rfl

/-- Exact Hilbert-space gradient of `smoothenedLoss` whenever `L.IsSymm`. -/
theorem hasGradientAt_smoothenedLoss (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    {L : Matrix Alt Alt ℝ} (hL : L.IsSymm) (D₀ D₁ : Dataset Alt R) (t : ℝ)
    (β : EuclideanSpace ℝ Feat) :
    HasGradientAt (smoothenedLoss f σ x L D₀ D₁ t) (smoothenedGrad f σ x L D₀ D₁ t β) β := by
  have hfun : smoothenedLoss f σ x L D₀ D₁ t = fun v ↦
      (1 - t) * gbtLoss f σ x L D₀ v + t * gbtLoss f σ x L D₁ v :=
    funext (smoothenedLoss_def f σ x L D₀ D₁ t)
  rw [hfun, hasGradientAt_iff_hasFDerivAt, smoothenedGrad_def, map_add, map_smul, map_smul]
  exact ((hasGradientAt_gbtLoss f σ x hL D₀ β).hasFDerivAt.const_smul (1 - t)).add
    ((hasGradientAt_gbtLoss f σ x hL D₁ β).hasFDerivAt.const_smul t)

private lemma existsUnique_isMinOn_smoothenedLoss_aux (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef)
    (D₀ D₁ : Dataset Alt R) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃! β : EuclideanSpace ℝ Feat, IsMinOn (smoothenedLoss f σ x L D₀ D₁ t) Set.univ β :=
  existsUnique_isMinOn_of_continuous_strongConvexOn (by positivity)
    (continuous_smoothenedLoss f σ x L D₀ D₁ t)
    (strongConvexOn_univ_smoothenedLoss_of_posSemidef f σ x hL D₀ D₁ ht₀ ht₁)
    fun β ↦ (hasGradientAt_smoothenedLoss f σ x (isHermitian_iff_isSymm.mp hL.isHermitian)
      D₀ D₁ t β).hasFDerivAt.differentiableAt

/-- Existence and uniqueness of the global minimizer of `smoothenedLoss f σ x L D₀ D₁ t` for
every `t ∈ [0, 1]`. -/
theorem existsUnique_isMinOn_smoothenedLoss [DecidableEq Alt] (f : RootLaw R) {σ : ℝ}
    (hσ : 0 < σ) (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D₀ D₁ : Dataset Alt R) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃! β : EuclideanSpace ℝ Feat, IsMinOn (smoothenedLoss f σ x L D₀ D₁ t) Set.univ β :=
  existsUnique_isMinOn_smoothenedLoss_aux f hσ x hL.posSemidef D₀ D₁ ht₀ ht₁

/-- Unique minimizer `β*_t = argmin_β ℒ_t(β | D₀, D₁)` along the interpolation path. -/
noncomputable def betaStarSmooth (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) (t : ℝ) :
    EuclideanSpace ℝ Feat := by
  classical
  exact if h : ∃! β : EuclideanSpace ℝ Feat,
      IsMinOn (smoothenedLoss f σ x L D₀ D₁ t) Set.univ β then Classical.choose h else 0

/-- Smoothly interpolated preference scores `θ*_t = xᵀ β*_t`. -/
noncomputable def thetaStarSmooth (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) (t : ℝ) : Alt → ℝ :=
  linearScore x (betaStarSmooth f σ x L D₀ D₁ t)

/-- At `t = 0`, `betaStarSmooth` coincides with `betaStar f σ x L D₀`. -/
@[simp, grind =] theorem betaStarSmooth_zero (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) :
    betaStarSmooth f σ x L D₀ D₁ 0 = betaStar f σ x L D₀ := by
  have hloss : smoothenedLoss f σ x L D₀ D₁ 0 = gbtLoss f σ x L D₀ :=
    funext (smoothenedLoss_zero f σ x L D₀ D₁)
  rw [betaStarSmooth, betaStar_def, hloss]

/-- At `t = 1`, `betaStarSmooth` coincides with `betaStar f σ x L D₁`. -/
@[simp, grind =] theorem betaStarSmooth_one (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) :
    betaStarSmooth f σ x L D₀ D₁ 1 = betaStar f σ x L D₁ := by
  have hloss : smoothenedLoss f σ x L D₀ D₁ 1 = gbtLoss f σ x L D₁ :=
    funext (smoothenedLoss_one f σ x L D₀ D₁)
  rw [betaStarSmooth, betaStar_def, hloss]

/-- At `t = 0`, `thetaStarSmooth` coincides with `linearGBT f σ x L D₀`. -/
@[simp, grind =] theorem thetaStarSmooth_zero (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) :
    thetaStarSmooth f σ x L D₀ D₁ 0 = linearGBT f σ x L D₀ := by
  rw [thetaStarSmooth, betaStarSmooth_zero, linearGBT_def]

/-- At `t = 1`, `thetaStarSmooth` coincides with `linearGBT f σ x L D₁`. -/
@[simp, grind =] theorem thetaStarSmooth_one (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D₀ D₁ : Dataset Alt R) :
    thetaStarSmooth f σ x L D₀ D₁ 1 = linearGBT f σ x L D₁ := by
  rw [thetaStarSmooth, betaStarSmooth_one, linearGBT_def]

/-- First-order stationarity characterization for `smoothenedLoss` when `t ∈ [0, 1]`. -/
theorem isMinOn_smoothenedLoss_iff_smoothenedGrad_eq_zero (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef)
    (D₀ D₁ : Dataset Alt R) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (β : EuclideanSpace ℝ Feat) :
    IsMinOn (smoothenedLoss f σ x L D₀ D₁ t) Set.univ β ↔
      smoothenedGrad f σ x L D₀ D₁ t β = 0 := by
  have hsym : L.IsSymm := isHermitian_iff_isSymm.mp hL.isHermitian
  have hconv : ConvexOn ℝ Set.univ (smoothenedLoss f σ x L D₀ D₁ t) :=
    strongConvexOn_zero.mp
      ((strongConvexOn_univ_smoothenedLoss_of_posSemidef f σ x hL D₀ D₁ ht₀ ht₁).mono
        (by positivity))
  have hg := hasGradientAt_smoothenedLoss f σ x hsym D₀ D₁ t β
  constructor
  · intro hmin
    have hderiv := (hmin.isLocalMin
      (Filter.Eventually.of_forall fun _ ↦ trivial)).hasFDerivAt_eq_zero hg.hasFDerivAt
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ Feat)).injective (by
      simpa only [map_zero] using hderiv)
  · intro hgrad0 z _
    have hfo := (strongConvexOn_zero.mpr hconv).add_add_le_of_hasFDerivWithinAt
      (Set.mem_univ β) (Set.mem_univ z) hg.hasFDerivAt.hasFDerivWithinAt
    simp only [InnerProductSpace.toDual_apply_apply, hgrad0, inner_zero_left, zero_div, zero_mul,
      add_zero] at hfo
    exact hfo

/-- Minimality of `betaStarSmooth` along `t ∈ [0, 1]`. -/
theorem isMinOn_betaStarSmooth (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef)
    (D₀ D₁ : Dataset Alt R) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsMinOn (smoothenedLoss f σ x L D₀ D₁ t) Set.univ (betaStarSmooth f σ x L D₀ D₁ t) := by
  classical
  have hex := existsUnique_isMinOn_smoothenedLoss_aux f hσ x hL D₀ D₁ ht₀ ht₁
  rw [betaStarSmooth, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- Vanishing gradient `smoothenedGrad = 0` at `betaStarSmooth` for `t ∈ [0, 1]`. -/
theorem smoothenedGrad_betaStarSmooth (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef)
    (D₀ D₁ : Dataset Alt R) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    smoothenedGrad f σ x L D₀ D₁ t (betaStarSmooth f σ x L D₀ D₁ t) = 0 :=
  (isMinOn_smoothenedLoss_iff_smoothenedGrad_eq_zero f σ x hL D₀ D₁ ht₀ ht₁ _).mp
    (isMinOn_betaStarSmooth f hσ x hL D₀ D₁ ht₀ ht₁)

/-- Uniqueness of `betaStarSmooth` via `smoothenedGrad = 0` for `t ∈ [0, 1]`. -/
theorem eq_betaStarSmooth_of_smoothenedGrad_eq_zero (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef)
    (D₀ D₁ : Dataset Alt R) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    {β : EuclideanSpace ℝ Feat} (hgrad : smoothenedGrad f σ x L D₀ D₁ t β = 0) :
    β = betaStarSmooth f σ x L D₀ D₁ t := by
  classical
  have hex := existsUnique_isMinOn_smoothenedLoss_aux f hσ x hL D₀ D₁ ht₀ ht₁
  have hb := isMinOn_betaStarSmooth f hσ x hL D₀ D₁ ht₀ ht₁
  have hmin := (isMinOn_smoothenedLoss_iff_smoothenedGrad_eq_zero f σ x hL D₀ D₁ ht₀ ht₁
    β).mpr hgrad
  exact (Classical.choose_spec hex).2 β hmin |>.trans
    ((Classical.choose_spec hex).2 (betaStarSmooth f σ x L D₀ D₁ t) hb).symm

end SmoothenedLoss

/-! ### 2. Operation-indexed smoothened loss on `[0, ∞)` -/

section SmoothenedOpLoss

variable {Alt Feat : Type*} [Fintype Alt] [Fintype Feat] {R : Set ℝ}

omit [Fintype Alt] in
/-- Single-operation perturbation term multiplying `λ` in the smoothened GBT loss for a basic
dataset operation `op` on dataset `D`. -/
noncomputable def opPerturbationLoss (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (β : EuclideanSpace ℝ Feat) : ℝ :=
  match op with
  | .append s =>
    f.phi (linearScore x β s.fst - linearScore x β s.snd) -
      s.val * (linearScore x β s.fst - linearScore x β s.snd)
  | .update n r _ =>
    if h : n < D.length then
      -(r - D[n].val) * (linearScore x β D[n].fst - linearScore x β D[n].snd)
    else 0
  | .exchange _ => 0
  | .shuffle _ _ => 0

omit [Fintype Alt] in
/-- Definitional expansion of `opPerturbationLoss`. -/
theorem opPerturbationLoss_def (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (β : EuclideanSpace ℝ Feat) :
    opPerturbationLoss f x D op β =
      match op with
      | .append s =>
        f.phi (linearScore x β s.fst - linearScore x β s.snd) -
          s.val * (linearScore x β s.fst - linearScore x β s.snd)
      | .update n r _ =>
        if h : n < D.length then
          -(r - D[n].val) * (linearScore x β D[n].fst - linearScore x β D[n].snd)
        else 0
      | .exchange _ => 0
      | .shuffle _ _ => 0 := rfl

omit [Fintype Alt] in
/-- Evaluation of `opPerturbationLoss` on `BasicDatasetOp.append s`. -/
@[simp, grind =] theorem opPerturbationLoss_append (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (s : CompSample Alt R) (β : EuclideanSpace ℝ Feat) :
    opPerturbationLoss f x D (.append s) β =
      f.phi (linearScore x β s.fst - linearScore x β s.snd) -
        s.val * (linearScore x β s.fst - linearScore x β s.snd) := rfl

omit [Fintype Alt] in
/-- Evaluation of `opPerturbationLoss` on `BasicDatasetOp.update n r hr`. -/
@[simp, grind =] theorem opPerturbationLoss_update (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (n : ℕ) (r : ℝ) (hr : r ∈ R) (β : EuclideanSpace ℝ Feat) :
    opPerturbationLoss f x D (.update n r hr) β =
      if h : n < D.length then
        -(r - D[n].val) * (linearScore x β D[n].fst - linearScore x β D[n].snd)
      else 0 := rfl

omit [Fintype Alt] in
/-- Evaluation of `opPerturbationLoss` on `BasicDatasetOp.exchange n`. -/
@[simp, grind =] theorem opPerturbationLoss_exchange (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (n : ℕ) (β : EuclideanSpace ℝ Feat) :
    opPerturbationLoss f x D (.exchange n) β = 0 := rfl

omit [Fintype Alt] in
/-- Evaluation of `opPerturbationLoss` on `BasicDatasetOp.shuffle N permN`. -/
@[simp, grind =] theorem opPerturbationLoss_shuffle (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (N : ℕ) (permN : Equiv.Perm (Fin N)) (β : EuclideanSpace ℝ Feat) :
    opPerturbationLoss f x D (.shuffle N permN) β = 0 := rfl

omit [Fintype Alt] in
/-- Continuity of `opPerturbationLoss f x D op` on `EuclideanSpace ℝ Feat`. -/
@[fun_prop]
theorem continuous_opPerturbationLoss (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) :
    Continuous (opPerturbationLoss f x D op) := by
  cases op with
  | append s =>
    have hdiff : Continuous (fun β : EuclideanSpace ℝ Feat ↦
        linearScore x β s.fst - linearScore x β s.snd) :=
      (continuous_linearScore_apply x s.fst).sub (continuous_linearScore_apply x s.snd)
    exact (f.continuous_phi.comp hdiff).sub (continuous_const.mul hdiff)
  | update n r hr =>
    by_cases hn : n < D.length
    · have heq : opPerturbationLoss f x D (.update n r hr) = fun β ↦
          -(r - D[n].val) * (linearScore x β D[n].fst - linearScore x β D[n].snd) := by
        ext β; simp [hn]
      rw [heq]
      exact continuous_const.mul
        ((continuous_linearScore_apply x D[n].fst).sub (continuous_linearScore_apply x D[n].snd))
    · have heq : opPerturbationLoss f x D (.update n r hr) = fun _ ↦ 0 := by
        ext β; simp [hn]
      rw [heq]; exact continuous_const
  | exchange _ => exact continuous_const
  | shuffle _ _ => exact continuous_const

/-- Operation-indexed smoothened GBT loss `ℒ_λ(β | D, op) = ℒ(β | D) + λ * opPerturbationLoss`
for parameter `lam : ℝ` and basic dataset operation `op : BasicDatasetOp Alt R`. -/
noncomputable def smoothenedOpLoss (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (lam : ℝ)
    (β : EuclideanSpace ℝ Feat) : ℝ :=
  gbtLoss f σ x L D β + lam * opPerturbationLoss f x D op β

/-- Definitional expansion of `smoothenedOpLoss`. -/
theorem smoothenedOpLoss_def (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (lam : ℝ)
    (β : EuclideanSpace ℝ Feat) :
    smoothenedOpLoss f σ x L D op lam β =
      gbtLoss f σ x L D β + lam * opPerturbationLoss f x D op β := rfl

/-- At `lam = 0`, `smoothenedOpLoss` reduces to `gbtLoss f σ x L D`. -/
@[simp, grind =] theorem smoothenedOpLoss_zero (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D : Dataset Alt R)
    (op : BasicDatasetOp Alt R) (β : EuclideanSpace ℝ Feat) :
    smoothenedOpLoss f σ x L D op 0 β = gbtLoss f σ x L D β := by
  simp [smoothenedOpLoss_def]

/-- At `lam = 1`, `smoothenedOpLoss` matches `gbtLoss f σ x L (op.apply hR D)` for every basic
dataset operation `op : BasicDatasetOp Alt R`. -/
theorem smoothenedOpLoss_one (hR : IsSymmetricAroundZero R) (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D : Dataset Alt R)
    (op : BasicDatasetOp Alt R) (β : EuclideanSpace ℝ Feat) :
    smoothenedOpLoss f σ x L D op 1 β = gbtLoss f σ x L (op.apply hR D) β := by
  cases op with
  | exchange n =>
    simp [smoothenedOpLoss_def, gbtLoss_exchangeSample hR]
  | shuffle N permN =>
    simp [smoothenedOpLoss_def, gbtLoss_shuffleDataset]
  | append s =>
    simp [smoothenedOpLoss_def, gbtLoss_appendDataset]
  | update n r hr =>
    by_cases hn : n < D.length
    · simp only [smoothenedOpLoss_def, opPerturbationLoss_update, hn, ↓reduceDIte, one_mul,
        BasicDatasetOp.apply_update, gbtLoss_updateDataset f σ x L D hn r hr]
      ring
    · simp [smoothenedOpLoss_def, hn, updateDataset_of_length_le r hr (not_lt.mp hn)]

/-- Exact identity between `smoothenedLoss` on `(D, appendDataset s D)` and `smoothenedOpLoss` on
`BasicDatasetOp.append s` for all `lam : ℝ`. -/
theorem smoothenedLoss_appendDataset_eq_smoothenedOpLoss (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D : Dataset Alt R)
    (s : CompSample Alt R) (lam : ℝ) (β : EuclideanSpace ℝ Feat) :
    smoothenedLoss f σ x L D (appendDataset s D) lam β =
      smoothenedOpLoss f σ x L D (.append s) lam β := by
  rw [smoothenedLoss_def, gbtLoss_appendDataset, smoothenedOpLoss_def, opPerturbationLoss_append]
  ring

/-- Exact identity between `smoothenedLoss` on `(D, updateDataset n r hr D)` and `smoothenedOpLoss`
on `BasicDatasetOp.update n r hr` for all `lam : ℝ`. -/
theorem smoothenedLoss_updateDataset_eq_smoothenedOpLoss (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D : Dataset Alt R)
    (n : ℕ) (r : ℝ) (hr : r ∈ R) (lam : ℝ) (β : EuclideanSpace ℝ Feat) :
    smoothenedLoss f σ x L D (updateDataset n r hr D) lam β =
      smoothenedOpLoss f σ x L D (.update n r hr) lam β := by
  rw [smoothenedLoss_def, smoothenedOpLoss_def, opPerturbationLoss_update]
  by_cases hn : n < D.length
  · rw [dite_eq_left hn, gbtLoss_updateDataset f σ x L D hn r hr]; ring
  · rw [dite_eq_right hn, updateDataset_of_length_le r hr (not_lt.mp hn)]; ring

/-- Continuity of `smoothenedOpLoss f σ x L D op lam` in `β`. -/
@[fun_prop]
theorem continuous_smoothenedOpLoss (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (lam : ℝ) :
    Continuous (smoothenedOpLoss f σ x L D op lam) :=
  (continuous_gbtLoss f σ x L D).add
    (continuous_const.mul (continuous_opPerturbationLoss f x D op))

omit [Fintype Alt] in
private lemma convexOn_univ_smul_opPerturbationLoss (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (fun β : EuclideanSpace ℝ Feat ↦ lam * opPerturbationLoss f x D op β) := by
  cases op with
  | append s =>
    have heq : (fun β : EuclideanSpace ℝ Feat ↦ lam * opPerturbationLoss f x D (.append s) β) =
        lam • (fun β ↦ empiricalPairLoss f [s] (linearScore x β)) := by
      ext β; simp [empiricalPairLoss_def]
    rw [heq]
    exact (convexOn_univ_empiricalPairLoss f x [s]).smul hlam
  | update n r hr =>
    by_cases hn : n < D.length
    · let gₗ : EuclideanSpace ℝ Feat →ₗ[ℝ] ℝ :=
        { toFun := fun β ↦
            (lam * -(r - D[n].val)) * (linearScore x β D[n].fst - linearScore x β D[n].snd)
          map_add' := fun β₁ β₂ ↦ by
            rw [linearScore_add]; simp only [Pi.add_apply]; ring
          map_smul' := fun c β ↦ by
            rw [linearScore_smul]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      have heq : (fun β : EuclideanSpace ℝ Feat ↦
          lam * opPerturbationLoss f x D (.update n r hr) β) = ⇑gₗ := by
        ext β; simp [gₗ, hn, mul_assoc]
      rw [heq]
      exact gₗ.convexOn convex_univ
    · have heq : (fun β : EuclideanSpace ℝ Feat ↦
          lam * opPerturbationLoss f x D (.update n r hr) β) = fun _ ↦ 0 := by
        ext β; simp [hn]
      rw [heq]
      exact convexOn_const 0 convex_univ
  | exchange _ =>
    simpa only [opPerturbationLoss_exchange, mul_zero] using convexOn_const (0 : ℝ) convex_univ
  | shuffle _ _ =>
    simpa only [opPerturbationLoss_shuffle, mul_zero] using convexOn_const (0 : ℝ) convex_univ

/-- Global `(1 / σ²)`-strong convexity of `smoothenedOpLoss f σ x L D op lam` for every `0 ≤ lam`
and any basic dataset operation `op`, whenever `L.PosSemidef`. -/
theorem strongConvexOn_univ_smoothenedOpLoss_of_posSemidef (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) {lam : ℝ} (hlam : 0 ≤ lam) :
    StrongConvexOn Set.univ (1 / σ ^ 2) (smoothenedOpLoss f σ x L D op lam) := by
  rw [strongConvexOn_iff_convex]
  have hc₀ := strongConvexOn_iff_convex.mp
    (strongConvexOn_univ_gbtLoss_of_posSemidef f σ x hL D)
  have heq : (fun β : EuclideanSpace ℝ Feat ↦
      smoothenedOpLoss f σ x L D op lam β - (1 / σ ^ 2) / 2 * ‖β‖ ^ 2) =
      (fun β ↦ gbtLoss f σ x L D β - (1 / σ ^ 2) / 2 * ‖β‖ ^ 2) +
        fun β ↦ lam * opPerturbationLoss f x D op β := by
    ext β; simp only [smoothenedOpLoss_def, Pi.add_apply]; ring
  rw [heq]
  exact hc₀.add (convexOn_univ_smul_opPerturbationLoss f x D op hlam)

/-- Global `(1 / σ²)`-strong convexity of `smoothenedOpLoss f σ x L D op lam` for every `0 ≤ lam`,
every basic dataset operation `op`, and any Laplacian matrix `L`. -/
theorem strongConvexOn_univ_smoothenedOpLoss [DecidableEq Alt] (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) {lam : ℝ} (hlam : 0 ≤ lam) :
    StrongConvexOn Set.univ (1 / σ ^ 2) (smoothenedOpLoss f σ x L D op lam) :=
  strongConvexOn_univ_smoothenedOpLoss_of_posSemidef f σ x hL.posSemidef D op hlam

omit [Fintype Alt] in
/-- Gradient vector `∇_β opPerturbationLoss` of the single-operation perturbation term in
`EuclideanSpace ℝ Feat`. -/
noncomputable def opPerturbationGrad (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (β : EuclideanSpace ℝ Feat) :
    EuclideanSpace ℝ Feat :=
  match op with
  | .append s =>
    (f.phiDeriv (linearScore x β s.fst - linearScore x β s.snd) - s.val) •
      WithLp.toLp 2 (fun d : Feat ↦ x d s.fst - x d s.snd)
  | .update n r _ =>
    if h : n < D.length then
      (-(r - D[n].val)) • WithLp.toLp 2 (fun d : Feat ↦ x d D[n].fst - x d D[n].snd)
    else 0
  | .exchange _ => 0
  | .shuffle _ _ => 0

omit [Fintype Alt] in
/-- Definitional expansion of `opPerturbationGrad`. -/
theorem opPerturbationGrad_def (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (β : EuclideanSpace ℝ Feat) :
    opPerturbationGrad f x D op β =
      match op with
      | .append s =>
        (f.phiDeriv (linearScore x β s.fst - linearScore x β s.snd) - s.val) •
          WithLp.toLp 2 (fun d : Feat ↦ x d s.fst - x d s.snd)
      | .update n r _ =>
        if h : n < D.length then
          (-(r - D[n].val)) • WithLp.toLp 2 (fun d : Feat ↦ x d D[n].fst - x d D[n].snd)
        else 0
      | .exchange _ => 0
      | .shuffle _ _ => 0 := rfl

omit [Fintype Alt] in
/-- Evaluation of `opPerturbationGrad` on `BasicDatasetOp.append s`. -/
@[simp, grind =] theorem opPerturbationGrad_append (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (s : CompSample Alt R) (β : EuclideanSpace ℝ Feat) :
    opPerturbationGrad f x D (.append s) β =
      (f.phiDeriv (linearScore x β s.fst - linearScore x β s.snd) - s.val) •
        WithLp.toLp 2 (fun d : Feat ↦ x d s.fst - x d s.snd) := rfl

omit [Fintype Alt] in
/-- Evaluation of `opPerturbationGrad` on `BasicDatasetOp.update n r hr`. -/
@[simp, grind =] theorem opPerturbationGrad_update (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (n : ℕ) (r : ℝ) (hr : r ∈ R) (β : EuclideanSpace ℝ Feat) :
    opPerturbationGrad f x D (.update n r hr) β =
      if h : n < D.length then
        (-(r - D[n].val)) • WithLp.toLp 2 (fun d : Feat ↦ x d D[n].fst - x d D[n].snd)
      else 0 := rfl

omit [Fintype Alt] in
/-- Evaluation of `opPerturbationGrad` on `BasicDatasetOp.exchange n`. -/
@[simp, grind =] theorem opPerturbationGrad_exchange (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (n : ℕ) (β : EuclideanSpace ℝ Feat) :
    opPerturbationGrad f x D (.exchange n) β = 0 := rfl

omit [Fintype Alt] in
/-- Evaluation of `opPerturbationGrad` on `BasicDatasetOp.shuffle N permN`. -/
@[simp, grind =] theorem opPerturbationGrad_shuffle (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (N : ℕ) (permN : Equiv.Perm (Fin N)) (β : EuclideanSpace ℝ Feat) :
    opPerturbationGrad f x D (.shuffle N permN) β = 0 := rfl

omit [Fintype Alt] in
/-- Exact Hilbert-space gradient of `opPerturbationLoss f x D op` at `β`. -/
theorem hasGradientAt_opPerturbationLoss (f : RootLaw R) (x : Matrix Feat Alt ℝ)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (β : EuclideanSpace ℝ Feat) :
    HasGradientAt (opPerturbationLoss f x D op) (opPerturbationGrad f x D op β) β := by
  cases op with
  | append s =>
    have hg1 : HasGradientAt
        (fun v : EuclideanSpace ℝ Feat ↦ f.phi (linearScore x v s.fst - linearScore x v s.snd))
        (f.phiDeriv (linearScore x β s.fst - linearScore x β s.snd) •
          WithLp.toLp 2 fun d : Feat ↦ x d s.fst - x d s.snd) β :=
      (f.hasDerivAt_phi _).comp_hasGradientAt (hasGradientAt_linearScore_sub x s.fst s.snd β)
    have hg2 : HasGradientAt
        (fun v : EuclideanSpace ℝ Feat ↦ s.val * (linearScore x v s.fst - linearScore x v s.snd))
        (s.val • WithLp.toLp 2 fun d : Feat ↦ x d s.fst - x d s.snd) β := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact (hasGradientAt_linearScore_sub x s.fst s.snd β).hasFDerivAt.const_smul s.val
    rw [opPerturbationGrad_append, hasGradientAt_iff_hasFDerivAt, sub_smul, map_sub]
    exact hg1.hasFDerivAt.sub hg2.hasFDerivAt
  | update n r hr =>
    by_cases hn : n < D.length
    · have hfun : opPerturbationLoss f x D (.update n r hr) = fun v ↦
          -(r - D[n].val) * (linearScore x v D[n].fst - linearScore x v D[n].snd) := by
        ext v; simp [hn]
      rw [hfun, opPerturbationGrad_update, dite_eq_left hn, hasGradientAt_iff_hasFDerivAt,
        map_smul]
      exact (hasGradientAt_linearScore_sub x D[n].fst D[n].snd β).hasFDerivAt.const_smul
        (-(r - D[n].val))
    · have hfun : opPerturbationLoss f x D (.update n r hr) = fun _ ↦ 0 := by
        ext v; simp [hn]
      rw [hfun, opPerturbationGrad_update, dite_eq_right hn, hasGradientAt_iff_hasFDerivAt,
        map_zero]
      exact hasFDerivAt_const 0 β
  | exchange _ =>
    rw [opPerturbationGrad_exchange, hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const 0 β
  | shuffle _ _ =>
    rw [opPerturbationGrad_shuffle, hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const 0 β

/-- Gradient vector `∇_β ℒ_λ(β | D, op)` of `smoothenedOpLoss` in `EuclideanSpace ℝ Feat`. -/
noncomputable def smoothenedOpGrad (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (lam : ℝ)
    (β : EuclideanSpace ℝ Feat) : EuclideanSpace ℝ Feat :=
  gbtGrad f σ x L D β + lam • opPerturbationGrad f x D op β

/-- Definitional expansion of `smoothenedOpGrad`. -/
theorem smoothenedOpGrad_def (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (lam : ℝ)
    (β : EuclideanSpace ℝ Feat) :
    smoothenedOpGrad f σ x L D op lam β =
      gbtGrad f σ x L D β + lam • opPerturbationGrad f x D op β := rfl

/-- Exact Hilbert-space gradient of `smoothenedOpLoss` whenever `L.IsSymm`. -/
theorem hasGradientAt_smoothenedOpLoss (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    {L : Matrix Alt Alt ℝ} (hL : L.IsSymm) (D : Dataset Alt R) (op : BasicDatasetOp Alt R)
    (lam : ℝ) (β : EuclideanSpace ℝ Feat) :
    HasGradientAt (smoothenedOpLoss f σ x L D op lam)
      (smoothenedOpGrad f σ x L D op lam β) β := by
  have hfun : smoothenedOpLoss f σ x L D op lam = fun v ↦
      gbtLoss f σ x L D v + lam * opPerturbationLoss f x D op v :=
    funext (smoothenedOpLoss_def f σ x L D op lam)
  rw [hfun, hasGradientAt_iff_hasFDerivAt, smoothenedOpGrad_def, map_add, map_smul]
  exact (hasGradientAt_gbtLoss f σ x hL D β).hasFDerivAt.add
    ((hasGradientAt_opPerturbationLoss f x D op β).hasFDerivAt.const_smul lam)

/-- Existence and uniqueness of the global minimizer of `smoothenedOpLoss f σ x L D op lam` for
`0 < σ`, positive semidefinite `L`, any basic operation `op`, and any `0 ≤ lam`. -/
theorem existsUnique_isMinOn_smoothenedOpLoss_of_posSemidef (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃! β : EuclideanSpace ℝ Feat, IsMinOn (smoothenedOpLoss f σ x L D op lam) Set.univ β :=
  existsUnique_isMinOn_of_continuous_strongConvexOn (by positivity)
    (continuous_smoothenedOpLoss f σ x L D op lam)
    (strongConvexOn_univ_smoothenedOpLoss_of_posSemidef f σ x hL D op hlam)
    fun β ↦ (hasGradientAt_smoothenedOpLoss f σ x (isHermitian_iff_isSymm.mp hL.isHermitian)
      D op lam β).hasFDerivAt.differentiableAt

/-- Existence and uniqueness of the global minimizer of `smoothenedOpLoss f σ x L D op lam` for
`0 < σ`, any Laplacian matrix `L`, any basic operation `op`, and any `0 ≤ lam`. -/
theorem existsUnique_isMinOn_smoothenedOpLoss [DecidableEq Alt] (f : RootLaw R) {σ : ℝ}
    (hσ : 0 < σ) (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃! β : EuclideanSpace ℝ Feat, IsMinOn (smoothenedOpLoss f σ x L D op lam) Set.univ β :=
  existsUnique_isMinOn_smoothenedOpLoss_of_posSemidef f hσ x hL.posSemidef D op hlam

/-- Global minimizer `β*_λ(D, op) = argmin_β ℒ_λ(β | D, op)` of `smoothenedOpLoss` (defaulting to
`0` when no unique minimizer exists). -/
noncomputable def betaStarOpSmooth (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (lam : ℝ) :
    EuclideanSpace ℝ Feat := by
  classical
  exact if h : ∃! β : EuclideanSpace ℝ Feat,
      IsMinOn (smoothenedOpLoss f σ x L D op lam) Set.univ β then
    Classical.choose h
  else 0

/-- Definitional expansion of `betaStarOpSmooth`. -/
theorem betaStarOpSmooth_def (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (lam : ℝ) :
    betaStarOpSmooth f σ x L D op lam = by
      classical
      exact if h : ∃! β : EuclideanSpace ℝ Feat,
          IsMinOn (smoothenedOpLoss f σ x L D op lam) Set.univ β then
        Classical.choose h
      else 0 := rfl

/-- Inferred linear score vector `θ*_λ(D, op) = xᵀ β*_λ(D, op)` along the operation-indexed
smoothened path. -/
noncomputable def thetaStarOpSmooth (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (lam : ℝ) :
    Alt → ℝ :=
  linearScore x (betaStarOpSmooth f σ x L D op lam)

/-- Definitional expansion of `thetaStarOpSmooth`. -/
theorem thetaStarOpSmooth_def (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (op : BasicDatasetOp Alt R) (lam : ℝ) :
    thetaStarOpSmooth f σ x L D op lam =
      linearScore x (betaStarOpSmooth f σ x L D op lam) := rfl

/-- At `lam = 0`, `betaStarOpSmooth` coincides with `betaStar f σ x L D`. -/
@[simp, grind =] theorem betaStarOpSmooth_zero (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D : Dataset Alt R)
    (op : BasicDatasetOp Alt R) :
    betaStarOpSmooth f σ x L D op 0 = betaStar f σ x L D := by
  have hloss : smoothenedOpLoss f σ x L D op 0 = gbtLoss f σ x L D :=
    funext (smoothenedOpLoss_zero f σ x L D op)
  rw [betaStarOpSmooth_def, betaStar_def, hloss]

/-- At `lam = 1`, `betaStarOpSmooth` coincides with `betaStar f σ x L (op.apply hR D)`. -/
@[grind =] theorem betaStarOpSmooth_one (hR : IsSymmetricAroundZero R) (f : RootLaw R)
    (σ : ℝ) (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D : Dataset Alt R)
    (op : BasicDatasetOp Alt R) :
    betaStarOpSmooth f σ x L D op 1 = betaStar f σ x L (op.apply hR D) := by
  have hloss : smoothenedOpLoss f σ x L D op 1 = gbtLoss f σ x L (op.apply hR D) :=
    funext (smoothenedOpLoss_one hR f σ x L D op)
  rw [betaStarOpSmooth_def, betaStar_def, hloss]

/-- At `lam = 0`, `thetaStarOpSmooth` coincides with `linearGBT f σ x L D`. -/
@[simp, grind =] theorem thetaStarOpSmooth_zero (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D : Dataset Alt R)
    (op : BasicDatasetOp Alt R) :
    thetaStarOpSmooth f σ x L D op 0 = linearGBT f σ x L D := by
  rw [thetaStarOpSmooth_def, betaStarOpSmooth_zero, linearGBT_def]

/-- At `lam = 1`, `thetaStarOpSmooth` coincides with `linearGBT f σ x L (op.apply hR D)`. -/
@[grind =] theorem thetaStarOpSmooth_one (hR : IsSymmetricAroundZero R) (f : RootLaw R)
    (σ : ℝ) (x : Matrix Feat Alt ℝ) (L : Matrix Alt Alt ℝ) (D : Dataset Alt R)
    (op : BasicDatasetOp Alt R) :
    thetaStarOpSmooth f σ x L D op 1 = linearGBT f σ x L (op.apply hR D) := by
  rw [thetaStarOpSmooth_def, betaStarOpSmooth_one hR, linearGBT_def]

/-- Agreement of `betaStarSmooth` on `(D, appendDataset s D)` with `betaStarOpSmooth` on
`BasicDatasetOp.append s` for all `lam : ℝ`. -/
theorem betaStarSmooth_appendDataset_eq (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (s : CompSample Alt R) (lam : ℝ) :
    betaStarSmooth f σ x L D (appendDataset s D) lam =
      betaStarOpSmooth f σ x L D (.append s) lam := by
  have hloss : smoothenedLoss f σ x L D (appendDataset s D) lam =
      smoothenedOpLoss f σ x L D (.append s) lam :=
    funext (smoothenedLoss_appendDataset_eq_smoothenedOpLoss f σ x L D s lam)
  rw [betaStarSmooth, betaStarOpSmooth_def, hloss]

/-- Agreement of `betaStarSmooth` on `(D, updateDataset n r hr D)` with `betaStarOpSmooth` on
`BasicDatasetOp.update n r hr` for all `lam : ℝ`. -/
theorem betaStarSmooth_updateDataset_eq (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (n : ℕ) (r : ℝ) (hr : r ∈ R) (lam : ℝ) :
    betaStarSmooth f σ x L D (updateDataset n r hr D) lam =
      betaStarOpSmooth f σ x L D (.update n r hr) lam := by
  have hloss : smoothenedLoss f σ x L D (updateDataset n r hr D) lam =
      smoothenedOpLoss f σ x L D (.update n r hr) lam :=
    funext (smoothenedLoss_updateDataset_eq_smoothenedOpLoss f σ x L D n r hr lam)
  rw [betaStarSmooth, betaStarOpSmooth_def, hloss]

/-- Agreement of `thetaStarSmooth` on `(D, appendDataset s D)` with `thetaStarOpSmooth` on
`BasicDatasetOp.append s` for all `lam : ℝ`. -/
theorem thetaStarSmooth_appendDataset_eq (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (s : CompSample Alt R) (lam : ℝ) :
    thetaStarSmooth f σ x L D (appendDataset s D) lam =
      thetaStarOpSmooth f σ x L D (.append s) lam := by
  rw [thetaStarSmooth, thetaStarOpSmooth_def, betaStarSmooth_appendDataset_eq]

/-- Agreement of `thetaStarSmooth` on `(D, updateDataset n r hr D)` with `thetaStarOpSmooth` on
`BasicDatasetOp.update n r hr` for all `lam : ℝ`. -/
theorem thetaStarSmooth_updateDataset_eq (f : RootLaw R) (σ : ℝ) (x : Matrix Feat Alt ℝ)
    (L : Matrix Alt Alt ℝ) (D : Dataset Alt R) (n : ℕ) (r : ℝ) (hr : r ∈ R) (lam : ℝ) :
    thetaStarSmooth f σ x L D (updateDataset n r hr D) lam =
      thetaStarOpSmooth f σ x L D (.update n r hr) lam := by
  rw [thetaStarSmooth, thetaStarOpSmooth_def, betaStarSmooth_updateDataset_eq]

/-- First-order stationarity characterization for `smoothenedOpLoss` whenever `L.PosSemidef` and
`0 ≤ lam`. -/
theorem isMinOn_smoothenedOpLoss_iff_smoothenedOpGrad_eq_zero (f : RootLaw R) (σ : ℝ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) {lam : ℝ} (hlam : 0 ≤ lam)
    (β : EuclideanSpace ℝ Feat) :
    IsMinOn (smoothenedOpLoss f σ x L D op lam) Set.univ β ↔
      smoothenedOpGrad f σ x L D op lam β = 0 := by
  have hsym : L.IsSymm := isHermitian_iff_isSymm.mp hL.isHermitian
  have hconv : ConvexOn ℝ Set.univ (smoothenedOpLoss f σ x L D op lam) :=
    strongConvexOn_zero.mp
      ((strongConvexOn_univ_smoothenedOpLoss_of_posSemidef f σ x hL D op hlam).mono
        (by positivity))
  have hg := hasGradientAt_smoothenedOpLoss f σ x hsym D op lam β
  constructor
  · intro hmin
    have hderiv := (hmin.isLocalMin
      (Filter.Eventually.of_forall fun _ ↦ trivial)).hasFDerivAt_eq_zero hg.hasFDerivAt
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ Feat)).injective (by
      simpa only [map_zero] using hderiv)
  · intro hgrad0 z _
    have hfo := (strongConvexOn_zero.mpr hconv).add_add_le_of_hasFDerivWithinAt
      (Set.mem_univ β) (Set.mem_univ z) hg.hasFDerivAt.hasFDerivWithinAt
    simp only [InnerProductSpace.toDual_apply_apply, hgrad0, inner_zero_left, zero_div, zero_mul,
      add_zero] at hfo
    exact hfo

/-- Global minimality of `betaStarOpSmooth` for `0 < σ`, positive semidefinite `L`, and
`0 ≤ lam`. -/
theorem isMinOn_betaStarOpSmooth (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsMinOn (smoothenedOpLoss f σ x L D op lam) Set.univ
      (betaStarOpSmooth f σ x L D op lam) := by
  classical
  have hex := existsUnique_isMinOn_smoothenedOpLoss_of_posSemidef f hσ x hL D op hlam
  rw [betaStarOpSmooth_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- Vanishing gradient `smoothenedOpGrad = 0` at `betaStarOpSmooth` for `0 < σ`, positive
semidefinite `L`, and `0 ≤ lam`. -/
theorem smoothenedOpGrad_betaStarOpSmooth (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) {lam : ℝ} (hlam : 0 ≤ lam) :
    smoothenedOpGrad f σ x L D op lam (betaStarOpSmooth f σ x L D op lam) = 0 :=
  (isMinOn_smoothenedOpLoss_iff_smoothenedOpGrad_eq_zero f σ x hL D op hlam _).mp
    (isMinOn_betaStarOpSmooth f hσ x hL D op hlam)

/-- Uniqueness characterization of `betaStarOpSmooth` via `smoothenedOpGrad = 0` for `0 < σ`,
positive semidefinite `L`, and `0 ≤ lam`. -/
theorem eq_betaStarOpSmooth_of_smoothenedOpGrad_eq_zero (f : RootLaw R) {σ : ℝ} (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L : Matrix Alt Alt ℝ} (hL : L.PosSemidef)
    (D : Dataset Alt R) (op : BasicDatasetOp Alt R) {lam : ℝ} (hlam : 0 ≤ lam)
    {β : EuclideanSpace ℝ Feat} (hgrad : smoothenedOpGrad f σ x L D op lam β = 0) :
    β = betaStarOpSmooth f σ x L D op lam := by
  classical
  have hex := existsUnique_isMinOn_smoothenedOpLoss_of_posSemidef f hσ x hL D op hlam
  have hb := isMinOn_betaStarOpSmooth f hσ x hL D op hlam
  have hmin := (isMinOn_smoothenedOpLoss_iff_smoothenedOpGrad_eq_zero f σ x hL D op hlam
    β).mpr hgrad
  exact (Classical.choose_spec hex).2 β hmin |>.trans
    ((Classical.choose_spec hex).2 (betaStarOpSmooth f σ x L D op lam) hb).symm

end SmoothenedOpLoss

/-! ### 3. Empirical Hessian `H(θ)` and Woodbury / chaining identity -/

section EmpiricalHessianAndWoodbury

variable {Alt Feat : Type*} [DecidableEq Alt] [Fintype Feat] {R : Set ℝ}

/-- Empirical CGF Hessian `H(θ) = ∑_{(a,b,r) ∈ D} Φ_f''(θ_a - θ_b) S_{ab}` as a matrix on
`Alt`. -/
noncomputable def empiricalHessian (f : RootLaw R) (D : Dataset Alt R) (θ : Alt → ℝ) :
    Matrix Alt Alt ℝ :=
  (D.map fun s ↦ f.phiSecondDeriv (θ s.fst - θ s.snd) • edgeLaplacian s.fst s.snd).sum

/-- Definitional expansion of `empiricalHessian`. -/
theorem empiricalHessian_def (f : RootLaw R) (D : Dataset Alt R) (θ : Alt → ℝ) :
    empiricalHessian f D θ =
      (D.map fun s ↦ f.phiSecondDeriv (θ s.fst - θ s.snd) • edgeLaplacian s.fst s.snd).sum :=
  rfl

/-- `empiricalHessian f D θ` is always a Laplacian matrix. -/
theorem isLaplacian_empiricalHessian [Fintype Alt] (f : RootLaw R) (D : Dataset Alt R)
    (θ : Alt → ℝ) :
    IsLaplacian (empiricalHessian f D θ) := by
  induction D with
  | nil => simp [empiricalHessian_def]
  | cons s D ih =>
    simp only [empiricalHessian_def, List.map_cons, List.sum_cons]
    exact ((isLaplacian_edgeLaplacian s.fst s.snd).smul (f.phiSecondDeriv_nonneg _)).add ih

/-- Score-space Hessian matrix contributed by `opPerturbationLoss`:
`Φ_f''(θ_{ab}) • edgeLaplacian a b` when `op = .append (a, b, r)` and `0` otherwise. -/
noncomputable def opPerturbationHessian (f : RootLaw R) (op : BasicDatasetOp Alt R)
    (θ : Alt → ℝ) : Matrix Alt Alt ℝ :=
  match op with
  | .append s => f.phiSecondDeriv (θ s.fst - θ s.snd) • edgeLaplacian s.fst s.snd
  | .update _ _ _ => 0
  | .exchange _ => 0
  | .shuffle _ _ => 0

/-- Definitional expansion of `opPerturbationHessian`. -/
theorem opPerturbationHessian_def (f : RootLaw R) (op : BasicDatasetOp Alt R) (θ : Alt → ℝ) :
    opPerturbationHessian f op θ =
      match op with
      | .append s => f.phiSecondDeriv (θ s.fst - θ s.snd) • edgeLaplacian s.fst s.snd
      | .update _ _ _ => 0
      | .exchange _ => 0
      | .shuffle _ _ => 0 := rfl

/-- `opPerturbationHessian f op θ` is always a Laplacian matrix. -/
theorem isLaplacian_opPerturbationHessian [Fintype Alt] (f : RootLaw R)
    (op : BasicDatasetOp Alt R) (θ : Alt → ℝ) :
    IsLaplacian (opPerturbationHessian f op θ) := by
  cases op with
  | append s =>
    exact (isLaplacian_edgeLaplacian s.fst s.snd).smul (f.phiSecondDeriv_nonneg _)
  | update _ _ _ => exact isLaplacian_zero
  | exchange _ => exact isLaplacian_zero
  | shuffle _ _ => exact isLaplacian_zero

/-- Off-diagonal entry `(empiricalHessian f D θ) a b` for `a ≠ b`. -/
theorem empiricalHessian_apply_of_ne (f : RootLaw R) (D : Dataset Alt R) (θ : Alt → ℝ)
    {a b : Alt} (hab : a ≠ b) :
    empiricalHessian f D θ a b =
      -(D.map fun s ↦ if (s.fst = a ∧ s.snd = b) ∨ (s.fst = b ∧ s.snd = a) then
        f.phiSecondDeriv (θ s.fst - θ s.snd) else 0).sum := by
  induction D with
  | nil => simp [empiricalHessian_def]
  | cons s D ih =>
    simp only [empiricalHessian_def, List.map_cons, List.sum_cons, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [← empiricalHessian_def, ih]
    have hedge : edgeLaplacian s.fst s.snd a b =
        if (s.fst = a ∧ s.snd = b) ∨ (s.fst = b ∧ s.snd = a) then -1 else 0 := by
      split_ifs with h
      · rcases h with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
        · rw [hfst, hsnd]; exact edgeLaplacian_apply_ab hab
        · rw [hfst, hsnd]; exact edgeLaplacian_apply_ba hab.symm
      · apply edgeLaplacian_apply_other
        push Not at h
        by_cases hca : a = s.fst
        · by_cases hdb : b = s.snd
          · exact False.elim (h.1 hca.symm hdb.symm)
          · right; exact ⟨fun hda ↦ hab (hca.trans hda.symm), hdb⟩
        · by_cases hcb : a = s.snd
          · by_cases hda : b = s.fst
            · exact False.elim (h.2 hda.symm hcb.symm)
            · right; exact ⟨hda, fun hdb ↦ hab (hcb.trans hdb.symm)⟩
          · left; exact ⟨hca, hcb⟩
    rw [hedge]
    split_ifs <;> ring

/-- `empiricalHessian` acts on `θ' : Alt → ℝ` as
`(empiricalHessian f D θ *ᵥ θ') c = ∑ s ∈ D, Φ''_f(θ_{s₁} - θ_{s₂}) * diffVec s₁ s₂ c *
(θ' s₁ - θ' s₂)`. -/
theorem empiricalHessian_mulVec [Fintype Alt] (f : RootLaw R) (D : Dataset Alt R) (θ θ' : Alt → ℝ) :
    empiricalHessian f D θ *ᵥ θ' =
      fun c ↦ (D.map fun s ↦ f.phiSecondDeriv (θ s.fst - θ s.snd) *
        diffVec s.fst s.snd c * (θ' s.fst - θ' s.snd)).sum := by
  ext c
  induction D with
  | nil => simp [empiricalHessian_def]
  | cons s D ih =>
    simp only [empiricalHessian_def, List.map_cons, List.sum_cons, Matrix.add_mulVec,
      Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← empiricalHessian_def, ih]
    have hmul : (edgeLaplacian s.fst s.snd *ᵥ θ') c =
        diffVec s.fst s.snd c * (θ' s.fst - θ' s.snd) := by
      rw [edgeLaplacian_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hmul]; ring

/-- Woodbury / chaining matrix identity:
`xᵀ *ᵥ (((1 / σ²) • 1 + x * (L + H) * xᵀ)⁻¹ *ᵥ (x *ᵥ v)) =
  ((1 + (σ² • (xᵀ * x)) * (L + H))⁻¹ * (σ² • (xᵀ * x))) *ᵥ v`. -/
theorem woodbury_chaining [Fintype Alt] [DecidableEq Feat] (σ : ℝ) (hσ : 0 < σ)
    (x : Matrix Feat Alt ℝ) {L H : Matrix Alt Alt ℝ} (hL : L.PosSemidef) (hH : H.PosSemidef)
    (v : Alt → ℝ) :
    let K : Matrix Feat Feat ℝ := (1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ) + x * (L + H) * xᵀ
    let X : Matrix Alt Alt ℝ := (σ ^ 2) • (xᵀ * x)
    xᵀ *ᵥ (K⁻¹ *ᵥ (x *ᵥ v)) = ((1 + X * (L + H))⁻¹ * X) *ᵥ v := by
  intro K X
  have hLH : (L + H).PosSemidef := hL.add hH
  have hX_pd : X.PosSemidef := (posSemidef_gramMatrix x).smul (by positivity)
  have hK_pd : K.PosDef := by
    have h1 : ((1 / σ ^ 2) • (1 : Matrix Feat Feat ℝ)).PosDef := PosDef.one.smul (by positivity)
    have h2 : (x * (L + H) * xᵀ).PosSemidef := by
      have hHerm : (x * (L + H) * xᵀ).IsHermitian := by
        rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose,
          isHermitian_iff_isSymm.mp hLH.isHermitian, Matrix.mul_assoc]
      refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
      change 0 ≤ w ⬝ᵥ ((x * (L + H) * xᵀ) *ᵥ w)
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simpa using hLH.dotProduct_mulVec_nonneg (xᵀ *ᵥ w)
    exact PosDef.add_posSemidef h1 h2
  have hA_unit : IsUnit (1 + X * (L + H)) :=
    isUnit_one_add_mul_of_posSemidef hX_pd hLH
  have hK_det : IsUnit K.det := (isUnit_iff_isUnit_det _).mp hK_pd.isUnit
  have hA_det : IsUnit (1 + X * (L + H)).det := (isUnit_iff_isUnit_det _).mp hA_unit
  have hPushScaled : (σ ^ 2) • (K * x) = x * (1 + (L + H) * X) := by
    have hσ2 : σ ^ 2 ≠ 0 := by positivity
    simp only [K, X, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc, smul_add, smul_smul,
      mul_one_div_cancel hσ2, one_smul]
  have hunit_T : IsUnit (1 + (L + H) * X) := by
    have htr : (1 + X * (L + H))ᵀ = 1 + (L + H) * X := by
      rw [transpose_add, transpose_one, transpose_mul,
        isHermitian_iff_isSymm.mp hX_pd.isHermitian,
        isHermitian_iff_isSymm.mp hLH.isHermitian]
    rw [← htr, isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
    exact hA_unit
  have hT_det : IsUnit (1 + (L + H) * X).det := (isUnit_iff_isUnit_det _).mp hunit_T
  have hstep1 : K * ((σ ^ 2) • x) = x * (1 + (L + H) * X) := by
    rw [Matrix.mul_smul, hPushScaled]
  have hstep2 : (σ ^ 2) • x = K⁻¹ * (x * (1 + (L + H) * X)) := by
    calc (σ ^ 2) • x = K⁻¹ * (K * ((σ ^ 2) • x)) :=
          (nonsing_inv_mul_cancel_left _ _ hK_det).symm
      _ = K⁻¹ * (x * (1 + (L + H) * X)) := by rw [hstep1]
  have hstep3 : K⁻¹ * x = ((σ ^ 2) • x) * (1 + (L + H) * X)⁻¹ := by
    calc K⁻¹ * x = (K⁻¹ * x) * ((1 + (L + H) * X) * (1 + (L + H) * X)⁻¹) := by
          rw [mul_nonsing_inv _ hT_det, Matrix.mul_one]
      _ = (K⁻¹ * (x * (1 + (L + H) * X))) * (1 + (L + H) * X)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = ((σ ^ 2) • x) * (1 + (L + H) * X)⁻¹ := by rw [← hstep2]
  have hstep4 : xᵀ * (K⁻¹ * x) = X * (1 + (L + H) * X)⁻¹ := by
    rw [hstep3, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
  have hcomm : (1 + X * (L + H)) * X = X * (1 + (L + H) * X) := by
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  have hstep5 : X * (1 + (L + H) * X)⁻¹ = (1 + X * (L + H))⁻¹ * X := by
    calc X * (1 + (L + H) * X)⁻¹
        = ((1 + X * (L + H))⁻¹ * (1 + X * (L + H))) * (X * (1 + (L + H) * X)⁻¹) := by
          rw [nonsing_inv_mul _ hA_det, Matrix.one_mul]
      _ = (1 + X * (L + H))⁻¹ * ((1 + X * (L + H)) * X) * (1 + (L + H) * X)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (1 + X * (L + H))⁻¹ * (X * (1 + (L + H) * X)) * (1 + (L + H) * X)⁻¹ := by
          rw [hcomm]
      _ = (1 + X * (L + H))⁻¹ * X := by
          rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hT_det]
  have hmat : xᵀ * K⁻¹ * x = (1 + X * (L + H))⁻¹ * X := by
    rw [Matrix.mul_assoc, hstep4, hstep5]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat]

end EmpiricalHessianAndWoodbury

end Papers.arxiv_2506_08616

end
