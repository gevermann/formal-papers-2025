module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520, https://arxiv.org/abs/2501.17520v5. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Coordinate Operators and CPI Conditional Sampling Maps (`arXiv:2501.17520`)

Coordinate projection, replacement, reassembly, isometric splitting, and conditional permutation
importance (CPI) sampling operators on `EuclideanSpace ℝ ι` from Angel Reyero-Lobo, Pierre Neuvial,
and Bertrand Thirion, *Conditional Feature Importance revisited: Double Robustness, Efficiency and
Inference* (`aistat_sobol-CPI.tex`, `arXiv:2501.17520`).

## Main declarations

- **Coordinate projection, replacement, and reassembly**:
  `dropCoord`, `dropCoordCLM`, `updateCoord`, `reassembleCoord`, `cpiSample`,
  `dist_updateCoord_updateCoord`, `dist_cpiSample_cpiSample`.
- **Coordinate splitting equivalences and isometries**:
  `coordSplitEquiv`, `coordSplitIsometry`, `coordSplitCLM`.

## Source correspondence

- `aistat_sobol-CPI.tex`:
  - Section 2.1: `dropCoord`, `dropCoordCLM`, `reassembleCoord`,
    `coordSplitEquiv`, `coordSplitIsometry`, `coordSplitCLM`.
  - Section 3.1: `cpiSample`, `dist_cpiSample_cpiSample`.
  - Section 3.2: `updateCoord`, `dist_updateCoord_updateCoord`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

/-! ### 1. Coordinate projection, replacement, and CPI sampling -/

section BasicCoord

variable {ι : Type*}

/-- Drop coordinate `j` from a Euclidean vector `x : EuclideanSpace ℝ ι`. -/
def dropCoord (j : ι) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ {l : ι // l ≠ j} :=
  WithLp.toLp 2 fun l ↦ x l.1

/-- Definitional equality for `dropCoord`. -/
theorem dropCoord_def (j : ι) (x : EuclideanSpace ℝ ι) :
    dropCoord j x = WithLp.toLp 2 fun l : {l : ι // l ≠ j} ↦ x l.1 := rfl

/-- Coordinatewise evaluation of `dropCoord`. -/
@[simp, grind =]
theorem dropCoord_apply (j : ι) (x : EuclideanSpace ℝ ι) (l : {l : ι // l ≠ j}) :
    dropCoord j x l = x l.1 := rfl

/-- `dropCoord j` maps `0` to `0`. -/
@[simp]
theorem dropCoord_zero (j : ι) : dropCoord j (0 : EuclideanSpace ℝ ι) = 0 := by
  ext l; simp

/-- `dropCoord j` preserves addition. -/
@[simp]
theorem dropCoord_add (j : ι) (x y : EuclideanSpace ℝ ι) :
    dropCoord j (x + y) = dropCoord j x + dropCoord j y := by
  ext l; simp

/-- `dropCoord j` preserves subtraction. -/
@[simp]
theorem dropCoord_sub (j : ι) (x y : EuclideanSpace ℝ ι) :
    dropCoord j (x - y) = dropCoord j x - dropCoord j y := by
  ext l; simp

/-- `dropCoord j` preserves scalar multiplication. -/
@[simp]
theorem dropCoord_smul (j : ι) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    dropCoord j (c • x) = c • dropCoord j x := by
  ext l; simp

private lemma continuous_eval_euclideanSpace (i : ι) :
    Continuous (fun x : EuclideanSpace ℝ ι ↦ x i) :=
  PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i

/-- Measurability of coordinate evaluation on `EuclideanSpace ℝ ι`. -/
theorem measurable_eval_euclideanSpace (i : ι) :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ x i) :=
  (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (ι → ℝ))

/-- Continuity of `dropCoord j`. -/
@[fun_prop]
theorem continuous_dropCoord (j : ι) : Continuous (dropCoord (ι := ι) j) :=
  (PiLp.continuous_toLp 2 (fun _ : {l : ι // l ≠ j} ↦ ℝ)).comp
    (continuous_pi fun l ↦ continuous_eval_euclideanSpace l.1)

/-- Measurability of `dropCoord j`. -/
@[fun_prop]
theorem measurable_dropCoord (j : ι) : Measurable (dropCoord (ι := ι) j) :=
  (WithLp.measurable_toLp 2 ({l : ι // l ≠ j} → ℝ)).comp
    (Measurable.of_eval fun l ↦ measurable_eval_euclideanSpace l.1)

/-- Replace coordinate `j` of `x : EuclideanSpace ℝ ι` with `s : ℝ`. -/
noncomputable def updateCoord (j : ι) (x : EuclideanSpace ℝ ι) (s : ℝ) : EuclideanSpace ℝ ι :=
  let _ := Classical.decEq ι
  WithLp.toLp 2 (Function.update x.ofLp j s)

/-- Definitional equality for `updateCoord`. -/
theorem updateCoord_def [DecidableEq ι] (j : ι) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    updateCoord j x s = WithLp.toLp 2 (Function.update x.ofLp j s) := by
  classical
  dsimp [updateCoord]
  congr 2
  exact Subsingleton.elim _ _

/-- Coordinatewise evaluation of `updateCoord`. -/
@[simp, grind =]
theorem updateCoord_apply [DecidableEq ι] (j : ι) (x : EuclideanSpace ℝ ι) (s : ℝ) (i : ι) :
    updateCoord j x s i = if i = j then s else x i := by
  rw [updateCoord_def]
  change Function.update x.ofLp j s i = _
  rw [Function.update_apply]

/-- Evaluating `updateCoord j x s` at `j` returns `s`. -/
theorem updateCoord_self (j : ι) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    updateCoord j x s j = s := by
  classical
  simp

/-- Evaluating `updateCoord j x s` away from `j` leaves `x` unchanged. -/
theorem updateCoord_of_ne (j : ι) (x : EuclideanSpace ℝ ι) (s : ℝ) {i : ι} (hi : i ≠ j) :
    updateCoord j x s i = x i := by
  classical
  simp [hi]

/-- Updating coordinate `j` with its existing value returns `x`. -/
@[simp]
theorem updateCoord_self_coord (j : ι) (x : EuclideanSpace ℝ ι) :
    updateCoord j x (x j) = x := by
  classical
  ext i
  by_cases hi : i = j <;> simp [hi]

/-- Updating coordinate `j` twice overwrites the first update. -/
@[simp]
theorem updateCoord_updateCoord (j : ι) (x : EuclideanSpace ℝ ι) (s t : ℝ) :
    updateCoord j (updateCoord j x s) t = updateCoord j x t := by
  classical
  ext i
  by_cases hi : i = j <;> simp [hi]

/-- Dropping coordinate `j` after `updateCoord j` recovers `dropCoord j x`. -/
@[simp, grind =]
theorem dropCoord_updateCoord (j : ι) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    dropCoord j (updateCoord j x s) = dropCoord j x := by
  classical
  ext l
  simp [l.2]

/-- Two vectors with identical `dropCoord j` agree after updating coordinate `j` to `x' j`. -/
theorem eq_updateCoord_of_dropCoord_eq {j : ι} {x x' : EuclideanSpace ℝ ι}
    (h : dropCoord j x = dropCoord j x') : x' = updateCoord j x (x' j) := by
  classical
  ext i
  by_cases hi : i = j
  · subst hi
    simp
  · have hl := congrArg (fun v : EuclideanSpace ℝ {l : ι // l ≠ j} ↦ v ⟨i, hi⟩) h
    simpa [hi] using hl.symm

/-- Continuity of `updateCoord j` in `(x, s)`. -/
@[fun_prop]
theorem continuous_updateCoord (j : ι) :
    Continuous (fun p : EuclideanSpace ℝ ι × ℝ ↦ updateCoord j p.1 p.2) := by
  classical
  have hpi : Continuous (fun p : EuclideanSpace ℝ ι × ℝ ↦
      fun i : ι ↦ updateCoord j p.1 p.2 i) := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = j
    · simp only [updateCoord_apply, hi, ↓reduceIte]
      exact continuous_snd
    · simp only [updateCoord_apply, hi, ↓reduceIte]
      exact (continuous_eval_euclideanSpace i).comp continuous_fst
  exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp hpi

/-- Measurability of `updateCoord j` in `(x, s)`. -/
@[fun_prop]
theorem measurable_updateCoord (j : ι) :
    Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦ updateCoord j p.1 p.2) := by
  classical
  have hpi : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
      fun i : ι ↦ updateCoord j p.1 p.2 i) := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i = j
    · simp only [updateCoord_apply, hi, ↓reduceIte]
      exact measurable_snd
    · simp only [updateCoord_apply, hi, ↓reduceIte]
      exact (measurable_eval_euclideanSpace i).comp measurable_fst
  exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp hpi

/-- Reassemble a `EuclideanSpace ℝ ι` vector from complementary coordinates `xMinus` and a
value `s` at coordinate `j`. -/
noncomputable def reassembleCoord (j : ι)
    (xMinus : EuclideanSpace ℝ {l : ι // l ≠ j}) (s : ℝ) : EuclideanSpace ℝ ι :=
  let _ := Classical.decEq ι
  WithLp.toLp 2 fun i ↦ if h : i = j then s else xMinus ⟨i, h⟩

/-- Reassembling `(dropCoord j x, s)` equals `updateCoord j x s`. -/
@[simp]
theorem reassembleCoord_dropCoord (j : ι) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    reassembleCoord j (dropCoord j x) s = updateCoord j x s := by
  classical
  ext i
  change (if h : i = j then s else dropCoord j x ⟨i, h⟩) = _
  split_ifs with h <;> simp [h]

/-- Dropping coordinate `j` after `reassembleCoord j` recovers `xMinus`. -/
@[simp]
theorem dropCoord_reassembleCoord (j : ι)
    (xMinus : EuclideanSpace ℝ {l : ι // l ≠ j}) (s : ℝ) :
    dropCoord j (reassembleCoord j xMinus s) = xMinus := by
  classical
  ext l
  change (if h : l.1 = j then s else xMinus ⟨l.1, h⟩) = xMinus l
  simp [l.2]

/-- Evaluating `reassembleCoord j xMinus s` at `j` returns `s`. -/
@[simp]
theorem reassembleCoord_self (j : ι)
    (xMinus : EuclideanSpace ℝ {l : ι // l ≠ j}) (s : ℝ) :
    reassembleCoord j xMinus s j = s := by
  classical
  change (if h : j = j then s else xMinus ⟨j, h⟩) = s
  simp

/-- Continuity of `reassembleCoord j` in `(xMinus, s)`. -/
@[fun_prop]
theorem continuous_reassembleCoord (j : ι) :
    Continuous (fun p : EuclideanSpace ℝ {l : ι // l ≠ j} × ℝ ↦ reassembleCoord j p.1 p.2) := by
  classical
  refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i = j
  · subst hi
    have hfun : (fun p : EuclideanSpace ℝ {l : ι // l ≠ i} × ℝ ↦
        if h : i = i then p.2 else p.1.ofLp ⟨i, h⟩) = fun p ↦ p.2 := by
      funext p; simp
    exact hfun ▸ continuous_snd
  · have hfun : (fun p : EuclideanSpace ℝ {l : ι // l ≠ j} × ℝ ↦
        if h : i = j then p.2 else p.1.ofLp ⟨i, h⟩) = fun p ↦ p.1 ⟨i, hi⟩ := by
      funext p; simp [hi]
    exact hfun ▸ (continuous_eval_euclideanSpace (ι := {l : ι // l ≠ j}) ⟨i, hi⟩).comp
      continuous_fst

/-- Measurability of `reassembleCoord j` in `(xMinus, s)`. -/
@[fun_prop]
theorem measurable_reassembleCoord (j : ι) :
    Measurable (fun p : EuclideanSpace ℝ {l : ι // l ≠ j} × ℝ ↦ reassembleCoord j p.1 p.2) := by
  classical
  refine (WithLp.measurable_toLp 2 (ι → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
  by_cases hi : i = j
  · subst hi
    have hfun : (fun p : EuclideanSpace ℝ {l : ι // l ≠ i} × ℝ ↦
        if h : i = i then p.2 else p.1.ofLp ⟨i, h⟩) = fun p ↦ p.2 := by
      funext p
      simp
    exact hfun ▸ measurable_snd
  · have hfun : (fun p : EuclideanSpace ℝ {l : ι // l ≠ j} × ℝ ↦
        if h : i = j then p.2 else p.1.ofLp ⟨i, h⟩) = fun p ↦ p.1 ⟨i, hi⟩ := by
      funext p
      simp [hi]
    have hm := (measurable_eval_euclideanSpace (ι := {l : ι // l ≠ j}) ⟨i, hi⟩).comp
      (measurable_fst : Measurable (Prod.fst : EuclideanSpace ℝ {l : ι // l ≠ j} × ℝ → _))
    exact hfun ▸ hm

/-- Conditional permutation importance (CPI) sample replacing coordinate `j` of `x` with
`νhat (dropCoord j x) + (x' j - νhat (dropCoord j x'))`. -/
noncomputable def cpiSample (j : ι) (νhat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x x' : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  updateCoord j x (νhat (dropCoord j x) + (x' j - νhat (dropCoord j x')))

/-- Definitional equality for `cpiSample`. -/
theorem cpiSample_def (j : ι) (νhat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x x' : EuclideanSpace ℝ ι) :
    cpiSample j νhat x x' =
      updateCoord j x (νhat (dropCoord j x) + (x' j - νhat (dropCoord j x'))) := rfl

/-- The `j`-th coordinate of `cpiSample j νhat x x'`. -/
@[simp, grind =]
theorem cpiSample_apply_eq (j : ι) (νhat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x x' : EuclideanSpace ℝ ι) :
    cpiSample j νhat x x' j = νhat (dropCoord j x) + (x' j - νhat (dropCoord j x')) := by
  classical
  simp [cpiSample]

/-- Every coordinate `l ≠ j` of `cpiSample j νhat x x'` equals `x l`. -/
@[simp, grind =]
theorem cpiSample_apply_ne (j : ι) (νhat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x x' : EuclideanSpace ℝ ι) {l : ι} (hl : l ≠ j) :
    cpiSample j νhat x x' l = x l := by
  classical
  simp [cpiSample, hl]

/-- Dropping coordinate `j` from `cpiSample j νhat x x'` recovers `dropCoord j x`. -/
@[simp, grind =]
theorem dropCoord_cpiSample (j : ι) (νhat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x x' : EuclideanSpace ℝ ι) :
    dropCoord j (cpiSample j νhat x x') = dropCoord j x := by
  simp [cpiSample]

/-- `cpiSample j νhat x x'` depends on `x` only through `dropCoord j x`. -/
theorem cpiSample_eq_reassembleCoord (j : ι) (νhat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x x' : EuclideanSpace ℝ ι) :
    cpiSample j νhat x x' =
      reassembleCoord j (dropCoord j x) (νhat (dropCoord j x) + (x' j - νhat (dropCoord j x'))) :=
  (reassembleCoord_dropCoord j x _).symm

/-- Measurability of `(x, x') ↦ cpiSample j νhat x x'` for measurable `νhat`. -/
@[fun_prop]
theorem measurable_cpiSample (j : ι) {νhat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hν : Measurable νhat) :
    Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      cpiSample j νhat p.1 p.2) := by
  have h1 : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      νhat (dropCoord j p.1)) := hν.comp ((measurable_dropCoord j).comp measurable_fst)
  have h2 : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2 j) :=
    (measurable_eval_euclideanSpace j).comp measurable_snd
  have h3 : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      νhat (dropCoord j p.2)) := hν.comp ((measurable_dropCoord j).comp measurable_snd)
  exact (measurable_updateCoord j).comp (measurable_fst.prodMk (h1.add (h2.sub h3)))

end BasicCoord

/-! ### 2. Coordinate splitting equivalences and Euclidean isometries -/

section DecidableCoord

variable {ι : Type*} [DecidableEq ι]

/-- Affine representation of `updateCoord j x s` along the `j`-th standard basis vector. -/
theorem updateCoord_eq_add_smul_single (j : ι) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    updateCoord j x s = x + (s - x j) • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  by_cases hi : i = j <;> simp [hi]

/-- Equivalence splitting `ι` into `{()}` (representing `j`) and `{l : ι // l ≠ j}`. -/
def coordSplitEquiv (j : ι) : ι ≃ Unit ⊕ {l : ι // l ≠ j} where
  toFun i := if h : i = j then Sum.inl () else Sum.inr ⟨i, h⟩
  invFun := Sum.elim (fun _ ↦ j) Subtype.val
  left_inv i := by by_cases h : i = j <;> simp [h]
  right_inv := by
    rintro (_ | ⟨l, hl⟩)
    · simp
    · simp [hl]

/-- `coordSplitEquiv j` maps `j` to `Sum.inl ()`. -/
@[simp, grind =]
theorem coordSplitEquiv_apply_self (j : ι) : coordSplitEquiv j j = Sum.inl () := by
  simp [coordSplitEquiv]

/-- `coordSplitEquiv j` maps `l ≠ j` to `Sum.inr ⟨l, h⟩`. -/
@[simp, grind =]
theorem coordSplitEquiv_apply_ne (j : ι) {l : ι} (hl : l ≠ j) :
    coordSplitEquiv j l = Sum.inr ⟨l, hl⟩ := by
  simp [coordSplitEquiv, hl]

/-- Inverse of `coordSplitEquiv j` on `Sum.inl ()` is `j`. -/
@[simp, grind =]
theorem coordSplitEquiv_symm_inl (j : ι) (u : Unit) :
    (coordSplitEquiv j).symm (Sum.inl u) = j := rfl

/-- Inverse of `coordSplitEquiv j` on `Sum.inr l` is `l.1`. -/
@[simp, grind =]
theorem coordSplitEquiv_symm_inr (j : ι) (l : {l : ι // l ≠ j}) :
    (coordSplitEquiv j).symm (Sum.inr l) = l.1 := rfl

end DecidableCoord

section FintypeCoord

variable {ι : Type*} [Fintype ι]

/-- Continuous linear projection dropping coordinate `j` from `EuclideanSpace ℝ ι`. -/
noncomputable def dropCoordCLM (j : ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ {l : ι // l ≠ j} :=
  { toLinearMap :=
      { toFun := dropCoord j
        map_add' := dropCoord_add j
        map_smul' := fun c x ↦ dropCoord_smul j c x }
    cont := continuous_dropCoord j }

omit [Fintype ι] in
/-- Evaluation of `dropCoordCLM` agrees with `dropCoord`. -/
@[simp, grind =]
theorem dropCoordCLM_apply (j : ι) (x : EuclideanSpace ℝ ι) :
    dropCoordCLM j x = dropCoord j x := rfl

/-- Distance between two coordinate updates at the same complementary coordinates. -/
theorem dist_updateCoord_updateCoord (j : ι) (x : EuclideanSpace ℝ ι) (s t : ℝ) :
    dist (updateCoord j x s) (updateCoord j x t) = |s - t| := by
  classical
  have hsub : updateCoord j x s - updateCoord j x t =
      (s - t) • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    by_cases hi : i = j <;> simp [hi]
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

/-- Euclidean distance between two CPI samples constructed with regression functions `ν` and
`νHat` on the same `(x, x')` pair. -/
theorem dist_cpiSample_cpiSample (j : ι) (ν νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x x' : EuclideanSpace ℝ ι) :
    dist (cpiSample j ν x x') (cpiSample j νHat x x') =
      |(ν (dropCoord j x) - νHat (dropCoord j x)) -
        (ν (dropCoord j x') - νHat (dropCoord j x'))| := by
  rw [cpiSample_def, cpiSample_def, dist_updateCoord_updateCoord]
  congr 1
  ring

end FintypeCoord

section FintypeDecidableCoord

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear isometric equivalence splitting `EuclideanSpace ℝ ι` into coordinate `j` and the
complementary coordinates `{l : ι // l ≠ j}`. -/
noncomputable def coordSplitIsometry (j : ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Unit ⊕ {l : ι // l ≠ j}) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (coordSplitEquiv j)

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ ι` into coordinate `j` and the
complementary coordinates `{l : ι // l ≠ j}`. -/
noncomputable def coordSplitCLM (j : ι) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ (Unit ⊕ {l : ι // l ≠ j}) :=
  (coordSplitIsometry j).toContinuousLinearEquiv

/-- Evaluating `coordSplitCLM j x` at `k` reads `x ((coordSplitEquiv j).symm k)`. -/
@[simp, grind =]
theorem coordSplitCLM_apply (j : ι) (x : EuclideanSpace ℝ ι) (k : Unit ⊕ {l : ι // l ≠ j}) :
    coordSplitCLM j x k = x ((coordSplitEquiv j).symm k) := rfl

/-- Evaluating `(coordSplitCLM j).symm y` at `i` reads `y (coordSplitEquiv j i)`. -/
@[simp, grind =]
theorem coordSplitCLM_symm_apply (j : ι) (y : EuclideanSpace ℝ (Unit ⊕ {l : ι // l ≠ j}))
    (i : ι) :
    (coordSplitCLM j).symm y i = y (coordSplitEquiv j i) := by
  change (coordSplitIsometry j).symm y i = _
  rw [coordSplitIsometry, LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

/-- `coordSplitCLM j` preserves Euclidean norms. -/
@[simp]
theorem norm_coordSplitCLM (j : ι) (x : EuclideanSpace ℝ ι) :
    ‖coordSplitCLM j x‖ = ‖x‖ :=
  (coordSplitIsometry j).norm_map x

/-- `coordSplitCLM j` preserves Euclidean distances. -/
@[simp]
theorem dist_coordSplitCLM (j : ι) (x y : EuclideanSpace ℝ ι) :
    dist (coordSplitCLM j x) (coordSplitCLM j y) = dist x y :=
  (coordSplitIsometry j).dist_map x y

/-- The first block of `sumEquivProd (coordSplitCLM j x)` evaluates to `x j`. -/
theorem sumEquivProd_coordSplitCLM_fst (j : ι) (x : EuclideanSpace ℝ ι) (u : Unit) :
    (EuclideanSpace.sumEquivProd (coordSplitCLM j x)).1 u = x j := rfl

/-- The second block of `sumEquivProd (coordSplitCLM j x)` is `dropCoord j x`. -/
theorem sumEquivProd_coordSplitCLM_snd (j : ι) (x : EuclideanSpace ℝ ι) :
    (EuclideanSpace.sumEquivProd (coordSplitCLM j x)).2 = dropCoord j x := by
  ext l; rfl

end FintypeDecidableCoord

end Papers.arxiv_2501_17520

end
