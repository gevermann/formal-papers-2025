module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramamonjy Andriamifidisoa (arXiv metadata:
   Ramamonjy Aandriamifidisoa) and Loukman Ben Saindou, "Algebraic Framework for Discrete
   Dynamical Systems over Laurent Series", arXiv:2508.04708 (v1),
   https://arxiv.org/abs/2508.04708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2508_04708.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Discrete Linear Dynamical Behaviors, Autoregressive Kernels, and Concrete Trajectory Spaces

This module develops, under standard Lean axioms, the behavioral theory and concrete signal
trajectory spaces over multivariate bilateral Laurent series, characterizing general
$\mathbf{D}'$-submodule behaviors versus autoregressive polynomial-matrix kernels $\ker R(X)$ and
analyzing periodic, uniformly bounded, bidirectional difference, and coupled two-variable discrete
linear behaviors.

## Main declarations

* `isCausalSeq_finOne_iff`, `example24Series`, `not_isCausalSeq_example24Series`:
  univariate causality characterization and the non-causal bilateral series $2 Y^{-1} + Y + 3 Y^2$.
* `discreteLinearBehaviorOfShiftInvariant`,
  `exists_discreteLinearBehavior_iff_linear_and_shiftInvariant`, `IsAutoregressiveBehavior`,
  `isAutoregressiveBehavior_iff_exists_pos_rows`, `scalarAutoregressiveBehavior`:
  shift-invariant $F$-subspace characterization of behaviors and autoregressive kernels $\ker R(X)$.
* `periodicTwoBehavior`, `periodicTwoBehaviorEquivProd`, `parityTrajectory`,
  `evenIndicatorTrajectory`, `bidirDiffPoly`, `bidirDiffBehavior`,
  `bidirDiffBehavior_eq_periodicTwoBehavior`, `bidirDiffBehaviorEquivProd`:
  period-$2$ behavior, its identification with $\ker(X - X^{-1})$, and $F \times F$ isomorphisms.
* `unitBoundedTrajectorySet`, `unitBoundedTrajectorySet_shiftInvariant`, `sinGridTrajectory`,
  `not_exists_behavior_coe_eq_unitBoundedTrajectorySet`, `IsBoundedLaurentSeries`,
  `boundedLaurentBehavior`, `span_unitBoundedTrajectorySet_eq_boundedLaurentBehavior`,
  `not_isAutoregressiveBehavior_boundedLaurentBehavior`:
  unit-ball shift-invariance vs. non-linearity, its $\mathbf{D}'$-span $\ell^\infty(\mathbb{Z}^2)$,
  and non-autoregressiveness of `boundedLaurentBehavior r` iff $r \ge 1$.
* `twoVarPolyMat`, `twoVarBehavior`, `claimedAltTrajectory`, `twoVarHomogTrajectory`,
  `mem_twoVarBehavior_snd_zero_iff`, `repairedPeriodFourTrajectory`, `twoVarSolutionTrajectory`,
  `twoVarBehaviorEquiv`, `twoVarBehaviorEquiv_real_witness`:
  coupled $2 \times 2$ autoregressive behavior, refutation of $(-1)^n d$, complete $c = 0$
  homogeneous classification, repaired period-$4$ family, and $F^3$ isomorphism.

## Source correspondence

* `ART-LA.tex` (`arXiv:2508.04708v1`):
  - Section 2.2, Examples 2.4–2.5: `isCausalSeq_finOne_iff`, `example24Series`,
    `not_isCausalSeq_example24Series`.
  - Section 2.3, Definitions 2.7 and 2.11: `discreteLinearBehaviorOfShiftInvariant`,
    `exists_discreteLinearBehavior_iff_linear_and_shiftInvariant`, `IsAutoregressiveBehavior`,
    `isAutoregressiveBehavior_iff_exists_pos_rows`, `scalarAutoregressiveBehavior`.
  - Section 2.3, Examples 2.9 and 2.13 (`ART-LA.tex` lines 221–223, 248–262): `periodicTwoBehavior`,
    `evenIndicatorTrajectory`, `periodicTwoBehaviorEquivProd`, `bidirDiffPoly`, `bidirDiffBehavior`,
    `parityTrajectory`, `bidirDiffBehaviorEquivProd`.
  - Section 2.3, Example 2.10 (`ART-LA.tex` lines 225–227): `unitBoundedTrajectorySet`,
    `unitBoundedTrajectorySet_shiftInvariant`, `sinGridTrajectory`, `IsBoundedLaurentSeries`,
    `boundedLaurentBehavior`, `span_unitBoundedTrajectorySet_eq_boundedLaurentBehavior`.
  - Section 2.3, Example 2.14 (`ART-LA.tex` lines 264–302): `twoVarPolyMat`, `twoVarBehavior`,
    `twoVarHomogTrajectory`, `mem_twoVarBehavior_snd_zero_iff`, `repairedPeriodFourTrajectory`,
    `twoVarSolutionTrajectory`, `twoVarBehaviorEquiv`, `twoVarBehaviorEquiv_real_witness`.

## Formalization notes

Three concrete statement divergences in Section 2.3 of `arXiv:2508.04708v1` are analyzed and
resolved here:

1. **Section 2.3, Example 2.9 vs. Example 2.13 (`ART-LA.tex` lines 221–223 and 248–262)**:
   Example 2.9 remarks that $\mathcal{B} = \{W \in \mathbf{A}' \mid W_{n+2} = W_n, \forall n \in
   \mathbb{Z}\}$ is "not necessarily defined by a Laurent polynomial kernel", whereas Example 2.13
   computes $\ker(X - X^{-1}) = \{W \in \mathbf{A}' \mid W_{n+1} = W_{n-1}, \forall n \in
   \mathbb{Z}\}$. Shifting the index by $1$ identifies the two behaviors
   (`bidirDiffBehavior_eq_periodicTwoBehavior`), showing that `periodicTwoBehavior F` is in fact
   autoregressive over every commutative ring (`isAutoregressiveBehavior_periodicTwoBehavior`),
   including $F = \mathbb{R}$.
2. **Section 2.3, Example 2.10 (`ART-LA.tex` lines 225–227)**:
   The literal unit-ball set $\{W \in \mathbf{A}' \mid |W_\alpha| \le 1, \forall \alpha \in
   \mathbb{Z}^2\}$ is not closed under multiplication by scalar constants in $\mathbb{R} \subseteq
   \mathbf{D}'$: for the paper's own trajectory $W_\alpha = \sin(\alpha_1 + \alpha_2)$, evaluating
   $2 \cdot W$ at $\alpha = (1, 0)$ gives $2 \sin(1) > 5/3 > 1$
   (`two_smul_sinGridTrajectory_not_mem_unitBoundedTrajectorySet`,
   `not_exists_behavior_coe_eq_unitBoundedTrajectorySet`). Replacing the fixed bound $1$ by uniform
   boundedness $\exists C \in \mathbb{R}, \forall \alpha, |W_\alpha| \le C$ yields the genuine
   $\mathbf{D}'$-submodule $\ell^\infty(\mathbb{Z}^r)$ (`boundedLaurentBehavior`), which contains
   `unitBoundedTrajectorySet` and `sinGridTrajectory` and is non-autoregressive for every $r \ge 1$
   (`not_isAutoregressiveBehavior_boundedLaurentBehavior`), establishing the behavioral generality
   noted in Example 2.10.
3. **Section 2.3, Example 2.14 (`ART-LA.tex` lines 296–301)**:
   In the $c = 0$ specialization $W_{1,n+1} = -W_{1,n-1}$ of the $2 \times 2$ system, the step size
   is $2$ rather than $1$. For the displayed sequence $W_{1,n} = (-1)^n d$, $W_{2,n} = 0$, the
   first row $(X + X^{-1}) \circ W_1$ evaluates at index $n$ to
   $(-1)^{n+1} d + (-1)^{n-1} d = 2 (-1)^{n+1} d$, which vanishes over an integral domain of
   characteristic $\neq 2$ (such as $\mathbb{R}$) if and only if $d = 0$
   (`claimedAltTrajectory_mem_twoVarBehavior_iff`,
   `claimedAltTrajectory_not_mem_twoVarBehavior_real`). Replacing $(-1)^n d$ by the period-$4$
   anti-periodic sequence $(-1)^{\lfloor n / 2 \rfloor} d$ gives exact solutions over every
   commutative ring (`repairedPeriodFourTrajectory_mem_twoVarBehavior`), and over any field of
   characteristic $\neq 2$ the full solution space is isomorphic to $F^3$ via evaluation at
   $(W_{1,0}, W_{1,1}, W_{2,0})$ (`twoVarBehaviorEquiv`).
-/

@[expose] public section

namespace Papers.arxiv_2508_04708

/-! ### Univariate Causality and Bilateral Series Example -/

theorem isCausalSeq_finOne_iff {F : Type*} [Zero F] (W : (Fin 1 → ℤ) → F) :
    IsCausalSeq W ↔ ∀ n : ℤ, n < 0 → W ![n] = 0 :=
  ⟨fun h n hn ↦ h ![n] ⟨0, hn⟩, fun h α ⟨i, hi⟩ ↦ by
    rw [Fin.eq_zero i] at hi
    have hα : α = ![α 0] := by ext j; rw [Fin.eq_zero j]; rfl
    exact hα ▸ h (α 0) hi⟩

/-- Univariate bilateral formal Laurent series $W(Y) = 2 Y^{-1} + Y + 3 Y^2 \in \mathbf{A}'$. -/
noncomputable def example24Series (F : Type*) [Semiring F] : LaurentSeriesSpace F 1 :=
  (2 : F) • seriesMonomial F ![-1] + seriesMonomial F ![1] + (3 : F) • seriesMonomial F ![2]

theorem example24Series_def (F : Type*) [Semiring F] :
    example24Series F =
      (2 : F) • seriesMonomial F ![-1] + seriesMonomial F ![1] +
        (3 : F) • seriesMonomial F ![2] :=
  rfl

@[simp]
theorem coeff_example24Series_neg_one (F : Type*) [Semiring F] :
    (example24Series F).coeff ![-1] = 2 := by
  simp [example24Series, coeff_seriesMonomial_of_ne F (by decide : (![1] : Fin 1 → ℤ) ≠ ![-1]),
    coeff_seriesTerm_of_ne F _ (by decide : (![2] : Fin 1 → ℤ) ≠ ![-1])]

@[simp]
theorem coeff_example24Series_one (F : Type*) [Semiring F] :
    (example24Series F).coeff ![1] = 1 := by
  simp [example24Series, coeff_seriesTerm_of_ne F _ (by decide : (![-1] : Fin 1 → ℤ) ≠ ![1]),
    coeff_seriesTerm_of_ne F _ (by decide : (![2] : Fin 1 → ℤ) ≠ ![1])]

@[simp]
theorem coeff_example24Series_two (F : Type*) [Semiring F] :
    (example24Series F).coeff ![2] = 3 := by
  simp [example24Series, coeff_seriesTerm_of_ne F _ (by decide : (![-1] : Fin 1 → ℤ) ≠ ![2]),
    coeff_seriesMonomial_of_ne F (by decide : (![1] : Fin 1 → ℤ) ≠ ![2])]

theorem coeff_example24Series_of_ne (F : Type*) [Semiring F] {α : Fin 1 → ℤ}
    (h₁ : α ≠ ![-1]) (h₂ : α ≠ ![1]) (h₃ : α ≠ ![2]) : (example24Series F).coeff α = 0 := by
  simp [example24Series, coeff_seriesTerm_of_ne F _ h₁.symm,
    coeff_seriesMonomial_of_ne F h₂.symm, coeff_seriesTerm_of_ne F _ h₃.symm]

theorem not_isCausalSeq_example24Series {F : Type*} [Semiring F]
    (h2 : (2 : F) ≠ 0) : ¬ IsCausalSeq (example24Series F).coeff := fun hc ↦
  h2 <| coeff_example24Series_neg_one F ▸ (isCausalSeq_finOne_iff _).mp hc (-1) (by omega)

/-! ### Shift-Invariant Subspaces and General Autoregressive Characterization -/

/-- Construct a discrete linear dynamical behavior from an $F$-submodule of $(\mathbf{A}')^l$
closed under all elementary forward and backward coordinate shifts $X_i^{\pm 1}$. -/
noncomputable def discreteLinearBehaviorOfShiftInvariant {F : Type*} [CommRing F] {r l : ℕ}
    (S : Submodule F (Fin l → LaurentSeriesSpace F r))
    (hpos : ∀ (i : Fin r) (W : Fin l → LaurentSeriesSpace F r), W ∈ S →
      (fun j ↦ shiftOp
        ((laurentVarUnit F i : (LaurentPolyRing F r)ˣ) : LaurentPolyRing F r) (W j)) ∈ S)
    (hneg : ∀ (i : Fin r) (W : Fin l → LaurentSeriesSpace F r), W ∈ S →
      (fun j ↦ shiftOp
        (((laurentVarUnit F i)⁻¹ : (LaurentPolyRing F r)ˣ) : LaurentPolyRing F r) (W j)) ∈ S) :
    DiscreteLinearBehavior F r l where
  behavior :=
    { carrier := S, zero_mem' := S.zero_mem, add_mem' := S.add_mem
      smul_mem' d {W} hW := by
        have hzpow : ∀ (i : Fin r) (k : ℤ) (U : Fin l → LaurentSeriesSpace F r), U ∈ S →
            (fun j ↦ shiftOp ((laurentVarUnit F i ^ k : (LaurentPolyRing F r)ˣ) :
              LaurentPolyRing F r) (U j)) ∈ S := fun i k ↦ by
          induction k using Int.induction_on with
          | zero => intro U hU; simpa [zpow_zero] using hU
          | succ m ih =>
            intro U hU; simpa [zpow_add_one, Units.val_mul, shiftOp_mul] using ih _ (hpos i U hU)
          | pred m ih =>
            intro U hU; simpa [zpow_sub_one, Units.val_mul, shiftOp_mul] using ih _ (hneg i U hU)
        have hmon : ∀ (α : Fin r → ℤ) (U : Fin l → LaurentSeriesSpace F r), U ∈ S →
            (fun j ↦ shiftOp (laurentMonomial F α) (U j)) ∈ S := fun α ↦ by
          rw [← prod_laurentVarUnit_zpow F α]
          suffices ∀ (s : Finset (Fin r)) (U : Fin l → LaurentSeriesSpace F r), U ∈ S →
              (fun j ↦ shiftOp (∏ i ∈ s, ((laurentVarUnit F i ^ α i :
                (LaurentPolyRing F r)ˣ) : LaurentPolyRing F r)) (U j)) ∈ S from this Finset.univ
          intro s; classical
          induction s using Finset.induction_on with
          | empty => intro U hU; simpa using hU
          | insert i s hi ih =>
            intro U hU; simpa [Finset.prod_insert hi, shiftOp_mul] using hzpow i (α i) _ (ih U hU)
        have hterm : ∀ (α : Fin r → ℤ) (c : F),
            (fun j ↦ shiftOp (laurentTerm F α c) (W j)) ∈ S := fun α c ↦ by
          have heq : (fun j ↦ shiftOp (laurentTerm F α c) (W j)) =
              c • (fun j ↦ shiftOp (laurentMonomial F α) (W j)) := by
            ext j β; simp [coeff_smul_laurentSeries_apply]
          exact heq ▸ S.smul_mem c (hmon α W hW)
        have hd : d • W = ∑ α ∈ d.coeff.support,
            (fun j ↦ shiftOp (laurentTerm F α (d.coeff α)) (W j)) := by
          ext j β; change (shiftOp d (W j)).coeff β = _
          conv_lhs => rw [← sum_laurentTerm_eq d]
          simp [Finsupp.sum, shiftOp_sum]
        exact hd ▸ S.sum_mem fun α _ ↦ hterm α (d.coeff α) }

@[simp]
theorem mem_discreteLinearBehaviorOfShiftInvariant_iff {F : Type*} [CommRing F] {r l : ℕ}
    (S : Submodule F (Fin l → LaurentSeriesSpace F r))
    (hpos : ∀ (i : Fin r) (W : Fin l → LaurentSeriesSpace F r), W ∈ S →
      (fun j ↦ shiftOp
        ((laurentVarUnit F i : (LaurentPolyRing F r)ˣ) : LaurentPolyRing F r) (W j)) ∈ S)
    (hneg : ∀ (i : Fin r) (W : Fin l → LaurentSeriesSpace F r), W ∈ S →
      (fun j ↦ shiftOp
        (((laurentVarUnit F i)⁻¹ : (LaurentPolyRing F r)ˣ) : LaurentPolyRing F r) (W j)) ∈ S)
    (W : Fin l → LaurentSeriesSpace F r) :
    W ∈ discreteLinearBehaviorOfShiftInvariant S hpos hneg ↔ W ∈ S :=
  Iff.rfl

/-- A subset $T \subseteq (\mathbf{A}')^l$ is the carrier of a discrete linear dynamical behavior
if and only if it is an $F$-linear subspace closed under coordinate shifts $X_i^{\pm 1}$. -/
theorem exists_discreteLinearBehavior_iff_linear_and_shiftInvariant {F : Type*} [CommRing F]
    {r l : ℕ} (T : Set (Fin l → LaurentSeriesSpace F r)) :
    (∃ B : DiscreteLinearBehavior F r l, (B : Set (Fin l → LaurentSeriesSpace F r)) = T) ↔
      ((0 : Fin l → LaurentSeriesSpace F r) ∈ T ∧
        (∀ W₁ ∈ T, ∀ W₂ ∈ T, W₁ + W₂ ∈ T) ∧
        (∀ (a : F) {W : Fin l → LaurentSeriesSpace F r}, W ∈ T → a • W ∈ T) ∧
        (∀ (i : Fin r) {W : Fin l → LaurentSeriesSpace F r}, W ∈ T →
          (fun j ↦ shiftOp
            ((laurentVarUnit F i : (LaurentPolyRing F r)ˣ) : LaurentPolyRing F r) (W j)) ∈ T ∧
          (fun j ↦ shiftOp
            (((laurentVarUnit F i)⁻¹ : (LaurentPolyRing F r)ˣ) : LaurentPolyRing F r)
            (W j)) ∈ T)) := by
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨B.zero_mem, fun _ h₁ _ h₂ ↦ B.add_mem h₁ h₂, fun a {W} hW ↦ ?_,
      fun i {W} hW ↦ ⟨shiftOp_Trajectory_mem B _ hW, shiftOp_Trajectory_mem B _ hW⟩⟩
    have ha : a • W = fun j ↦ shiftOp (algebraMap F (LaurentPolyRing F r) a) (W j) := by
      ext j β; rw [Pi.smul_apply, shiftOp_algebraMap]
    exact ha ▸ shiftOp_Trajectory_mem B _ hW
  · rintro ⟨h0, hadd, hsmul, hshift⟩
    let S : Submodule F (Fin l → LaurentSeriesSpace F r) :=
      { carrier := T, zero_mem' := h0, add_mem' := fun h₁ h₂ ↦ hadd _ h₁ _ h₂
        smul_mem' := fun a _ hW ↦ hsmul a hW }
    exact ⟨discreteLinearBehaviorOfShiftInvariant S (fun i W (hW : W ∈ T) ↦ (hshift i hW).1)
      (fun i W (hW : W ∈ T) ↦ (hshift i hW).2), rfl⟩

/-- A discrete linear dynamical behavior $\mathcal{B} \subseteq (\mathbf{A}')^l$ is autoregressive
if it coincides with the kernel $\ker R(X)$ of the shift operator associated to some Laurent
polynomial matrix $R(X) \in (\mathbf{D}')^{k \times l}$. -/
def IsAutoregressiveBehavior {F : Type*} [CommRing F] {r l : ℕ}
    (B : DiscreteLinearBehavior F r l) : Prop :=
  ∃ (k : ℕ) (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r)),
    B = autoregressiveBehavior R

theorem isAutoregressiveBehavior_def {F : Type*} [CommRing F] {r l : ℕ}
    (B : DiscreteLinearBehavior F r l) :
    IsAutoregressiveBehavior B =
      ∃ (k : ℕ) (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r)),
        B = autoregressiveBehavior R :=
  rfl

@[simp, grind =]
theorem isAutoregressiveBehavior_iff {F : Type*} [CommRing F] {r l : ℕ}
    (B : DiscreteLinearBehavior F r l) :
    IsAutoregressiveBehavior B ↔
      ∃ (k : ℕ) (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r)),
        B = autoregressiveBehavior R :=
  Iff.rfl

theorem isAutoregressiveBehavior_autoregressiveBehavior {F : Type*} [CommRing F] {r k l : ℕ}
    (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r)) :
    IsAutoregressiveBehavior (autoregressiveBehavior R) :=
  ⟨k, R, rfl⟩

theorem isAutoregressiveBehavior_top {F : Type*} [CommRing F] {r l : ℕ} :
    IsAutoregressiveBehavior (⊤ : DiscreteLinearBehavior F r l) :=
  ⟨0, 0, autoregressiveBehavior_zero.symm⟩

theorem isAutoregressiveBehavior_bot {F : Type*} [CommRing F] {r l : ℕ} :
    IsAutoregressiveBehavior (⊥ : DiscreteLinearBehavior F r l) :=
  ⟨l, 1, autoregressiveBehavior_one.symm⟩

theorem isAutoregressiveBehavior_iff_exists_pos_rows {F : Type*} [CommRing F] {r l : ℕ}
    (B : DiscreteLinearBehavior F r l) :
    IsAutoregressiveBehavior B ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r)),
        B = autoregressiveBehavior R :=
  ⟨by rintro ⟨k, R, rfl⟩
      cases k with
      | zero => exact ⟨1, le_rfl, 0, by rw [Subsingleton.elim R 0]; simp⟩
      | succ m => exact ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), R, rfl⟩,
    fun ⟨k, _, R, hR⟩ ↦ ⟨k, R, hR⟩⟩

/-- Scalar ($k = l = 1$) autoregressive behavior $\ker P(X) = \{W \in (\mathbf{A}')^1 \mid
P(X) \circ W_0(Y) = 0\}$ defined by a single Laurent polynomial $P(X) \in \mathbf{D}'$. -/
noncomputable def scalarAutoregressiveBehavior {F : Type*} [CommRing F] {r : ℕ}
    (P : LaurentPolyRing F r) : DiscreteLinearBehavior F r 1 :=
  autoregressiveBehavior (Matrix.of fun (_ _ : Fin 1) ↦ P)

theorem scalarAutoregressiveBehavior_def {F : Type*} [CommRing F] {r : ℕ}
    (P : LaurentPolyRing F r) :
    scalarAutoregressiveBehavior P =
      autoregressiveBehavior (Matrix.of fun (_ _ : Fin 1) ↦ P) :=
  rfl

@[simp, grind =]
theorem mem_scalarAutoregressiveBehavior_iff {F : Type*} [CommRing F] {r : ℕ}
    (P : LaurentPolyRing F r) (W : Fin 1 → LaurentSeriesSpace F r) :
    W ∈ scalarAutoregressiveBehavior P ↔ shiftOp P (W 0) = 0 := by
  rw [scalarAutoregressiveBehavior, mem_autoregressiveBehavior_iff_forall_row]
  simp

theorem isAutoregressiveBehavior_scalarAutoregressiveBehavior {F : Type*} [CommRing F] {r : ℕ}
    (P : LaurentPolyRing F r) :
    IsAutoregressiveBehavior (scalarAutoregressiveBehavior P) :=
  isAutoregressiveBehavior_autoregressiveBehavior _

@[simp]
theorem scalarAutoregressiveBehavior_zero {F : Type*} [CommRing F] {r : ℕ} :
    scalarAutoregressiveBehavior (0 : LaurentPolyRing F r) = ⊤ :=
  SetLike.ext fun _ ↦ by simp

@[simp]
theorem scalarAutoregressiveBehavior_one {F : Type*} [CommRing F] {r : ℕ} :
    scalarAutoregressiveBehavior (1 : LaurentPolyRing F r) = ⊥ := by
  refine SetLike.ext fun W ↦ ?_
  rw [mem_scalarAutoregressiveBehavior_iff, shiftOp_one, LinearMap.id_apply,
    mem_bot_discreteLinearBehavior]
  constructor
  · intro h
    ext i α
    rw [Fin.eq_zero i, h, coeff_zero_laurentSeries_apply, Pi.zero_apply,
      coeff_zero_laurentSeries_apply]
  · intro h
    rw [h, Pi.zero_apply]

/-! ### Period-2 Trajectories and Bidirectional Difference Kernel -/

private lemma finOne_eq_singleton (α : Fin 1 → ℤ) : α = ![α 0] := by
  ext i
  rw [Fin.eq_zero i]
  rfl

private lemma finOne_add_singleton (m n : ℤ) :
    (![m] : Fin 1 → ℤ) + ![n] = ![m + n] := by
  ext i
  rw [Fin.eq_zero i]
  rfl

/-- Univariate discrete linear dynamical behavior consisting of bilateral trajectories
$W \in (\mathbf{A}')^1$ that are periodic of period $2$, i.e., $W_{n+2} = W_n$ for all
$n \in \mathbb{Z}$. -/
noncomputable def periodicTwoBehavior (F : Type*) [CommRing F] :
    DiscreteLinearBehavior F 1 1 where
  behavior :=
    { carrier := {W | ∀ n : ℤ, (W 0).coeff ![n + 2] = (W 0).coeff ![n]}
      zero_mem' := by
        intro n
        simp [coeff_zero_laurentSeries_apply]
      add_mem' {W₁ W₂} h₁ h₂ := by
        intro n
        change (W₁ 0 + W₂ 0).coeff ![n + 2] = (W₁ 0 + W₂ 0).coeff ![n]
        rw [coeff_add_laurentSeries_apply, coeff_add_laurentSeries_apply, h₁ n, h₂ n]
      smul_mem' d {W} hW := by
        intro n
        rw [Pi.smul_apply, smul_laurentPoly_eq_shiftOp, coeff_shiftOp, coeff_shiftOp,
          Finsupp.sum, Finsupp.sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hα₁ : α + ![n + 2] = ![α 0 + n + 2] := by
          ext i
          rw [Fin.eq_zero i]
          simp [add_assoc]
        have hα₂ : α + ![n] = ![α 0 + n] := by
          ext i
          rw [Fin.eq_zero i]
          simp
        rw [hα₁, hα₂, hW (α 0 + n)] }

theorem periodicTwoBehavior_def (F : Type*) [CommRing F] :
    (periodicTwoBehavior F : Set (Fin 1 → LaurentSeriesSpace F 1)) =
      {W | ∀ n : ℤ, (W 0).coeff ![n + 2] = (W 0).coeff ![n]} :=
  rfl

@[simp, grind =]
theorem mem_periodicTwoBehavior_iff {F : Type*} [CommRing F]
    (W : Fin 1 → LaurentSeriesSpace F 1) :
    W ∈ periodicTwoBehavior F ↔ ∀ n : ℤ, (W 0).coeff ![n + 2] = (W 0).coeff ![n] :=
  Iff.rfl

/-- Two-parameter univariate parity trajectory taking value $a$ at even indices and $b$ at odd
indices. -/
noncomputable def parityTrajectory {F : Type*} [CommRing F] (a b : F) :
    Fin 1 → LaurentSeriesSpace F 1 :=
  fun _ ↦ TotalAddMonoidAlgebra.ofCoeff fun α ↦ if Even (α 0) then a else b

theorem parityTrajectory_def {F : Type*} [CommRing F] (a b : F) :
    parityTrajectory a b =
      fun _ ↦ TotalAddMonoidAlgebra.ofCoeff fun α ↦ if Even (α 0) then a else b :=
  rfl

@[simp, grind =]
theorem coeff_parityTrajectory {F : Type*} [CommRing F] (a b : F) (i : Fin 1) (α : Fin 1 → ℤ) :
    (parityTrajectory a b i).coeff α = if Even (α 0) then a else b :=
  congr_fun (coeff_ofCoeff_laurentSeries _) α

theorem coeff_parityTrajectory_zero {F : Type*} [CommRing F] (a b : F) :
    (parityTrajectory a b 0).coeff ![0] = a := by
  simp

theorem coeff_parityTrajectory_one {F : Type*} [CommRing F] (a b : F) :
    (parityTrajectory a b 0).coeff ![1] = b := by
  simp

theorem parityTrajectory_injective {F : Type*} [CommRing F] {a₁ b₁ a₂ b₂ : F} :
    parityTrajectory a₁ b₁ = parityTrajectory a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have h0 := congr_arg (fun W ↦ (W 0).coeff ![0]) h
    have h1 := congr_arg (fun W ↦ (W 0).coeff ![1]) h
    simpa using And.intro h0 h1
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The even-exponent indicator trajectory $W(Y) = \sum_{n\text{ even}} Y^n \in (\mathbf{A}')^1$
with $W_n = 1$ for even $n$ and $W_n = 0$ for odd $n$. -/
noncomputable def evenIndicatorTrajectory (F : Type*) [CommRing F] :
    Fin 1 → LaurentSeriesSpace F 1 :=
  parityTrajectory 1 0

theorem evenIndicatorTrajectory_def (F : Type*) [CommRing F] :
    evenIndicatorTrajectory F = parityTrajectory (1 : F) 0 :=
  rfl

@[simp, grind =]
theorem coeff_evenIndicatorTrajectory (F : Type*) [CommRing F] (i : Fin 1) (α : Fin 1 → ℤ) :
    (evenIndicatorTrajectory F i).coeff α = if Even (α 0) then 1 else 0 :=
  coeff_parityTrajectory 1 0 i α

theorem parityTrajectory_mem_periodicTwoBehavior {F : Type*} [CommRing F] (a b : F) :
    parityTrajectory a b ∈ periodicTwoBehavior F := by
  rw [mem_periodicTwoBehavior_iff]
  intro n
  have heven : Even (n + 2) ↔ Even n := by
    simp
  simp [heven]

theorem evenIndicatorTrajectory_mem_periodicTwoBehavior (F : Type*) [CommRing F] :
    evenIndicatorTrajectory F ∈ periodicTwoBehavior F :=
  parityTrajectory_mem_periodicTwoBehavior 1 0

theorem evenIndicatorTrajectory_ne_zero (F : Type*) [CommRing F] [Nontrivial F] :
    evenIndicatorTrajectory F ≠ 0 := by
  intro h
  have h0 : (evenIndicatorTrajectory F 0).coeff ![0] =
      ((0 : Fin 1 → LaurentSeriesSpace F 1) 0).coeff ![0] :=
    congr_arg (fun W ↦ (W 0).coeff ![0]) h
  simp [coeff_zero_laurentSeries_apply] at h0

/-- The bidirectional difference Laurent polynomial $R(X) = X - X^{-1} \in \mathbf{D}'$. -/
noncomputable def bidirDiffPoly (F : Type*) [CommRing F] : LaurentPolyRing F 1 :=
  laurentMonomial F ![1] - laurentMonomial F ![-1]

theorem bidirDiffPoly_def (F : Type*) [CommRing F] :
    bidirDiffPoly F = laurentMonomial F ![1] - laurentMonomial F ![-1] :=
  rfl

/-- The bidirectional difference behavior $\mathcal{B} = \ker(X - X^{-1}) \subseteq
(\mathbf{A}')^1$. -/
noncomputable def bidirDiffBehavior (F : Type*) [CommRing F] : DiscreteLinearBehavior F 1 1 :=
  scalarAutoregressiveBehavior (bidirDiffPoly F)

theorem bidirDiffBehavior_def (F : Type*) [CommRing F] :
    bidirDiffBehavior F = scalarAutoregressiveBehavior (bidirDiffPoly F) :=
  rfl

@[simp, grind =]
theorem coeff_shiftOp_bidirDiffPoly {F : Type*} [CommRing F]
    (W : LaurentSeriesSpace F 1) (n : ℤ) :
    (shiftOp (bidirDiffPoly F) W).coeff ![n] = W.coeff ![n + 1] - W.coeff ![n - 1] := by
  rw [bidirDiffPoly, shiftOp_sub, LinearMap.sub_apply, coeff_sub_laurentSeries_apply,
    coeff_shiftOp_laurentMonomial, coeff_shiftOp_laurentMonomial, finOne_add_singleton,
    finOne_add_singleton]
  have h1 : (1 : ℤ) + n = n + 1 := add_comm 1 n
  have h2 : (-1 : ℤ) + n = n - 1 := by omega
  rw [h1, h2]

theorem mem_bidirDiffBehavior_iff_step {F : Type*} [CommRing F]
    (W : Fin 1 → LaurentSeriesSpace F 1) :
    W ∈ bidirDiffBehavior F ↔ ∀ n : ℤ, (W 0).coeff ![n + 1] = (W 0).coeff ![n - 1] := by
  rw [bidirDiffBehavior, mem_scalarAutoregressiveBehavior_iff]
  constructor
  · intro h n
    have hn : (shiftOp (bidirDiffPoly F) (W 0)).coeff ![n] =
        (0 : LaurentSeriesSpace F 1).coeff ![n] :=
      congr_arg (fun S ↦ S.coeff ![n]) h
    rw [coeff_shiftOp_bidirDiffPoly, coeff_zero_laurentSeries_apply] at hn
    exact sub_eq_zero.mp hn
  · intro h
    refine laurentSeriesSpace_ext fun α ↦ ?_
    rw [finOne_eq_singleton α, coeff_shiftOp_bidirDiffPoly, coeff_zero_laurentSeries_apply]
    exact sub_eq_zero.mpr (h (α 0))

/-- The bidirectional difference kernel $\ker(X - X^{-1})$ coincides identically with the period-$2$
behavior $\{W \in (\mathbf{A}')^1 \mid \forall n \in \mathbb{Z}, W_{n+2} = W_n\}$. -/
theorem bidirDiffBehavior_eq_periodicTwoBehavior (F : Type*) [CommRing F] :
    bidirDiffBehavior F = periodicTwoBehavior F := by
  refine SetLike.ext fun W ↦ ?_
  rw [mem_bidirDiffBehavior_iff_step, mem_periodicTwoBehavior_iff]
  constructor
  · intro h n
    have hn := h (n + 1)
    have h1 : n + 1 + 1 = n + 2 := by omega
    have h2 : n + 1 - 1 = n := by omega
    rwa [h1, h2] at hn
  · intro h n
    have hn := h (n - 1)
    have h1 : n - 1 + 2 = n + 1 := by omega
    rwa [h1] at hn

/-- Every period-$2$ trajectory space `periodicTwoBehavior F` is an autoregressive behavior,
realized explicitly as the Laurent polynomial kernel $\ker(X - X^{-1})$. -/
theorem isAutoregressiveBehavior_periodicTwoBehavior (F : Type*) [CommRing F] :
    IsAutoregressiveBehavior (periodicTwoBehavior F) := by
  rw [← bidirDiffBehavior_eq_periodicTwoBehavior]
  exact isAutoregressiveBehavior_scalarAutoregressiveBehavior (bidirDiffPoly F)

theorem parityTrajectory_mem_bidirDiffBehavior {F : Type*} [CommRing F] (a b : F) :
    parityTrajectory a b ∈ bidirDiffBehavior F := by
  rw [bidirDiffBehavior_eq_periodicTwoBehavior]
  exact parityTrajectory_mem_periodicTwoBehavior a b

theorem evenIndicatorTrajectory_mem_bidirDiffBehavior (F : Type*) [CommRing F] :
    evenIndicatorTrajectory F ∈ bidirDiffBehavior F :=
  parityTrajectory_mem_bidirDiffBehavior 1 0

private lemma periodicTwo_even_coeff {F : Type*} [CommRing F]
    {W : Fin 1 → LaurentSeriesSpace F 1} (hW : W ∈ periodicTwoBehavior F) (k : ℤ) :
    (W 0).coeff ![2 * k] = (W 0).coeff ![0] := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * ((m : ℤ) + 1) = 2 * (m : ℤ) + 2 := by omega
    rw [hstep, hW (2 * (m : ℤ)), ih]
  | pred m ih =>
    have hstep : 2 * (-(m : ℤ) - 1) + 2 = 2 * (-(m : ℤ)) := by omega
    have hm := hW (2 * (-(m : ℤ) - 1))
    rw [hstep] at hm
    rw [← hm, ih]

private lemma periodicTwo_odd_coeff {F : Type*} [CommRing F]
    {W : Fin 1 → LaurentSeriesSpace F 1} (hW : W ∈ periodicTwoBehavior F) (k : ℤ) :
    (W 0).coeff ![2 * k + 1] = (W 0).coeff ![1] := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * ((m : ℤ) + 1) + 1 = (2 * (m : ℤ) + 1) + 2 := by omega
    rw [hstep, hW (2 * (m : ℤ) + 1), ih]
  | pred m ih =>
    have hstep : (2 * (-(m : ℤ) - 1) + 1) + 2 = 2 * (-(m : ℤ)) + 1 := by omega
    have hm := hW (2 * (-(m : ℤ) - 1) + 1)
    rw [hstep] at hm
    rw [← hm, ih]

theorem eq_parityTrajectory_of_mem_bidirDiffBehavior {F : Type*} [CommRing F]
    {W : Fin 1 → LaurentSeriesSpace F 1} (hW : W ∈ bidirDiffBehavior F) :
    W = parityTrajectory ((W 0).coeff ![0]) ((W 0).coeff ![1]) := by
  rw [bidirDiffBehavior_eq_periodicTwoBehavior] at hW
  ext i α
  rw [Fin.eq_zero i, coeff_parityTrajectory]
  conv_lhs => rw [finOne_eq_singleton α]
  by_cases he : Even (α 0)
  · simp only [he, ↓reduceIte]
    rcases he with ⟨k, hk⟩
    have hk2 : α 0 = 2 * k := by omega
    rw [hk2, periodicTwo_even_coeff hW k]
  · simp only [he, ↓reduceIte]
    rcases Int.not_even_iff_odd.mp he with ⟨k, hk⟩
    rw [hk, periodicTwo_odd_coeff hW k]

/-- Complete parity parameterization of $\ker(X - X^{-1})$: a trajectory lies in
`bidirDiffBehavior F` if and only if its even-indexed coefficients equal some $a \in F$ and its
odd-indexed coefficients equal some $b \in F$. -/
theorem mem_bidirDiffBehavior_iff_exists_parity {F : Type*} [CommRing F]
    (W : Fin 1 → LaurentSeriesSpace F 1) :
    W ∈ bidirDiffBehavior F ↔ ∃ a b : F, W = parityTrajectory a b := by
  constructor
  · intro hW
    exact ⟨(W 0).coeff ![0], (W 0).coeff ![1], eq_parityTrajectory_of_mem_bidirDiffBehavior hW⟩
  · rintro ⟨a, b, rfl⟩
    exact parityTrajectory_mem_bidirDiffBehavior a b

/-- Canonical $F$-linear isomorphism $\ker(X - X^{-1}) \simeq_F F \times F$ evaluating a
period-$2$ trajectory at indices $0$ and $1$. -/
noncomputable def bidirDiffBehaviorEquivProd (F : Type*) [CommRing F] :
    (bidirDiffBehavior F).behavior ≃ₗ[F] F × F where
  toFun W := ((W.1 0).coeff ![0], (W.1 0).coeff ![1])
  map_add' W₁ W₂ := by
    ext <;> rfl
  map_smul' c W := by
    ext <;> rfl
  invFun p := ⟨parityTrajectory p.1 p.2, parityTrajectory_mem_bidirDiffBehavior p.1 p.2⟩
  left_inv W := by
    ext1
    exact (eq_parityTrajectory_of_mem_bidirDiffBehavior W.2).symm
  right_inv p := by
    ext <;> simp

@[simp]
theorem bidirDiffBehaviorEquivProd_apply {F : Type*} [CommRing F]
    (W : (bidirDiffBehavior F).behavior) :
    bidirDiffBehaviorEquivProd F W = ((W.1 0).coeff ![0], (W.1 0).coeff ![1]) :=
  rfl

@[simp]
theorem bidirDiffBehaviorEquivProd_symm_apply {F : Type*} [CommRing F] (p : F × F) :
    ((bidirDiffBehaviorEquivProd F).symm p : Fin 1 → LaurentSeriesSpace F 1) =
      parityTrajectory p.1 p.2 :=
  rfl

/-- Canonical $F$-linear isomorphism from `periodicTwoBehavior F` to $F \times F$ evaluating a
period-$2$ trajectory at indices $0$ and $1$. -/
noncomputable def periodicTwoBehaviorEquivProd (F : Type*) [CommRing F] :
    (periodicTwoBehavior F).behavior ≃ₗ[F] F × F where
  toFun W := ((W.1 0).coeff ![0], (W.1 0).coeff ![1])
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  invFun p := ⟨parityTrajectory p.1 p.2, parityTrajectory_mem_periodicTwoBehavior p.1 p.2⟩
  left_inv W := by
    ext1; exact (eq_parityTrajectory_of_mem_bidirDiffBehavior
      (by rw [bidirDiffBehavior_eq_periodicTwoBehavior]; exact W.2)).symm
  right_inv _ := by ext <;> simp

@[simp] theorem periodicTwoBehaviorEquivProd_apply {F : Type*} [CommRing F]
    (W : (periodicTwoBehavior F).behavior) :
    periodicTwoBehaviorEquivProd F W = ((W.1 0).coeff ![0], (W.1 0).coeff ![1]) := rfl

@[simp] theorem periodicTwoBehaviorEquivProd_symm_apply {F : Type*} [CommRing F] (p : F × F) :
    ((periodicTwoBehaviorEquivProd F).symm p : Fin 1 → LaurentSeriesSpace F 1) =
      parityTrajectory p.1 p.2 := rfl

/-! ### Unit-Bounded Set Counterexample and Uniformly Bounded $\ell^\infty$ Behavior -/

/-- The literal unit-bounded set $\{W \in (\mathbf{A}')^1 \mid \forall \alpha \in \mathbb{Z}^2,
|W_\alpha| \le 1\}$ over $\mathbb{R}$ on the two-dimensional integer lattice $\mathbb{Z}^2$. -/
def unitBoundedTrajectorySet : Set (Fin 1 → LaurentSeriesSpace ℝ 2) :=
  {W | ∀ α : Fin 2 → ℤ, |(W 0).coeff α| ≤ 1}

theorem unitBoundedTrajectorySet_def :
    unitBoundedTrajectorySet = {W | ∀ α : Fin 2 → ℤ, |(W 0).coeff α| ≤ 1} :=
  rfl

@[simp, grind =]
theorem mem_unitBoundedTrajectorySet_iff (W : Fin 1 → LaurentSeriesSpace ℝ 2) :
    W ∈ unitBoundedTrajectorySet ↔ ∀ α : Fin 2 → ℤ, |(W 0).coeff α| ≤ 1 :=
  Iff.rfl

/-- Two-dimensional sinusoidal grid trajectory $W(Y_1, Y_2) = \sum_{\alpha \in \mathbb{Z}^2}
\sin(\alpha_1 + \alpha_2) Y^\alpha$. -/
noncomputable def sinGridTrajectory : Fin 1 → LaurentSeriesSpace ℝ 2 :=
  fun _ ↦ TotalAddMonoidAlgebra.ofCoeff fun α ↦ Real.sin ((α 0 : ℝ) + (α 1 : ℝ))

theorem sinGridTrajectory_def :
    sinGridTrajectory =
      fun _ ↦ TotalAddMonoidAlgebra.ofCoeff fun α ↦ Real.sin ((α 0 : ℝ) + (α 1 : ℝ)) :=
  rfl

@[simp, grind =]
theorem coeff_sinGridTrajectory (i : Fin 1) (α : Fin 2 → ℤ) :
    (sinGridTrajectory i).coeff α = Real.sin ((α 0 : ℝ) + (α 1 : ℝ)) :=
  congr_fun (coeff_ofCoeff_laurentSeries _) α

theorem sinGridTrajectory_mem_unitBoundedTrajectorySet :
    sinGridTrajectory ∈ unitBoundedTrajectorySet := by
  intro α
  rw [coeff_sinGridTrajectory]
  exact Real.abs_sin_le_one _

private lemma one_lt_two_mul_sin_one : (1 : ℝ) < 2 * Real.sin 1 := by
  have hsin : (1 : ℝ) - 1 ^ 3 / 6 < Real.sin 1 :=
    Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1)
  linarith

/-- Scaling `sinGridTrajectory` by $2 \in \mathbb{R}$ leaves `unitBoundedTrajectorySet` because
$|(2 \cdot W)_{(1, 0)}| = |2 \sin(1)| > 1$. -/
theorem two_smul_sinGridTrajectory_not_mem_unitBoundedTrajectorySet :
    ((2 : ℝ) • sinGridTrajectory) ∉ unitBoundedTrajectorySet := by
  intro hmem
  have h10 := hmem ![(1 : ℤ), 0]
  change |(2 : ℝ) * (sinGridTrajectory 0).coeff ![(1 : ℤ), 0]| ≤ 1 at h10
  rw [coeff_sinGridTrajectory] at h10
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one,
    Int.cast_zero, add_zero] at h10
  have hgt : (1 : ℝ) < |(2 : ℝ) * Real.sin 1| :=
    one_lt_two_mul_sin_one.trans_le (le_abs_self _)
  linarith

/-- Shifting `sinGridTrajectory` by the constant Laurent polynomial $2 \in \mathbf{D}'$ leaves
`unitBoundedTrajectorySet`. -/
theorem shiftOp_two_sinGridTrajectory_not_mem_unitBoundedTrajectorySet :
    (fun i ↦ shiftOp (algebraMap ℝ (LaurentPolyRing ℝ 2) 2) (sinGridTrajectory i)) ∉
      unitBoundedTrajectorySet := by
  have heq : (fun i ↦ shiftOp (algebraMap ℝ (LaurentPolyRing ℝ 2) 2) (sinGridTrajectory i)) =
      (2 : ℝ) • sinGridTrajectory := by
    ext i α
    rw [shiftOp_algebraMap, Pi.smul_apply]
  rw [heq]
  exact two_smul_sinGridTrajectory_not_mem_unitBoundedTrajectorySet

theorem add_self_sinGridTrajectory_not_mem_unitBoundedTrajectorySet :
    sinGridTrajectory + sinGridTrajectory ∉ unitBoundedTrajectorySet := by
  have heq : sinGridTrajectory + sinGridTrajectory = (2 : ℝ) • sinGridTrajectory :=
    (two_smul ℝ sinGridTrajectory).symm
  rw [heq]
  exact two_smul_sinGridTrajectory_not_mem_unitBoundedTrajectorySet

/-- The literal unit ball `unitBoundedTrajectorySet` is not the underlying trajectory set of any
$\mathbf{D}'$-submodule behavior `DiscreteLinearBehavior ℝ 2 1`. -/
theorem not_exists_behavior_coe_eq_unitBoundedTrajectorySet :
    ¬ ∃ B : DiscreteLinearBehavior ℝ 2 1,
      (B : Set (Fin 1 → LaurentSeriesSpace ℝ 2)) = unitBoundedTrajectorySet := by
  rintro ⟨B, hB⟩
  have hsin : sinGridTrajectory ∈ B := by
    rw [← SetLike.mem_coe, hB]
    exact sinGridTrajectory_mem_unitBoundedTrajectorySet
  have hshift :
      (fun i ↦ shiftOp (algebraMap ℝ (LaurentPolyRing ℝ 2) 2) (sinGridTrajectory i)) ∈ B :=
    shiftOp_Trajectory_mem B (algebraMap ℝ (LaurentPolyRing ℝ 2) 2) hsin
  have hmem :
      (fun i ↦ shiftOp (algebraMap ℝ (LaurentPolyRing ℝ 2) 2) (sinGridTrajectory i)) ∈
        unitBoundedTrajectorySet := by
    rwa [← hB, SetLike.mem_coe]
  exact shiftOp_two_sinGridTrajectory_not_mem_unitBoundedTrajectorySet hmem

/-- A real bilateral Laurent series $W \in \mathbf{A}'$ is uniformly bounded
($W \in \ell^\infty(\mathbb{Z}^r)$) if there exists $C \in \mathbb{R}$ such that $|W_\alpha| \le C$
for all $\alpha \in \mathbb{Z}^r$. -/
def IsBoundedLaurentSeries {r : ℕ} (W : LaurentSeriesSpace ℝ r) : Prop :=
  ∃ C : ℝ, ∀ α : Fin r → ℤ, |W.coeff α| ≤ C

theorem isBoundedLaurentSeries_def {r : ℕ} (W : LaurentSeriesSpace ℝ r) :
    IsBoundedLaurentSeries W = ∃ C : ℝ, ∀ α : Fin r → ℤ, |W.coeff α| ≤ C :=
  rfl

@[simp, grind =]
theorem isBoundedLaurentSeries_iff {r : ℕ} (W : LaurentSeriesSpace ℝ r) :
    IsBoundedLaurentSeries W ↔ ∃ C : ℝ, ∀ α : Fin r → ℤ, |W.coeff α| ≤ C :=
  Iff.rfl

theorem isBoundedLaurentSeries_zero {r : ℕ} :
    IsBoundedLaurentSeries (0 : LaurentSeriesSpace ℝ r) :=
  ⟨0, fun α ↦ by simp [coeff_zero_laurentSeries_apply]⟩

theorem isBoundedLaurentSeries_add {r : ℕ} {W₁ W₂ : LaurentSeriesSpace ℝ r}
    (h₁ : IsBoundedLaurentSeries W₁) (h₂ : IsBoundedLaurentSeries W₂) :
    IsBoundedLaurentSeries (W₁ + W₂) := by
  rcases h₁ with ⟨C₁, hC₁⟩
  rcases h₂ with ⟨C₂, hC₂⟩
  refine ⟨C₁ + C₂, fun α ↦ ?_⟩
  rw [coeff_add_laurentSeries_apply]
  exact (abs_add_le _ _).trans (add_le_add (hC₁ α) (hC₂ α))

theorem isBoundedLaurentSeries_shiftOp {r : ℕ} (d : LaurentPolyRing ℝ r)
    {W : LaurentSeriesSpace ℝ r} (hW : IsBoundedLaurentSeries W) :
    IsBoundedLaurentSeries (shiftOp d W) := by
  rcases hW with ⟨C, hC⟩
  have hC0 : 0 ≤ C := (abs_nonneg (W.coeff 0)).trans (hC 0)
  refine ⟨∑ α ∈ d.coeff.support, |d.coeff α| * C, fun β ↦ ?_⟩
  rw [coeff_shiftOp, Finsupp.sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun α _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC (α + β)) (abs_nonneg (d.coeff α))

/-- The $\mathbf{D}'$-submodule behavior $\ell^\infty(\mathbb{Z}^r) \subseteq (\mathbf{A}')^1$ of
uniformly bounded real bilateral trajectories on $\mathbb{Z}^r$. -/
noncomputable def boundedLaurentBehavior (r : ℕ) : DiscreteLinearBehavior ℝ r 1 where
  behavior :=
    { carrier := {W | IsBoundedLaurentSeries (W 0)}
      zero_mem' := by exact isBoundedLaurentSeries_zero
      add_mem' {W₁ W₂} h₁ h₂ := by exact isBoundedLaurentSeries_add h₁ h₂
      smul_mem' d {W} hW := by
        change IsBoundedLaurentSeries ((d • W) 0)
        rw [Pi.smul_apply, smul_laurentPoly_eq_shiftOp]
        exact isBoundedLaurentSeries_shiftOp d hW }

theorem boundedLaurentBehavior_def (r : ℕ) :
    (boundedLaurentBehavior r : Set (Fin 1 → LaurentSeriesSpace ℝ r)) =
      {W | IsBoundedLaurentSeries (W 0)} :=
  rfl

@[simp, grind =]
theorem mem_boundedLaurentBehavior_iff {r : ℕ} (W : Fin 1 → LaurentSeriesSpace ℝ r) :
    W ∈ boundedLaurentBehavior r ↔ IsBoundedLaurentSeries (W 0) :=
  Iff.rfl

theorem unitBoundedTrajectorySet_subset_boundedLaurentBehavior :
    unitBoundedTrajectorySet ⊆
      (boundedLaurentBehavior 2 : Set (Fin 1 → LaurentSeriesSpace ℝ 2)) :=
  fun _ h ↦ ⟨1, h⟩

theorem unitBoundedTrajectorySet_shiftInvariant (α : Fin 2 → ℤ)
    {W : Fin 1 → LaurentSeriesSpace ℝ 2} (hW : W ∈ unitBoundedTrajectorySet) :
    (fun j ↦ shiftOp (laurentMonomial ℝ α) (W j)) ∈ unitBoundedTrajectorySet :=
  fun β ↦ by rw [coeff_shiftOp_laurentMonomial]; exact hW (α + β)

theorem span_unitBoundedTrajectorySet_eq_boundedLaurentBehavior :
    Submodule.span (LaurentPolyRing ℝ 2) unitBoundedTrajectorySet =
      (boundedLaurentBehavior 2).behavior := by
  refine le_antisymm (Submodule.span_le.mpr unitBoundedTrajectorySet_subset_boundedLaurentBehavior)
    fun W ⟨C, hC⟩ ↦ ?_
  let M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hmem : M⁻¹ • W ∈ unitBoundedTrajectorySet := fun α ↦ by
    change |M⁻¹ * (W 0).coeff α| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM)]
    calc M⁻¹ * |(W 0).coeff α| ≤ M⁻¹ * M :=
          mul_le_mul_of_nonneg_left ((hC α).trans (le_max_left C 1)) (inv_nonneg.mpr hM.le)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have heq : algebraMap ℝ (LaurentPolyRing ℝ 2) M • (M⁻¹ • W) = W := by
    ext j α
    rw [Pi.smul_apply, smul_laurentPoly_eq_shiftOp, shiftOp_algebraMap,
      coeff_smul_laurentSeries_apply, Pi.smul_apply, coeff_smul_laurentSeries_apply,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
  exact heq ▸ Submodule.smul_mem _ _ (Submodule.subset_span hmem)

theorem sinGridTrajectory_mem_boundedLaurentBehavior :
    sinGridTrajectory ∈ boundedLaurentBehavior 2 :=
  unitBoundedTrajectorySet_subset_boundedLaurentBehavior
    sinGridTrajectory_mem_unitBoundedTrajectorySet

theorem seriesMonomial_mem_boundedLaurentBehavior {r : ℕ} (γ : Fin r → ℤ) :
    (fun _ : Fin 1 ↦ seriesMonomial ℝ γ) ∈ boundedLaurentBehavior r := by
  refine ⟨1, fun α ↦ ?_⟩
  rw [coeff_seriesMonomial]
  split_ifs <;> norm_num

/-- Evaluating $d(X) \circ Y^0$ at exponent $-\alpha$ recovers the coefficient $d_\alpha$ of any
Laurent polynomial $d(X) \in \mathbf{D}'$. -/
theorem coeff_shiftOp_seriesMonomial_zero {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) (α : Fin r → ℤ) :
    (shiftOp d (seriesMonomial F 0)).coeff (-α) = d.coeff α := by
  have h1 : (-α : Fin r → ℤ) = -α + 0 := (add_zero _).symm
  rw [h1, ← coeff_shiftOp_laurentMonomial (-α) _ 0, ← LinearMap.comp_apply, ← shiftOp_mul,
    mul_comm, shiftOp_mul, LinearMap.comp_apply, shiftOp_laurentMonomial_seriesMonomial,
    sub_neg_eq_add, zero_add, coeff_shiftOp_zero_eq_scalarProduct,
    scalarProduct_seriesMonomial_right]

theorem eq_zero_of_shiftOp_seriesMonomial_zero {F : Type*} [CommRing F] {r : ℕ}
    {d : LaurentPolyRing F r} (h : shiftOp d (seriesMonomial F 0) = 0) :
    d = 0 := by
  refine laurentPolyRing_ext fun α ↦ ?_
  rw [← coeff_shiftOp_seriesMonomial_zero d α, h, coeff_zero_laurentSeries_apply]
  simp

/-- For every positive dimension $r \ge 1$, the $\ell^\infty(\mathbb{Z}^r)$ behavior
`boundedLaurentBehavior r` is a valid $\mathbf{D}'$-submodule that is not autoregressive (cannot
be written as $\ker R(X)$ for any Laurent polynomial matrix $R(X)$). -/
theorem not_isAutoregressiveBehavior_boundedLaurentBehavior {r : ℕ} (hr : 1 ≤ r) :
    ¬ IsAutoregressiveBehavior (boundedLaurentBehavior r) := by
  rintro ⟨k, R, hR⟩
  have hδ : (fun _ : Fin 1 ↦ seriesMonomial ℝ (0 : Fin r → ℤ)) ∈ autoregressiveBehavior R := by
    rw [← hR]
    exact seriesMonomial_mem_boundedLaurentBehavior 0
  rw [mem_autoregressiveBehavior_iff_forall_row] at hδ
  have hR0 : R = 0 := by
    ext i j α
    rw [Fin.eq_zero j]
    have hi := hδ i
    rw [Fin.sum_univ_one] at hi
    rw [eq_zero_of_shiftOp_seriesMonomial_zero hi]
    simp
  rw [hR0, autoregressiveBehavior_zero] at hR
  let U : Fin 1 → LaurentSeriesSpace ℝ r :=
    fun _ ↦ TotalAddMonoidAlgebra.ofCoeff fun α ↦ (α ⟨0, hr⟩ : ℝ)
  have hU : U ∈ boundedLaurentBehavior r := by
    rw [hR]
    exact mem_top_discreteLinearBehavior U
  rcases hU with ⟨C, hC⟩
  let n : ℤ := ⌈max C 0⌉ + 1
  have hn := hC (fun _ ↦ n)
  have hUcoeff : (U 0).coeff (fun _ ↦ n) = (n : ℝ) :=
    congr_fun (coeff_ofCoeff_laurentSeries _) (fun _ ↦ n)
  rw [hUcoeff] at hn
  have hceil : max C 0 ≤ (⌈max C 0⌉ : ℝ) := Int.le_ceil (max C 0)
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have h0_le : (0 : ℝ) ≤ max C 0 := le_max_right C 0
  have hn_cast : (n : ℝ) = (⌈max C 0⌉ : ℝ) + 1 := by
    dsimp [n]
    push_cast
    rfl
  have hn_gt_C : C < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have habs : |(n : ℝ)| = (n : ℝ) := abs_of_pos hn_pos
  linarith

theorem boundedLaurentBehavior_zero_eq_top :
    boundedLaurentBehavior 0 = ⊤ := by
  refine SetLike.ext fun W ↦ ?_
  simp only [mem_boundedLaurentBehavior_iff, isBoundedLaurentSeries_iff,
    mem_top_discreteLinearBehavior, iff_true]
  refine ⟨|(W 0).coeff 0|, fun α ↦ ?_⟩
  rw [Subsingleton.elim α 0]

theorem isAutoregressiveBehavior_boundedLaurentBehavior_zero :
    IsAutoregressiveBehavior (boundedLaurentBehavior 0) := by
  rw [boundedLaurentBehavior_zero_eq_top]
  exact isAutoregressiveBehavior_top

/-- Dimension sharpness: `boundedLaurentBehavior r` is autoregressive if and only if $r = 0$. -/
theorem isAutoregressiveBehavior_boundedLaurentBehavior_iff {r : ℕ} :
    IsAutoregressiveBehavior (boundedLaurentBehavior r) ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr0
    exact not_isAutoregressiveBehavior_boundedLaurentBehavior (Nat.one_le_iff_ne_zero.mpr hr0) h
  · rintro rfl
    exact isAutoregressiveBehavior_boundedLaurentBehavior_zero

/-! ### Coupled Two-Variable Autoregressive Behavior and Complete Parameterization -/

/-- The $2 \times 2$ univariate Laurent polynomial matrix
$R(X) = \begin{pmatrix} X + X^{-1} & 1 \\ 0 & X^{-1} - 1 \end{pmatrix} \in
(\mathbf{D}')^{2 \times 2}$. -/
noncomputable def twoVarPolyMat (F : Type*) [CommRing F] :
    Matrix (Fin 2) (Fin 2) (LaurentPolyRing F 1) :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then laurentMonomial F ![1] + laurentMonomial F ![-1] else 1
    else
      if j = 0 then 0 else laurentMonomial F ![-1] - 1

theorem twoVarPolyMat_def (F : Type*) [CommRing F] :
    twoVarPolyMat F =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then laurentMonomial F ![1] + laurentMonomial F ![-1] else 1
        else
          if j = 0 then 0 else laurentMonomial F ![-1] - 1 :=
  rfl

@[simp, grind =]
theorem twoVarPolyMat_zero_zero (F : Type*) [CommRing F] :
    twoVarPolyMat F 0 0 = laurentMonomial F ![1] + laurentMonomial F ![-1] :=
  rfl

@[simp, grind =]
theorem twoVarPolyMat_zero_one (F : Type*) [CommRing F] :
    twoVarPolyMat F 0 1 = 1 :=
  rfl

@[simp, grind =]
theorem twoVarPolyMat_one_zero (F : Type*) [CommRing F] :
    twoVarPolyMat F 1 0 = 0 :=
  rfl

@[simp, grind =]
theorem twoVarPolyMat_one_one (F : Type*) [CommRing F] :
    twoVarPolyMat F 1 1 = laurentMonomial F ![-1] - 1 :=
  rfl

/-- Coupled two-variable autoregressive behavior $\mathcal{B} = \ker R(X) \subseteq
(\mathbf{A}')^2$ defined by `twoVarPolyMat F`. -/
noncomputable def twoVarBehavior (F : Type*) [CommRing F] : DiscreteLinearBehavior F 1 2 :=
  autoregressiveBehavior (twoVarPolyMat F)

theorem twoVarBehavior_def (F : Type*) [CommRing F] :
    twoVarBehavior F = autoregressiveBehavior (twoVarPolyMat F) :=
  rfl

theorem isAutoregressiveBehavior_twoVarBehavior (F : Type*) [CommRing F] :
    IsAutoregressiveBehavior (twoVarBehavior F) :=
  isAutoregressiveBehavior_autoregressiveBehavior (twoVarPolyMat F)

@[grind =]
theorem coeff_matrixShiftOp_twoVarPolyMat_zero {F : Type*} [CommRing F]
    (W : Fin 2 → LaurentSeriesSpace F 1) (n : ℤ) :
    (matrixShiftOp (twoVarPolyMat F) W 0).coeff ![n] =
      (W 0).coeff ![n + 1] + (W 0).coeff ![n - 1] + (W 1).coeff ![n] := by
  rw [matrixShiftOp_apply, Fin.sum_univ_two, twoVarPolyMat_zero_zero, twoVarPolyMat_zero_one,
    shiftOp_add, shiftOp_one, LinearMap.add_apply, LinearMap.id_apply,
    coeff_add_laurentSeries_apply, coeff_add_laurentSeries_apply, coeff_shiftOp_laurentMonomial,
    coeff_shiftOp_laurentMonomial, finOne_add_singleton, finOne_add_singleton]
  have h1 : (1 : ℤ) + n = n + 1 := add_comm 1 n
  have h2 : (-1 : ℤ) + n = n - 1 := by omega
  rw [h1, h2]

@[grind =]
theorem coeff_matrixShiftOp_twoVarPolyMat_one {F : Type*} [CommRing F]
    (W : Fin 2 → LaurentSeriesSpace F 1) (n : ℤ) :
    (matrixShiftOp (twoVarPolyMat F) W 1).coeff ![n] =
      (W 1).coeff ![n - 1] - (W 1).coeff ![n] := by
  rw [matrixShiftOp_apply, Fin.sum_univ_two, twoVarPolyMat_one_zero, twoVarPolyMat_one_one,
    shiftOp_zero, shiftOp_sub, shiftOp_one, LinearMap.zero_apply, zero_add, LinearMap.sub_apply,
    LinearMap.id_apply, coeff_sub_laurentSeries_apply, coeff_shiftOp_laurentMonomial,
    finOne_add_singleton]
  have h1 : (-1 : ℤ) + n = n - 1 := by omega
  rw [h1]

/-- Componentwise recurrence characterization of `twoVarBehavior F`:
$W_{1,n+1} + W_{1,n-1} + W_{2,n} = 0$ and $W_{2,n-1} = W_{2,n}$ for all $n \in \mathbb{Z}$. -/
theorem mem_twoVarBehavior_iff {F : Type*} [CommRing F]
    (W : Fin 2 → LaurentSeriesSpace F 1) :
    W ∈ twoVarBehavior F ↔
      (∀ n : ℤ, (W 0).coeff ![n + 1] + (W 0).coeff ![n - 1] + (W 1).coeff ![n] = 0) ∧
        (∀ n : ℤ, (W 1).coeff ![n - 1] = (W 1).coeff ![n]) := by
  rw [twoVarBehavior, mem_autoregressiveBehavior_iff]
  constructor
  · intro h
    constructor
    · intro n
      have h0 : (matrixShiftOp (twoVarPolyMat F) W 0).coeff ![n] =
          ((0 : Fin 2 → LaurentSeriesSpace F 1) 0).coeff ![n] :=
        congr_arg (fun S ↦ (S 0).coeff ![n]) h
      rw [coeff_matrixShiftOp_twoVarPolyMat_zero, Pi.zero_apply,
        coeff_zero_laurentSeries_apply] at h0
      exact h0
    · intro n
      have h1 : (matrixShiftOp (twoVarPolyMat F) W 1).coeff ![n] =
          ((0 : Fin 2 → LaurentSeriesSpace F 1) 1).coeff ![n] :=
        congr_arg (fun S ↦ (S 1).coeff ![n]) h
      rw [coeff_matrixShiftOp_twoVarPolyMat_one, Pi.zero_apply,
        coeff_zero_laurentSeries_apply] at h1
      exact sub_eq_zero.mp h1
  · rintro ⟨h0, h1⟩
    ext i α
    rw [finOne_eq_singleton α, Pi.zero_apply, coeff_zero_laurentSeries_apply]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [coeff_matrixShiftOp_twoVarPolyMat_zero]
      exact h0 (α 0)
    · rw [Fin.eq_zero j, Fin.succ_zero_eq_one, coeff_matrixShiftOp_twoVarPolyMat_one]
      exact sub_eq_zero.mpr (h1 (α 0))

/-- For any trajectory $W \in \mathrm{twoVarBehavior}\; F$, the second component $W_2$ is constant
across all lattice indices $n \in \mathbb{Z}$. -/
theorem const_snd_of_mem_twoVarBehavior {F : Type*} [CommRing F]
    {W : Fin 2 → LaurentSeriesSpace F 1} (hW : W ∈ twoVarBehavior F) (n : ℤ) :
    (W 1).coeff ![n] = (W 1).coeff ![0] := by
  have h2 := (mem_twoVarBehavior_iff W).mp hW |>.2
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    have hk := h2 ((k : ℤ) + 1)
    have hsub : (k : ℤ) + 1 - 1 = (k : ℤ) := by omega
    rw [hsub] at hk
    rw [← hk, ih]
  | pred k ih =>
    rw [h2 (-(k : ℤ)), ih]

theorem fst_step_of_mem_twoVarBehavior {F : Type*} [CommRing F]
    {W : Fin 2 → LaurentSeriesSpace F 1} (hW : W ∈ twoVarBehavior F) (n : ℤ) :
    (W 0).coeff ![n + 1] + (W 0).coeff ![n - 1] = -(W 1).coeff ![0] := by
  have h1 := (mem_twoVarBehavior_iff W).mp hW |>.1 n
  rw [const_snd_of_mem_twoVarBehavior hW n] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- The alternating two-component trajectory $W_{1,n} = (-1)^n d$, $W_{2,n} = 0$ over a
commutative ring $F$. -/
noncomputable def claimedAltTrajectory {F : Type*} [CommRing F] (d : F) :
    Fin 2 → LaurentSeriesSpace F 1 :=
  fun j ↦
    if j = 0 then
      TotalAddMonoidAlgebra.ofCoeff fun α ↦ (((-1 : Fˣ) ^ (α 0) : Fˣ) : F) * d
    else
      0

theorem claimedAltTrajectory_def {F : Type*} [CommRing F] (d : F) :
    claimedAltTrajectory d =
      fun j ↦
        if j = 0 then
          TotalAddMonoidAlgebra.ofCoeff fun α ↦ (((-1 : Fˣ) ^ (α 0) : Fˣ) : F) * d
        else
          0 :=
  rfl

@[simp, grind =]
theorem coeff_claimedAltTrajectory_zero {F : Type*} [CommRing F] (d : F) (α : Fin 1 → ℤ) :
    (claimedAltTrajectory d 0).coeff α = (((-1 : Fˣ) ^ (α 0) : Fˣ) : F) * d :=
  congr_fun (coeff_ofCoeff_laurentSeries _) α

@[simp, grind =]
theorem coeff_claimedAltTrajectory_one {F : Type*} [CommRing F] (d : F) (α : Fin 1 → ℤ) :
    (claimedAltTrajectory d 1).coeff α = 0 :=
  rfl

private lemma neg_one_unit_zpow_add_two {F : Type*} [CommRing F] (m : ℤ) :
    (((-1 : Fˣ) ^ (m + 2) : Fˣ) : F) = (((-1 : Fˣ) ^ m : Fˣ) : F) := by
  rw [zpow_add, zpow_two, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]
  ring

private lemma neg_one_unit_zpow_add_one {F : Type*} [CommRing F] (m : ℤ) :
    (((-1 : Fˣ) ^ (m + 1) : Fˣ) : F) = -(((-1 : Fˣ) ^ m : Fˣ) : F) := by
  rw [zpow_add_one, Units.val_mul, Units.val_neg, Units.val_one]
  ring

theorem coeff_matrixShiftOp_claimedAltTrajectory_zero {F : Type*} [CommRing F] (d : F) (n : ℤ) :
    (matrixShiftOp (twoVarPolyMat F) (claimedAltTrajectory d) 0).coeff ![n] =
      2 * ((((-1 : Fˣ) ^ (n - 1) : Fˣ) : F) * d) := by
  rw [coeff_matrixShiftOp_twoVarPolyMat_zero, coeff_claimedAltTrajectory_zero,
    coeff_claimedAltTrajectory_zero, coeff_claimedAltTrajectory_one]
  simp only [Matrix.cons_val_zero, add_zero]
  have hstep : n + 1 = (n - 1) + 2 := by omega
  rw [hstep, neg_one_unit_zpow_add_two]
  ring

theorem coeff_matrixShiftOp_claimedAltTrajectory_zero_at_one {F : Type*} [CommRing F] (d : F) :
    (matrixShiftOp (twoVarPolyMat F) (claimedAltTrajectory d) 0).coeff ![1] = 2 * d := by
  rw [coeff_matrixShiftOp_claimedAltTrajectory_zero]
  simp

theorem coeff_matrixShiftOp_claimedAltTrajectory_zero_at_zero {F : Type*} [CommRing F] (d : F) :
    (matrixShiftOp (twoVarPolyMat F) (claimedAltTrajectory d) 0).coeff ![0] = -(2 * d) := by
  rw [coeff_matrixShiftOp_claimedAltTrajectory_zero]
  have hneg : (0 : ℤ) - 1 = -2 + 1 := by omega
  have htwo : (-2 : ℤ) + 2 = 0 := by omega
  rw [hneg, neg_one_unit_zpow_add_one, ← neg_one_unit_zpow_add_two (-2), htwo, zpow_zero,
    Units.val_one]
  ring

/-- Universal ring characterization: the alternating trajectory $W_{1,n} = (-1)^n d$, $W_{2,n} = 0$
lies in `twoVarBehavior F` if and only if $2 d = 0$ in $F$. -/
theorem claimedAltTrajectory_mem_twoVarBehavior_iff_two_mul {F : Type*} [CommRing F] (d : F) :
    claimedAltTrajectory d ∈ twoVarBehavior F ↔ (2 : F) * d = 0 := by
  rw [mem_twoVarBehavior_iff]
  constructor
  · rintro ⟨h0, _⟩
    have h1 := h0 1
    simp only [coeff_claimedAltTrajectory_zero, coeff_claimedAltTrajectory_one,
      Matrix.cons_val_zero, add_zero] at h1
    have htwo : (1 : ℤ) + 1 = 0 + 2 := by omega
    have hzero : (1 : ℤ) - 1 = 0 := by omega
    rw [htwo, hzero, neg_one_unit_zpow_add_two, zpow_zero, Units.val_one, one_mul] at h1
    calc
      (2 : F) * d = d + d := two_mul d
      _ = 0 := h1
  · intro h2d
    refine ⟨fun n ↦ ?_, fun _ ↦ rfl⟩
    simp only [coeff_claimedAltTrajectory_zero, coeff_claimedAltTrajectory_one,
      Matrix.cons_val_zero, add_zero]
    have hstep : n + 1 = (n - 1) + 2 := by omega
    rw [hstep, neg_one_unit_zpow_add_two]
    calc
      (((-1 : Fˣ) ^ (n - 1) : Fˣ) : F) * d + (((-1 : Fˣ) ^ (n - 1) : Fˣ) : F) * d =
          (((-1 : Fˣ) ^ (n - 1) : Fˣ) : F) * ((2 : F) * d) := by ring
      _ = 0 := by rw [h2d, mul_zero]

/-- Over any commutative ring without zero divisors and with $2 \neq 0$ (including every field of
characteristic $\neq 2$), `claimedAltTrajectory d` belongs to `twoVarBehavior F` if and only if
$d = 0$. -/
theorem claimedAltTrajectory_mem_twoVarBehavior_iff {F : Type*} [CommRing F] [NoZeroDivisors F]
    (hchar : (2 : F) ≠ 0) (d : F) :
    claimedAltTrajectory d ∈ twoVarBehavior F ↔ d = 0 := by
  rw [claimedAltTrajectory_mem_twoVarBehavior_iff_two_mul, mul_eq_zero, or_iff_right hchar]

theorem claimedAltTrajectory_not_mem_twoVarBehavior_real {d : ℝ} (hd : d ≠ 0) :
    claimedAltTrajectory d ∉ twoVarBehavior ℝ := by
  rw [claimedAltTrajectory_mem_twoVarBehavior_iff (by norm_num : (2 : ℝ) ≠ 0) d]
  exact hd

/-- Repaired period-$4$ anti-periodic trajectory $W_{1,n} = (-1)^{\lfloor n / 2 \rfloor} d$,
$W_{2,n} = 0$, solving $(X + X^{-1}) \circ W_1 = 0$ and $(X^{-1} - 1) \circ W_2 = 0$ over any
commutative ring. -/
noncomputable def repairedPeriodFourTrajectory {F : Type*} [CommRing F] (d : F) :
    Fin 2 → LaurentSeriesSpace F 1 :=
  fun j ↦
    if j = 0 then
      TotalAddMonoidAlgebra.ofCoeff fun α ↦ (((-1 : Fˣ) ^ (α 0 / 2) : Fˣ) : F) * d
    else
      0

theorem repairedPeriodFourTrajectory_def {F : Type*} [CommRing F] (d : F) :
    repairedPeriodFourTrajectory d =
      fun j ↦
        if j = 0 then
          TotalAddMonoidAlgebra.ofCoeff fun α ↦ (((-1 : Fˣ) ^ (α 0 / 2) : Fˣ) : F) * d
        else
          0 :=
  rfl

@[simp, grind =]
theorem coeff_repairedPeriodFourTrajectory_zero {F : Type*} [CommRing F]
    (d : F) (α : Fin 1 → ℤ) :
    (repairedPeriodFourTrajectory d 0).coeff α = (((-1 : Fˣ) ^ (α 0 / 2) : Fˣ) : F) * d :=
  congr_fun (coeff_ofCoeff_laurentSeries _) α

@[simp, grind =]
theorem coeff_repairedPeriodFourTrajectory_one {F : Type*} [CommRing F]
    (d : F) (α : Fin 1 → ℤ) :
    (repairedPeriodFourTrajectory d 1).coeff α = 0 :=
  rfl

/-- For every scalar $d \in F$ over any commutative ring $F$, `repairedPeriodFourTrajectory d` lies
in `twoVarBehavior F`. -/
theorem repairedPeriodFourTrajectory_mem_twoVarBehavior {F : Type*} [CommRing F] (d : F) :
    repairedPeriodFourTrajectory d ∈ twoVarBehavior F := by
  rw [mem_twoVarBehavior_iff]
  refine ⟨fun n ↦ ?_, fun _ ↦ rfl⟩
  simp only [coeff_repairedPeriodFourTrajectory_zero, coeff_repairedPeriodFourTrajectory_one,
    Matrix.cons_val_zero, add_zero]
  have hdiv : (n + 1) / 2 = (n - 1) / 2 + 1 := by omega
  rw [hdiv, neg_one_unit_zpow_add_one]
  ring

theorem repairedPeriodFourTrajectory_ne_zero {F : Type*} [CommRing F] {d : F} (hd : d ≠ 0) :
    repairedPeriodFourTrajectory d ≠ 0 := by
  intro h
  have h0 : (repairedPeriodFourTrajectory d 0).coeff ![0] =
      ((0 : Fin 2 → LaurentSeriesSpace F 1) 0).coeff ![0] :=
    congr_arg (fun W ↦ (W 0).coeff ![0]) h
  simp only [coeff_repairedPeriodFourTrajectory_zero, Matrix.cons_val_zero, Int.zero_ediv,
    zpow_zero, Units.val_one, one_mul, Pi.zero_apply, coeff_zero_laurentSeries_apply] at h0
  exact hd h0

/-- Three-parameter trajectory family parameterized by $(a, b, c) = (W_{1,0}, W_{1,1}, W_{2,0}) \in
F^3$:
$W_{1,n} = (-1)^{\lfloor n / 2 \rfloor} \bigl((a \text{ if } n \text{ even else } b) + c / 2\bigr)
- c / 2$ and $W_{2,n} = c$. -/
noncomputable def twoVarSolutionTrajectory {F : Type*} [Field F] (a b c : F) :
    Fin 2 → LaurentSeriesSpace F 1 :=
  fun j ↦
    if j = 0 then
      TotalAddMonoidAlgebra.ofCoeff fun α ↦
        (((-1 : Fˣ) ^ (α 0 / 2) : Fˣ) : F) * ((if Even (α 0) then a else b) + c / 2) - c / 2
    else
      TotalAddMonoidAlgebra.ofCoeff fun _ ↦ c

theorem twoVarSolutionTrajectory_def {F : Type*} [Field F] (a b c : F) :
    twoVarSolutionTrajectory a b c =
      fun j ↦
        if j = 0 then
          TotalAddMonoidAlgebra.ofCoeff fun α ↦
            (((-1 : Fˣ) ^ (α 0 / 2) : Fˣ) : F) * ((if Even (α 0) then a else b) + c / 2) - c / 2
        else
          TotalAddMonoidAlgebra.ofCoeff fun _ ↦ c :=
  rfl

@[simp, grind =]
theorem coeff_twoVarSolutionTrajectory_zero {F : Type*} [Field F]
    (a b c : F) (α : Fin 1 → ℤ) :
    (twoVarSolutionTrajectory a b c 0).coeff α =
      (((-1 : Fˣ) ^ (α 0 / 2) : Fˣ) : F) * ((if Even (α 0) then a else b) + c / 2) - c / 2 :=
  congr_fun (coeff_ofCoeff_laurentSeries _) α

@[simp, grind =]
theorem coeff_twoVarSolutionTrajectory_one {F : Type*} [Field F]
    (a b c : F) (α : Fin 1 → ℤ) :
    (twoVarSolutionTrajectory a b c 1).coeff α = c :=
  congr_fun (coeff_ofCoeff_laurentSeries _) α

theorem coeff_twoVarSolutionTrajectory_at_zero {F : Type*} [Field F] (a b c : F) :
    (twoVarSolutionTrajectory a b c 0).coeff ![0] = a := by
  simp

theorem coeff_twoVarSolutionTrajectory_at_one {F : Type*} [Field F] (a b c : F) :
    (twoVarSolutionTrajectory a b c 0).coeff ![1] = b := by
  simp

theorem twoVarSolutionTrajectory_self_zero {F : Type*} [Field F] (d : F) :
    twoVarSolutionTrajectory d d 0 = repairedPeriodFourTrajectory d := by
  ext j α
  fin_cases j <;> dsimp
  · simp
  · simp

theorem twoVarSolutionTrajectory_mem_twoVarBehavior {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (a b c : F) :
    twoVarSolutionTrajectory a b c ∈ twoVarBehavior F := by
  rw [mem_twoVarBehavior_iff]
  refine ⟨fun n ↦ ?_, fun _ ↦ by simp⟩
  rw [coeff_twoVarSolutionTrajectory_zero, coeff_twoVarSolutionTrajectory_zero,
    coeff_twoVarSolutionTrajectory_one]
  change (((-1 : Fˣ) ^ ((n + 1) / 2) : Fˣ) : F) *
        ((if Even (n + 1) then a else b) + c / 2) - c / 2 +
      (((((-1 : Fˣ) ^ ((n - 1) / 2) : Fˣ) : F) *
        ((if Even (n - 1) then a else b) + c / 2) - c / 2)) + c = 0
  have hdiv : (n + 1) / 2 = (n - 1) / 2 + 1 := by omega
  have heven : (if Even (n + 1) then a else b) = (if Even (n - 1) then a else b) := by
    refine if_congr ?_ rfl rfl
    have hstep : n + 1 = (n - 1) + 2 := by omega
    rw [hstep]
    simp
  rw [hdiv, neg_one_unit_zpow_add_one, heven]
  field_simp [h2]
  ring

private lemma zero_of_homogeneous_two_step {F : Type*} [AddCommGroup F] {f : ℤ → F}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hstep : ∀ n : ℤ, f (n + 1) + f (n - 1) = 0) (n : ℤ) :
    f n = 0 := by
  suffices hpair : ∀ m : ℤ, f m = 0 ∧ f (m + 1) = 0 from (hpair n).1
  intro m
  induction m using Int.induction_on with
  | zero => exact ⟨hf0, by simpa using hf1⟩
  | succ k ih =>
    rcases ih with ⟨hk0, hk1⟩
    refine ⟨hk1, ?_⟩
    have hs := hstep ((k : ℤ) + 1)
    have hsub : (k : ℤ) + 1 - 1 = (k : ℤ) := by omega
    rw [hsub, hk0, add_zero] at hs
    exact hs
  | pred k ih =>
    rcases ih with ⟨hk0, hk1⟩
    refine ⟨?_, ?_⟩
    · have hs := hstep (-(k : ℤ))
      have hadd : -(k : ℤ) + 1 = -(k : ℤ) + 1 := rfl
      rw [hk1, zero_add] at hs
      exact hs
    · have hcancel : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
      rwa [hcancel]

theorem eq_twoVarSolutionTrajectory_of_mem {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {W : Fin 2 → LaurentSeriesSpace F 1} (hW : W ∈ twoVarBehavior F) :
    W = twoVarSolutionTrajectory ((W 0).coeff ![0]) ((W 0).coeff ![1]) ((W 1).coeff ![0]) := by
  let S := twoVarSolutionTrajectory ((W 0).coeff ![0]) ((W 0).coeff ![1]) ((W 1).coeff ![0])
  have hD : W - S ∈ twoVarBehavior F :=
    (twoVarBehavior F).sub_mem hW (twoVarSolutionTrajectory_mem_twoVarBehavior h2 _ _ _)
  have hD1_zero : ((W - S) 1).coeff ![0] = 0 := by
    change (W 1 - S 1).coeff ![0] = 0
    rw [coeff_sub_laurentSeries_apply]
    simp [S]
  have hD1 : ∀ n : ℤ, ((W - S) 1).coeff ![n] = 0 := fun n ↦
    (const_snd_of_mem_twoVarBehavior hD n).trans hD1_zero
  have hD0 : ∀ n : ℤ, ((W - S) 0).coeff ![n] = 0 := by
    refine zero_of_homogeneous_two_step ?_ ?_ (fun n ↦ ?_)
    · change (W 0 - S 0).coeff ![0] = 0
      rw [coeff_sub_laurentSeries_apply]
      simp [S]
    · change (W 0 - S 0).coeff ![1] = 0
      rw [coeff_sub_laurentSeries_apply]
      simp [S]
    · rw [fst_step_of_mem_twoVarBehavior hD n, hD1_zero, neg_zero]
  refine sub_eq_zero.mp ?_
  ext j α
  rw [finOne_eq_singleton α, Pi.zero_apply, coeff_zero_laurentSeries_apply]
  fin_cases j
  · exact hD0 (α 0)
  · exact hD1 (α 0)

/-- Over any field $F$ of characteristic $\neq 2$, a trajectory lies in `twoVarBehavior F` if and
only if it belongs to the three-parameter family `twoVarSolutionTrajectory a b c`. -/
theorem mem_twoVarBehavior_iff_exists_params {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (W : Fin 2 → LaurentSeriesSpace F 1) :
    W ∈ twoVarBehavior F ↔ ∃ a b c : F, W = twoVarSolutionTrajectory a b c := by
  constructor
  · intro hW
    exact ⟨(W 0).coeff ![0], (W 0).coeff ![1], (W 1).coeff ![0],
      eq_twoVarSolutionTrajectory_of_mem h2 hW⟩
  · rintro ⟨a, b, c, rfl⟩
    exact twoVarSolutionTrajectory_mem_twoVarBehavior h2 a b c

/-- Canonical $F$-linear isomorphism $\ker R(X) \simeq_F F \times F \times F$ over any field $F$
with $2 \neq 0$, sending $W \in \mathrm{twoVarBehavior}\; F$ to $(W_{1,0}, W_{1,1}, W_{2,0})$. -/
noncomputable def twoVarBehaviorEquiv {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    (twoVarBehavior F).behavior ≃ₗ[F] F × F × F where
  toFun W := ((W.1 0).coeff ![0], (W.1 0).coeff ![1], (W.1 1).coeff ![0])
  map_add' W₁ W₂ := by
    ext <;> rfl
  map_smul' c W := by
    ext <;> rfl
  invFun p := ⟨twoVarSolutionTrajectory p.1 p.2.1 p.2.2,
    twoVarSolutionTrajectory_mem_twoVarBehavior h2 p.1 p.2.1 p.2.2⟩
  left_inv W := by
    ext1
    exact (eq_twoVarSolutionTrajectory_of_mem h2 W.2).symm
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    simp

@[simp]
theorem twoVarBehaviorEquiv_apply {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (W : (twoVarBehavior F).behavior) :
    twoVarBehaviorEquiv h2 W = ((W.1 0).coeff ![0], (W.1 0).coeff ![1], (W.1 1).coeff ![0]) :=
  rfl

@[simp]
theorem twoVarBehaviorEquiv_symm_apply {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (p : F × F × F) :
    ((twoVarBehaviorEquiv h2).symm p : Fin 2 → LaurentSeriesSpace F 1) =
      twoVarSolutionTrajectory p.1 p.2.1 p.2.2 :=
  rfl

/-- Two-parameter homogeneous trajectory family with $W_2 = 0$ and
$W_{1,n} = (-1)^{\lfloor n / 2 \rfloor} (a \text{ if } n \text{ even else } b)$. -/
noncomputable def twoVarHomogTrajectory {F : Type*} [CommRing F] (a b : F) :
    Fin 2 → LaurentSeriesSpace F 1 := fun j ↦
  if j = 0 then TotalAddMonoidAlgebra.ofCoeff fun α ↦
    (((-1 : Fˣ) ^ (α 0 / 2) : Fˣ) : F) * (if Even (α 0) then a else b) else 0

theorem twoVarHomogTrajectory_def {F : Type*} [CommRing F] (a b : F) :
    twoVarHomogTrajectory a b = fun j ↦
      if j = 0 then TotalAddMonoidAlgebra.ofCoeff fun α ↦
        (((-1 : Fˣ) ^ (α 0 / 2) : Fˣ) : F) * (if Even (α 0) then a else b) else 0 := rfl

@[simp, grind =] theorem coeff_twoVarHomogTrajectory_zero {F : Type*} [CommRing F]
    (a b : F) (α : Fin 1 → ℤ) : (twoVarHomogTrajectory a b 0).coeff α =
      (((-1 : Fˣ) ^ (α 0 / 2) : Fˣ) : F) * (if Even (α 0) then a else b) :=
  congr_fun (coeff_ofCoeff_laurentSeries _) α

@[simp, grind =] theorem coeff_twoVarHomogTrajectory_one {F : Type*} [CommRing F]
    (a b : F) (α : Fin 1 → ℤ) : (twoVarHomogTrajectory a b 1).coeff α = 0 := rfl

theorem twoVarHomogTrajectory_self_eq_repairedPeriodFour {F : Type*} [CommRing F] (d : F) :
    twoVarHomogTrajectory d d = repairedPeriodFourTrajectory d := by
  ext j α; fin_cases j <;> simp

theorem twoVarHomogTrajectory_mem_twoVarBehavior {F : Type*} [CommRing F] (a b : F) :
    twoVarHomogTrajectory a b ∈ twoVarBehavior F := by
  rw [mem_twoVarBehavior_iff]
  refine ⟨fun n ↦ ?_, fun _ ↦ rfl⟩
  rw [coeff_twoVarHomogTrajectory_zero, coeff_twoVarHomogTrajectory_zero,
    coeff_twoVarHomogTrajectory_one]
  change (((-1 : Fˣ) ^ ((n + 1) / 2) : Fˣ) : F) * (if Even (n + 1) then a else b) +
    (((-1 : Fˣ) ^ ((n - 1) / 2) : Fˣ) : F) * (if Even (n - 1) then a else b) + 0 = 0
  have hdiv : (n + 1) / 2 = (n - 1) / 2 + 1 := by omega
  have heven : (if Even (n + 1) then a else b) = (if Even (n - 1) then a else b) :=
    if_congr (by rw [show n + 1 = (n - 1) + 2 by omega]; simp) rfl rfl
  rw [hdiv, neg_one_unit_zpow_add_one, heven]; ring

theorem mem_twoVarBehavior_snd_zero_iff {F : Type*} [CommRing F]
    (W : Fin 2 → LaurentSeriesSpace F 1) :
    (W ∈ twoVarBehavior F ∧ W 1 = 0) ↔ ∃ a b : F, W = twoVarHomogTrajectory a b := by
  refine ⟨fun ⟨hW, hW1⟩ ↦ ?_, fun ⟨a, b, h⟩ ↦ h ▸ ⟨twoVarHomogTrajectory_mem_twoVarBehavior a b,
    rfl⟩⟩
  let S := twoVarHomogTrajectory ((W 0).coeff ![0]) ((W 0).coeff ![1])
  refine ⟨(W 0).coeff ![0], (W 0).coeff ![1], sub_eq_zero.mp ?_⟩
  have hD : W - S ∈ twoVarBehavior F :=
    (twoVarBehavior F).sub_mem hW (twoVarHomogTrajectory_mem_twoVarBehavior _ _)
  have hD1 : (W - S) 1 = 0 := by ext α; simp [S, hW1]
  have hD0 : ∀ n : ℤ, ((W - S) 0).coeff ![n] = 0 := zero_of_homogeneous_two_step
    (by change (W 0 - S 0).coeff ![0] = 0; rw [coeff_sub_laurentSeries_apply]; simp [S])
    (by change (W 0 - S 0).coeff ![1] = 0; rw [coeff_sub_laurentSeries_apply]; simp [S])
    (fun n ↦ by rw [fst_step_of_mem_twoVarBehavior hD n, hD1, coeff_zero_laurentSeries_apply,
      neg_zero])
  ext j α
  rw [finOne_eq_singleton α, Pi.zero_apply, coeff_zero_laurentSeries_apply]
  fin_cases j
  · exact hD0 (α 0)
  · simp [hW1]

theorem twoVarBehaviorEquiv_real_witness :
    repairedPeriodFourTrajectory (1 : ℝ) ≠ 0 ∧
      twoVarBehaviorEquiv (F := ℝ) (by norm_num)
        ⟨repairedPeriodFourTrajectory 1, repairedPeriodFourTrajectory_mem_twoVarBehavior 1⟩ =
        (1, 1, 0) ∧
      (((twoVarBehaviorEquiv (F := ℝ) (by norm_num)).symm (1, 1, 2) :
        Fin 2 → LaurentSeriesSpace ℝ 1) 1).coeff ![0] = 2 :=
  ⟨repairedPeriodFourTrajectory_ne_zero one_ne_zero, by simp, by simp⟩

end Papers.arxiv_2508_04708
