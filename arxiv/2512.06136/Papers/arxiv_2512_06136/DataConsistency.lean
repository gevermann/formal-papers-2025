module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongzhang Li, M. Kanat Camlibel,
   "Data-driven Synchronization for Network Systems with Noiseless Data", arXiv:2512.06136 (v1),
   https://arxiv.org/abs/2512.06136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2512_06136.Defs

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Data Consistency, System Identifiability, and Subspace Inclusion

This module develops the foundational data-consistency, full-row-rank identifiability, and
subspace-inclusion theory for Section 3 of Yongzhang Li and M. Kanat Camlibel, *Data-driven
Synchronization for Network Systems with Noiseless Data* (`arXiv:2512.06136v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Noiseless LTI trajectories and data-consistent systems**: `extendInput_apply_lt`,
  `extendInput_apply_ge`, `isTrajectoryOf_iff`, `mem_dataConsistentSet_iff_isTrajectoryOf`,
  `IsTrajectoryOf.mem_dataConsistentSet`, and `IsTrajectoryOf.nonempty_dataConsistentSet`.
- **Canonical full row rank and right inverses**: `hasFullRowRank_iff_rank_eq_card`,
  `hasFullRowRank_iff_vecMul_injective`, `isRightInverse_iff_rightInverse_mulVec`, and
  `hasFullRowRank_iff_exists_isRightInverse` on `Matrix.HasFullRowRank` and `IsRightInverse`.
- **Noiseless system identifiability**: `subsingleton_dataConsistentSet_of_hasFullRowRank`,
  `subsingleton_dataConsistentSet_iff`, and the non-vacuity witness
  `exists_identifiable_trajectory`.
- **Auxiliary subspace inclusion (Lemma 7)**: `range_fromRows_le_of_forall_isSchurStable` and
  `range_fromRows_le_of_isTrajectoryOf`, establishing
  $\mathrm{im}\begin{bmatrix} I_n \\ r K \end{bmatrix} \subseteq
  \mathrm{im}\begin{bmatrix} X_- \\ U_- \end{bmatrix}$ for every
  $r \in \sigma(C) \setminus \{\mu\}$.
-/

public section

open Filter Polynomial
open scoped Topology Matrix

namespace Papers.arxiv_2512_06136

/-! ### Noiseless LTI Trajectories and Data-Consistent Systems -/

/-- Evaluation of `extendInput u` at a time step `k < T` within the finite data horizon. -/
@[simp, grind =]
theorem extendInput_apply_lt {m T : ℕ} (u : Fin T → Fin m → ℝ) {k : ℕ} (hk : k < T) :
    extendInput u k = u ⟨k, hk⟩ := by
  rw [extendInput_def]
  split_ifs
  rfl

/-- Evaluation of `extendInput u` at a time step `T ≤ k` outside the finite data horizon. -/
@[simp, grind =]
theorem extendInput_apply_ge {m T : ℕ} (u : Fin T → Fin m → ℝ) {k : ℕ} (hk : T ≤ k) :
    extendInput u k = 0 := by
  rw [extendInput_def]
  split_ifs with h
  · exact absurd h (Nat.not_lt.mpr hk)
  · rfl

/-- Stepwise recurrence characterization of `IsTrajectoryOf`: $(u, x)$ is a noiseless
trajectory of $(A_{\mathrm{true}}, B_{\mathrm{true}})$ if and only if
$x(k + 1) = A_{\mathrm{true}} x(k) + B_{\mathrm{true}} u(k)$ for all $k \in \{0, \dots, T - 1\}$.
-/
@[simp, grind =]
theorem isTrajectoryOf_iff {n m T : ℕ} {A_true : Matrix (Fin n) (Fin n) ℝ}
    {B_true : Matrix (Fin n) (Fin m) ℝ} {u : Fin T → Fin m → ℝ}
    {x : Fin (T + 1) → Fin n → ℝ} :
    IsTrajectoryOf A_true B_true u x ↔
      ∀ k : Fin T, x k.succ = A_true *ᵥ x k.castSucc + B_true *ᵥ u k := by
  rw [isTrajectoryOf_def]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have hk_succ := h k.succ
    have hk_cast := h k.castSucc
    rw [Fin.val_succ] at hk_succ
    rw [Fin.val_castSucc] at hk_cast
    rw [hk_succ, Matrix.controlTrajectory_succ, ← hk_cast, extendInput_apply_lt u k.isLt]
  · obtain ⟨j, hj⟩ := k
    induction j with
    | zero =>
      change x 0 = Matrix.controlTrajectory A_true B_true (x 0) (extendInput u) 0
      rw [Matrix.controlTrajectory_zero]
    | succ j ih =>
      let k' : Fin T := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have hstep := h k'
      have hih := ih (Nat.lt_succ_of_lt k'.isLt)
      change x k'.succ =
        Matrix.controlTrajectory A_true B_true (x 0) (extendInput u) (j + 1)
      rw [Matrix.controlTrajectory_succ, ← hih, extendInput_apply_lt u k'.isLt]
      exact hstep

/-- A system pair $(A_{\mathrm{true}}, B_{\mathrm{true}})$ belongs to the data-consistent set of
$(u, x)$ if and only if $(u, x)$ is a noiseless trajectory of
$(A_{\mathrm{true}}, B_{\mathrm{true}})$. -/
theorem mem_dataConsistentSet_iff_isTrajectoryOf {n m T : ℕ}
    {A_true : Matrix (Fin n) (Fin n) ℝ} {B_true : Matrix (Fin n) (Fin m) ℝ}
    {u : Fin T → Fin m → ℝ} {x : Fin (T + 1) → Fin n → ℝ} :
    (A_true, B_true) ∈
        dataConsistentSet (inputDataMatrix u) (priorStateMatrix x) (nextStateMatrix x) ↔
      IsTrajectoryOf A_true B_true u x := by
  rw [mem_dataConsistentSet_iff, isTrajectoryOf_iff, ← Matrix.ext_iff]
  refine ⟨fun h k ↦ funext fun i ↦ ?_, fun h i k ↦ ?_⟩
  · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h i k
  · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (h k) i

/-- If $(u, x)$ is a trajectory of $(A_{\mathrm{true}}, B_{\mathrm{true}})$, then
$(A_{\mathrm{true}}, B_{\mathrm{true}})$ lies in the associated data-consistent set. -/
theorem IsTrajectoryOf.mem_dataConsistentSet {n m T : ℕ}
    {A_true : Matrix (Fin n) (Fin n) ℝ} {B_true : Matrix (Fin n) (Fin m) ℝ}
    {u : Fin T → Fin m → ℝ} {x : Fin (T + 1) → Fin n → ℝ}
    (h : IsTrajectoryOf A_true B_true u x) :
    (A_true, B_true) ∈
      dataConsistentSet (inputDataMatrix u) (priorStateMatrix x) (nextStateMatrix x) :=
  mem_dataConsistentSet_iff_isTrajectoryOf.mpr h

/-- Data collected from a noiseless LTI trajectory yield a nonempty data-consistent set. -/
theorem IsTrajectoryOf.nonempty_dataConsistentSet {n m T : ℕ}
    {A_true : Matrix (Fin n) (Fin n) ℝ} {B_true : Matrix (Fin n) (Fin m) ℝ}
    {u : Fin T → Fin m → ℝ} {x : Fin (T + 1) → Fin n → ℝ}
    (h : IsTrajectoryOf A_true B_true u x) :
    (dataConsistentSet (inputDataMatrix u) (priorStateMatrix x) (nextStateMatrix x)).Nonempty :=
  ⟨(A_true, B_true), h.mem_dataConsistentSet⟩

/-! ### Canonical Full Row Rank, Right Inverses, and Unique System Identification -/

/-- Full row rank of a real matrix is equivalent to its rank equaling its number of rows. -/
theorem hasFullRowRank_iff_rank_eq_card {r c : Type*} [Fintype r] [Fintype c]
    (M : Matrix r c ℝ) :
    M.HasFullRowRank ↔ M.rank = Fintype.card r := by
  rw [Matrix.hasFullRowRank_def, ← LinearMap.range_eq_top, Matrix.rank]
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.eq_top_of_finrank_eq ?_⟩
  · rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]
  · rw [h, Module.finrank_fintype_fun_eq_card]

/-- Full row rank is equivalent to injectivity of left row-vector multiplication `M.vecMul`. -/
theorem hasFullRowRank_iff_vecMul_injective {r c : Type*} [Fintype r] [Fintype c]
    (M : Matrix r c ℝ) :
    M.HasFullRowRank ↔ Function.Injective M.vecMul :=
  (hasFullRowRank_iff_rank_eq_card M).trans M.rank_eq_card_iff_vecMul_injective

/-- Matrix right inversion $M R = I_r$ is equivalent to `R.mulVec` being a right inverse of
`M.mulVec`. -/
theorem isRightInverse_iff_rightInverse_mulVec {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq r] (M : Matrix r c ℝ) (R : Matrix c r ℝ) :
    IsRightInverse M R ↔ Function.RightInverse R.mulVec M.mulVec := by
  rw [isRightInverse_iff]
  refine ⟨fun h y ↦ ?_, fun h ↦ ?_⟩
  · rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  · ext i j
    have hj := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hj

/-- Full row rank is equivalent to existence of a matrix right inverse $R$ with $M R = I_r$. -/
theorem hasFullRowRank_iff_exists_isRightInverse {r c : Type*} [Fintype c] [DecidableEq r]
    (M : Matrix r c ℝ) :
    M.HasFullRowRank ↔ ∃ R : Matrix c r ℝ, IsRightInverse M R := by
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
  refine ⟨fun hsurj ↦ ?_, fun ⟨R, hR⟩ ↦ ?_⟩
  · refine ⟨Matrix.of fun k j ↦ (hsurj (Pi.single j 1)).choose k, ?_⟩
    rw [isRightInverse_iff]
    ext i j
    have hj := congrFun (hsurj (Pi.single j 1)).choose_spec i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hj
  · have hmem : ∀ j : r, Pi.single j (1 : ℝ) ∈ LinearMap.range M.mulVecLin := by
      intro j
      refine ⟨fun k ↦ R k j, ?_⟩
      ext i
      have hij := congrFun (congrFun (isRightInverse_iff.mp hR) i) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
        eq_comm] using hij
    have hli : LinearIndependent ℝ
        (fun j : r ↦ (⟨Pi.single j (1 : ℝ), hmem j⟩ : LinearMap.range M.mulVecLin)) := by
      rw [linearIndependent_iff']
      intro s g hg j hj
      have hgj := congrFun (congrArg Subtype.val hg) j
      simpa [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq', hj] using hgj
    have : Module.Finite ℝ (LinearMap.range M.mulVecLin) :=
      Module.Finite.of_surjective _ (LinearMap.surjective_rangeRestrict _)
    have : Finite r := hli.finite
    have _ := Fintype.ofFinite r
    exact ((isRightInverse_iff_rightInverse_mulVec M R).mp hR).surjective

/-- If the stacked data matrix $\begin{bmatrix} X_- \\ U_- \end{bmatrix}$ has full row rank, then
at most one LTI system pair $(A, B)$ is consistent with $(U_-, X_-, X_+)$. -/
theorem subsingleton_dataConsistentSet_of_hasFullRowRank {n m T : ℕ}
    {U_minus : Matrix (Fin m) (Fin T) ℝ} {X_minus X_plus : Matrix (Fin n) (Fin T) ℝ}
    (hfull : (Matrix.fromRows X_minus U_minus).HasFullRowRank) :
    (dataConsistentSet U_minus X_minus X_plus).Subsingleton := by
  have hinj := (hasFullRowRank_iff_vecMul_injective _).mp hfull
  rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂
  rw [mem_dataConsistentSet_iff] at h₁ h₂
  have hmul : Matrix.fromCols (A₁ - A₂) (B₁ - B₂) * Matrix.fromRows X_minus U_minus = 0 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.sub_mul, Matrix.sub_mul]
    calc
      A₁ * X_minus - A₂ * X_minus + (B₁ * U_minus - B₂ * U_minus) =
          (A₁ * X_minus + B₁ * U_minus) - (A₂ * X_minus + B₂ * U_minus) := by abel
      _ = X_plus - X_plus := by rw [← h₁, ← h₂]
      _ = 0 := sub_self X_plus
  have hrows : ∀ i : Fin n, Matrix.fromCols (A₁ - A₂) (B₁ - B₂) i = 0 := by
    intro i
    apply hinj
    ext k
    have hik := congrFun (congrFun hmul i) k
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hik
  have hzero : Matrix.fromCols (A₁ - A₂) (B₁ - B₂) = 0 := by
    ext i j
    exact congrFun (hrows i) j
  rw [← Matrix.fromCols_zero, Matrix.fromCols_ext_iff, sub_eq_zero, sub_eq_zero] at hzero
  exact Prod.ext hzero.1 hzero.2

/-- Noiseless system identifiability characterization: for positive state dimension $0 < n$ and
nonempty $\Sigma_{\mathcal{D}}$, the data-consistent set $\Sigma_{\mathcal{D}}$ contains a single
system if and only if $\begin{bmatrix} X_- \\ U_- \end{bmatrix}$ has full row rank. -/
theorem subsingleton_dataConsistentSet_iff {n m T : ℕ}
    {U_minus : Matrix (Fin m) (Fin T) ℝ} {X_minus X_plus : Matrix (Fin n) (Fin T) ℝ}
    (hn : 0 < n) (hD : (dataConsistentSet U_minus X_minus X_plus).Nonempty) :
    (dataConsistentSet U_minus X_minus X_plus).Subsingleton ↔
      (Matrix.fromRows X_minus U_minus).HasFullRowRank := by
  refine ⟨fun hsub ↦ ?_, subsingleton_dataConsistentSet_of_hasFullRowRank⟩
  rw [hasFullRowRank_iff_vecMul_injective]
  intro w₁ w₂ hw₁₂
  change w₁ ᵥ* Matrix.fromRows X_minus U_minus = w₂ ᵥ* Matrix.fromRows X_minus U_minus at hw₁₂
  let w : Fin n ⊕ Fin m → ℝ := w₁ - w₂
  have hw : w ᵥ* Matrix.fromRows X_minus U_minus = 0 := by
    rw [Matrix.sub_vecMul, hw₁₂, sub_self]
  obtain ⟨⟨A, B⟩, hAB⟩ := hD
  rw [mem_dataConsistentSet_iff] at hAB
  let i₀ : Fin n := ⟨0, hn⟩
  let A₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i = i₀ then w (Sum.inl j) else 0
  let B₀ : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ if i = i₀ then w (Sum.inr j) else 0
  have h0 : A₀ * X_minus + B₀ * U_minus = 0 := by
    ext i k
    by_cases hi : i = i₀
    · subst hi
      have hwk := congrFun hw k
      rw [Matrix.vecMul_fromRows] at hwk
      simpa [A₀, B₀, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hwk
    · simp [A₀, B₀, hi, Matrix.mul_apply]
  have hAB' : (A + A₀, B + B₀) ∈ dataConsistentSet U_minus X_minus X_plus := by
    rw [mem_dataConsistentSet_iff, Matrix.add_mul, Matrix.add_mul]
    calc
      X_plus = A * X_minus + B * U_minus + (A₀ * X_minus + B₀ * U_minus) := by
        rw [hAB, h0, add_zero]
      _ = A * X_minus + A₀ * X_minus + (B * U_minus + B₀ * U_minus) := by abel
  have heq := hsub hAB' (mem_dataConsistentSet_iff.mpr hAB)
  have hA₀ : A₀ = 0 := by simpa using congrArg Prod.fst heq
  have hB₀ : B₀ = 0 := by simpa using congrArg Prod.snd heq
  have hw0 : w = 0 := by
    ext (j | j)
    · simpa [A₀] using congrFun (congrFun hA₀ i₀) j
    · simpa [B₀] using congrFun (congrFun hB₀ i₀) j
  exact sub_eq_zero.mp hw0

/-- Concrete non-vacuity witness for noiseless system identifiability: there exist $1 \times 1$
system matrices $(A, B)$ and a length-$2$ input-state trajectory $(u, x)$ satisfying
`IsTrajectoryOf A B u x`, full row rank of $\begin{bmatrix} X_- \\ U_- \end{bmatrix}$, and
uniqueness of the data-consistent model in $\Sigma_{\mathcal{D}}$. -/
theorem exists_identifiable_trajectory :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (u : Fin 2 → Fin 1 → ℝ) (x : Fin 3 → Fin 1 → ℝ),
      IsTrajectoryOf A B u x ∧
        (Matrix.fromRows (priorStateMatrix x) (inputDataMatrix u)).HasFullRowRank ∧
        (dataConsistentSet (inputDataMatrix u) (priorStateMatrix x)
          (nextStateMatrix x)).Subsingleton := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let u : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 1]
  let x : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2]
  have h_traj : IsTrajectoryOf A B u x := by
    rw [isTrajectoryOf_iff]
    intro k
    ext i
    fin_cases k <;> fin_cases i <;> simp [A, B, u, x]; norm_num
  let R : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.of fun k j ↦ match k, j with
      | ⟨0, _⟩, Sum.inl ⟨0, _⟩ => 1
      | ⟨0, _⟩, Sum.inr ⟨0, _⟩ => -1
      | ⟨1, _⟩, Sum.inl ⟨0, _⟩ => 0
      | ⟨1, _⟩, Sum.inr ⟨0, _⟩ => 1
  have hR : IsRightInverse (Matrix.fromRows (priorStateMatrix x) (inputDataMatrix u)) R := by
    rw [isRightInverse_iff]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [R, x, u, Matrix.mul_apply]
  have hfull : (Matrix.fromRows (priorStateMatrix x) (inputDataMatrix u)).HasFullRowRank :=
    (hasFullRowRank_iff_exists_isRightInverse _).mpr ⟨R, hR⟩
  exact ⟨A, B, u, x, h_traj, hfull, subsingleton_dataConsistentSet_of_hasFullRowRank hfull⟩

/-! ### Auxiliary Subspace Inclusion Lemma -/

private lemma norm_multiset_prod_le_pow {s : Multiset ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ z ∈ s, ‖z‖ ≤ B) :
    ‖s.prod‖ ≤ B ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
    exact mul_le_mul (hs a (Multiset.mem_cons_self a t))
      (ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)) (norm_nonneg _) hB

private lemma abs_eval_charpoly_le_of_isSchurStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSchurStable) (y : ℝ) :
    |A.charpoly.eval y| ≤ (|y| + 1) ^ n := by
  let pℂ : ℂ[X] := A.charpoly.map Complex.ofRealHom
  have hp_monic : pℂ.Monic := (Matrix.charpoly_monic A).map Complex.ofRealHom
  have hp_splits : pℂ.Splits := IsAlgClosed.splits pℂ
  have hp_prod : pℂ = (pℂ.roots.map fun z ↦ X - Polynomial.C z).prod :=
    hp_splits.eq_prod_roots_of_monic hp_monic
  have hp_card : pℂ.roots.card = n := by
    rw [← hp_splits.natDegree_eq_card_roots, (Matrix.charpoly_monic A).natDegree_map,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have heval : pℂ.eval (y : ℂ) = ((A.charpoly.eval y : ℝ) : ℂ) := by
    change (A.charpoly.map Complex.ofRealHom).eval (Complex.ofRealHom y) = _
    rw [Polynomial.eval_map_apply]
    rfl
  have hnorm_eq : |A.charpoly.eval y| = ‖pℂ.eval (y : ℂ)‖ := by
    rw [heval, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hp_prod, Polynomial.eval_multiset_prod, Multiset.map_map]
  have hcard_map :
      (pℂ.roots.map (Polynomial.eval (y : ℂ) ∘ fun z ↦ X - Polynomial.C z)).card = n := by
    rw [Multiset.card_map, hp_card]
  rw [← hcard_map]
  refine norm_multiset_prod_le_pow (B := |y| + 1) (by positivity) fun w hw ↦ ?_
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hspec : z ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
    exact Polynomial.isRoot_of_mem_roots hz
  have hz_lt : ‖z‖ < 1 :=
    Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA z hspec
  calc
    ‖(y : ℂ) - z‖ ≤ ‖(y : ℂ)‖ + ‖z‖ := norm_sub_le _ _
    _ = |y| + ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |y| + 1 := by linarith

private lemma eval_charpoly_add_smul_eq {n : ℕ} {M M₀ : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ α : ℝ, (M + α • M₀).IsSchurStable) (y α : ℝ) :
    (M + α • M₀).charpoly.eval y = M.charpoly.eval y := by
  let P_mat : Matrix (Fin n) (Fin n) ℝ[X] :=
    Matrix.of fun i j ↦
      Polynomial.C ((Matrix.scalar (Fin n) y - M) i j) - Polynomial.C (M₀ i j) * X
  let q : ℝ[X] := P_mat.det
  have hq_eval : ∀ β : ℝ, q.eval β = (M + β • M₀).charpoly.eval y := by
    intro β
    rw [Matrix.eval_charpoly]
    change Polynomial.evalRingHom β P_mat.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [P_mat]
    ring
  have hbdd : IsBoundedUnder (· ≤ ·) atTop fun β : ℝ ↦ |q.eval β| := by
    refine ⟨(|y| + 1) ^ n, eventually_map.mpr (Eventually.of_forall fun β ↦ ?_)⟩
    change |q.eval β| ≤ (|y| + 1) ^ n
    rw [hq_eval β]
    exact abs_eval_charpoly_le_of_isSchurStable (h β) y
  have hdeg : q.degree ≤ 0 := Polynomial.isBoundedUnder_abs_atTop_iff.mp hbdd
  have hconst : q.eval α = q.eval 0 := by
    rw [Polynomial.eq_C_of_degree_le_zero hdeg, Polynomial.eval_C, Polynomial.eval_C]
  simpa [hq_eval] using hconst

private lemma isNilpotent_of_forall_add_smul_isSchurStable {n : ℕ} {M M₀ : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ α : ℝ, (M + α • M₀).IsSchurStable) :
    M₀ ^ n = 0 := by
  have hdet_eq : ∀ (w t : ℝ), t ≠ 0 →
      (Matrix.scalar (Fin n) w - (t • M + M₀)).det = (Matrix.scalar (Fin n) w - t • M).det := by
    intro w t ht
    have heval := eval_charpoly_add_smul_eq h (t⁻¹ * w) t⁻¹
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly] at heval
    have hL : Matrix.scalar (Fin n) w - (t • M + M₀) =
        t • (Matrix.scalar (Fin n) (t⁻¹ * w) - (M + t⁻¹ • M₀)) := by
      ext i j
      by_cases hij : i = j
      · simp [hij, Matrix.scalar_apply]; field_simp
      · simp [hij, Matrix.scalar_apply]; field_simp
    have hR : Matrix.scalar (Fin n) w - t • M =
        t • (Matrix.scalar (Fin n) (t⁻¹ * w) - M) := by
      ext i j
      by_cases hij : i = j
      · simp [hij, Matrix.scalar_apply]; field_simp
      · simp [hij, Matrix.scalar_apply]
    rw [hL, hR, Matrix.det_smul, Matrix.det_smul, heval]
  have hchar_eval : ∀ w : ℝ, M₀.charpoly.eval w = (X ^ n : ℝ[X]).eval w := by
    intro w
    let seq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have hseq_tendsto : Tendsto seq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq_ne : ∀ k : ℕ, seq k ≠ 0 := fun k ↦ by positivity
    let f₁ : ℝ → ℝ := fun t ↦ (Matrix.scalar (Fin n) w - (t • M + M₀)).det
    let f₂ : ℝ → ℝ := fun t ↦ (Matrix.scalar (Fin n) w - t • M).det
    have hf₁_cont : Continuous f₁ := by fun_prop
    have hf₂_cont : Continuous f₂ := by fun_prop
    have hlim₁ : Tendsto (f₁ ∘ seq) atTop (𝓝 (f₁ 0)) :=
      (hf₁_cont.tendsto 0).comp hseq_tendsto
    have hlim₂ : Tendsto (f₂ ∘ seq) atTop (𝓝 (f₂ 0)) :=
      (hf₂_cont.tendsto 0).comp hseq_tendsto
    have hlim_eq : Tendsto (f₁ ∘ seq) atTop (𝓝 (f₂ 0)) :=
      hlim₂.congr fun k ↦ (hdet_eq w (seq k) (hseq_ne k)).symm
    have hf0 : f₁ 0 = f₂ 0 := tendsto_nhds_unique hlim₁ hlim_eq
    rw [Matrix.eval_charpoly]
    simpa [f₁, f₂, Matrix.scalar_apply] using hf0
  have hchar : M₀.charpoly = X ^ n := Polynomial.funext hchar_eval
  have hcayley := Matrix.aeval_self_charpoly M₀
  rwa [hchar, map_pow, aeval_X] at hcayley

private lemma eq_zero_of_transpose_mul_self_eq_zero {n m : ℕ} {Z : Matrix (Fin n) (Fin m) ℝ}
    (hZ : Zᵀ * Z = 0) :
    Z = 0 := by
  ext i j
  have hdiag : ∑ r : Fin n, Z r j * Z r j = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hZ j) j
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_self_nonneg (Z r j)).mp hdiag
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

private lemma eq_zero_of_isSymm_of_pow_eq_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) :
    ∀ {d : ℕ}, S ^ (2 ^ d) = 0 → S = 0
  | 0, h0 => by simpa using h0
  | d + 1, hd => by
    have hpow_symm : (S ^ (2 ^ d))ᵀ = S ^ (2 ^ d) := by
      rw [Matrix.transpose_pow, hS.eq]
    have hsq : (S ^ (2 ^ d))ᵀ * S ^ (2 ^ d) = 0 := by
      rwa [hpow_symm, ← pow_add, ← two_mul, mul_comm, ← pow_succ]
    exact eq_zero_of_isSymm_of_pow_eq_zero hS (eq_zero_of_transpose_mul_self_eq_zero hsq)

private lemma eq_zero_of_isSymm_of_isNilpotent {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) {k : ℕ} (hk : S ^ k = 0) :
    S = 0 := by
  have hlt : k ≤ 2 ^ k := Nat.le_of_lt k.lt_two_pow_self
  have hpow : S ^ (2 ^ k) = 0 := by
    rw [← Nat.add_sub_of_le hlt, pow_add, hk, zero_mul]
  exact eq_zero_of_isSymm_of_pow_eq_zero hS hpow

/-- Auxiliary column-space inclusion for data-driven synchronization: if $\Sigma_{\mathcal{D}}$ is
nonempty and $K$ renders $A + r B K$ Schur stable for every $r \in \sigma(C) \setminus \{\mu\}$ and
every $(A, B) \in \Sigma_{\mathcal{D}}$, then
$$\mathrm{im}\begin{bmatrix} I_n \\ r K \end{bmatrix} \subseteq
  \mathrm{im}\begin{bmatrix} X_- \\ U_- \end{bmatrix}$$
for every $r \in \sigma(C) \setminus \{\mu\}$. -/
theorem range_fromRows_le_of_forall_isSchurStable
    {p n m T : ℕ}
    {U_minus : Matrix (Fin m) (Fin T) ℝ}
    {X_minus X_plus : Matrix (Fin n) (Fin T) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ}
    (hD : (dataConsistentSet U_minus X_minus X_plus).Nonempty)
    (hK : ∀ r ∈ spectrum ℝ C \ {μ},
      ∀ AB ∈ dataConsistentSet U_minus X_minus X_plus,
        (AB.1 + r • (AB.2 * K)).IsSchurStable) :
    ∀ r ∈ spectrum ℝ C \ {μ},
      LinearMap.range (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (r • K)).mulVecLin ≤
        LinearMap.range (Matrix.fromRows X_minus U_minus).mulVecLin := by
  obtain ⟨⟨A₁, B₁⟩, hAB₁⟩ := hD
  rw [mem_dataConsistentSet_iff] at hAB₁
  intro r hr
  have hnil : ∀ (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ),
      A₀ * X_minus + B₀ * U_minus = 0 → (A₀ + r • (B₀ * K)) ^ n = 0 := by
    intro A₀ B₀ h0
    refine isNilpotent_of_forall_add_smul_isSchurStable (M := A₁ + r • (B₁ * K)) fun α ↦ ?_
    have hmem : (A₁ + α • A₀, B₁ + α • B₀) ∈ dataConsistentSet U_minus X_minus X_plus := by
      rw [mem_dataConsistentSet_iff, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul,
        Matrix.smul_mul]
      calc
        X_plus = (A₁ * X_minus + B₁ * U_minus) + α • (A₀ * X_minus + B₀ * U_minus) := by
          rw [hAB₁, h0, smul_zero, add_zero]
        _ = A₁ * X_minus + α • (A₀ * X_minus) + (B₁ * U_minus + α • (B₀ * U_minus)) := by
          rw [smul_add]; abel
    have hschur := hK r hr (A₁ + α • A₀, B₁ + α • B₀) hmem
    have heq : (A₁ + α • A₀) + r • ((B₁ + α • B₀) * K) =
        (A₁ + r • (B₁ * K)) + α • (A₀ + r • (B₀ * K)) := by
      rw [Matrix.add_mul, Matrix.smul_mul, smul_add, smul_add, smul_comm r α]
      abel
    rwa [heq] at hschur
  have hzero : ∀ (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ),
      A₀ * X_minus + B₀ * U_minus = 0 → A₀ + r • (B₀ * K) = 0 := by
    intro A₀ B₀ h0
    let M₀ : Matrix (Fin n) (Fin n) ℝ := A₀ + r • (B₀ * K)
    have h0' : (M₀ᵀ * A₀) * X_minus + (M₀ᵀ * B₀) * U_minus = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, h0, Matrix.mul_zero]
    have hgram_eq : M₀ᵀ * A₀ + r • ((M₀ᵀ * B₀) * K) = M₀ᵀ * M₀ := by
      dsimp [M₀]
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
    have hgram_nil : (M₀ᵀ * M₀) ^ n = 0 := by
      rw [← hgram_eq]
      exact hnil (M₀ᵀ * A₀) (M₀ᵀ * B₀) h0'
    have hgram_symm : (M₀ᵀ * M₀).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact eq_zero_of_transpose_mul_self_eq_zero
      (eq_zero_of_isSymm_of_isNilpotent hgram_symm hgram_nil)
  rintro _ ⟨v, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hv0 : v = 0 := Subsingleton.elim v 0
    rw [hv0, map_zero]
    exact Submodule.zero_mem _
  · let g : Fin n ⊕ Fin m → ℝ :=
      (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (r • K)).mulVecLin v
    let D : Matrix (Fin n ⊕ Fin m) (Fin T) ℝ := Matrix.fromRows X_minus U_minus
    have hcompl := (Dᵀ).isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at hcompl
    have htop : g ∈ LinearMap.ker Dᵀ.mulVecLin ⊔ LinearMap.range D.mulVecLin := by
      rw [hcompl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨w, hw, u, hu, hgu⟩ := Submodule.mem_sup.mp htop
    by_cases hw0 : w = 0
    · subst hw0
      rw [zero_add] at hgu
      change g ∈ LinearMap.range D.mulVecLin
      rwa [← hgu]
    · exfalso
      let i₀ : Fin n := ⟨0, hn⟩
      let A₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i = i₀ then w (Sum.inl j) else 0
      let B₀ : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ if i = i₀ then w (Sum.inr j) else 0
      have hw_ker : Dᵀ *ᵥ w = 0 := LinearMap.mem_ker.mp hw
      have hw_vecMul : w ᵥ* D = 0 := by
        simpa [Matrix.mulVec_transpose] using hw_ker
      have h0 : A₀ * X_minus + B₀ * U_minus = 0 := by
        ext i k
        by_cases hi : i = i₀
        · subst hi
          have hwk := congrFun hw_vecMul k
          dsimp [D] at hwk
          rw [Matrix.vecMul_fromRows] at hwk
          simpa [A₀, B₀, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hwk
        · simp [A₀, B₀, hi, Matrix.mul_apply]
      have hM₀_zero : A₀ + r • (B₀ * K) = 0 := hzero A₀ B₀ h0
      have hval_zero : ((A₀ + r • (B₀ * K)) *ᵥ v) i₀ = 0 := by
        rw [hM₀_zero, Matrix.zero_mulVec, Pi.zero_apply]
      have hval_dot : ((A₀ + r • (B₀ * K)) *ᵥ v) i₀ = w ⬝ᵥ g := by
        have hsum : w ⬝ᵥ g =
            (w ∘ Sum.inl) ⬝ᵥ v + (w ∘ Sum.inr) ⬝ᵥ ((r • K) *ᵥ v) := by
          dsimp [g]
          simp [Matrix.fromRows_mulVec, dotProduct, Fintype.sum_sum_type]
        rw [hsum, Matrix.add_mulVec, Pi.add_apply]
        refine congrArg₂ (· + ·) ?_ ?_
        · simp [A₀, Matrix.mulVec, dotProduct]
        · rw [← Matrix.mul_smul, ← Matrix.mulVec_mulVec]
          simp [B₀, Matrix.mulVec, dotProduct]
      obtain ⟨z, rfl⟩ := hu
      have hw_orth : w ⬝ᵥ (D *ᵥ z) = 0 := by
        rw [Matrix.dotProduct_mulVec, hw_vecMul, zero_dotProduct]
      have hwg_self : w ⬝ᵥ g = w ⬝ᵥ w := by
        rw [← hgu, dotProduct_add, Matrix.mulVecLin_apply, hw_orth, add_zero]
      have hww_zero : ∑ idx : Fin n ⊕ Fin m, w idx * w idx = 0 := by
        change w ⬝ᵥ w = 0
        rw [← hwg_self, ← hval_dot, hval_zero]
      have hall :=
        (Finset.sum_eq_zero_iff_of_nonneg fun idx _ ↦ mul_self_nonneg (w idx)).mp hww_zero
      exact hw0 (funext fun idx ↦ mul_self_eq_zero.mp (hall idx (Finset.mem_univ idx)))

/-- Trajectory-specialized column-space inclusion lemma for a synchronizing feedback gain $K$. -/
theorem range_fromRows_le_of_isTrajectoryOf
    {p n m T : ℕ}
    {A_true : Matrix (Fin n) (Fin n) ℝ} {B_true : Matrix (Fin n) (Fin m) ℝ}
    {u : Fin T → Fin m → ℝ} {x : Fin (T + 1) → Fin n → ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ}
    (h_traj : IsTrajectoryOf A_true B_true u x)
    (hK : ∀ r ∈ spectrum ℝ C \ {μ},
      ∀ AB ∈ dataConsistentSet (inputDataMatrix u) (priorStateMatrix x) (nextStateMatrix x),
        (AB.1 + r • (AB.2 * K)).IsSchurStable) :
    ∀ r ∈ spectrum ℝ C \ {μ},
      LinearMap.range (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (r • K)).mulVecLin ≤
        LinearMap.range (Matrix.fromRows (priorStateMatrix x) (inputDataMatrix u)).mulVecLin :=
  range_fromRows_le_of_forall_isSchurStable h_traj.nonempty_dataConsistentSet hK

end Papers.arxiv_2512_06136
