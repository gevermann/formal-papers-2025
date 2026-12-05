module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal O. Vontobel, "Understanding the
   ratio of the partition sum to its Bethe approximation via double covers", arXiv:2509.19910
   (v1), https://arxiv.org/abs/2509.19910. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_19910.FactorGraph
public import PaperLib.Probability.StatisticalMechanics.LatticeCorrelation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Cycle Graphical Model Analysis

Formalizes Section IV (`sec:single:cycle:nfg:1`) and Appendix A
(`app:proof:prop:partition:function:calculation:example:1`) of Pascal O. Vontobel,
*Understanding the Ratio of the Partition Sum to its Bethe Approximation via Double Covers*
(`arXiv:2509.19910v1`).

## Main declarations

- `singleCycleNFG`: the single-cycle binary normal factor graph with one degree-$2$ function node
  and one full self-loop edge (Figure 4).
- `perronEigenvalue`, `secondEigenvalue`: the eigenvalues $\lambda_1 > |\lambda_2|$ of a
  strictly positive $2 \times 2$ transfer matrix $\mathbf{T}_{f_1}$.
- `singleCycle_partitionSum`, `singleCycle_degreeTwoBethePartitionSum`,
  `singleCycle_spaBethePartitionSum`: exact formulas for $Z(\mathcal{N})$,
  $Z_{\mathrm{B}, 2}(\mathcal{N})$, and $Z_{\mathrm{B}}(\mathcal{N})$ (Proposition 1 and
  Appendix A).
- `singleCycle_betheRatio`, `singleCycle_betheRatio_taylor`: exact ratio
  $\rho(\mathcal{N}) = 1 - \xi^2 / (1 + \xi + \xi^2)$ and its fourth-order expansion
  $1 - \xi^2 + \xi^3 + O(\xi^4)$ for $\xi = \lambda_2 / \lambda_1$.
- `isingSingleCycleMatrix`, `isingSingleCycle_betheRatio`: the log-supermodular symmetric
  specialization $\mathbf{T}_{f_1} = \bigl(\begin{smallmatrix} 1 & \theta \\ \theta & 1
  \end{smallmatrix}\bigr)$ with $\rho(\mathcal{N}) = 2(1+\theta)/(3 + \theta^2) \in (2/3, 1]$.

## Source correspondence

- Section IV (`sec:single:cycle:nfg:1`, Fig. 4): `singleCycleNFG`, `perronEigenvalue`,
  `secondEigenvalue`, `perronEigenvalue_gt_abs_secondEigenvalue`, `det_sub_scalar_eq_zero_iff`.
- Proposition 1 (`prop:partition:function:calculation:example:1`) and Appendix A
  (`app:proof:prop:partition:function:calculation:example:1`): `singleCycle_partitionSum`,
  `singleCycle_degreeTwoBethePartitionSum`, `singleCycle_spaBethePartitionSum`.
- Section IV ratio & log-supermodular special case: `singleCycle_betheRatio`,
  `singleCycle_betheRatio_taylor`, `isingSingleCycleMatrix`, `isingSingleCycle_logSupermodular`,
  `isingSingleCycle_isLogSupermodular`, `isingSingleCycle_betheRatio`,
  `isingSingleCycle_xi_and_limits`, `isingSingleCycle_xi_tendsto`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_19910

open scoped BigOperators

section SingleCycleModel

/-- Port equivalence identifying the two ports `((), 0)` and `((), 1)` of the single degree-$2$
function node with the two endpoints `((), false)` and `((), true)` of the single self-loop edge
in Figure 4. -/
def singleCyclePortEquiv :
    (Σ _f : Unit, Fin 2) ≃ Empty ⊕ (Unit × Bool) where
  toFun
    | ⟨(), 0⟩ => Sum.inr ((), false)
    | ⟨(), 1⟩ => Sum.inr ((), true)
  invFun
    | Sum.inl h => Empty.elim h
    | Sum.inr ((), false) => ⟨(), 0⟩
    | Sum.inr ((), true) => ⟨(), 1⟩
  left_inv := by
    rintro ⟨⟨⟩, i⟩
    fin_cases i <;> rfl
  right_inv := by
    rintro (h | ⟨⟨⟩, b⟩)
    · exact Empty.elim h
    · cases b <;> rfl

/-- The single-cycle normal factor graph $\mathcal{N}$ (Section IV, Figure 4) consisting of one
function node of degree $2$ and one full self-loop edge over `{false, true}`, parameterized by
its $2 \times 2$ transfer matrix `T`. -/
def singleCycleNFG (T : Matrix Bool Bool ℝ) :
    NormalFactorGraph Unit Empty Unit Bool where
  arity _ := 2
  potential _ x := T (x 0) (x 1)
  halfAttach h := Empty.elim h
  fullAttach
    | (), false => ⟨(), 0⟩
    | (), true => ⟨(), 1⟩
  portEquiv := singleCyclePortEquiv
  portEquiv_halfAttach h := Empty.elim h
  portEquiv_fullAttach
    | (), false => rfl
    | (), true => rfl

/-- Entrywise strict positivity of a $2 \times 2$ matrix over `Bool`. -/
def IsEntrywisePos (T : Matrix Bool Bool ℝ) : Prop :=
  ∀ i j : Bool, 0 < T i j

/-- Discriminant $(T_{00} - T_{11})^2 + 4 T_{01} T_{10}$ of the characteristic polynomial of a
$2 \times 2$ matrix `T` over `Bool`. -/
def charDiscr (T : Matrix Bool Bool ℝ) : ℝ :=
  (T false false - T true true) ^ 2 + 4 * T false true * T true false

theorem charDiscr_pos {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    0 < charDiscr T := by
  have h1 : 0 ≤ (T false false - T true true) ^ 2 := sq_nonneg _
  have h2 : 0 < 4 * T false true * T true false := by
    have := hT false true
    have := hT true false
    positivity
  unfold charDiscr
  linarith

/-- Leading (Perron-Frobenius) eigenvalue $\lambda_1$ of a $2 \times 2$ matrix `T` over `Bool`. -/
noncomputable def perronEigenvalue (T : Matrix Bool Bool ℝ) : ℝ :=
  (T false false + T true true + Real.sqrt (charDiscr T)) / 2

/-- Second eigenvalue $\lambda_2$ of a $2 \times 2$ matrix `T` over `Bool`. -/
noncomputable def secondEigenvalue (T : Matrix Bool Bool ℝ) : ℝ :=
  (T false false + T true true - Real.sqrt (charDiscr T)) / 2

private theorem trace_bool_matrix (T : Matrix Bool Bool ℝ) :
    Matrix.trace T = T false false + T true true := by
  simp [Matrix.trace, add_comm]

private def boolFinTwoEquiv : Bool ≃ Fin 2 where
  toFun
    | false => 0
    | true => 1
  invFun
    | 0 => false
    | 1 => true
  left_inv
    | false => rfl
    | true => rfl
  right_inv
    | 0 => rfl
    | 1 => rfl

theorem det_bool_matrix (T : Matrix Bool Bool ℝ) :
    Matrix.det T = T false false * T true true - T false true * T true false := by
  rw [← Matrix.det_reindex_self boolFinTwoEquiv T, Matrix.det_fin_two]
  rfl

theorem perronEigenvalue_add_secondEigenvalue (T : Matrix Bool Bool ℝ) :
    perronEigenvalue T + secondEigenvalue T = Matrix.trace T := by
  simp only [perronEigenvalue, secondEigenvalue, trace_bool_matrix]
  ring

theorem perronEigenvalue_mul_secondEigenvalue {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    perronEigenvalue T * secondEigenvalue T = Matrix.det T := by
  have hd : 0 ≤ charDiscr T := (charDiscr_pos hT).le
  simp only [perronEigenvalue, secondEigenvalue, det_bool_matrix]
  calc
    (T false false + T true true + Real.sqrt (charDiscr T)) / 2 *
        ((T false false + T true true - Real.sqrt (charDiscr T)) / 2) =
      ((T false false + T true true) ^ 2 - Real.sqrt (charDiscr T) ^ 2) / 4 := by ring
    _ = ((T false false + T true true) ^ 2 - charDiscr T) / 4 := by rw [Real.sq_sqrt hd]
    _ = T false false * T true true - T false true * T true false := by
      simp only [charDiscr]
      ring

theorem perronEigenvalue_pos {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    0 < perronEigenvalue T := by
  have h1 : 0 < T false false := hT false false
  have h2 : 0 < T true true := hT true true
  have h3 : 0 ≤ Real.sqrt (charDiscr T) := Real.sqrt_nonneg _
  simp only [perronEigenvalue]
  linarith

/-- Perron-Frobenius spectral gap for strictly positive $2 \times 2$ matrices:
$\lambda_1 > |\lambda_2|$. -/
theorem perronEigenvalue_gt_abs_secondEigenvalue {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    |secondEigenvalue T| < perronEigenvalue T := by
  have htr : 0 < T false false + T true true := add_pos (hT false false) (hT true true)
  have hsq : 0 < Real.sqrt (charDiscr T) := Real.sqrt_pos.mpr (charDiscr_pos hT)
  rw [abs_lt]
  simp only [perronEigenvalue, secondEigenvalue]
  constructor <;> linarith

private theorem det_sub_scalar_eq {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) (lam : ℝ) :
    Matrix.det (T - Matrix.scalar Bool lam) =
      (lam - perronEigenvalue T) * (lam - secondEigenvalue T) := by
  have htr : T false false + T true true = perronEigenvalue T + secondEigenvalue T := by
    rw [← trace_bool_matrix, perronEigenvalue_add_secondEigenvalue]
  have hdet : T false false * T true true - T false true * T true false =
      perronEigenvalue T * secondEigenvalue T := by
    rw [← det_bool_matrix, perronEigenvalue_mul_secondEigenvalue hT]
  rw [det_bool_matrix]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false, sub_zero]
  calc
    (T false false - lam) * (T true true - lam) - T false true * T true false =
      (T false false * T true true - T false true * T true false) -
        (T false false + T true true) * lam + lam ^ 2 := by ring
    _ = perronEigenvalue T * secondEigenvalue T -
        (perronEigenvalue T + secondEigenvalue T) * lam + lam ^ 2 := by rw [hdet, htr]
    _ = (lam - perronEigenvalue T) * (lam - secondEigenvalue T) := by ring

/-- The Perron-Frobenius eigenvalue $\lambda_1$ is a root of the characteristic polynomial
$\det(\mathbf{T}_{f_1} - \lambda \mathbf{I}) = 0$. -/
theorem perronEigenvalue_isEigenvalue {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    Matrix.det (T - Matrix.scalar Bool (perronEigenvalue T)) = 0 := by
  rw [det_sub_scalar_eq hT, sub_self, zero_mul]

/-- The second eigenvalue $\lambda_2$ is a root of the characteristic polynomial
$\det(\mathbf{T}_{f_1} - \lambda \mathbf{I}) = 0$. -/
theorem secondEigenvalue_isEigenvalue {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    Matrix.det (T - Matrix.scalar Bool (secondEigenvalue T)) = 0 := by
  rw [det_sub_scalar_eq hT, sub_self, mul_zero]

/-- Complete characterization of the roots of the characteristic polynomial
$\det(\mathbf{T}_{f_1} - \lambda \mathbf{I}) = 0$ for a strictly positive $2 \times 2$
matrix `T`: $\lambda$ is a root if and only if $\lambda = \lambda_1$ or $\lambda = \lambda_2$. -/
theorem det_sub_scalar_eq_zero_iff {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) (lam : ℝ) :
    Matrix.det (T - Matrix.scalar Bool lam) = 0 ↔
      lam = perronEigenvalue T ∨ lam = secondEigenvalue T := by
  rw [det_sub_scalar_eq hT, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Proposition 1, Part 1 (`prop:partition:function:calculation:example:1`):
$$Z(\mathcal{N}) = \sum_{a_{e_1}} f_1(a_{e_1}, a_{e_1}) = \mathrm{Tr}(\mathbf{T}_{f_1})
= \lambda_1 + \lambda_2.$$ -/
theorem singleCycle_partitionSum (T : Matrix Bool Bool ℝ) :
    (singleCycleNFG T).partitionSum = Matrix.trace T ∧
      (singleCycleNFG T).partitionSum = perronEigenvalue T + secondEigenvalue T := by
  have hsum : (singleCycleNFG T).partitionSum = T false false + T true true := by
    let eCfg : NormalFactorGraph.Config Empty Unit Bool ≃ Bool :=
      { toFun := fun a ↦ a (Sum.inr ())
        invFun := fun b e ↦ match e with
          | Sum.inl h => Empty.elim h
          | Sum.inr () => b
        left_inv := fun a ↦ funext fun e ↦ by
          rcases e with h | ⟨⟩
          · exact Empty.elim h
          · rfl
        right_inv := fun _ ↦ rfl }
    simp only [NormalFactorGraph.partitionSum, NormalFactorGraph.globalFun,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton]
    have hpt : ∀ a : NormalFactorGraph.Config Empty Unit Bool,
        (singleCycleNFG T).potential PUnit.unit ((singleCycleNFG T).localConfig a PUnit.unit) =
          T (eCfg a) (eCfg a) := fun _ ↦ rfl
    simp_rw [hpt]
    rw [Fintype.sum_equiv eCfg _ (fun b ↦ T b b) (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
  refine ⟨?_, ?_⟩
  · rw [hsum, trace_bool_matrix]
  · rw [hsum, ← trace_bool_matrix, perronEigenvalue_add_secondEigenvalue]

private theorem trace_sq_bool_matrix (T : Matrix Bool Bool ℝ) :
    Matrix.trace (T ^ 2) =
      T false false ^ 2 + 2 * T false true * T true false + T true true ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply, Fintype.sum_bool]
  ring

/-- Partition sum of the $2$-cover of `singleCycleNFG T` indexed by $\sigma \in S_2$:
identity gives $(\mathrm{Tr}(\mathbf{T}))^2$ and swap gives $\mathrm{Tr}(\mathbf{T}^2)$
(Appendix A). -/
private theorem singleCycle_cover2_partitionSum (T : Matrix Bool Bool ℝ)
    (σ : Equiv.Perm (Fin 2)) :
    ((singleCycleNFG T).graphCover 2 (fun _ ↦ σ)).partitionSum =
      if σ = 1 then (Matrix.trace T) ^ 2 else Matrix.trace (T ^ 2) := by
  let eCfg : NormalFactorGraph.Config (Empty × Fin 2) (Unit × Fin 2) Bool ≃ (Bool × Bool) :=
    { toFun := fun a ↦ (a (Sum.inr ((), 0)), a (Sum.inr ((), 1)))
      invFun := fun p e ↦ match e with
        | Sum.inl (h, _) => Empty.elim h
        | Sum.inr ((), i) => if i = 0 then p.1 else p.2
      left_inv := fun a ↦ funext fun e ↦ by
        rcases e with ⟨h, _⟩ | ⟨⟨⟩, i⟩
        · exact Empty.elim h
        · fin_cases i <;> rfl
      right_inv := fun p ↦ by cases p; rfl }
  have hcover : ((singleCycleNFG T).graphCover 2 (fun _ ↦ σ)).partitionSum =
      ∑ p : Bool × Bool, T p.1 (if σ.symm 0 = 0 then p.1 else p.2) *
        T p.2 (if σ.symm 1 = 0 then p.1 else p.2) := by
    simp only [NormalFactorGraph.partitionSum, NormalFactorGraph.globalFun]
    refine Fintype.sum_equiv eCfg _ _ fun a ↦ ?_
    simp only [Fintype.prod_prod_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.prod_singleton, Fin.prod_univ_two]
    change T (a (Sum.inr ((), 0))) (a (Sum.inr ((), σ.symm 0))) *
      T (a (Sum.inr ((), 1))) (a (Sum.inr ((), σ.symm 1))) = _
    dsimp only [eCfg, Equiv.coe_fn_mk]
    generalize h0 : σ.symm 0 = s0
    generalize h1 : σ.symm 1 = s1
    fin_cases s0 <;> fin_cases s1 <;> simp
  rw [hcover]
  by_cases hσ : σ = 1
  · subst hσ
    have hs0 : (1 : Equiv.Perm (Fin 2)).symm 0 = 0 := rfl
    have hs1 : (1 : Equiv.Perm (Fin 2)).symm 1 = 1 := rfl
    simp only [↓reduceIte, hs0, hs1, one_ne_zero, Fintype.sum_prod_type, Fintype.sum_bool,
      trace_bool_matrix]
    ring
  · have hswap : σ = Equiv.swap 0 1 := by
      ext i
      fin_cases i
      · by_cases h0 : σ 0 = 0
        · exfalso
          apply hσ
          ext j
          fin_cases j
          · exact congrArg Fin.val h0
          · have h1 : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
            have h1' : (σ 1).val ≠ 0 := fun h ↦ h1 (Fin.ext h)
            have := (σ 1).isLt
            change (σ 1).val = 1
            omega
        · have h0' : (σ 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have := (σ 0).isLt
          change (σ 0).val = 1
          omega
      · by_cases h1 : σ 1 = 1
        · exfalso
          apply hσ
          ext j
          fin_cases j
          · have h0 : σ 0 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h1.symm)) (by decide)
            have h0' : (σ 0).val ≠ 1 := fun h ↦ h0 (Fin.ext h)
            have := (σ 0).isLt
            change (σ 0).val = 0
            omega
          · exact congrArg Fin.val h1
        · have h1' : (σ 1).val ≠ 1 := fun h ↦ h1 (Fin.ext h)
          have := (σ 1).isLt
          change (σ 1).val = 0
          omega
    subst hswap
    simp only [hσ, ↓reduceIte, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
      one_ne_zero, Fintype.sum_prod_type, Fintype.sum_bool, trace_sq_bool_matrix]
    ring

/-- Proposition 1, Part 2 (`prop:partition:function:calculation:example:1`, Appendix A):
$$Z_{\mathrm{B}, 2}(\mathcal{N})
= \sqrt{\frac{1}{2} \bigl(\mathrm{Tr}(\mathbf{T}_{f_1})\bigr)^2
  + \frac{1}{2} \mathrm{Tr}\bigl((\mathbf{T}_{f_1})^2\bigr)}
= \sqrt{\lambda_1^2 + \lambda_1 \lambda_2 + \lambda_2^2}.$$ -/
theorem singleCycle_degreeTwoBethePartitionSum {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    (singleCycleNFG T).degreeMBethePartitionSum 2 =
      Real.sqrt ((1 / 2 : ℝ) * (Matrix.trace T) ^ 2 + (1 / 2 : ℝ) * Matrix.trace (T ^ 2)) ∧
    (singleCycleNFG T).degreeMBethePartitionSum 2 =
      Real.sqrt (perronEigenvalue T ^ 2 + perronEigenvalue T * secondEigenvalue T +
        secondEigenvalue T ^ 2) := by
  have hcard : Fintype.card (NormalFactorGraph.CoverPermutation Unit 2) = 2 := by
    simp [Fintype.card_perm]
  have hperm2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : σ 0 = 0
    · left
      ext i
      fin_cases i
      · exact congrArg Fin.val h0
      · have h1 : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
        have h1' : (σ 1).val ≠ 0 := fun h ↦ h1 (Fin.ext h)
        have := (σ 1).isLt
        change (σ 1).val = 1
        omega
    · right
      have h0' : (σ 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have := (σ 0).isLt
      have h0_eq : σ 0 = 1 := Fin.ext (by change (σ 0).val = 1; omega)
      ext i
      fin_cases i
      · exact congrArg Fin.val h0_eq
      · have h1 : σ 1 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0_eq.symm)) (by decide)
        have h1' : (σ 1).val ≠ 1 := fun h ↦ h1 (Fin.ext h)
        have := (σ 1).isLt
        change (σ 1).val = 0
        omega
  let ePerm : Equiv.Perm (Fin 2) ≃ NormalFactorGraph.CoverPermutation Unit 2 :=
    (Equiv.funUnique Unit (Equiv.Perm (Fin 2))).symm
  have hsum : (∑ π : NormalFactorGraph.CoverPermutation Unit 2,
      ((singleCycleNFG T).graphCover 2 π).partitionSum) =
      (Matrix.trace T) ^ 2 + Matrix.trace (T ^ 2) := by
    rw [← Fintype.sum_equiv ePerm
      (fun σ ↦ ((singleCycleNFG T).graphCover 2 (fun _ ↦ σ)).partitionSum)
      (fun π ↦ ((singleCycleNFG T).graphCover 2 π).partitionSum)
      (fun _ ↦ rfl)]
    rw [hperm2, Finset.sum_pair (by decide)]
    rw [singleCycle_cover2_partitionSum T 1, singleCycle_cover2_partitionSum T (Equiv.swap 0 1)]
    simp
  have hform1 : (singleCycleNFG T).degreeMBethePartitionSum 2 =
      Real.sqrt ((1 / 2 : ℝ) * (Matrix.trace T) ^ 2 + (1 / 2 : ℝ) * Matrix.trace (T ^ 2)) := by
    simp only [NormalFactorGraph.degreeMBethePartitionSum, hcard, hsum, Nat.cast_ofNat,
      ← Real.sqrt_eq_rpow]
    congr 1
    ring
  have htr2 : Matrix.trace (T ^ 2) =
      perronEigenvalue T ^ 2 + secondEigenvalue T ^ 2 := by
    have htr : Matrix.trace T = perronEigenvalue T + secondEigenvalue T :=
      (perronEigenvalue_add_secondEigenvalue T).symm
    have hdet : Matrix.det T = perronEigenvalue T * secondEigenvalue T :=
      (perronEigenvalue_mul_secondEigenvalue hT).symm
    have hid : Matrix.trace (T ^ 2) = (Matrix.trace T) ^ 2 - 2 * Matrix.det T := by
      rw [trace_sq_bool_matrix, trace_bool_matrix, det_bool_matrix]
      ring
    rw [hid, htr, hdet]
    ring
  refine ⟨hform1, ?_⟩
  rw [hform1, ← perronEigenvalue_add_secondEigenvalue, htr2]
  congr 1
  ring

/-- Perron-Frobenius stationary SPA messages on `singleCycleNFG T` (Appendix A):
the clockwise message (`true` endpoint) uses the normalized right Perron eigenvector of `T`,
and the counter-clockwise message (`false` endpoint) uses the normalized left Perron
eigenvector of `T`. -/
noncomputable def singleCyclePerronMessage (T : Matrix Bool Bool ℝ) :
    NormalFactorGraph.SPAMessage Unit Bool where
  msg
    | (), false, a =>
      let l0 := T true false
      let l1 := perronEigenvalue T - T false false
      (if a then l1 else l0) / (l0 + l1)
    | (), true, a =>
      let r0 := T false true
      let r1 := perronEigenvalue T - T false false
      (if a then r1 else r0) / (r0 + r1)

private theorem perronEigenvalue_sub_diag_pos {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    0 < perronEigenvalue T - T false false := by
  have h01 : 0 < T false true := hT false true
  have h10 : 0 < T true false := hT true false
  have hdiscr : (T false false - T true true) ^ 2 < charDiscr T := by
    unfold charDiscr
    linarith [mul_pos h01 h10]
  have hsqrt : |T false false - T true true| < Real.sqrt (charDiscr T) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdiscr
  have hle : T false false - T true true ≤ |T false false - T true true| := le_abs_self _
  unfold perronEigenvalue
  linarith

private theorem perronEigenvalue_char_eq {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    (perronEigenvalue T - T false false) * (perronEigenvalue T - T true true) =
      T false true * T true false := by
  have hd : 0 ≤ charDiscr T := (charDiscr_pos hT).le
  simp only [perronEigenvalue]
  calc
    ((T false false + T true true + Real.sqrt (charDiscr T)) / 2 - T false false) *
        ((T false false + T true true + Real.sqrt (charDiscr T)) / 2 - T true true) =
      (Real.sqrt (charDiscr T) ^ 2 - (T false false - T true true) ^ 2) / 4 := by ring
    _ = (charDiscr T - (T false false - T true true) ^ 2) / 4 := by rw [Real.sq_sqrt hd]
    _ = T false true * T true false := by
      simp only [charDiscr]
      ring

private theorem sum_fin2_bool (g : (Fin 2 → Bool) → ℝ) :
    (∑ x : Fin 2 → Bool, g x) =
      g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p ↦ g ![p.1, p.2]) (fun x ↦ by congr 1; exact (e.left_inv x).symm)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- The Perron eigenvector messages in Appendix A satisfy the stationary SPA fixed-point
equations on `singleCycleNFG T`. -/
theorem singleCycle_perronMessage_isSPAFixedPoint {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    (singleCycleNFG T).IsSPAFixedPoint (singleCyclePerronMessage T) := by
  have h01 : 0 < T false true := hT false true
  have h10 : 0 < T true false := hT true false
  have hr1 : 0 < perronEigenvalue T - T false false := perronEigenvalue_sub_diag_pos hT
  have hlam : 0 < perronEigenvalue T := perronEigenvalue_pos hT
  have hchar : (perronEigenvalue T - T false false) * (perronEigenvalue T - T true true) =
      T false true * T true false := perronEigenvalue_char_eq hT
  have hLsum : 0 < T true false + (perronEigenvalue T - T false false) := by linarith
  have hRsum : 0 < T false true + (perronEigenvalue T - T false false) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨⟩ b a
    cases b <;> cases a <;>
      simp only [singleCyclePerronMessage, ↓reduceIte, Bool.false_eq_true] <;> positivity
  · intro ⟨⟩ b
    cases b <;>
    · simp only [singleCyclePerronMessage, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      field_simp [hLsum.ne', hRsum.ne']
      ring
  · intro ⟨⟩ b
    cases b
    · -- Outgoing message at `false` endpoint comes from port `1` (`true`), receiving `msg () false`
      have hZ : (∑ x : Fin 2 → Bool,
          T (x 0) (x 1) * (singleCyclePerronMessage T).msg () false (x 0)) =
          perronEigenvalue T := by
        rw [sum_fin2_bool]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, singleCyclePerronMessage,
          ↓reduceIte, Bool.false_eq_true]
        field_simp [hLsum.ne']
        nlinarith [hchar]
      have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      have hZ_eq : (∑ x : Fin 2 → Bool,
          T (x 0) (x 1) * ∏ j ∈ Finset.univ.erase (1 : Fin 2),
            (singleCyclePerronMessage T).msg () false (x j)) =
          perronEigenvalue T := by
        simp_rw [herase1, Finset.prod_singleton]
        exact hZ
      refine ⟨?_, fun a ↦ ?_⟩
      · change (∑ x : Fin 2 → Bool,
          T (x 0) (x 1) * ∏ j ∈ Finset.univ.erase (1 : Fin 2),
            (singleCyclePerronMessage T).msg () false (x j)) ≠ 0
        rw [hZ_eq]
        exact hlam.ne'
      · change (singleCyclePerronMessage T).msg () false a =
          (∑ x : Fin 2 → Bool,
            if x 1 = a then
              T (x 0) (x 1) * ∏ j ∈ Finset.univ.erase (1 : Fin 2),
                (singleCyclePerronMessage T).msg () false (x j)
            else 0) /
          (∑ x : Fin 2 → Bool,
            T (x 0) (x 1) * ∏ j ∈ Finset.univ.erase (1 : Fin 2),
              (singleCyclePerronMessage T).msg () false (x j))
        rw [hZ_eq]
        simp_rw [herase1, Finset.prod_singleton]
        rw [sum_fin2_bool]
        cases a <;>
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, singleCyclePerronMessage,
            ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
          field_simp [hLsum.ne', hlam.ne']
          nlinarith [hchar]
    · -- Outgoing message at `true` endpoint comes from port `0` (`false`), receiving `msg () true`
      have hZ : (∑ x : Fin 2 → Bool,
          T (x 0) (x 1) * (singleCyclePerronMessage T).msg () true (x 1)) =
          perronEigenvalue T := by
        rw [sum_fin2_bool]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, singleCyclePerronMessage,
          ↓reduceIte, Bool.false_eq_true]
        field_simp [hRsum.ne']
        nlinarith [hchar]
      have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      have hZ_eq : (∑ x : Fin 2 → Bool,
          T (x 0) (x 1) * ∏ j ∈ Finset.univ.erase (0 : Fin 2),
            (singleCyclePerronMessage T).msg () true (x j)) =
          perronEigenvalue T := by
        simp_rw [herase0, Finset.prod_singleton]
        exact hZ
      refine ⟨?_, fun a ↦ ?_⟩
      · change (∑ x : Fin 2 → Bool,
          T (x 0) (x 1) * ∏ j ∈ Finset.univ.erase (0 : Fin 2),
            (singleCyclePerronMessage T).msg () true (x j)) ≠ 0
        rw [hZ_eq]
        exact hlam.ne'
      · change (singleCyclePerronMessage T).msg () true a =
          (∑ x : Fin 2 → Bool,
            if x 0 = a then
              T (x 0) (x 1) * ∏ j ∈ Finset.univ.erase (0 : Fin 2),
                (singleCyclePerronMessage T).msg () true (x j)
            else 0) /
          (∑ x : Fin 2 → Bool,
            T (x 0) (x 1) * ∏ j ∈ Finset.univ.erase (0 : Fin 2),
              (singleCyclePerronMessage T).msg () true (x j))
        rw [hZ_eq]
        simp_rw [herase0, Finset.prod_singleton]
        rw [sum_fin2_bool]
        cases a <;>
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, singleCyclePerronMessage,
            ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
          field_simp [hRsum.ne', hlam.ne']
          nlinarith [hchar]

/-- Proposition 1, Part 3 (`prop:partition:function:calculation:example:1`, Appendix A):
evaluated at the Perron eigenvector SPA fixed-point messages,
$Z_{\mathrm{B}}(\mathcal{N}) = \lambda_1$. -/
theorem singleCycle_spaBethePartitionSum {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    (singleCycleNFG T).spaBethePartitionSum (singleCyclePerronMessage T) =
      perronEigenvalue T := by
  have h01 : 0 < T false true := hT false true
  have h10 : 0 < T true false := hT true false
  have hr1 : 0 < perronEigenvalue T - T false false := perronEigenvalue_sub_diag_pos hT
  have hchar : (perronEigenvalue T - T false false) * (perronEigenvalue T - T true true) =
      T false true * T true false := perronEigenvalue_char_eq hT
  have hLsum : 0 < T true false + (perronEigenvalue T - T false false) := by linarith
  have hRsum : 0 < T false true + (perronEigenvalue T - T false false) := by linarith
  have hedge_pos : 0 < T true false * T false true +
      (perronEigenvalue T - T false false) * (perronEigenvalue T - T false false) := by
    positivity
  dsimp only [NormalFactorGraph.spaBethePartitionSum, NormalFactorGraph.nodePartitionSum,
    NormalFactorGraph.edgePartitionSum, singleCycleNFG, singleCyclePortEquiv, Equiv.coe_fn_mk]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton,
    Fin.prod_univ_two, Fintype.sum_bool]
  rw [sum_fin2_bool]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, singleCyclePerronMessage,
    ↓reduceIte, Bool.false_eq_true]
  field_simp [hLsum.ne', hRsum.ne', hedge_pos.ne']
  nlinarith [hchar]

/-- Section IV ratio formula: for $\xi = \lambda_2 / \lambda_1$,
$$\rho(\mathcal{N}) = \frac{\lambda_1^2 + \lambda_1 \lambda_2}{\lambda_1^2 + \lambda_1 \lambda_2 +
\lambda_2^2} = 1 - \frac{\xi^2}{1 + \xi + \xi^2}.$$ -/
theorem singleCycle_betheRatio {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    let lam1 := perronEigenvalue T
    let lam2 := secondEigenvalue T
    let xi := lam2 / lam1
    (singleCycleNFG T).betheRatio (singleCycleNFG T |>.spaBethePartitionSum
      (singleCyclePerronMessage T)) =
      (lam1 ^ 2 + lam1 * lam2) / (lam1 ^ 2 + lam1 * lam2 + lam2 ^ 2) ∧
    (singleCycleNFG T).betheRatio (singleCycleNFG T |>.spaBethePartitionSum
      (singleCyclePerronMessage T)) =
      1 - xi ^ 2 / (1 + xi + xi ^ 2) := by
  intro lam1 lam2 xi
  have hlam1 : 0 < lam1 := perronEigenvalue_pos hT
  have habs : |lam2| < lam1 := perronEigenvalue_gt_abs_secondEigenvalue hT
  have hquad_pos : 0 < lam1 ^ 2 + lam1 * lam2 + lam2 ^ 2 := by
    have h1 : -lam1 < lam2 := (abs_lt.mp habs).1
    nlinarith
  have hxi_denom : 1 + xi + xi ^ 2 ≠ 0 := by
    have : 1 + xi + xi ^ 2 = (lam1 ^ 2 + lam1 * lam2 + lam2 ^ 2) / lam1 ^ 2 := by
      simp only [xi]
      field_simp [hlam1.ne']
    rw [this]
    exact div_ne_zero hquad_pos.ne' (pow_ne_zero 2 hlam1.ne')
  have hZ := (singleCycle_partitionSum T).2
  have hZB2 := (singleCycle_degreeTwoBethePartitionSum hT).2
  have hZB := singleCycle_spaBethePartitionSum hT
  have hsq : ((singleCycleNFG T).degreeMBethePartitionSum 2) ^ 2 =
      lam1 ^ 2 + lam1 * lam2 + lam2 ^ 2 := by
    rw [hZB2, Real.sq_sqrt hquad_pos.le]
  have hfirst : (singleCycleNFG T).betheRatio
      ((singleCycleNFG T).spaBethePartitionSum (singleCyclePerronMessage T)) =
      (lam1 ^ 2 + lam1 * lam2) / (lam1 ^ 2 + lam1 * lam2 + lam2 ^ 2) := by
    simp only [NormalFactorGraph.betheRatio, hZ, hZB, hsq]
    congr 1
    ring
  refine ⟨hfirst, ?_⟩
  rw [hfirst, eq_sub_iff_add_eq, div_add_div _ _ hquad_pos.ne' hxi_denom,
    div_eq_one_iff_eq (mul_ne_zero hquad_pos.ne' hxi_denom)]
  dsimp only [xi]
  field_simp [hlam1.ne']

/-- Fourth-order Taylor expansion and remainder bound from Section IV:
for $\xi = \lambda_2 / \lambda_1$ with $|\xi + \xi^2| < 1$,
$$\rho(\mathcal{N}) = 1 - \xi^2 + \xi^3 - \frac{\xi^5}{1 + \xi + \xi^2},
\qquad \left|\rho(\mathcal{N}) - (1 - \xi^2 + \xi^3)\right|
\le \frac{|\xi|^4}{1 - |\xi + \xi^2|}.$$ -/
theorem singleCycle_betheRatio_taylor {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T)
    (hsmall : |secondEigenvalue T / perronEigenvalue T +
      (secondEigenvalue T / perronEigenvalue T) ^ 2| < 1) :
    let xi := secondEigenvalue T / perronEigenvalue T
    let rho := (singleCycleNFG T).betheRatio
      ((singleCycleNFG T).spaBethePartitionSum (singleCyclePerronMessage T))
    rho = 1 - xi ^ 2 + xi ^ 3 - xi ^ 5 / (1 + xi + xi ^ 2) ∧
    |rho - (1 - xi ^ 2 + xi ^ 3)| ≤ |xi| ^ 4 / (1 - |xi + xi ^ 2|) := by
  intro xi rho
  have hlam1 : 0 < perronEigenvalue T := perronEigenvalue_pos hT
  have habs : |secondEigenvalue T| < perronEigenvalue T :=
    perronEigenvalue_gt_abs_secondEigenvalue hT
  have hxi_lt : |xi| < 1 := by
    simp only [xi, abs_div, abs_of_pos hlam1]
    exact (div_lt_one hlam1).mpr habs
  have hdenom_pos : 0 < 1 + xi + xi ^ 2 := by
    have : 1 + xi + xi ^ 2 = 1 + (xi + xi ^ 2) := by ring
    linarith [(abs_lt.mp hsmall).1]
  have hrho := (singleCycle_betheRatio hT).2
  have hexact : rho = 1 - xi ^ 2 + xi ^ 3 - xi ^ 5 / (1 + xi + xi ^ 2) := by
    change (singleCycleNFG T).betheRatio _ = _
    rw [hrho]
    have h1 : 1 - xi ^ 2 / (1 + xi + xi ^ 2) = (1 + xi) / (1 + xi + xi ^ 2) := by
      rw [one_sub_div hdenom_pos.ne']
      congr 1
      ring
    have h2 : (1 - xi ^ 2 + xi ^ 3) - xi ^ 5 / (1 + xi + xi ^ 2) =
        (1 + xi) / (1 + xi + xi ^ 2) := by
      rw [sub_div' hdenom_pos.ne']
      congr 1
      ring
    rw [h1, h2]
  refine ⟨hexact, ?_⟩
  have hdiff : rho - (1 - xi ^ 2 + xi ^ 3) = -(xi ^ 5 / (1 + xi + xi ^ 2)) := by
    linarith
  rw [hdiff, abs_neg, abs_div, abs_pow, abs_of_pos hdenom_pos]
  have hxi5 : |xi| ^ 5 ≤ |xi| ^ 4 := by
    calc |xi| ^ 5 = |xi| ^ 4 * |xi| := by ring
      _ ≤ |xi| ^ 4 * 1 := mul_le_mul_of_nonneg_left hxi_lt.le (by positivity)
      _ = |xi| ^ 4 := mul_one _
  have hden_ge : 1 - |xi + xi ^ 2| ≤ 1 + xi + xi ^ 2 := by
    have : 1 + xi + xi ^ 2 = 1 + (xi + xi ^ 2) := by ring
    linarith [neg_abs_le (xi + xi ^ 2)]
  have hden_sub_pos : 0 < 1 - |xi + xi ^ 2| := by linarith
  calc
    |xi| ^ 5 / (1 + xi + xi ^ 2) ≤ |xi| ^ 4 / (1 + xi + xi ^ 2) := by
      gcongr
    _ ≤ |xi| ^ 4 / (1 - |xi + xi ^ 2|) := by
      exact div_le_div_of_nonneg_left (by positivity) hden_sub_pos hden_ge

/-- Symmetric $2 \times 2$ transfer matrix
$\mathbf{T}_{f_1} = \bigl(\begin{smallmatrix} 1 & \theta \\ \theta & 1 \end{smallmatrix}\bigr)$
from the log-supermodular special case at the end of Section IV. -/
def isingSingleCycleMatrix (θ : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun a b ↦ if a = b then 1 else θ

theorem isingSingleCycle_isEntrywisePos {θ : ℝ} (hθ : 0 < θ) :
    IsEntrywisePos (isingSingleCycleMatrix θ) := by
  intro i j
  cases i <;> cases j <;> simp [isingSingleCycleMatrix, hθ]

/-- Log-supermodularity of the binary potential $f_1(a, b) = \mathbf{T}_{f_1}(a, b)$ on
$\{0, 1\}^2$ for $0 < \theta \le 1$:
$f_1(\mathbf{a} \vee \mathbf{b}) f_1(\mathbf{a} \wedge \mathbf{b}) \ge f_1(\mathbf{a})
f_1(\mathbf{b})$. -/
theorem isingSingleCycle_logSupermodular {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (a1 a2 b1 b2 : Bool) :
    isingSingleCycleMatrix θ (a1 || b1) (a2 || b2) *
      isingSingleCycleMatrix θ (a1 && b1) (a2 && b2) ≥
      isingSingleCycleMatrix θ a1 a2 * isingSingleCycleMatrix θ b1 b2 := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp only [isingSingleCycleMatrix, Matrix.of_apply, Bool.false_or, Bool.true_or,
      Bool.false_and, Bool.true_and, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      mul_one, one_mul, ge_iff_le]
  all_goals nlinarith

/-- Log-supermodularity of the symmetric binary potential
$(a, b) \mapsto \mathbf{T}_{f_1}(a, b)$ on `Bool × Bool` for $0 < \theta \le 1$, expressed via
`ProbabilityTheory.IsLogSupermodular`. -/
theorem isingSingleCycle_isLogSupermodular {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ProbabilityTheory.IsLogSupermodular
      (fun p : Bool × Bool ↦ isingSingleCycleMatrix θ p.1 p.2) := by
  rw [ProbabilityTheory.isLogSupermodular_iff]
  refine ⟨fun p ↦ (isingSingleCycle_isEntrywisePos hθ0 p.1 p.2).le, fun x y ↦ ?_⟩
  have hsup : ∀ a b : Bool, a ⊔ b = (a || b) := by decide
  have hinf : ∀ a b : Bool, a ⊓ b = (a && b) := by decide
  simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, hsup, hinf]
  exact isingSingleCycle_logSupermodular hθ0 hθ1 x.1 x.2 y.1 y.2

private theorem isingSingleCycle_betheRatio_of_pos {θ : ℝ} (hθ0 : 0 < θ) :
    perronEigenvalue (isingSingleCycleMatrix θ) = 1 + θ ∧
    secondEigenvalue (isingSingleCycleMatrix θ) = 1 - θ ∧
    (singleCycleNFG (isingSingleCycleMatrix θ)).betheRatio
      ((singleCycleNFG (isingSingleCycleMatrix θ)).spaBethePartitionSum
        (singleCyclePerronMessage (isingSingleCycleMatrix θ))) =
      2 * (1 + θ) / (3 + θ ^ 2) := by
  have hdiscr : charDiscr (isingSingleCycleMatrix θ) = (2 * θ) ^ 2 := by
    simp only [charDiscr, isingSingleCycleMatrix, Matrix.of_apply, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false]
    ring
  have hsqrt : Real.sqrt (charDiscr (isingSingleCycleMatrix θ)) = 2 * θ := by
    rw [hdiscr, Real.sqrt_sq (by linarith)]
  have hlam1 : perronEigenvalue (isingSingleCycleMatrix θ) = 1 + θ := by
    unfold perronEigenvalue
    rw [hsqrt]
    simp only [isingSingleCycleMatrix, Matrix.of_apply, ↓reduceIte]
    ring
  have hlam2 : secondEigenvalue (isingSingleCycleMatrix θ) = 1 - θ := by
    unfold secondEigenvalue
    rw [hsqrt]
    simp only [isingSingleCycleMatrix, Matrix.of_apply, ↓reduceIte]
    ring
  have hpos := isingSingleCycle_isEntrywisePos hθ0
  have hrho0 := (singleCycle_betheRatio hpos).1
  have hdenom : 3 + θ ^ 2 ≠ 0 := by positivity
  have hrho : (singleCycleNFG (isingSingleCycleMatrix θ)).betheRatio
      ((singleCycleNFG (isingSingleCycleMatrix θ)).spaBethePartitionSum
        (singleCyclePerronMessage (isingSingleCycleMatrix θ))) =
      2 * (1 + θ) / (3 + θ ^ 2) := by
    rw [hrho0, hlam1, hlam2, div_eq_div_iff (by nlinarith [sq_nonneg θ]) hdenom]
    ring
  exact ⟨hlam1, hlam2, hrho⟩

/-- Eigenvalues and ratio $\rho(\mathcal{N})$ for the symmetric log-supermodular single-cycle
model with $\mathbf{T}_{f_1} = \bigl(\begin{smallmatrix} 1 & \theta \\ \theta & 1
\end{smallmatrix}\bigr)$ ($0 < \theta \le 1$):
$\lambda_1 = 1 + \theta$, $\lambda_2 = 1 - \theta$, $\xi = \frac{1 - \theta}{1 + \theta}$, and
$$\rho(\mathcal{N}) = \frac{2(1 + \theta)}{3 + \theta^2} \in (2/3, 1].$$ -/
theorem isingSingleCycle_betheRatio {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    perronEigenvalue (isingSingleCycleMatrix θ) = 1 + θ ∧
    secondEigenvalue (isingSingleCycleMatrix θ) = 1 - θ ∧
    (singleCycleNFG (isingSingleCycleMatrix θ)).betheRatio
      ((singleCycleNFG (isingSingleCycleMatrix θ)).spaBethePartitionSum
        (singleCyclePerronMessage (isingSingleCycleMatrix θ))) =
      2 * (1 + θ) / (3 + θ ^ 2) ∧
    (2 / 3 : ℝ) < (singleCycleNFG (isingSingleCycleMatrix θ)).betheRatio
      ((singleCycleNFG (isingSingleCycleMatrix θ)).spaBethePartitionSum
        (singleCyclePerronMessage (isingSingleCycleMatrix θ))) ∧
    (singleCycleNFG (isingSingleCycleMatrix θ)).betheRatio
      ((singleCycleNFG (isingSingleCycleMatrix θ)).spaBethePartitionSum
        (singleCyclePerronMessage (isingSingleCycleMatrix θ))) ≤ 1 := by
  obtain ⟨hlam1, hlam2, hrho⟩ := isingSingleCycle_betheRatio_of_pos hθ0
  refine ⟨hlam1, hlam2, hrho, ?_, ?_⟩
  · rw [hrho, div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_nonneg θ]
  · rw [hrho, div_le_one (by positivity)]
    nlinarith [sq_nonneg (1 - θ)]

/-- Eigenvalue ratio $\xi = \lambda_2 / \lambda_1 = (1 - \theta) / (1 + \theta)$ and boundary
limits $\lim_{\theta \to 1} \rho(\mathcal{N}) = 1$ and
$\lim_{\theta \to 0^+} \rho(\mathcal{N}) = 2/3$ for the symmetric single-cycle model
(Section IV). -/
theorem isingSingleCycle_xi_and_limits :
    (∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
      secondEigenvalue (isingSingleCycleMatrix θ) / perronEigenvalue (isingSingleCycleMatrix θ) =
        (1 - θ) / (1 + θ)) ∧
    Filter.Tendsto
      (fun θ : ℝ ↦ (singleCycleNFG (isingSingleCycleMatrix θ)).betheRatio
        ((singleCycleNFG (isingSingleCycleMatrix θ)).spaBethePartitionSum
          (singleCyclePerronMessage (isingSingleCycleMatrix θ))))
      (nhds 1) (nhds 1) ∧
    Filter.Tendsto
      (fun θ : ℝ ↦ (singleCycleNFG (isingSingleCycleMatrix θ)).betheRatio
        ((singleCycleNFG (isingSingleCycleMatrix θ)).spaBethePartitionSum
          (singleCyclePerronMessage (isingSingleCycleMatrix θ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3)) := by
  have hev : ∀ {θ : ℝ}, 0 < θ →
      (singleCycleNFG (isingSingleCycleMatrix θ)).betheRatio
        ((singleCycleNFG (isingSingleCycleMatrix θ)).spaBethePartitionSum
          (singleCyclePerronMessage (isingSingleCycleMatrix θ))) =
      2 * (1 + θ) / (3 + θ ^ 2) :=
    fun hθ ↦ (isingSingleCycle_betheRatio_of_pos hθ).2.2
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ0 _
    obtain ⟨hlam1, hlam2, _⟩ := isingSingleCycle_betheRatio_of_pos hθ0
    rw [hlam1, hlam2]
  · have hcont : ContinuousAt (fun θ : ℝ ↦ 2 * (1 + θ) / (3 + θ ^ 2)) 1 := by
      fun_prop (disch := norm_num)
    have hlim : Filter.Tendsto (fun θ : ℝ ↦ 2 * (1 + θ) / (3 + θ ^ 2)) (nhds 1) (nhds 1) := by
      convert hcont.tendsto using 2
      norm_num
    refine hlim.congr' ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with θ hθ
    exact (hev hθ).symm
  · have hcont : ContinuousAt (fun θ : ℝ ↦ 2 * (1 + θ) / (3 + θ ^ 2)) 0 := by
      fun_prop (disch := norm_num)
    have hlim : Filter.Tendsto (fun θ : ℝ ↦ 2 * (1 + θ) / (3 + θ ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3)) := by
      convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
      norm_num
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact (hev hθ).symm

/-- Boundary limits $\lim_{\theta \to 1} \xi(\theta) = 0$ and
$\lim_{\theta \to 0^+} \xi(\theta) = 1$ for the eigenvalue ratio
$\xi(\theta) = \lambda_2(\theta) / \lambda_1(\theta)$ in the symmetric single-cycle model
(Section IV). -/
theorem isingSingleCycle_xi_tendsto :
    Filter.Tendsto
      (fun θ : ℝ ↦
        secondEigenvalue (isingSingleCycleMatrix θ) / perronEigenvalue (isingSingleCycleMatrix θ))
      (nhds 1) (nhds 0) ∧
    Filter.Tendsto
      (fun θ : ℝ ↦
        secondEigenvalue (isingSingleCycleMatrix θ) / perronEigenvalue (isingSingleCycleMatrix θ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hev : ∀ {θ : ℝ}, 0 < θ →
      secondEigenvalue (isingSingleCycleMatrix θ) / perronEigenvalue (isingSingleCycleMatrix θ) =
        (1 - θ) / (1 + θ) := by
    intro θ hθ
    obtain ⟨hlam1, hlam2, _⟩ := isingSingleCycle_betheRatio_of_pos hθ
    rw [hlam1, hlam2]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousAt (fun θ : ℝ ↦ (1 - θ) / (1 + θ)) 1 := by
      fun_prop (disch := norm_num)
    have hlim : Filter.Tendsto (fun θ : ℝ ↦ (1 - θ) / (1 + θ)) (nhds 1) (nhds 0) := by
      convert hcont.tendsto using 2
      norm_num
    refine hlim.congr' ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with θ hθ
    exact (hev hθ).symm
  · have hcont : ContinuousAt (fun θ : ℝ ↦ (1 - θ) / (1 + θ)) 0 := by
      fun_prop (disch := norm_num)
    have hlim : Filter.Tendsto (fun θ : ℝ ↦ (1 - θ) / (1 + θ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
      norm_num
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact (hev hθ).symm

end SingleCycleModel

end Papers.arxiv_2509_19910
