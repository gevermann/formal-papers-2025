module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunghyun Lee, "Multispecies totally
   asymmetric simple exclusion process with long-range swap", arXiv:2509.00830 (v1),
   https://arxiv.org/abs/2509.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00830.Scattering
public import TauCeti.GroupTheory.Perm.Coxeter
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Yang–Baxter Integrability, Multi-Particle Scattering, and Bethe Ansatz

This module formalizes the Yang–Baxter relations, multi-particle scattering matrices
$\mathbf{A}_\sigma$, and Bethe ansatz solution of Eunghyun Lee, *Multispecies totally asymmetric
simple exclusion process with long-range swap* (`arXiv:2509.00830v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2509_00830.matT_comm_of_disjoint`, `Papers.arxiv_2509_00830.matT_mul_self_swap`,
  `Papers.arxiv_2509_00830.matT_ybe`, `Papers.arxiv_2509_00830.matT_ybe_alt`,
  `Papers.arxiv_2509_00830.matR_ybe`: relations `(C1)`, `(C2)`, and the Yang–Baxter equation
  `(C3)`.
* `Papers.arxiv_2509_00830.wordScatter`, `Papers.arxiv_2509_00830.scatterA`,
  `Papers.arxiv_2509_00830.wordScatter_eq_scatterA`,
  `Papers.arxiv_2509_00830.scatterA_mul_transposition`,
  `Papers.arxiv_2509_00830.scatterA_mulVec_ket`: multi-particle scattering matrices
  $\mathbf{A}_\sigma$ constructed via `CoxeterSystem.lift` on `TauCeti.permCoxeterSystem`,
  independence of transposition decomposition, and closed-form ket action over
  `Finset.univ.inversions σ`.
* `Papers.arxiv_2509_00830.betheEps`, `Papers.arxiv_2509_00830.betheAnsatz`,
  `Papers.arxiv_2509_00830.betheAnsatz_hasDerivAt`,
  `Papers.arxiv_2509_00830.betheAnsatz_boundary`: Bethe ansatz solution $\mathbf{U}(X; t)$,
  free-evolution differential equation, and boundary conditions for all adjacent pairs.

## Source correspondence

* Proposition `\label{221am818}` and equations `\eqref{157pm610}`, `\eqref{232pm618}`,
  `\eqref{eq:YB-again}`
  (`Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:1776-1825`):
  `matT_comm_of_disjoint`, `matT_mul_self_swap`, `matT_ybe`, `matT_ybe_alt`, `matR_ybe`,
  `wordScatter`, `scatterA`, `wordScatter_eq_scatterA`, `scatterA_mul_transposition`,
  `scatterA_mulVec_ket`.
* Proposition `\label{1230am831}` and equation `\eqref{537pm817}`
  (`Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex`:
  lines 1763–1774, 1829–1858):
  `betheEps`, `betheAnsatz`, `betheAnsatz_hasDerivAt`, `betheAnsatz_boundary`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_00830

open Matrix BigOperators Finset TauCeti TauCeti.BraidGroup

/-! ### Yang–Baxter equation and multi-particle scattering matrices $\mathbf{A}_\sigma$ -/

private theorem transposition_i_strandSucc_j {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) :
    transposition i (strandSucc j) = strandSucc j := by
  have hne1 : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
  have hne2 : strandSucc i ≠ strandSucc j := by
    intro h
    exact hne1 (by
      have := congrArg Fin.val h
      rw [val_strandSucc, val_strandSucc] at this
      omega)
  rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hne1.symm hne2.symm]

private theorem transposition_j_strand_i {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) :
    transposition j (strand i) = strand i := by
  have hst : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hne1 : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
  rw [transposition_eq_swap, hst, Equiv.swap_apply_of_ne_of_ne (strand_ne_strandSucc i) hne1]

private theorem transposition_j_strandSucc_i {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) :
    transposition j (strandSucc i) = strandSucc j := by
  rw [← strand_eq_strandSucc_of_succ hij, transposition_apply_strand]

/-- Relation `(C1)` from Proposition `\label{221am818}`: scattering operators on disjoint adjacent
pairs commute. -/
theorem matT_comm_of_disjoint {n N : ℕ} {i j : Fin (n - 1)}
    (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) (ξβ ξα ξδ ξγ : ℂ) :
    matT n N i ξβ ξα * matT n N j ξδ ξγ = matT n N j ξδ ξγ * matT n N i ξβ ξα := by
  rw [matT_def, matT_def]
  exact twoSiteOp_comm_of_disjoint h _ _

/-- Relation `(C2)` from Proposition `\label{221am818}`: unitarity
$\mathbf{T}_{i,\beta\alpha} \mathbf{T}_{i,\alpha\beta} = \mathbb{I}$. -/
theorem matT_mul_self_swap {n N : ℕ} (i : Fin (n - 1)) {ξβ ξα : ℂ}
    (hα0 : ξα ≠ 0) (hβ0 : ξβ ≠ 0) (hα1 : ξα ≠ 1) (hβ1 : ξβ ≠ 1) :
    matT n N i ξβ ξα * matT n N i ξα ξβ = 1 := by
  apply matrix_ext_ket
  intro ν
  rw [← Matrix.mulVec_mulVec, matT_mulVec_ket, Matrix.mulVec_smul, matT_mulVec_ket, smul_smul,
    Matrix.one_mulVec]
  have hcomp : (ν ∘ transposition i) ∘ transposition i = ν := by
    funext k
    change ν ((transposition i * transposition i) k) = ν k
    rw [transposition_mul_self]
    rfl
  rw [hcomp, Function.comp_apply, Function.comp_apply, transposition_apply_strand,
    transposition_apply_strandSucc, scatterFactor_mul_swap hα0 hβ0 hα1 hβ1, one_smul]

private theorem word_braid_comp {n : ℕ} {α : Type*} (ν : Fin n → α)
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) :
    ((ν ∘ transposition i) ∘ transposition j) ∘ transposition i =
      ((ν ∘ transposition j) ∘ transposition i) ∘ transposition j := by
  funext k
  change ν ((transposition i * transposition j * transposition i) k) =
    ν ((transposition j * transposition i * transposition j) k)
  rw [transposition_braid (Or.inl hij)]

/-- Yang–Baxter equation `\eqref{eq:YB-again}` on adjacent indices `i, j` with `j = i + 1`:
$\mathbf{T}_{i,\gamma\beta}\mathbf{T}_{j,\gamma\alpha}\mathbf{T}_{i,\beta\alpha} =
\mathbf{T}_{j,\beta\alpha}\mathbf{T}_{i,\gamma\alpha}\mathbf{T}_{j,\gamma\beta}$. -/
theorem matT_ybe {n N : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) (ξγ ξβ ξα : ℂ) :
    matT n N i ξγ ξβ * matT n N j ξγ ξα * matT n N i ξβ ξα =
      matT n N j ξβ ξα * matT n N i ξγ ξα * matT n N j ξγ ξβ := by
  apply matrix_ext_ket; intro ν
  simp only [← Matrix.mulVec_mulVec, matT_mulVec_ket, Matrix.mulVec_smul, smul_smul]
  rw [word_braid_comp ν hij]
  congr 1
  simp only [Function.comp_apply, strand_eq_strandSucc_of_succ hij, transposition_apply_strand,
    transposition_apply_strandSucc, transposition_i_strandSucc_j hij,
    transposition_j_strand_i hij, transposition_j_strandSucc_i hij]
  ring

/-- Alternative `(C3)` ordering of the Yang–Baxter equation from the proof of Proposition
`\label{221am818}`:
$\mathbf{T}_{j,\gamma\beta}\mathbf{T}_{i,\gamma\alpha}\mathbf{T}_{j,\beta\alpha} =
\mathbf{T}_{i,\beta\alpha}\mathbf{T}_{j,\gamma\alpha}\mathbf{T}_{i,\gamma\beta}$. -/
theorem matT_ybe_alt {n N : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) (ξγ ξβ ξα : ℂ) :
    matT n N j ξγ ξβ * matT n N i ξγ ξα * matT n N j ξβ ξα =
      matT n N i ξβ ξα * matT n N j ξγ ξα * matT n N i ξγ ξβ := by
  apply matrix_ext_ket; intro ν
  simp only [← Matrix.mulVec_mulVec, matT_mulVec_ket, Matrix.mulVec_smul, smul_smul]
  rw [← word_braid_comp ν hij]
  congr 1
  simp only [Function.comp_apply, strand_eq_strandSucc_of_succ hij, transposition_apply_strand,
    transposition_apply_strandSucc, transposition_i_strandSucc_j hij,
    transposition_j_strand_i hij, transposition_j_strandSucc_i hij]
  ring

/-- Three-particle Yang–Baxter equation `\eqref{eq:YB-again}` on `Word 3 N`:
$(\mathbf{R}_{\gamma\beta} \otimes \mathbf{I})(\mathbf{I} \otimes \mathbf{R}_{\gamma\alpha})
(\mathbf{R}_{\beta\alpha} \otimes \mathbf{I}) =
(\mathbf{I} \otimes \mathbf{R}_{\beta\alpha})(\mathbf{R}_{\gamma\alpha} \otimes \mathbf{I})
(\mathbf{I} \otimes \mathbf{R}_{\gamma\beta})$. -/
theorem matR_ybe (N : ℕ) (ξγ ξβ ξα : ℂ) :
    matT 3 N ⟨0, by omega⟩ ξγ ξβ * matT 3 N ⟨1, by omega⟩ ξγ ξα *
        matT 3 N ⟨0, by omega⟩ ξβ ξα =
      matT 3 N ⟨1, by omega⟩ ξβ ξα * matT 3 N ⟨0, by omega⟩ ξγ ξα *
        matT 3 N ⟨1, by omega⟩ ξγ ξβ :=
  matT_ybe (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl ξγ ξβ ξα

/-- Product of two-particle scattering matrices `\eqref{232pm618}` along an adjacent-transposition
word `w = [i₁, ..., iₖ]` representing $\sigma = s_{i_1} \cdots s_{i_k}$. -/
noncomputable def wordScatter (n N : ℕ) :
    List (Fin (n - 1)) → (Fin n → ℂ) → Matrix (Word n N) (Word n N) ℂ
  | [], _ => 1
  | i :: w, ξ =>
      wordScatter n N w (ξ ∘ transposition i) * matT n N i (ξ (strandSucc i)) (ξ (strand i))

@[simp]
theorem wordScatter_nil (n N : ℕ) (ξ : Fin n → ℂ) : wordScatter n N [] ξ = 1 := by rfl

@[simp]
theorem wordScatter_cons (n N : ℕ) (i : Fin (n - 1)) (w : List (Fin (n - 1))) (ξ : Fin n → ℂ) :
    wordScatter n N (i :: w) ξ =
      wordScatter n N w (ξ ∘ transposition i) * matT n N i (ξ (strandSucc i)) (ξ (strand i)) := by
  rfl

/-- Appending an adjacent transposition $s_i$ to a word `w` with product $\tau$ multiplies on the
left by $\mathbf{T}_{i, \xi_{\tau(i+1)} \xi_{\tau(i)}}$, directly matching `\eqref{232pm618}`. -/
theorem wordScatter_concat (n N : ℕ) (w : List (Fin (n - 1))) (i : Fin (n - 1)) (ξ : Fin n → ℂ) :
    wordScatter n N (w.concat i) ξ =
      matT n N i (ξ ((permCoxeterSystem n).wordProd w (strandSucc i)))
        (ξ ((permCoxeterSystem n).wordProd w (strand i))) * wordScatter n N w ξ := by
  induction w generalizing ξ with
  | nil =>
      simp [CoxeterSystem.wordProd_nil]
  | cons j w ih =>
      simp only [List.concat_cons, wordScatter_cons, ih (ξ ∘ transposition j),
        CoxeterSystem.wordProd_cons, permCoxeterSystem_simple, Matrix.mul_assoc]
      rfl

/-! ### Coxeter cocycle construction of $\mathbf{A}_\sigma$ -/

private abbrev NonSing : Type := { z : ℂ // z ≠ 0 ∧ z ≠ 1 }

private structure ScatterCocycle (n N : ℕ) where
  perm : Equiv.Perm (Fin n)
  mat : (Fin n → NonSing) → Matrix (Word n N) (Word n N) ℂ

@[ext]
private theorem ScatterCocycle.ext {n N : ℕ} {a b : ScatterCocycle n N}
    (hp : a.perm = b.perm) (hm : a.mat = b.mat) : a = b := by
  cases a; cases b; cases hp; cases hm; rfl

private noncomputable instance instOneScatterCocycle (n N : ℕ) : One (ScatterCocycle n N) :=
  ⟨⟨1, fun _ ↦ 1⟩⟩

private noncomputable instance instMulScatterCocycle (n N : ℕ) : Mul (ScatterCocycle n N) :=
  ⟨fun a b ↦ ⟨a.perm * b.perm, fun ξ ↦ b.mat (ξ ∘ a.perm) * a.mat ξ⟩⟩

private theorem scatterCocycle_one_perm (n N : ℕ) :
    (1 : ScatterCocycle n N).perm = 1 := rfl

private theorem scatterCocycle_one_mat (n N : ℕ) (ξ : Fin n → NonSing) :
    (1 : ScatterCocycle n N).mat ξ = 1 := rfl

private theorem scatterCocycle_mul_perm {n N : ℕ} (a b : ScatterCocycle n N) :
    (a * b).perm = a.perm * b.perm := rfl

private theorem scatterCocycle_mul_mat {n N : ℕ} (a b : ScatterCocycle n N)
    (ξ : Fin n → NonSing) :
    (a * b).mat ξ = b.mat (ξ ∘ a.perm) * a.mat ξ := rfl

private noncomputable instance instMonoidScatterCocycle (n N : ℕ) :
    Monoid (ScatterCocycle n N) where
  mul_assoc a b c := by
    refine ScatterCocycle.ext ?_ (funext fun ξ ↦ ?_)
    · simp only [scatterCocycle_mul_perm, mul_assoc]
    · simp only [scatterCocycle_mul_mat, scatterCocycle_mul_perm, Matrix.mul_assoc]; rfl
  one_mul a := by
    refine ScatterCocycle.ext ?_ (funext fun ξ ↦ ?_)
    · simp only [scatterCocycle_mul_perm, scatterCocycle_one_perm, one_mul]
    · simp only [scatterCocycle_mul_mat, scatterCocycle_one_perm, scatterCocycle_one_mat,
        Matrix.mul_one]; rfl
  mul_one a := by
    refine ScatterCocycle.ext ?_ (funext fun ξ ↦ ?_)
    · simp only [scatterCocycle_mul_perm, scatterCocycle_one_perm, mul_one]
    · simp only [scatterCocycle_mul_mat, scatterCocycle_one_mat, Matrix.one_mul]

private noncomputable def scatterGen (n N : ℕ) (i : Fin (n - 1)) : ScatterCocycle n N :=
  ⟨transposition i, fun ξ ↦ matT n N i (ξ (strandSucc i)).1 (ξ (strand i)).1⟩

private theorem scatterGen_mul_self (n N : ℕ) (i : Fin (n - 1)) :
    scatterGen n N i * scatterGen n N i = 1 := by
  apply ScatterCocycle.ext (transposition_mul_self i)
  funext ξ
  change matT n N i ((ξ ∘ transposition i) (strandSucc i)).1
        ((ξ ∘ transposition i) (strand i)).1 *
      matT n N i (ξ (strandSucc i)).1 (ξ (strand i)).1 = 1
  simp only [Function.comp_apply, transposition_apply_strand, transposition_apply_strandSucc]
  exact matT_mul_self_swap i (ξ (strandSucc i)).2.1 (ξ (strand i)).2.1
    (ξ (strandSucc i)).2.2 (ξ (strand i)).2.2

private theorem scatterGen_comm (n N : ℕ) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    scatterGen n N i * scatterGen n N j = scatterGen n N j * scatterGen n N i := by
  have hdisj := nodup_strand_strandSucc_strand_strandSucc h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdisj
  rcases hdisj with ⟨⟨_, h13, h14⟩, ⟨h23, h24⟩, _⟩
  apply ScatterCocycle.ext (transposition_mul_transposition_comm h)
  funext ξ
  change matT n N j ((ξ ∘ transposition i) (strandSucc j)).1
        ((ξ ∘ transposition i) (strand j)).1 *
      matT n N i (ξ (strandSucc i)).1 (ξ (strand i)).1 =
    matT n N i ((ξ ∘ transposition j) (strandSucc i)).1
        ((ξ ∘ transposition j) (strand i)).1 *
      matT n N j (ξ (strandSucc j)).1 (ξ (strand j)).1
  simp only [Function.comp_apply, transposition_eq_swap,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm h14) (Ne.symm h24),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm h13) (Ne.symm h23),
    Equiv.swap_apply_of_ne_of_ne h23 h24,
    Equiv.swap_apply_of_ne_of_ne h13 h14]
  exact matT_comm_of_disjoint (Or.symm h) _ _ _ _

private theorem scatterGen_braid (n N : ℕ) {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) :
    scatterGen n N i * scatterGen n N j * scatterGen n N i =
      scatterGen n N j * scatterGen n N i * scatterGen n N j := by
  apply ScatterCocycle.ext (transposition_braid (Or.inl hij))
  funext ξ
  change matT n N i ((ξ ∘ (transposition i * transposition j)) (strandSucc i)).1
        ((ξ ∘ (transposition i * transposition j)) (strand i)).1 *
      (matT n N j ((ξ ∘ transposition i) (strandSucc j)).1
        ((ξ ∘ transposition i) (strand j)).1 *
        matT n N i (ξ (strandSucc i)).1 (ξ (strand i)).1) =
    matT n N j ((ξ ∘ (transposition j * transposition i)) (strandSucc j)).1
        ((ξ ∘ (transposition j * transposition i)) (strand j)).1 *
      (matT n N i ((ξ ∘ transposition j) (strandSucc i)).1
        ((ξ ∘ transposition j) (strand i)).1 *
        matT n N j (ξ (strandSucc j)).1 (ξ (strand j)).1)
  simp only [Function.comp_apply, Equiv.Perm.mul_apply, strand_eq_strandSucc_of_succ hij,
    transposition_apply_strand, transposition_apply_strandSucc, transposition_i_strandSucc_j hij,
    transposition_j_strand_i hij, transposition_j_strandSucc_i hij, ← Matrix.mul_assoc]
  exact matT_ybe hij (ξ (strandSucc j)).1 (ξ (strandSucc i)).1 (ξ (strand i)).1

private theorem isLiftable_scatterGen (n N : ℕ) :
    (CoxeterMatrix.A (n - 1)).IsLiftable (scatterGen n N) := by
  intro i j
  let a := scatterGen n N i
  let b := scatterGen n N j
  change (a * b) ^ (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = 1
  split_ifs with h1 h2
  · subst h1; rw [pow_one]; exact scatterGen_mul_self n N i
  · have hbr : a * b * a = b * a * b := by
      rcases h2 with h2 | h2
      · exact (scatterGen_braid n N h2).symm
      · exact scatterGen_braid n N h2
    have hsqa : a * a = 1 := scatterGen_mul_self n N i
    have hsqb : b * b = 1 := scatterGen_mul_self n N j
    calc (a * b) ^ 3 = (a * b * a) * (b * a * b) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (b * a * b) * (b * a * b) := by rw [hbr]
      _ = b * a * (b * b) * a * b := by simp only [mul_assoc]
      _ = b * (a * a) * b := by simp only [hsqb, mul_one, mul_assoc]
      _ = 1 := by rw [hsqa, mul_one, hsqb]
  · have hdisj : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by
      have hne : (i : ℕ) ≠ j := fun h ↦ h1 (Fin.ext h); omega
    have hcomm : a * b = b * a := scatterGen_comm n N hdisj
    calc (a * b) ^ 2 = a * (b * a) * b := by simp only [pow_two, mul_assoc]
      _ = a * (a * b) * b := by rw [hcomm]
      _ = (a * a) * (b * b) := by simp only [mul_assoc]
      _ = 1 := by rw [scatterGen_mul_self, scatterGen_mul_self, one_mul]

private noncomputable def scatterHom (n N : ℕ) : Equiv.Perm (Fin n) →* ScatterCocycle n N :=
  (permCoxeterSystem n).lift ⟨scatterGen n N, isLiftable_scatterGen n N⟩

private theorem scatterHom_perm (n N : ℕ) (σ : Equiv.Perm (Fin n)) :
    (scatterHom n N σ).perm = σ := by
  refine (permCoxeterSystem n).simple_induction_right
    (p := fun τ ↦ (scatterHom n N τ).perm = τ) σ ?_ ?_
  · rw [map_one]; rfl
  · intro τ i ih
    rw [map_mul, permCoxeterSystem_simple]
    change (scatterHom n N τ).perm * (scatterHom n N (transposition i)).perm = τ * transposition i
    rw [ih, ← permCoxeterSystem_simple, scatterHom, CoxeterSystem.lift_apply_simple]
    change τ * transposition i = τ * (permCoxeterSystem n).simple i
    rw [permCoxeterSystem_simple]

/-- Canonical multi-particle scattering matrix $\mathbf{A}_\sigma$ of Proposition
`\label{221am818}`, defined via the universal property of the symmetric-group Coxeter system. -/
noncomputable def scatterA (n N : ℕ) (σ : Equiv.Perm (Fin n)) (ξ : Fin n → ℂ) :
    Matrix (Word n N) (Word n N) ℂ := by
  classical
  exact if hξ : ∀ a, ξ a ≠ 0 ∧ ξ a ≠ 1 then
    (scatterHom n N σ).mat (fun a ↦ ⟨ξ a, hξ a⟩)
  else if σ = 1 then 1 else 0

@[simp]
theorem scatterA_one (n N : ℕ) (ξ : Fin n → ℂ) : scatterA n N 1 ξ = 1 := by
  rw [scatterA]
  split_ifs with hξ h1
  · rw [map_one]; rfl
  · rfl
  · exact absurd rfl h1

theorem scatterA_transposition (n N : ℕ) (i : Fin (n - 1)) {ξ : Fin n → ℂ}
    (hξ : ∀ a, ξ a ≠ 0 ∧ ξ a ≠ 1) :
    scatterA n N (transposition i) ξ = matT n N i (ξ (strandSucc i)) (ξ (strand i)) := by
  rw [scatterA]
  split_ifs
  rw [← permCoxeterSystem_simple, scatterHom, CoxeterSystem.lift_apply_simple]
  rfl

theorem scatterA_mul (n N : ℕ) (σ τ : Equiv.Perm (Fin n)) {ξ : Fin n → ℂ}
    (hξ : ∀ a, ξ a ≠ 0 ∧ ξ a ≠ 1) :
    scatterA n N (σ * τ) ξ = scatterA n N τ (ξ ∘ σ) * scatterA n N σ ξ := by
  have hξσ : ∀ a, (ξ ∘ σ) a ≠ 0 ∧ (ξ ∘ σ) a ≠ 1 := fun a ↦ hξ (σ a)
  simp only [scatterA]
  split_ifs
  rw [map_mul]
  change (scatterHom n N τ).mat ((fun a ↦ ⟨ξ a, hξ a⟩) ∘ (scatterHom n N σ).perm) *
      (scatterHom n N σ).mat (fun a ↦ ⟨ξ a, hξ a⟩) =
    (scatterHom n N τ).mat (fun a ↦ ⟨(ξ ∘ σ) a, hξσ a⟩) *
      (scatterHom n N σ).mat (fun a ↦ ⟨ξ a, hξ a⟩)
  rw [scatterHom_perm]
  rfl

/-- Right transposition cocycle law used in the proof of Proposition `\label{1230am831}`:
$\mathbf{A}_{\sigma T_i} = \mathbf{T}_{i, \xi_{\sigma(i+1)} \xi_{\sigma(i)}} \mathbf{A}_\sigma$. -/
theorem scatterA_mul_transposition (n N : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    {ξ : Fin n → ℂ} (hξ : ∀ a, ξ a ≠ 0 ∧ ξ a ≠ 1) :
    scatterA n N (σ * transposition i) ξ =
      matT n N i (ξ (σ (strandSucc i))) (ξ (σ (strand i))) * scatterA n N σ ξ := by
  rw [scatterA_mul n N σ (transposition i) hξ,
    scatterA_transposition n N i (ξ := ξ ∘ σ) (fun a ↦ hξ (σ a))]
  rfl

/-- Well-definedness of $\mathbf{A}_\sigma$ (Proposition `\label{221am818}`): for every
adjacent-transposition word `w`, the product `wordScatter n N w ξ` equals `scatterA` of its
permutation product. -/
theorem wordScatter_eq_scatterA (n N : ℕ) (w : List (Fin (n - 1))) {ξ : Fin n → ℂ}
    (hξ : ∀ a, ξ a ≠ 0 ∧ ξ a ≠ 1) :
    wordScatter n N w ξ = scatterA n N ((permCoxeterSystem n).wordProd w) ξ := by
  induction w generalizing ξ with
  | nil =>
      simp [CoxeterSystem.wordProd_nil]
  | cons i w ih =>
      rw [wordScatter_cons, ih (ξ := ξ ∘ transposition i) (fun a ↦ hξ (transposition i a)),
        CoxeterSystem.wordProd_cons, permCoxeterSystem_simple,
        scatterA_mul n N (transposition i) _ hξ, scatterA_transposition n N i hξ]

/-- Independence of transposition decomposition (Proposition `\label{221am818}`): any two words with
the same permutation product yield identical scattering matrices `\eqref{232pm618}`. -/
theorem wordScatter_eq_of_wordProd_eq (n N : ℕ) {w₁ w₂ : List (Fin (n - 1))}
    (hw : (permCoxeterSystem n).wordProd w₁ = (permCoxeterSystem n).wordProd w₂)
    {ξ : Fin n → ℂ} (hξ : ∀ a, ξ a ≠ 0 ∧ ξ a ≠ 1) :
    wordScatter n N w₁ ξ = wordScatter n N w₂ ξ := by
  rw [wordScatter_eq_scatterA n N w₁ hξ, wordScatter_eq_scatterA n N w₂ hξ, hw]

/-! ### Closed-form ket action of $\mathbf{A}_\sigma$ over `Finset.univ.inversions σ` -/

private theorem transposition_preserves_lt_of_ne {n : ℕ} (i : Fin (n - 1)) {x y : Fin n}
    (hxy : x < y) (hne : (x, y) ≠ (strand i, strandSucc i)) :
    transposition i x < transposition i y := by
  by_contra h
  have hle : transposition i y ≤ transposition i x := not_lt.mp h
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact ne_of_lt hxy ((transposition i).injective heq).symm
  · rcases eq_strand_of_transposition_lt hxy hlt with ⟨rfl, rfl⟩
    exact hne rfl

private theorem inversions_mul_transposition_of_lt {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin (n - 1)) (h : σ (strand i) < σ (strandSucc i)) :
    Finset.univ.inversions (σ * transposition i) =
      insert (strand i, strandSucc i)
        ((Finset.univ.inversions σ).image
          (fun p ↦ (transposition i p.1, transposition i p.2))) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_inversions, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_image, Prod.mk.injEq, Equiv.Perm.mul_apply]
  have hab : strand i < strandSucc i := by
    rw [Fin.lt_def, val_strand, val_strandSucc]; omega
  constructor
  · rintro ⟨hxy, hσ⟩
    by_cases heq : x = strand i ∧ y = strandSucc i
    · exact Or.inl heq
    · right
      refine ⟨(transposition i x, transposition i y), ⟨?_, ?_⟩, ?_, ?_⟩
      · exact transposition_preserves_lt_of_ne i hxy (fun he ↦ heq (Prod.mk.inj he))
      · exact hσ
      · change (transposition i * transposition i) x = x
        rw [transposition_mul_self]; rfl
      · change (transposition i * transposition i) y = y
        rw [transposition_mul_self]; rfl
  · rintro (⟨rfl, rfl⟩ | ⟨⟨u, v⟩, ⟨huv, hσ⟩, rfl, rfl⟩)
    · refine ⟨hab, ?_⟩
      rw [transposition_apply_strand, transposition_apply_strandSucc]
      exact h
    · have hne : (u, v) ≠ (strand i, strandSucc i) := by
        rintro ⟨rfl, rfl⟩; exact not_lt_of_gt h hσ
      refine ⟨transposition_preserves_lt_of_ne i huv hne, ?_⟩
      change σ ((transposition i * transposition i) v) < σ ((transposition i * transposition i) u)
      rw [transposition_mul_self]
      exact hσ

private theorem prod_scatterFactor_inversions_mul_transposition {n N : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin (n - 1)) {ξ : Fin n → ℂ} (hξ : ∀ a, ξ a ≠ 0 ∧ ξ a ≠ 1) (ν : Word n N) :
    (∏ p ∈ Finset.univ.inversions (σ * transposition i),
        scatterFactor (ξ ((σ * transposition i) p.1)) (ξ ((σ * transposition i) p.2))
          (ν ((σ * transposition i) p.2)) (ν ((σ * transposition i) p.1))) =
      (∏ p ∈ Finset.univ.inversions σ,
        scatterFactor (ξ (σ p.1)) (ξ (σ p.2)) (ν (σ p.2)) (ν (σ p.1))) *
        scatterFactor (ξ (σ (strandSucc i))) (ξ (σ (strand i)))
          (ν (σ (strand i))) (ν (σ (strandSucc i))) := by
  let φ : Fin n × Fin n → Fin n × Fin n := fun p ↦ (transposition i p.1, transposition i p.2)
  have hφ_inj : Function.Injective φ := fun p q hpq ↦
    Prod.ext ((transposition i).injective (congrArg Prod.fst hpq))
      ((transposition i).injective (congrArg Prod.snd hpq))
  have hstep : ∀ τ : Equiv.Perm (Fin n), τ (strand i) < τ (strandSucc i) →
      (∏ p ∈ Finset.univ.inversions (τ * transposition i),
          scatterFactor (ξ ((τ * transposition i) p.1)) (ξ ((τ * transposition i) p.2))
            (ν ((τ * transposition i) p.2)) (ν ((τ * transposition i) p.1))) =
        scatterFactor (ξ (τ (strandSucc i))) (ξ (τ (strand i)))
          (ν (τ (strand i))) (ν (τ (strandSucc i))) *
        (∏ p ∈ Finset.univ.inversions τ,
          scatterFactor (ξ (τ p.1)) (ξ (τ p.2)) (ν (τ p.2)) (ν (τ p.1))) := by
    intro τ hτ
    rw [inversions_mul_transposition_of_lt τ i hτ]
    have hnotmem : (strand i, strandSucc i) ∉ (Finset.univ.inversions τ).image φ := by
      simp only [Finset.mem_image, Finset.mem_inversions, Finset.mem_univ, true_and, φ,
        Prod.mk.injEq]
      rintro ⟨⟨u, v⟩, ⟨huv, _⟩, hu, hv⟩
      have hu' : u = strandSucc i := by
        have h1 : (transposition i * transposition i) u = transposition i (strand i) :=
          congrArg (transposition i) hu
        rwa [transposition_mul_self, Equiv.Perm.one_apply, transposition_apply_strand] at h1
      have hv' : v = strand i := by
        have h1 : (transposition i * transposition i) v = transposition i (strandSucc i) :=
          congrArg (transposition i) hv
        rwa [transposition_mul_self, Equiv.Perm.one_apply, transposition_apply_strandSucc] at h1
      subst hu'; subst hv'
      rw [Fin.lt_def, val_strand, val_strandSucc] at huv
      omega
    rw [Finset.prod_insert hnotmem, Finset.prod_image (fun a _ b _ hab ↦ hφ_inj hab)]
    congr 1
    · simp only [Equiv.Perm.mul_apply, transposition_apply_strand, transposition_apply_strandSucc]
    · apply Finset.prod_congr rfl
      intro p _
      simp only [φ, Equiv.Perm.mul_apply]
      have h1 : transposition i (transposition i p.1) = p.1 := by
        change (transposition i * transposition i) p.1 = p.1
        rw [transposition_mul_self]; rfl
      have h2 : transposition i (transposition i p.2) = p.2 := by
        change (transposition i * transposition i) p.2 = p.2
        rw [transposition_mul_self]; rfl
      rw [h1, h2]
  have hne : σ (strand i) ≠ σ (strandSucc i) := fun h ↦
    strand_ne_strandSucc i (σ.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hstep σ hlt, mul_comm]
  · let τ := σ * transposition i
    have hτ : τ (strand i) < τ (strandSucc i) := by
      simp only [τ, Equiv.Perm.mul_apply, transposition_apply_strand,
        transposition_apply_strandSucc]
      exact hgt
    have hτσ : τ * transposition i = σ := mul_transposition_mul_self σ i
    have hback := hstep τ hτ
    rw [hτσ] at hback
    rw [hback]
    simp only [τ, Equiv.Perm.mul_apply, transposition_apply_strand, transposition_apply_strandSucc]
    have hswap := scatterFactor_mul_swap (ξβ := ξ (σ (strandSucc i))) (ξα := ξ (σ (strand i)))
      (hξ (σ (strand i))).1 (hξ (σ (strandSucc i))).1
      (hξ (σ (strand i))).2 (hξ (σ (strandSucc i))).2
      (ν (σ (strand i))) (ν (σ (strandSucc i)))
    let P := ∏ p ∈ Finset.univ.inversions (σ * transposition i),
      scatterFactor (ξ ((σ * transposition i) p.1)) (ξ ((σ * transposition i) p.2))
        (ν ((σ * transposition i) p.2)) (ν ((σ * transposition i) p.1))
    calc P
        = (scatterFactor (ξ (σ (strand i))) (ξ (σ (strandSucc i)))
              (ν (σ (strandSucc i))) (ν (σ (strand i))) *
            scatterFactor (ξ (σ (strandSucc i))) (ξ (σ (strand i)))
              (ν (σ (strand i))) (ν (σ (strandSucc i)))) * P := by rw [hswap, one_mul]
      _ = _ := by
          simp only [P, Equiv.Perm.mul_apply]
          ring

/-- Closed-form ket action of the multi-particle scattering matrix $\mathbf{A}_\sigma$ as a product
of two-particle scattering factors over the inversion set `Finset.univ.inversions σ`. -/
theorem scatterA_mulVec_ket {n N : ℕ} (σ : Equiv.Perm (Fin n)) {ξ : Fin n → ℂ}
    (hξ : ∀ a, ξ a ≠ 0 ∧ ξ a ≠ 1) (ν : Word n N) :
    scatterA n N σ ξ *ᵥ ket ℂ ν =
      (∏ p ∈ Finset.univ.inversions σ,
        scatterFactor (ξ (σ p.1)) (ξ (σ p.2)) (ν (σ p.2)) (ν (σ p.1))) • ket ℂ (ν ∘ σ) := by
  refine (permCoxeterSystem n).simple_induction_right
    (p := fun τ ↦ scatterA n N τ ξ *ᵥ ket ℂ ν =
      (∏ p ∈ Finset.univ.inversions τ,
        scatterFactor (ξ (τ p.1)) (ξ (τ p.2)) (ν (τ p.2)) (ν (τ p.1))) • ket ℂ (ν ∘ τ))
    σ ?_ ?_
  · rw [scatterA_one, Matrix.one_mulVec]
    have hinv : Finset.univ.inversions (1 : Equiv.Perm (Fin n)) = ∅ :=
      Finset.inversions_eq_empty_of_monotone (fun _ _ h ↦ h) _
    rw [hinv, Finset.prod_empty, one_smul]
    rfl
  · intro τ i ih
    rw [permCoxeterSystem_simple, scatterA_mul_transposition n N τ i hξ, ← Matrix.mulVec_mulVec,
      ih, Matrix.mulVec_smul, matT_mulVec_ket, smul_smul, Function.comp_apply, Function.comp_apply,
      ← prod_scatterFactor_inversions_mul_transposition τ i hξ ν]
    rfl

/-- Explicit entrywise formula for the multi-particle scattering matrix $\mathbf{A}_\sigma$. -/
theorem scatterA_apply {n N : ℕ} (σ : Equiv.Perm (Fin n)) {ξ : Fin n → ℂ}
    (hξ : ∀ a, ξ a ≠ 0 ∧ ξ a ≠ 1) (π ν : Word n N) :
    scatterA n N σ ξ π ν =
      if π = ν ∘ σ then
        ∏ p ∈ Finset.univ.inversions σ,
          scatterFactor (ξ (σ p.1)) (ξ (σ p.2)) (ν (σ p.2)) (ν (σ p.1))
      else 0 := by
  have h := congrFun (scatterA_mulVec_ket σ hξ ν) π
  simpa [Matrix.mulVec, dotProduct, ket_apply, Finset.sum_ite_eq'] using h

/-! ### Bethe ansatz solution $\mathbf{U}(x_1, \dots, x_n; t)$ and boundary conditions -/

/-- Dispersion relation $\varepsilon(z) = z^{-1} - 1$ for the Bethe ansatz `\eqref{537pm817}`. -/
noncomputable def betheEps (z : ℂ) : ℂ :=
  z⁻¹ - 1

theorem betheEps_def (z : ℂ) : betheEps z = z⁻¹ - 1 := by rfl

/-- Multi-particle Bethe ansatz solution `\eqref{537pm817}`:
$\mathbf{U}(X; t) = \sum_{\sigma \in \mathcal{S}_n} \big(\prod_i \xi_{\sigma(i)}^{X_i}
e^{\varepsilon(\xi_i) t}\big) \mathbf{A}_\sigma$. -/
noncomputable def betheAnsatz (n N : ℕ) (ξ : Fin n → ℂ) (X : PosVec n) (t : ℝ) :
    Matrix (Word n N) (Word n N) ℂ :=
  ∑ σ : Equiv.Perm (Fin n),
    (∏ i : Fin n, ξ (σ i) ^ (X i) * Complex.exp (betheEps (ξ i) * (t : ℂ))) •
      scatterA n N σ ξ

theorem betheAnsatz_def (n N : ℕ) (ξ : Fin n → ℂ) (X : PosVec n) (t : ℝ) :
    betheAnsatz n N ξ X t =
      ∑ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, ξ (σ i) ^ (X i) * Complex.exp (betheEps (ξ i) * (t : ℂ))) •
          scatterA n N σ ξ := by
  rfl

private theorem prod_bethe_factor (n : ℕ) (ξ : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (X : PosVec n)
    (t : ℝ) :
    (∏ i : Fin n, ξ (σ i) ^ (X i) * Complex.exp (betheEps (ξ i) * (t : ℂ))) =
      (∏ i : Fin n, ξ (σ i) ^ (X i)) *
        Complex.exp ((∑ i : Fin n, betheEps (ξ i)) * (t : ℂ)) := by
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.sum_mul]

private theorem prod_zpow_shiftLeftAt {n : ℕ} (ξ : Fin n → ℂ) (hξ : ∀ i, ξ i ≠ 0)
    (σ : Equiv.Perm (Fin n)) (X : PosVec n) (k : Fin n) :
    (∏ i : Fin n, ξ (σ i) ^ (shiftLeftAt X k i)) =
      (ξ (σ k))⁻¹ * (∏ i : Fin n, ξ (σ i) ^ (X i)) := by
  have hk : k ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ k
  rw [← Finset.mul_prod_erase _ _ hk, ← Finset.mul_prod_erase _ _ hk]
  have heq : ∏ i ∈ Finset.univ.erase k, ξ (σ i) ^ (shiftLeftAt X k i) =
      ∏ i ∈ Finset.univ.erase k, ξ (σ i) ^ (X i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [shiftLeftAt_of_ne X (Finset.ne_of_mem_erase hi)]
  rw [heq, shiftLeftAt_same, zpow_sub_one₀ (hξ (σ k)), mul_comm (ξ (σ k) ^ X k), mul_assoc]

/-- The Bethe ansatz `\eqref{537pm817}` satisfies the free evolution differential equation
`\eqref{514pm817}` entrywise for all nonzero spectral parameters $\xi_1, \dots, \xi_n$, all
position vectors $X \in \mathbb{Z}^n$, and all $t \in \mathbb{R}$. -/
theorem betheAnsatz_hasDerivAt {n N : ℕ} {ξ : Fin n → ℂ} (hξ : ∀ i, ξ i ≠ 0)
    (X : PosVec n) (t : ℝ) (π ν : Word n N) :
    HasDerivAt (fun s : ℝ ↦ betheAnsatz n N ξ X s π ν)
      ((∑ k : Fin n, betheAnsatz n N ξ (shiftLeftAt X k) t -
        (n : ℂ) • betheAnsatz n N ξ X t) π ν) t := by
  let E : ℂ := ∑ i : Fin n, betheEps (ξ i)
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (E * (s : ℂ)))
      (E * Complex.exp (E * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ E * (s : ℂ)) E t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul E
    simpa [mul_comm] using hlin.cexp
  let c : ℂ := ∑ σ : Equiv.Perm (Fin n), (∏ i : Fin n, ξ (σ i) ^ (X i)) * scatterA n N σ ξ π ν
  have hfun : (fun s : ℝ ↦ betheAnsatz n N ξ X s π ν) =
      fun s : ℝ ↦ c * Complex.exp (E * (s : ℂ)) := by
    funext s
    simp only [betheAnsatz, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, prod_bethe_factor,
      c, E, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  rw [hfun]
  have hderiv : HasDerivAt (fun s : ℝ ↦ c * Complex.exp (E * (s : ℂ)))
      (c * (E * Complex.exp (E * (t : ℂ)))) t := hexp.const_mul c
  convert hderiv using 1
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, betheAnsatz,
    prod_bethe_factor, c, E]
  rw [Finset.sum_comm]
  have hsum : ∀ σ : Equiv.Perm (Fin n),
      (∑ k : Fin n, (∏ i : Fin n, ξ (σ i) ^ shiftLeftAt X k i) *
          Complex.exp ((∑ i : Fin n, betheEps (ξ i)) * (t : ℂ)) * scatterA n N σ ξ π ν) -
        (n : ℂ) * ((∏ i : Fin n, ξ (σ i) ^ X i) *
          Complex.exp ((∑ i : Fin n, betheEps (ξ i)) * (t : ℂ)) * scatterA n N σ ξ π ν) =
      (∏ i : Fin n, ξ (σ i) ^ X i) * scatterA n N σ ξ π ν *
        ((∑ i : Fin n, betheEps (ξ i)) * Complex.exp ((∑ i : Fin n, betheEps (ξ i)) * (t : ℂ))) :=
    by
    intro σ
    have hEσ : ∑ i : Fin n, betheEps (ξ i) = (∑ k : Fin n, (ξ (σ k))⁻¹) - (n : ℂ) := by
      have h1 : ∑ i : Fin n, betheEps (ξ i) = (∑ i : Fin n, (ξ i)⁻¹) - (n : ℂ) := by
        simp [betheEps, Finset.sum_sub_distrib]
      rw [h1, Equiv.sum_comp σ (fun i ↦ (ξ i)⁻¹)]
    have hshift : ∑ k : Fin n, (∏ i : Fin n, ξ (σ i) ^ shiftLeftAt X k i) =
        (∑ k : Fin n, (ξ (σ k))⁻¹) * (∏ i : Fin n, ξ (σ i) ^ X i) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      exact prod_zpow_shiftLeftAt ξ hξ σ X k
    simp only [mul_assoc]
    rw [← Finset.sum_mul, hshift, hEσ]
    ring
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_mul (s := Finset.univ)
      (f := fun σ : Equiv.Perm (Fin n) ↦ (∏ i : Fin n, ξ (σ i) ^ X i) * scatterA n N σ ξ π ν)]
  apply Finset.sum_congr rfl
  intro σ _
  exact hsum σ

private theorem prod_zpow_update_add_one {n : ℕ} (ξ : Fin n → ℂ) (hξ : ∀ i, ξ i ≠ 0)
    (σ : Equiv.Perm (Fin n)) (X : PosVec n) (k : Fin n) :
    (∏ i : Fin n, ξ (σ i) ^ (Function.update X k (X k + 1) i)) =
      ξ (σ k) * (∏ i : Fin n, ξ (σ i) ^ (X i)) := by
  have hk : k ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ k
  rw [← Finset.mul_prod_erase _ _ hk, ← Finset.mul_prod_erase _ _ hk]
  have heq : ∏ i ∈ Finset.univ.erase k, ξ (σ i) ^ (Function.update X k (X k + 1) i) =
      ∏ i ∈ Finset.univ.erase k, ξ (σ i) ^ (X i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [heq, Function.update_self, zpow_add_one₀ (hξ (σ k)), mul_comm (ξ (σ k) ^ X k), mul_assoc]

/-- Proposition `\label{1230am831}`: the Bethe ansatz solution `\eqref{537pm817}` satisfies the
two-particle boundary condition `\eqref{122pm816}` for every adjacent pair `i : Fin (n - 1)` and
every position vector $X$ with $X_{i+1} = X_i$. -/
theorem betheAnsatz_boundary {n N : ℕ} {ξ : Fin n → ℂ} (hξ : ∀ a, ξ a ≠ 0 ∧ ξ a ≠ 1)
    (i : Fin (n - 1)) {X : PosVec n} (hX : X (strandSucc i) = X (strand i)) (t : ℝ) :
    betheAnsatz n N ξ X t =
      matBOp n N ℂ i * betheAnsatz n N ξ (shiftLeftAt X (strand i)) t +
        matB'Op n N ℂ i *
          betheAnsatz n N ξ (Function.update X (strandSucc i) (X (strandSucc i) + 1)) t := by
  have hξ0 : ∀ a, ξ a ≠ 0 := fun a ↦ (hξ a).1
  apply sub_eq_zero.mp
  let c : Equiv.Perm (Fin n) → ℂ := fun σ ↦
    (∏ k : Fin n, ξ (σ k) ^ (X k)) * Complex.exp ((∑ k : Fin n, betheEps (ξ k)) * (t : ℂ))
  let f : Equiv.Perm (Fin n) → Matrix (Word n N) (Word n N) ℂ := fun σ ↦
    c σ • (scatteringDenomOp n N i (ξ (σ (strand i))) (ξ (σ (strandSucc i))) * scatterA n N σ ξ)
  have hrew : betheAnsatz n N ξ X t -
      (matBOp n N ℂ i * betheAnsatz n N ξ (shiftLeftAt X (strand i)) t +
        matB'Op n N ℂ i *
          betheAnsatz n N ξ (Function.update X (strandSucc i) (X (strandSucc i) + 1)) t) =
      ∑ σ : Equiv.Perm (Fin n), f σ := by
    simp only [betheAnsatz, Matrix.mul_sum, Matrix.mul_smul, prod_bethe_factor,
      prod_zpow_shiftLeftAt ξ hξ0, prod_zpow_update_add_one ξ hξ0, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [f, c, scatteringDenomOp_def, sub_mul, one_mul, smul_mul_assoc, smul_sub,
      sub_add_eq_sub_sub]
    congr 1
    · congr 1; rw [mul_assoc, mul_smul, smul_comm]
    · rw [mul_assoc, mul_smul, smul_comm]
  rw [hrew]
  have hX_inv : ∀ k : Fin n, X (transposition i k) = X k := by
    intro k
    by_cases hk1 : k = strand i
    · subst hk1; rw [transposition_apply_strand, hX]
    · by_cases hk2 : k = strandSucc i
      · subst hk2; rw [transposition_apply_strandSucc, hX]
      · rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  have hc_swap : ∀ σ : Equiv.Perm (Fin n), c (σ * transposition i) = c σ := fun σ ↦ by
    simp only [c]; congr 1
    rw [← Equiv.prod_comp (transposition i) (fun k ↦ ξ (σ k) ^ X k)]
    exact Finset.prod_congr rfl fun k _ ↦ by simp only [Equiv.Perm.mul_apply, hX_inv]
  have hpair : ∀ σ : Equiv.Perm (Fin n), f σ + f (σ * transposition i) = 0 := fun σ ↦ by
    simp only [f, hc_swap, Equiv.Perm.mul_apply, transposition_apply_strand,
      transposition_apply_strandSucc, scatterA_mul_transposition n N σ i hξ, ← Matrix.mul_assoc]
    rw [scatteringDenomOp_mul_matT n N i (hξ (σ (strand i))).1 (hξ (σ (strandSucc i))).1
      (hξ (σ (strandSucc i))).2, neg_mul, smul_neg, add_neg_cancel]
  have hreindex : ∑ σ : Equiv.Perm (Fin n), f (σ * transposition i) =
      ∑ σ : Equiv.Perm (Fin n), f σ :=
    Equiv.sum_comp (Equiv.mulRight (transposition i)) f
  have htwo : (2 : ℂ) • (∑ σ : Equiv.Perm (Fin n), f σ) = 0 := by
    rw [two_smul]; nth_rw 2 [← hreindex]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun σ _ ↦ hpair σ
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

end Papers.arxiv_2509_00830
