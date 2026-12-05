module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar Singh, Ashish Kumar Patra,
   Anurag K. S. V., Sai Shankar P., Ruchika Bhat, Jaiganesh G, "A Polylogarithmic-Time Quantum
   Algorithm for the Laplace Transform", arXiv:2512.17980, https://arxiv.org/abs/2512.17980.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_17980.PauliDecomp

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SELECT Operator Factorization (Lemma 1), Explicit Quantum Circuits, and Complexity Analysis

This module formalizes Sections 4.1, 4.2, 4.3 (Lemma 1, `main.tex:515-550`), and 4.5
(`main.tex:877-949`) of Singh et al. (`arXiv:2512.17980`), including:

1. The exact binary-expansion factorization of the two-register `SELECT` operator into `d' + d * d'`
   controlled unitaries each controlled on at most two ancilla qubits
   (`selectOp_eq_controlled_prod`, `lemma1_controlled_unitary_count`,
   `lemma1_controlled_unitary_isBigO`), valid for all commuting Hermitian `L, H` (covering both
   `L = H` and independent arithmetic progressions `L ≠ H`).
2. Formalization Note 1 on `eqn: sel_op_no_reduction` (`main.tex:536-546`, repeated at
   `main.tex:446-456`, `main.tex:911-934`, `main.tex:1077-1082`): showing that the displayed double
   product agrees identically with `SELECT` at `d = 1` (`paperSelProduct_eq_selectOp_of_d_eq_one`),
   and providing a concrete compiling counterexample at `d = 2, d' = 1, n = 1` under all standing
   hypotheses (`paperSelProduct_ne_selectOp_counterexample`) where nesting the `l_b`-only factor
   inside `∏_{a=0}^{d-1}` applies it `d` times instead of once.
3. Explicit `Cslib.Quantum.Circuit (d + d' + n)` implementations of `SELECT`:
   - `selectCircuit` using phase-shift, controlled-phase, controlled-`R_Z`, and doubly-controlled
     `R_Z` gates (arity `≤ 3`, at most 2 control qubits), with exact length
     `(d' + d * d') * (n + 1)`;
   - `selectTwoQubitCircuit` further decomposing each `CC-R_Z` into 5 two-qubit gates (`C-R_Z` and
     `CNOT`), using only 1- and 2-qubit gates (arity `≤ 2`) of length
     `d' * (n + 1) + d * d' * (5 * n + 1)`.
4. Exact and asymptotic width `O(log N)` (`qlt_circuit_width_isBigO`) and gate complexity
   `O((log N)^3)` (`qlt_select_gate_complexity_isBigO`,
   `qlt_select_twoQubit_gate_complexity_isBigO`).
-/

public section

namespace Papers.arxiv_2512_17980

open Matrix Complex
open Cslib (BitString)
open Cslib.Quantum (Gate PlacedGate Circuit)
open scoped Finset

/-! ### Three-Register Qubit Layout and Wire Embeddings -/

/-- Wire index of qubit `a` of the `j`-ancilla register inside the `(d + d' + n)`-qubit circuit. -/
def wireJ (d d' n : ℕ) (a : Fin d) : Fin (d + d' + n) :=
  ⟨a.1, by omega⟩

/-- Wire index of qubit `b` of the `l`-ancilla register inside the `(d + d' + n)`-qubit circuit. -/
def wireL (d d' n : ℕ) (b : Fin d') : Fin (d + d' + n) :=
  ⟨d + b.1, by omega⟩

/-- Wire index of qubit `k` of the system register inside the `(d + d' + n)`-qubit circuit. -/
def wireS (d d' n : ℕ) (k : Fin n) : Fin (d + d' + n) :=
  ⟨d + d' + k.1, by omega⟩

/-- Equivalence identifying the three-register basis `(BitString d × BitString d') × BitString n`
with the flat register `BitString (d + d' + n)`. -/
def regEquiv (d d' n : ℕ) :
    (BitString d × BitString d') × BitString n ≃ BitString (d + d' + n) :=
  (Equiv.prodCongr (Fin.appendEquiv d d') (Equiv.refl (BitString n))).trans
    (Fin.appendEquiv (d + d') n)

/-- Reading wire `wireJ a` from `regEquiv d d' n ((j, l), x)` yields `j a`. -/
theorem regEquiv_wireJ (d d' n : ℕ) (j : BitString d) (l : BitString d') (x : BitString n)
    (a : Fin d) :
    regEquiv d d' n ((j, l), x) (wireJ d d' n a) = j a := by
  have h1 : wireJ d d' n a = Fin.castAdd n (Fin.castAdd d' a) := Fin.ext rfl
  rw [h1, regEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  change Fin.append (Fin.append j l) x (Fin.castAdd n (Fin.castAdd d' a)) = j a
  rw [Fin.append_left, Fin.append_left]

/-- Reading wire `wireL b` from `regEquiv d d' n ((j, l), x)` yields `l b`. -/
theorem regEquiv_wireL (d d' n : ℕ) (j : BitString d) (l : BitString d') (x : BitString n)
    (b : Fin d') :
    regEquiv d d' n ((j, l), x) (wireL d d' n b) = l b := by
  have h1 : wireL d d' n b = Fin.castAdd n (Fin.natAdd d b) := Fin.ext rfl
  rw [h1, regEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  change Fin.append (Fin.append j l) x (Fin.castAdd n (Fin.natAdd d b)) = l b
  rw [Fin.append_left, Fin.append_right]

/-- Reading wire `wireS k` from `regEquiv d d' n ((j, l), x)` yields `x k`. -/
theorem regEquiv_wireS (d d' n : ℕ) (j : BitString d) (l : BitString d') (x : BitString n)
    (k : Fin n) :
    regEquiv d d' n ((j, l), x) (wireS d d' n k) = x k := by
  have h1 : wireS d d' n k = Fin.natAdd (d + d') k := Fin.ext rfl
  rw [h1, regEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  change Fin.append (Fin.append j l) x (Fin.natAdd (d + d') k) = x k
  rw [Fin.append_right]

/-- Embedding of the single wire `l_b` into `Fin (d + d' + n)`. -/
def embL (d d' n : ℕ) (b : Fin d') : Fin 1 ↪ Fin (d + d' + n) where
  toFun _ := wireL d d' n b
  inj' i j _ := Subsingleton.elim i j

private theorem embL_apply (d d' n : ℕ) (b : Fin d') (i : Fin 1) :
    embL d d' n b i = wireL d d' n b := rfl

/-- Embedding of the two wires `(j_a, l_b)` into `Fin (d + d' + n)`. -/
def embJL (d d' n : ℕ) (a : Fin d) (b : Fin d') : Fin 2 ↪ Fin (d + d' + n) where
  toFun := ![wireJ d d' n a, wireL d d' n b]
  inj' i j hij := by
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; simp [wireJ, wireL, Fin.ext_iff] at hij; omega)

private theorem embJL_zero (d d' n : ℕ) (a : Fin d) (b : Fin d') :
    embJL d d' n a b 0 = wireJ d d' n a := rfl

private theorem embJL_one (d d' n : ℕ) (a : Fin d) (b : Fin d') :
    embJL d d' n a b 1 = wireL d d' n b := rfl

/-- Embedding of the two wires `(l_b, s_k)` into `Fin (d + d' + n)`. -/
def embLS (d d' n : ℕ) (b : Fin d') (k : Fin n) : Fin 2 ↪ Fin (d + d' + n) where
  toFun := ![wireL d d' n b, wireS d d' n k]
  inj' i j hij := by
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; simp [wireL, wireS, Fin.ext_iff] at hij; omega)

private theorem embLS_zero (d d' n : ℕ) (b : Fin d') (k : Fin n) :
    embLS d d' n b k 0 = wireL d d' n b := rfl

private theorem embLS_one (d d' n : ℕ) (b : Fin d') (k : Fin n) :
    embLS d d' n b k 1 = wireS d d' n k := rfl

/-- Embedding of the three wires `(j_a, l_b, s_k)` into `Fin (d + d' + n)`. -/
def embJLS (d d' n : ℕ) (a : Fin d) (b : Fin d') (k : Fin n) : Fin 3 ↪ Fin (d + d' + n) where
  toFun := ![wireJ d d' n a, wireL d d' n b, wireS d d' n k]
  inj' i j hij := by
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; simp [wireJ, wireL, wireS, Fin.ext_iff] at hij; omega)

private theorem embJLS_zero (d d' n : ℕ) (a : Fin d) (b : Fin d') (k : Fin n) :
    embJLS d d' n a b k 0 = wireJ d d' n a := rfl

private theorem embJLS_one (d d' n : ℕ) (a : Fin d) (b : Fin d') (k : Fin n) :
    embJLS d d' n a b k 1 = wireL d d' n b := rfl

private theorem embJLS_two (d d' n : ℕ) (a : Fin d) (b : Fin d') (k : Fin n) :
    embJLS d d' n a b k 2 = wireS d d' n k := rfl

/-! ### Lemma 1: Binary-Expansion Controlled-Unitary Factorization of SELECT -/

/-- Single-ancilla-controlled operator `|0⟩⟨0|_{l_b} ⊗ I + |1⟩⟨1|_{l_b} ⊗ U` on the three-register
space (`main.tex:538-540`). -/
def ctrlLOp {d d' n : ℕ} (b : Fin d') (U : Matrix (BitString n) (BitString n) ℂ) :
    Matrix ((BitString d × BitString d') × BitString n)
      ((BitString d × BitString d') × BitString n) ℂ :=
  fun p q =>
    if p.1 = q.1 then
      if p.1.2 b then U p.2 q.2 else (1 : Matrix (BitString n) (BitString n) ℂ) p.2 q.2
    else 0

/-- Double-ancilla-controlled operator acting as `U` when `j_a = 1 ∧ l_b = 1` and `I` otherwise
(`main.tex:538-545`). -/
def ctrlJLOp {d d' n : ℕ} (a : Fin d) (b : Fin d')
    (U : Matrix (BitString n) (BitString n) ℂ) :
    Matrix ((BitString d × BitString d') × BitString n)
      ((BitString d × BitString d') × BitString n) ℂ :=
  fun p q =>
    if p.1 = q.1 then
      if p.1.1 a && p.1.2 b then U p.2 q.2
      else (1 : Matrix (BitString n) (BitString n) ℂ) p.2 q.2
    else 0

/-- Block-diagonal controlled matrix `fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0`. -/
private def blockCtrl {d d' n : ℕ}
    (F : BitString d × BitString d' → Matrix (BitString n) (BitString n) ℂ) :
    Matrix ((BitString d × BitString d') × BitString n)
      ((BitString d × BitString d') × BitString n) ℂ :=
  fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0

private theorem ctrlLOp_eq_blockCtrl {d d' n : ℕ} (b : Fin d')
    (U : Matrix (BitString n) (BitString n) ℂ) :
    ctrlLOp (d := d) b U = blockCtrl (fun jl => if jl.2 b then U else 1) := by
  ext ⟨p₁, y⟩ ⟨p₂, x⟩
  simp only [ctrlLOp, blockCtrl]
  by_cases hp : p₁ = p₂
  · subst hp
    cases p₁.2 b <;> simp
  · simp [hp]

private theorem ctrlJLOp_eq_blockCtrl {d d' n : ℕ} (a : Fin d) (b : Fin d')
    (U : Matrix (BitString n) (BitString n) ℂ) :
    ctrlJLOp a b U = blockCtrl (fun jl => if jl.1 a && jl.2 b then U else 1) := by
  ext ⟨p₁, y⟩ ⟨p₂, x⟩
  simp only [ctrlJLOp, blockCtrl]
  by_cases hp : p₁ = p₂
  · subst hp
    cases p₁.1 a <;> cases p₁.2 b <;> simp
  · simp [hp]

private theorem blockCtrl_mul {d d' n : ℕ}
    (F G : BitString d × BitString d' → Matrix (BitString n) (BitString n) ℂ) :
    blockCtrl F * blockCtrl G = blockCtrl (fun jl => F jl * G jl) := by
  ext ⟨p₁, y⟩ ⟨p₂, x⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blockCtrl]
  by_cases hp : p₁ = p₂
  · subst hp
    rw [Finset.sum_eq_single p₁
      (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha.symm]) (by simp)]
    simp [Matrix.mul_apply]
  · have h0 : (∑ a : BitString d × BitString d', ∑ b : BitString n,
        (if p₁ = a then F p₁ y b else 0) * (if a = p₂ then G a b x else 0)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : p₁ = a
      · subst h1; simp [hp]
      · simp [h1]
    rw [h0, ite_eq_right (fun h => absurd h hp)]

private theorem blockCtrl_one {d d' n : ℕ} :
    blockCtrl (d := d) (d' := d') (n := n) (fun _ => 1) = 1 := by
  ext ⟨p₁, y⟩ ⟨p₂, x⟩
  simp only [blockCtrl, Matrix.one_apply, Prod.mk.injEq]
  by_cases hp : p₁ = p₂ <;> simp [hp]

private theorem blockCtrl_list_prod {d d' n : ℕ} {α : Type*} (l : List α)
    (F : α → BitString d × BitString d' → Matrix (BitString n) (BitString n) ℂ) :
    (l.map fun i => blockCtrl (F i)).prod = blockCtrl (fun jl => (l.map fun i => F i jl).prod) := by
  induction l with
  | nil => simp [blockCtrl_one]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih, blockCtrl_mul]

private theorem exp_sum_list_comm {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (l : List α) (f : α → Matrix ι ι ℂ) (hcomm : ∀ a b, Commute (f a) (f b)) :
    NormedSpace.exp ((l.map f).sum) = (l.map fun a => NormedSpace.exp (f a)).prod := by
  induction l with
  | nil => simp [NormedSpace.exp_zero]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have hct : Commute (f a) (t.map f).sum := by
      clear ih
      induction t with
      | nil => exact Commute.zero_right _
      | cons b s ihs =>
        simp only [List.map_cons, List.sum_cons]
        exact (hcomm a b).add_right ihs
    rw [Matrix.exp_add_of_commute _ _ hct, ih]

/-- The `d'` single-controlled unitaries in the repaired Lemma 1 factorization of `SELECT`. -/
noncomputable def selectSingleFactors {d d' n : ℕ} (K h_t : ℝ)
    (L H : Matrix (BitString n) (BitString n) ℂ) :
    List (Matrix ((BitString d × BitString d') × BitString n)
      ((BitString d × BitString d') × BitString n) ℂ) :=
  (List.finRange d').map fun b : Fin d' =>
    ctrlLOp b (NormedSpace.exp ((-Complex.I * ((h_t * (2 : ℝ) ^ (b : ℕ) : ℝ) : ℂ)) •
      ((-(K : ℂ)) • L + H)))

/-- The `d * d'` double-controlled unitaries in the repaired Lemma 1 factorization of `SELECT`. -/
noncomputable def selectDoubleFactors {d d' n : ℕ} (h_k h_t : ℝ)
    (L : Matrix (BitString n) (BitString n) ℂ) :
    List (Matrix ((BitString d × BitString d') × BitString n)
      ((BitString d × BitString d') × BitString n) ℂ) :=
  (List.finRange d).flatMap fun a : Fin d =>
    (List.finRange d').map fun b : Fin d' =>
      ctrlJLOp a b (NormedSpace.exp
        ((-Complex.I * ((h_t * h_k * (2 : ℝ) ^ ((a : ℕ) + (b : ℕ)) : ℝ) : ℂ)) • L))

/-- **Repaired Exact Factorization for Lemma 1 (`main.tex:515-550`)**:
For any commuting `L, H` (in particular, any diagonal matrices `L, H`, whether `L = H` or
`L ≠ H`), `selectOp K h_k h_t L H` factors identically as the product of the `d'`
single-controlled unitaries `selectSingleFactors` and the `d * d'` double-controlled unitaries
`selectDoubleFactors`. -/
theorem selectOp_eq_controlled_prod {d d' n : ℕ} (K h_k h_t : ℝ)
    {L H : Matrix (BitString n) (BitString n) ℂ} (hLH : Commute L H) :
    selectOp (d := d) (d' := d') K h_k h_t L H =
      (selectSingleFactors K h_t L H).prod * (selectDoubleFactors h_k h_t L).prod := by
  let A_mat : Matrix (BitString n) (BitString n) ℂ := (-(K : ℂ)) • L + H
  have hcommAL : Commute A_mat L := by
    simp only [A_mat]
    exact ((Commute.refl L).smul_left _).add_left hLH.symm
  let fL : Fin d' → BitString d × BitString d' → Matrix (BitString n) (BitString n) ℂ :=
    fun b jl =>
      if jl.2 b then
        NormedSpace.exp ((-Complex.I * ((h_t * (2 : ℝ) ^ (b : ℕ) : ℝ) : ℂ)) • A_mat)
      else 1
  let fJL : Fin d × Fin d' → BitString d × BitString d' → Matrix (BitString n) (BitString n) ℂ :=
    fun ab jl =>
      if jl.1 ab.1 && jl.2 ab.2 then
        NormedSpace.exp
          ((-Complex.I * ((h_t * h_k * (2 : ℝ) ^ ((ab.1 : ℕ) + (ab.2 : ℕ)) : ℝ) : ℂ)) • L)
      else 1
  have hsingle : selectSingleFactors (d := d) K h_t L H =
      (List.finRange d').map fun b => blockCtrl (fL b) := by
    simp only [selectSingleFactors, ctrlLOp_eq_blockCtrl]
    rfl
  have hdouble : selectDoubleFactors (d := d) (d' := d') h_k h_t L =
      ((List.finRange d).flatMap fun a => (List.finRange d').map fun b => (a, b)).map
        fun ab => blockCtrl (fJL ab) := by
    simp only [selectDoubleFactors, ctrlJLOp_eq_blockCtrl, List.map_flatMap, List.map_map]
    rfl
  rw [hsingle, hdouble, blockCtrl_list_prod, blockCtrl_list_prod, blockCtrl_mul]
  have hsel : selectOp (d := d) (d' := d') K h_k h_t L H =
      blockCtrl (fun jl => lapLchsUnitary L H (gridK K h_k jl.1) (gridT h_t jl.2)) := by
    ext ⟨p₁, y⟩ ⟨p₂, x⟩
    exact selectOp_apply K h_k h_t L H p₁.1 p₂.1 p₁.2 p₂.2 y x
  rw [hsel]
  congr 1
  funext ⟨j, l⟩
  have h1 : ((List.finRange d').map fun b => fL b (j, l)).prod =
      NormedSpace.exp ((-Complex.I * (gridT h_t l : ℂ)) • A_mat) := by
    have hf : ∀ b : Fin d', fL b (j, l) =
        NormedSpace.exp
          ((-Complex.I * (((l b).toNat : ℝ) * h_t * (2 : ℝ) ^ (b : ℕ) : ℝ) : ℂ) • A_mat) := by
      intro b
      cases hlb : l b <;> simp [fL, hlb, NormedSpace.exp_zero]
    simp_rw [hf]
    rw [← exp_sum_list_comm]
    · congr 1
      have hsum : ((List.finRange d').map fun b : Fin d' =>
          (-Complex.I * ((((l b).toNat : ℝ) * h_t * (2 : ℝ) ^ (b : ℕ) : ℝ) : ℂ)) • A_mat).sum =
          (∑ b : Fin d',
            (-Complex.I * ((((l b).toNat : ℝ) * h_t * (2 : ℝ) ^ (b : ℕ) : ℝ) : ℂ))) • A_mat := by
        rw [← List.sum_toFinset _ (List.nodup_finRange d')]
        have hfin : (List.finRange d').toFinset = Finset.univ := by ext b; simp
        rw [hfin, Finset.sum_smul]
      rw [hsum]
      congr 1
      rw [gridT_apply, Cslib.BitString.val_equivFin_eq_sum]
      push_cast
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    · intro b₁ b₂
      exact ((Commute.refl A_mat).smul_left _).smul_right _
  have h2 : (((List.finRange d).flatMap fun a => (List.finRange d').map fun b => (a, b)).map
      fun ab => fJL ab (j, l)).prod =
      NormedSpace.exp
        ((-Complex.I * (gridT h_t l : ℂ) * (((Cslib.BitString.equivFin d j : ℕ) : ℝ) * h_k : ℝ)) •
          L) := by
    have hf : ∀ ab : Fin d × Fin d', fJL ab (j, l) =
        NormedSpace.exp
          ((-Complex.I *
            ((((j ab.1).toNat : ℝ) * ((l ab.2).toNat : ℝ) * h_t * h_k *
              (2 : ℝ) ^ ((ab.1 : ℕ) + (ab.2 : ℕ)) : ℝ) : ℂ)) • L) := by
      intro ⟨a, b⟩
      cases hja : j a <;> cases hlb : l b <;> simp [fJL, hja, hlb, NormedSpace.exp_zero]
    simp_rw [hf]
    rw [← exp_sum_list_comm]
    · congr 1
      have hnodup :
          ((List.finRange d).flatMap fun a => (List.finRange d').map fun b => (a, b)).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun a _ => (List.nodup_finRange d').map (fun b₁ b₂ h => (Prod.mk.inj h).2), ?_⟩
        refine (List.nodup_finRange d).imp ?_
        intro a₁ a₂ hne p hp₁ hp₂
        simp only [List.mem_map] at hp₁ hp₂
        obtain ⟨_, _, rfl⟩ := hp₁
        obtain ⟨_, _, h2'⟩ := hp₂
        exact hne (Prod.mk.inj h2').1.symm
      rw [← List.sum_toFinset _ hnodup]
      have hfin : ((List.finRange d).flatMap
          fun a => (List.finRange d').map fun b => (a, b)).toFinset = Finset.univ := by
        ext ⟨a, b⟩
        simp
      rw [hfin, ← Finset.sum_smul]
      congr 1
      rw [Fintype.sum_prod_type, gridT_apply, Cslib.BitString.val_equivFin_eq_sum,
        Cslib.BitString.val_equivFin_eq_sum]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pow_add]
      ring
    · intro ab₁ ab₂
      exact ((Commute.refl L).smul_left _).smul_right _
  rw [h1, h2]
  have hcommExp : Commute ((-Complex.I * (gridT h_t l : ℂ)) • A_mat)
      ((-Complex.I * (gridT h_t l : ℂ) *
        (((Cslib.BitString.equivFin d j : ℕ) : ℝ) * h_k : ℝ)) • L) :=
    (hcommAL.smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcommExp, lapLchsUnitary_eq]
  congr 1
  simp only [A_mat, gridK_apply]
  ext y x
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **Lemma 1 exact count (`main.tex:515-550`)**: The exact factorization uses `d' + d * d'`
controlled unitaries (`d'` single-controlled and `d * d'` double-controlled, hence every unitary
is controlled by at most two ancilla qubits). -/
theorem lemma1_controlled_unitary_count (d d' n : ℕ) (K h_k h_t : ℝ)
    (L H : Matrix (BitString n) (BitString n) ℂ) :
    (selectSingleFactors (d := d) (d' := d') K h_t L H).length +
      (selectDoubleFactors (d := d) (d' := d') h_k h_t L).length =
      d' + d * d' := by
  simp [selectSingleFactors, selectDoubleFactors, List.length_flatMap]

/-- **Lemma 1 asymptotic scaling (`main.tex:515-519`, `lem:1`)**:
When `d = d' = n = log₂ N` (with `N = 2^n`), the number of controlled unitaries `n + n * n`
scales as `O((log N)^2)`. -/
theorem lemma1_controlled_unitary_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ((n + n * n : ℕ) : ℝ))
      (fun n : ℕ => (Real.log ((2 ^ n : ℕ) : ℝ)) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 / (Real.log 2) ^ 2, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hlog : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : ((n + n * n : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    push_cast
    nlinarith
  have hcancel : 2 / Real.log 2 ^ 2 * ((n : ℝ) * Real.log 2) ^ 2 = 2 * (n : ℝ) ^ 2 := by
    have hne : Real.log 2 ^ 2 ≠ 0 := pow_ne_zero 2 hlog2.ne'
    field_simp [hne]
  linarith

/-! ### Formalization Note 1: Discrepancy in `eqn: sel_op_no_reduction` for `d ≥ 2` -/

/-- The literal `(a, b)` factor displayed in `eqn: sel_op_no_reduction` (`main.tex:536-546`,
repeated at `main.tex:446-456`, `main.tex:911-934`, `main.tex:1077-1082`) for `L = H`. -/
noncomputable def paperSelFactor {d d' n : ℕ} (K h_k h_t : ℝ)
    (L : Matrix (BitString n) (BitString n) ℂ) (a : Fin d) (b : Fin d') :
    Matrix ((BitString d × BitString d') × BitString n)
      ((BitString d × BitString d') × BitString n) ℂ :=
  ctrlLOp b (NormedSpace.exp
      ((-Complex.I * ((h_t * (-K + 1) * (2 : ℝ) ^ (b : ℕ) : ℝ) : ℂ)) • L)) *
    ctrlJLOp a b (NormedSpace.exp
      ((-Complex.I * ((h_t * h_k * (2 : ℝ) ^ ((a : ℕ) + (b : ℕ)) : ℝ) : ℂ)) • L))

/-- The literal double product `∏_{a=0}^{d-1} ∏_{b=0}^{d'-1}` displayed in
`eqn: sel_op_no_reduction` (`main.tex:536-546`). -/
noncomputable def paperSelProduct {d d' n : ℕ} (K h_k h_t : ℝ)
    (L : Matrix (BitString n) (BitString n) ℂ) :
    Matrix ((BitString d × BitString d') × BitString n)
      ((BitString d × BitString d') × BitString n) ℂ :=
  ((List.finRange d).flatMap fun a : Fin d =>
    (List.finRange d').map fun b : Fin d' => paperSelFactor K h_k h_t L a b).prod

/-- At `d = 1` (including the single-qubit example in Section 4.5 and Section 5.2.3),
`paperSelProduct` agrees identically with `selectOp` when `L = H`. -/
theorem paperSelProduct_eq_selectOp_of_d_eq_one {d' n : ℕ} (K h_k h_t : ℝ)
    (L : Matrix (BitString n) (BitString n) ℂ) :
    paperSelProduct (d := 1) (d' := d') K h_k h_t L =
      selectOp (d := 1) (d' := d') K h_k h_t L L := by
  rw [selectOp_eq_controlled_prod K h_k h_t (Commute.refl L), paperSelProduct]
  have hlist1 : List.finRange 1 = [0] := rfl
  simp only [hlist1, List.flatMap_cons, List.flatMap_nil, List.append_nil, selectSingleFactors,
    selectDoubleFactors, paperSelFactor]
  have hLH : (-(K : ℂ)) • L + L = ((-K + 1 : ℝ) : ℂ) • L := by
    ext y x
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hsmul : ∀ b : Fin d',
      (-Complex.I * ((h_t * (2 : ℝ) ^ (b : ℕ) : ℝ) : ℂ)) • ((-(K : ℂ)) • L + L) =
        (-Complex.I * ((h_t * (-K + 1) * (2 : ℝ) ^ (b : ℕ) : ℝ) : ℂ)) • L := by
    intro b
    rw [hLH, smul_smul]
    congr 1
    push_cast
    ring
  simp_rw [hsmul]
  let g₁ : Fin d' → Matrix ((BitString 1 × BitString d') × BitString n)
      ((BitString 1 × BitString d') × BitString n) ℂ := fun b =>
    ctrlLOp b (NormedSpace.exp
      ((-Complex.I * ((h_t * (-K + 1) * (2 : ℝ) ^ (b : ℕ) : ℝ) : ℂ)) • L))
  let g₂ : Fin d' → Matrix ((BitString 1 × BitString d') × BitString n)
      ((BitString 1 × BitString d') × BitString n) ℂ := fun b =>
    ctrlJLOp (0 : Fin 1) b (NormedSpace.exp
      ((-Complex.I * ((h_t * h_k * (2 : ℝ) ^ ((0 : ℕ) + (b : ℕ)) : ℝ) : ℂ)) • L))
  have hcomm : ∀ b₁ b₂ : Fin d', Commute (g₁ b₁) (g₂ b₂) := by
    intro b₁ b₂
    simp only [g₁, g₂, ctrlLOp_eq_blockCtrl, ctrlJLOp_eq_blockCtrl]
    rw [Commute, SemiconjBy, blockCtrl_mul, blockCtrl_mul]
    congr 1
    funext ⟨j, l⟩
    cases hlb₁ : l b₁ <;> cases hja : j 0 <;> cases hlb₂ : l b₂ <;>
      simp only [hlb₁, hja, hlb₂, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        Matrix.one_mul, Matrix.mul_one]
    have hc : Commute
        ((-Complex.I * ((h_t * (-K + 1) * (2 : ℝ) ^ (b₁ : ℕ) : ℝ) : ℂ)) • L)
        ((-Complex.I * ((h_t * h_k * (2 : ℝ) ^ ((0 : ℕ) + (b₂ : ℕ)) : ℝ) : ℂ)) • L) :=
      ((Commute.refl L).smul_left _).smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hc, add_comm, Matrix.exp_add_of_commute _ _ hc.symm]
  have hprod_mul : ∀ s : List (Fin d'),
      (s.map fun b => g₁ b * g₂ b).prod = (s.map g₁).prod * (s.map g₂).prod := by
    intro s
    induction s with
    | nil => simp
    | cons b t ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      have hct : Commute (g₂ b) (t.map g₁).prod := by
        clear ih
        induction t with
        | nil => exact Commute.one_right _
        | cons b' t' ih' =>
          simp only [List.map_cons, List.prod_cons]
          exact (hcomm b' b).symm.mul_right ih'
      calc g₁ b * g₂ b * ((t.map g₁).prod * (t.map g₂).prod)
          = g₁ b * (g₂ b * (t.map g₁).prod) * (t.map g₂).prod := by simp only [mul_assoc]
        _ = g₁ b * ((t.map g₁).prod * g₂ b) * (t.map g₂).prod := by rw [hct.eq]
        _ = g₁ b * (t.map g₁).prod * (g₂ b * (t.map g₂).prod) := by simp only [mul_assoc]
  exact hprod_mul (List.finRange d')

/-- **Formalization Note 1 (Counterexample to `eqn: sel_op_no_reduction` at `d = 2`)**:
Under all standing hypotheses of `arXiv:2512.17980` (`L = H = diag(1, 2) ⪰ 0` with arithmetic-
progression real and imaginary parts `s_0 = 1 + i, s_1 = 2 + 2i`, `h_k = h_t = 1 > 0`, `K = 0`),
the literal double product `paperSelProduct` of `eqn: sel_op_no_reduction` (`main.tex:536-546`)
does not equal `selectOp` for `d = 2, d' = 1, n = 1` because the `l_b`-only factor is applied
`d = 2` times instead of once. -/
theorem paperSelProduct_ne_selectOp_counterexample :
    paperSelProduct (d := 2) (d' := 1) 0 1 1 (apDiagMatrix (n := 1) 1 1) ≠
      selectOp (d := 2) (d' := 1) 0 1 1
        (apDiagMatrix (n := 1) 1 1) (apDiagMatrix (n := 1) 1 1) := by
  intro heq
  let j0 : BitString 2 := fun _ => false
  let l1 : BitString 1 := fun _ => true
  let x0 : BitString 1 := fun _ => false
  have hentry := congrFun (congrFun heq ((j0, l1), x0)) ((j0, l1), x0)
  have hRHS : selectOp (d := 2) (d' := 1) 0 1 1
      (apDiagMatrix (n := 1) 1 1) (apDiagMatrix (n := 1) 1 1) ((j0, l1), x0) ((j0, l1), x0) =
      Complex.exp (-Complex.I) := by
    rw [selectOp_apply]
    simp only [↓reduceIte, apDiagMatrix_eq_diagonal, lapLchsUnitary_diagonal,
      Matrix.diagonal_apply]
    congr 1
    have hj : (Cslib.BitString.equivFin 2 j0 : ℕ) = 0 := Cslib.BitString.val_equivFin_false 2
    have hl : (Cslib.BitString.equivFin 1 l1 : ℕ) = 1 := by
      rw [Cslib.BitString.val_equivFin_eq_sum, Fin.sum_univ_one]
      rfl
    have hx : (Cslib.BitString.equivFin 1 x0 : ℕ) = 0 := Cslib.BitString.val_equivFin_false 1
    simp [gridK_apply, gridT_apply, apSeq_apply, hj, hl, hx]
  have hLHS : paperSelProduct (d := 2) (d' := 1) 0 1 1
      (apDiagMatrix (n := 1) 1 1) ((j0, l1), x0) ((j0, l1), x0) =
      Complex.exp (-2 * Complex.I) := by
    have hL2 : List.finRange 2 = [0, 1] := rfl
    have hL1 : List.finRange 1 = [0] := rfl
    simp only [paperSelProduct, hL2, hL1, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.prod_cons,
      List.prod_nil, Matrix.mul_one, paperSelFactor, ctrlLOp_eq_blockCtrl, ctrlJLOp_eq_blockCtrl,
      blockCtrl_mul]
    simp only [blockCtrl, ↓reduceIte, j0, l1, Bool.false_and, Bool.false_eq_true, Matrix.mul_one]
    have hmat : (-Complex.I * ((1 * (-(0 : ℝ) + 1) * (2 : ℝ) ^ ((0 : Fin 1) : ℕ) : ℝ) : ℂ)) •
        apDiagMatrix (n := 1) 1 1 =
        Matrix.diagonal fun x : BitString 1 => -Complex.I * (apSeq 1 1 x : ℂ) := by
      rw [apDiagMatrix_eq_diagonal]
      ext y x
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hmat, exp_diagonal_complex, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    simp only [↓reduceIte, ← Complex.exp_add]
    congr 1
    have hx : (Cslib.BitString.equivFin 1 x0 : ℕ) = 0 := Cslib.BitString.val_equivFin_false 1
    simp only [apSeq_apply, hx, Nat.cast_zero, mul_zero, add_zero, Complex.ofReal_one, mul_one]
    ring
  rw [hLHS, hRHS] at hentry
  have h1 : Complex.exp (-Complex.I) = 1 := by
    have hmul : Complex.exp (-Complex.I) * Complex.exp (-Complex.I) =
        1 * Complex.exp (-Complex.I) := by
      rw [← Complex.exp_add, one_mul]
      have harg : -Complex.I + -Complex.I = -2 * Complex.I := by ring
      rw [harg, hentry]
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) hmul
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have him := congrArg Complex.im hk
  simp only [Complex.neg_im, Complex.I_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul,
    add_zero, sub_zero, mul_one, Complex.re_ofNat, Complex.im_ofNat] at him
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rcases lt_or_ge k 0 with hkneg | hkpos
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
    nlinarith
  · rcases eq_or_lt_of_le hkpos with rfl | hkgt
    · norm_num at him
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkgt
      nlinarith

/-! ### Explicit `Cslib.Quantum.Circuit` Implementation of `SELECT` -/

/-- Phase-shift and controlled-`R_Z` gates implementing a single `l_b`-controlled exponential
`exp(-i θ_b (-K L + H))` on wires `l_b` and `s_0, ..., s_{n-1}` (`1 + n` gates, arity `≤ 2`). -/
noncomputable def singleCtrlBlock (d d' n : ℕ) (b : Fin d') (θ_b c₀ δ_c : ℝ) :
    Circuit (d + d' + n) :=
  let αI := c₀ + δ_c * (((2 : ℝ) ^ n - 1) / 2)
  ⟨1, gateP (-(θ_b * αI)), embL d d' n b⟩ ::
    (List.finRange n).map fun k : Fin n =>
      ⟨2, ctrlGateRZ (-(θ_b * δ_c * (2 : ℝ) ^ (k : ℕ))), embLS d d' n b k⟩

/-- Controlled-phase and doubly-controlled-`R_Z` gates implementing a `(j_a, l_b)`-controlled
exponential `exp(-i θ_{a,b} L)` on wires `(j_a, l_b)` and `s_0, ..., s_{n-1}` (`1 + n` gates,
arity `≤ 3`, controlled on at most 2 ancilla qubits). -/
noncomputable def doubleCtrlBlock (d d' n : ℕ) (a : Fin d) (b : Fin d') (θ_ab a₀ δ_a : ℝ) :
    Circuit (d + d' + n) :=
  let αI := a₀ + δ_a * (((2 : ℝ) ^ n - 1) / 2)
  ⟨2, ctrlGateP (-(θ_ab * αI)), embJL d d' n a b⟩ ::
    (List.finRange n).map fun k : Fin n =>
      ⟨3, ccGateRZ (-(θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ))), embJLS d d' n a b k⟩

/-- The full explicit quantum circuit `selectCircuit : Cslib.Quantum.Circuit (d + d' + n)`
implementing `SELECT` for arithmetic-progression diagonal `L = apDiagMatrix a₀ δ_a` and
`H = apDiagMatrix b₀ δ_b` using gates controlled on at most two ancilla qubits
(`main.tex:905-948`). -/
noncomputable def selectCircuit (d d' n : ℕ) (K h_k h_t a₀ δ_a b₀ δ_b : ℝ) :
    Circuit (d + d' + n) :=
  ((List.finRange d').flatMap fun b : Fin d' =>
      singleCtrlBlock d d' n b (h_t * (2 : ℝ) ^ (b : ℕ)) (-K * a₀ + b₀) (-K * δ_a + δ_b)) ++
    ((List.finRange d).flatMap fun a : Fin d =>
      (List.finRange d').flatMap fun b : Fin d' =>
        doubleCtrlBlock d d' n a b (h_t * h_k * (2 : ℝ) ^ ((a : ℕ) + (b : ℕ))) a₀ δ_a)

/-- Exact gate count of `selectCircuit`: `(d' + d * d') * (n + 1)` gates. -/
theorem selectCircuit_length (d d' n : ℕ) (K h_k h_t a₀ δ_a b₀ δ_b : ℝ) :
    (selectCircuit d d' n K h_k h_t a₀ δ_a b₀ δ_b).length = (d' + d * d') * (n + 1) := by
  simp only [selectCircuit, List.length_append, List.length_flatMap, singleCtrlBlock,
    doubleCtrlBlock, List.length_cons, List.length_map, List.length_finRange, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

/-- Every gate in `selectCircuit` acts on at most 3 qubits (i.e. at most 2 control qubits). -/
theorem selectCircuit_max_arity (d d' n : ℕ) (K h_k h_t a₀ δ_a b₀ δ_b : ℝ)
    {g : PlacedGate (d + d' + n)}
    (hg : g ∈ selectCircuit d d' n K h_k h_t a₀ δ_a b₀ δ_b) :
    g.arity ≤ 3 := by
  simp only [selectCircuit, List.mem_append, List.mem_flatMap, singleCtrlBlock, doubleCtrlBlock,
    List.mem_cons, List.mem_map] at hg
  rcases hg with ⟨_, _, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, _, _, _, rfl | ⟨_, _, rfl⟩⟩ <;>
    (dsimp only; omega)

private theorem placed_diag_matrix {m k : ℕ} (A : Fin k ↪ Fin m) (U : Gate k)
    (φ : (Fin k → Bool) → ℝ)
    (hU : ∀ y x : Fin k → Bool,
      (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x =
        if y = x then Complex.exp (Complex.I * (φ x : ℂ)) else 0) :
    (Cslib.Quantum.place A U : Matrix (BitString m) (BitString m) ℂ) =
      Matrix.diagonal fun z : BitString m => Complex.exp (Complex.I * (φ (z ∘ A) : ℂ)) := by
  ext y x
  rw [Cslib.Quantum.place_apply, hU, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · rw [ite_eq_right (fun h => absurd h hyx)]
    refine ite_eq_right_iff.mpr fun h1 => ite_eq_right_iff.mpr fun h2 => absurd ?_ hyx
    funext j
    by_cases hj : ∃ i, A i = j
    · obtain ⟨i, rfl⟩ := hj
      exact congrFun h2 i
    · exact h1 j hj

private theorem sum_pow_two_fin' (n : ℕ) :
    ∑ k : Fin n, (2 : ℝ) ^ (k : ℕ) = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    ring

private theorem singleCtrlBlock_matrix (d d' n : ℕ) (b : Fin d') (θ_b c₀ δ_c : ℝ) :
    (Circuit.matrix (singleCtrlBlock d d' n b θ_b c₀ δ_c) :
        Matrix (BitString (d + d' + n)) (BitString (d + d' + n)) ℂ) =
      Matrix.diagonal fun z : BitString (d + d' + n) =>
        Complex.exp (Complex.I *
          (if z (wireL d d' n b) then
            -(θ_b * (c₀ + δ_c * ((Cslib.BitString.equivFin n (fun k => z (wireS d d' n k)) :
              ℕ) : ℝ)))
          else 0 : ℝ)) := by
  have hP : ((⟨1, gateP (-(θ_b * (c₀ + δ_c * (((2 : ℝ) ^ n - 1) / 2)))),
        embL d d' n b⟩ : PlacedGate (d + d' + n)).matrix :
        Matrix (BitString (d + d' + n)) (BitString (d + d' + n)) ℂ) =
      Matrix.diagonal fun z => Complex.exp (Complex.I *
        ((if z (wireL d d' n b) then
          -(θ_b * (c₀ + δ_c * (((2 : ℝ) ^ n - 1) / 2))) else 0 : ℝ) : ℂ)) := by
    rw [PlacedGate.matrix, placed_diag_matrix (embL d d' n b)
        (gateP (-(θ_b * (c₀ + δ_c * (((2 : ℝ) ^ n - 1) / 2)))))
        (fun x => if x 0 then -(θ_b * (c₀ + δ_c * (((2 : ℝ) ^ n - 1) / 2))) else 0)
        (fun y x => by
          rw [gateP_apply]
          by_cases hyx : y = x
          · subst hyx; cases y 0 <;> simp
          · simp [hyx])]
    ext y x
    simp only [Matrix.diagonal_apply, Function.comp_apply, embL_apply]
    by_cases h : y = x <;> simp [h]
  have hRZ : ∀ k : Fin n,
      ((⟨2, ctrlGateRZ (-(θ_b * δ_c * (2 : ℝ) ^ (k : ℕ))), embLS d d' n b k⟩ :
          PlacedGate (d + d' + n)).matrix :
          Matrix (BitString (d + d' + n)) (BitString (d + d' + n)) ℂ) =
        Matrix.diagonal fun z => Complex.exp (Complex.I *
          ((if z (wireL d d' n b) then
            (if z (wireS d d' n k) then
              -(θ_b * δ_c * (2 : ℝ) ^ (k : ℕ)) / 2
            else -(-(θ_b * δ_c * (2 : ℝ) ^ (k : ℕ)) / 2))
          else 0 : ℝ) : ℂ)) := by
    intro k
    rw [PlacedGate.matrix, placed_diag_matrix (embLS d d' n b k)
        (ctrlGateRZ (-(θ_b * δ_c * (2 : ℝ) ^ (k : ℕ))))
        (fun x => if x 0 then
          if x 1 then -(θ_b * δ_c * (2 : ℝ) ^ (k : ℕ)) / 2
          else -(-(θ_b * δ_c * (2 : ℝ) ^ (k : ℕ)) / 2)
        else 0)
        (fun y x => by
          rw [ctrlGateRZ_apply]
          by_cases hyx : y = x
          · subst hyx; cases y 0 <;> simp
          · simp [hyx])]
    ext y x
    simp only [Matrix.diagonal_apply, Function.comp_apply, embLS_zero, embLS_one]
    by_cases h : y = x <;> simp [h]
  have hind : ∀ l : List (Fin n),
      (Circuit.matrix (l.map fun k : Fin n =>
          (⟨2, ctrlGateRZ (-(θ_b * δ_c * (2 : ℝ) ^ (k : ℕ))), embLS d d' n b k⟩ :
            PlacedGate (d + d' + n))) :
          Matrix (BitString (d + d' + n)) (BitString (d + d' + n)) ℂ) =
        Matrix.diagonal fun z => Complex.exp (Complex.I *
          (((l.map fun k : Fin n =>
            if z (wireL d d' n b) then
              if z (wireS d d' n k) then -(θ_b * δ_c * (2 : ℝ) ^ (k : ℕ)) / 2
              else -(-(θ_b * δ_c * (2 : ℝ) ^ (k : ℕ)) / 2)
            else 0).sum : ℝ) : ℂ)) := by
    intro l
    induction l with
    | nil => ext y x; simp [Matrix.diagonal_apply, Matrix.one_apply]
    | cons k t iht =>
      simp only [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, iht, hRZ k,
        Matrix.diagonal_mul_diagonal, List.sum_cons, Complex.ofReal_add, mul_add]
      congr 1 with z
      rw [← Complex.exp_add, add_comm]
  simp only [singleCtrlBlock, Circuit.matrix_cons, Submonoid.coe_mul, hP, hind (List.finRange n),
    Matrix.diagonal_mul_diagonal]
  congr 1 with z
  rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  congr 2
  apply congrArg Complex.ofReal
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  have hfin : (List.finRange n).toFinset = Finset.univ := by ext k; simp
  rw [hfin]
  by_cases hlb : z (wireL d d' n b) = true
  · simp only [hlb, ↓reduceIte]
    rw [Cslib.BitString.val_equivFin_eq_sum]
    push_cast
    have hbit : ∀ k : Fin n,
        (if z (wireS d d' n k) = true then -(θ_b * δ_c * (2 : ℝ) ^ (k : ℕ)) / 2
          else -(-(θ_b * δ_c * (2 : ℝ) ^ (k : ℕ)) / 2)) =
          θ_b * δ_c * (2 : ℝ) ^ (k : ℕ) / 2 -
            θ_b * δ_c * ((z (wireS d d' n k)).toNat : ℝ) * (2 : ℝ) ^ (k : ℕ) := by
      intro k
      by_cases hzk : z (wireS d d' n k) = true
      · simp only [hzk, ↓reduceIte, Bool.toNat_true, Nat.cast_one]
        ring
      · have hzf : z (wireS d d' n k) = false := Bool.eq_false_iff.mpr hzk
        simp only [hzf, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.cast_zero]
        ring
    rw [Finset.sum_congr rfl fun k _ => hbit k, Finset.sum_sub_distrib]
    have h1 : (∑ k : Fin n, θ_b * δ_c * (2 : ℝ) ^ (k : ℕ) / 2) =
        θ_b * δ_c * (((2 : ℝ) ^ n - 1) / 2) := by
      have : (∑ k : Fin n, θ_b * δ_c * (2 : ℝ) ^ (k : ℕ) / 2) =
          (θ_b * δ_c / 2) * ∑ k : Fin n, (2 : ℝ) ^ (k : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, sum_pow_two_fin']
      ring
    have h2 : (∑ k : Fin n, θ_b * δ_c * ((z (wireS d d' n k)).toNat : ℝ) * (2 : ℝ) ^ (k : ℕ)) =
        θ_b * δ_c * ∑ k : Fin n, ((z (wireS d d' n k)).toNat : ℝ) * (2 : ℝ) ^ (k : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2]
    ring
  · simp [hlb]

private theorem doubleCtrlBlock_matrix (d d' n : ℕ) (a : Fin d) (b : Fin d') (θ_ab a₀ δ_a : ℝ) :
    (Circuit.matrix (doubleCtrlBlock d d' n a b θ_ab a₀ δ_a) :
        Matrix (BitString (d + d' + n)) (BitString (d + d' + n)) ℂ) =
      Matrix.diagonal fun z : BitString (d + d' + n) =>
        Complex.exp (Complex.I *
          (if z (wireJ d d' n a) && z (wireL d d' n b) then
            -(θ_ab * (a₀ + δ_a * ((Cslib.BitString.equivFin n (fun k => z (wireS d d' n k)) :
              ℕ) : ℝ)))
          else 0 : ℝ)) := by
  have hP : ((⟨2, ctrlGateP (-(θ_ab * (a₀ + δ_a * (((2 : ℝ) ^ n - 1) / 2)))),
        embJL d d' n a b⟩ : PlacedGate (d + d' + n)).matrix :
        Matrix (BitString (d + d' + n)) (BitString (d + d' + n)) ℂ) =
      Matrix.diagonal fun z => Complex.exp (Complex.I *
        ((if z (wireJ d d' n a) && z (wireL d d' n b) then
          -(θ_ab * (a₀ + δ_a * (((2 : ℝ) ^ n - 1) / 2))) else 0 : ℝ) : ℂ)) := by
    rw [PlacedGate.matrix, placed_diag_matrix (embJL d d' n a b)
        (ctrlGateP (-(θ_ab * (a₀ + δ_a * (((2 : ℝ) ^ n - 1) / 2)))))
        (fun x => if x 0 && x 1 then -(θ_ab * (a₀ + δ_a * (((2 : ℝ) ^ n - 1) / 2))) else 0)
        (fun y x => by
          rw [ctrlGateP_apply]
          by_cases hyx : y = x
          · subst hyx; cases y 0 <;> cases y 1 <;> simp
          · simp [hyx])]
    ext y x
    simp only [Matrix.diagonal_apply, Function.comp_apply, embJL_zero, embJL_one]
    by_cases h : y = x <;> simp [h]
  have hRZ : ∀ k : Fin n,
      ((⟨3, ccGateRZ (-(θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ))), embJLS d d' n a b k⟩ :
          PlacedGate (d + d' + n)).matrix :
          Matrix (BitString (d + d' + n)) (BitString (d + d' + n)) ℂ) =
        Matrix.diagonal fun z => Complex.exp (Complex.I *
          ((if z (wireJ d d' n a) && z (wireL d d' n b) then
            (if z (wireS d d' n k) then
              -(θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ)) / 2
            else -(-(θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ)) / 2))
          else 0 : ℝ) : ℂ)) := by
    intro k
    rw [PlacedGate.matrix, placed_diag_matrix (embJLS d d' n a b k)
        (ccGateRZ (-(θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ))))
        (fun x => if x 0 && x 1 then
          if x 2 then -(θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ)) / 2
          else -(-(θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ)) / 2)
        else 0)
        (fun y x => by
          rw [ccGateRZ_apply]
          by_cases hyx : y = x
          · subst hyx; cases y 0 <;> cases y 1 <;> simp
          · simp [hyx])]
    ext y x
    simp only [Matrix.diagonal_apply, Function.comp_apply, embJLS_zero, embJLS_one, embJLS_two]
    by_cases h : y = x <;> simp [h]
  have hind : ∀ l : List (Fin n),
      (Circuit.matrix (l.map fun k : Fin n =>
          (⟨3, ccGateRZ (-(θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ))), embJLS d d' n a b k⟩ :
            PlacedGate (d + d' + n))) :
          Matrix (BitString (d + d' + n)) (BitString (d + d' + n)) ℂ) =
        Matrix.diagonal fun z => Complex.exp (Complex.I *
          (((l.map fun k : Fin n =>
            if z (wireJ d d' n a) && z (wireL d d' n b) then
              if z (wireS d d' n k) then -(θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ)) / 2
              else -(-(θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ)) / 2)
            else 0).sum : ℝ) : ℂ)) := by
    intro l
    induction l with
    | nil => ext y x; simp [Matrix.diagonal_apply, Matrix.one_apply]
    | cons k t iht =>
      simp only [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, iht, hRZ k,
        Matrix.diagonal_mul_diagonal, List.sum_cons, Complex.ofReal_add, mul_add]
      congr 1 with z
      rw [← Complex.exp_add, add_comm]
  simp only [doubleCtrlBlock, Circuit.matrix_cons, Submonoid.coe_mul, hP, hind (List.finRange n),
    Matrix.diagonal_mul_diagonal]
  congr 1 with z
  rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  congr 2
  apply congrArg Complex.ofReal
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  have hfin : (List.finRange n).toFinset = Finset.univ := by ext k; simp
  rw [hfin]
  by_cases hc : (z (wireJ d d' n a) && z (wireL d d' n b)) = true
  · simp only [hc, ↓reduceIte]
    rw [Cslib.BitString.val_equivFin_eq_sum]
    push_cast
    have hbit : ∀ k : Fin n,
        (if z (wireS d d' n k) = true then -(θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ)) / 2
          else -(-(θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ)) / 2)) =
          θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ) / 2 -
            θ_ab * δ_a * ((z (wireS d d' n k)).toNat : ℝ) * (2 : ℝ) ^ (k : ℕ) := by
      intro k
      by_cases hzk : z (wireS d d' n k) = true
      · simp only [hzk, ↓reduceIte, Bool.toNat_true, Nat.cast_one]
        ring
      · have hzf : z (wireS d d' n k) = false := Bool.eq_false_iff.mpr hzk
        simp only [hzf, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.cast_zero]
        ring
    rw [Finset.sum_congr rfl fun k _ => hbit k, Finset.sum_sub_distrib]
    have h1 : (∑ k : Fin n, θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ) / 2) =
        θ_ab * δ_a * (((2 : ℝ) ^ n - 1) / 2) := by
      have : (∑ k : Fin n, θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ) / 2) =
          (θ_ab * δ_a / 2) * ∑ k : Fin n, (2 : ℝ) ^ (k : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, sum_pow_two_fin']
      ring
    have h2 : (∑ k : Fin n, θ_ab * δ_a * ((z (wireS d d' n k)).toNat : ℝ) * (2 : ℝ) ^ (k : ℕ)) =
        θ_ab * δ_a * ∑ k : Fin n, ((z (wireS d d' n k)).toNat : ℝ) * (2 : ℝ) ^ (k : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2]
    ring
  · simp [hc]

private theorem circuit_matrix_flatMap_diag {m : ℕ} {α : Type*} (l : List α)
    (C : α → Circuit m) (φ : α → BitString m → ℝ)
    (hC : ∀ a, (Circuit.matrix (C a) : Matrix (BitString m) (BitString m) ℂ) =
      Matrix.diagonal fun z => Complex.exp (Complex.I * (φ a z : ℂ))) :
    (Circuit.matrix (l.flatMap C) : Matrix (BitString m) (BitString m) ℂ) =
      Matrix.diagonal fun z =>
        Complex.exp (Complex.I * (((l.map fun a => φ a z).sum : ℝ) : ℂ)) := by
  induction l with
  | nil => ext y x; simp [Matrix.diagonal_apply, Matrix.one_apply]
  | cons a t ih =>
    simp only [List.flatMap_cons, Circuit.matrix_append, Submonoid.coe_mul, ih, hC a,
      Matrix.diagonal_mul_diagonal, List.map_cons, List.sum_cons, Complex.ofReal_add, mul_add]
    congr 1 with z
    rw [← Complex.exp_add, add_comm]

/-- **Exact Circuit Implementation Theorem (`main.tex:905-948`)**:
Reindexed along `regEquiv d d' n`, the unitary matrix of `selectCircuit` equals the exact
`selectOp` operator for arithmetic-progression diagonal `L = apDiagMatrix a₀ δ_a` and
`H = apDiagMatrix b₀ δ_b` (both `L = H` and independent `L ≠ H`). -/
theorem selectCircuit_matrix_eq_selectOp (d d' n : ℕ) (K h_k h_t a₀ δ_a b₀ δ_b : ℝ) :
    (Circuit.matrix (selectCircuit d d' n K h_k h_t a₀ δ_a b₀ δ_b) :
        Matrix (BitString (d + d' + n)) (BitString (d + d' + n)) ℂ).submatrix
      (regEquiv d d' n) (regEquiv d d' n) =
      selectOp (d := d) (d' := d') K h_k h_t
        (apDiagMatrix (n := n) a₀ δ_a) (apDiagMatrix (n := n) b₀ δ_b) := by
  have hsingle :
      (Circuit.matrix ((List.finRange d').flatMap fun b : Fin d' =>
          singleCtrlBlock d d' n b (h_t * (2 : ℝ) ^ (b : ℕ)) (-K * a₀ + b₀) (-K * δ_a + δ_b)) :
        Matrix (BitString (d + d' + n)) (BitString (d + d' + n)) ℂ) =
      Matrix.diagonal fun z => Complex.exp (Complex.I *
        ((∑ b : Fin d', if z (wireL d d' n b) then
          -(h_t * (2 : ℝ) ^ (b : ℕ) *
            ((-K * a₀ + b₀) + (-K * δ_a + δ_b) *
              ((Cslib.BitString.equivFin n (fun k => z (wireS d d' n k)) : ℕ) : ℝ)))
        else 0 : ℝ) : ℂ)) := by
    rw [circuit_matrix_flatMap_diag (List.finRange d') _ _
      (fun b => singleCtrlBlock_matrix d d' n b _ _ _)]
    congr 1 with z
  have hdouble :
      (Circuit.matrix ((List.finRange d).flatMap fun a : Fin d =>
          (List.finRange d').flatMap fun b : Fin d' =>
            doubleCtrlBlock d d' n a b (h_t * h_k * (2 : ℝ) ^ ((a : ℕ) + (b : ℕ))) a₀ δ_a) :
        Matrix (BitString (d + d' + n)) (BitString (d + d' + n)) ℂ) =
      Matrix.diagonal fun z => Complex.exp (Complex.I *
        ((∑ a : Fin d, ∑ b : Fin d', if z (wireJ d d' n a) && z (wireL d d' n b) then
          -(h_t * h_k * (2 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
            (a₀ + δ_a * ((Cslib.BitString.equivFin n (fun k => z (wireS d d' n k)) : ℕ) : ℝ)))
        else 0 : ℝ) : ℂ)) := by
    rw [circuit_matrix_flatMap_diag (List.finRange d) _ _ (fun a =>
      circuit_matrix_flatMap_diag (List.finRange d') _ _ (fun b =>
        doubleCtrlBlock_matrix d d' n a b _ _ _))]
    congr 1 with z
  have hcirc : (Circuit.matrix (selectCircuit d d' n K h_k h_t a₀ δ_a b₀ δ_b) :
      Matrix (BitString (d + d' + n)) (BitString (d + d' + n)) ℂ) =
      Matrix.diagonal fun z => Complex.exp (Complex.I *
        (((∑ b : Fin d', if z (wireL d d' n b) then
            -(h_t * (2 : ℝ) ^ (b : ℕ) *
              ((-K * a₀ + b₀) + (-K * δ_a + δ_b) *
                ((Cslib.BitString.equivFin n (fun k => z (wireS d d' n k)) : ℕ) : ℝ)))
          else 0) +
          (∑ a : Fin d, ∑ b : Fin d', if z (wireJ d d' n a) && z (wireL d d' n b) then
            -(h_t * h_k * (2 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
              (a₀ + δ_a * ((Cslib.BitString.equivFin n (fun k => z (wireS d d' n k)) : ℕ) : ℝ)))
          else 0) : ℝ) : ℂ)) := by
    rw [selectCircuit, Circuit.matrix_append, Submonoid.coe_mul, hsingle, hdouble,
      Matrix.diagonal_mul_diagonal]
    congr 1 with z
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, add_comm]
  rw [hcirc]
  ext ⟨⟨j₁, l₁⟩, y⟩ ⟨⟨j₂, l₂⟩, x⟩
  rw [Matrix.submatrix_apply, Matrix.diagonal_apply, selectOp_apply,
    apDiagMatrix_eq_diagonal, apDiagMatrix_eq_diagonal, lapLchsUnitary_diagonal]
  have heqv : (regEquiv d d' n ((j₁, l₁), y) = regEquiv d d' n ((j₂, l₂), x)) ↔
      ((j₁, l₁) = (j₂, l₂) ∧ y = x) := by
    rw [(regEquiv d d' n).injective.eq_iff, Prod.mk.injEq]
  rw [if_congr heqv rfl rfl]
  by_cases hp : (j₁, l₁) = (j₂, l₂)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    simp only [true_and, ↓reduceIte, Matrix.diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      congr 1
      have hJ : ∀ a, regEquiv d d' n ((j₁, l₁), y) (wireJ d d' n a) = j₁ a :=
        regEquiv_wireJ d d' n j₁ l₁ y
      have hL : ∀ b, regEquiv d d' n ((j₁, l₁), y) (wireL d d' n b) = l₁ b :=
        regEquiv_wireL d d' n j₁ l₁ y
      have hS : (fun k => regEquiv d d' n ((j₁, l₁), y) (wireS d d' n k)) = y :=
        funext (regEquiv_wireS d d' n j₁ l₁ y)
      simp_rw [hJ, hL, hS]
      have hsum1 : (∑ b : Fin d', if l₁ b = true then
          -(h_t * (2 : ℝ) ^ (b : ℕ) *
            ((-K * a₀ + b₀) + (-K * δ_a + δ_b) * ((Cslib.BitString.equivFin n y : ℕ) : ℝ)))
          else 0) =
          -(gridT h_t l₁ * ((-K) * apSeq a₀ δ_a y + apSeq b₀ δ_b y)) := by
        have hterm : ∀ b : Fin d', (if l₁ b = true then
            -(h_t * (2 : ℝ) ^ (b : ℕ) *
              ((-K * a₀ + b₀) + (-K * δ_a + δ_b) * ((Cslib.BitString.equivFin n y : ℕ) : ℝ)))
            else 0) =
            -(((l₁ b).toNat : ℝ) * (2 : ℝ) ^ (b : ℕ) * h_t *
              ((-K) * apSeq a₀ δ_a y + apSeq b₀ δ_b y)) := by
          intro b
          cases l₁ b <;> simp [apSeq_apply]; ring
        simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, gridT_apply,
          Cslib.BitString.val_equivFin_eq_sum]
        push_cast
        ring
      have hsum2 : (∑ a : Fin d, ∑ b : Fin d', if (j₁ a && l₁ b) = true then
          -(h_t * h_k * (2 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
            (a₀ + δ_a * ((Cslib.BitString.equivFin n y : ℕ) : ℝ)))
          else 0) =
          -(gridT h_t l₁ * (((Cslib.BitString.equivFin d j₁ : ℕ) : ℝ) * h_k *
            apSeq a₀ δ_a y)) := by
        have hterm : ∀ a : Fin d, ∀ b : Fin d', (if (j₁ a && l₁ b) = true then
            -(h_t * h_k * (2 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
              (a₀ + δ_a * ((Cslib.BitString.equivFin n y : ℕ) : ℝ)))
            else 0) =
            -((((j₁ a).toNat : ℝ) * (2 : ℝ) ^ (a : ℕ)) *
              (((l₁ b).toNat : ℝ) * (2 : ℝ) ^ (b : ℕ)) *
              (h_t * h_k * apSeq a₀ δ_a y)) := by
          intro a b
          cases j₁ a <;> cases l₁ b <;> simp [apSeq_apply, pow_add]; ring
        simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          gridT_apply, Cslib.BitString.val_equivFin_eq_sum]
        push_cast
        congr 1
        rw [← Finset.sum_mul]
        ring
      rw [hsum1, hsum2, gridK_apply]
      push_cast
      ring
    · simp [hyx]
  · simp [hp]

/-! ### Elementary 1- and 2-Qubit Decomposition of `CC-R_Z` and `SELECT` -/

private def emb2of3 {m : ℕ} (e : Fin 3 ↪ Fin m) (i j : Fin 3) (hij : i ≠ j) :
    Fin 2 ↪ Fin m where
  toFun := ![e i, e j]
  inj' u v huv := by
    fin_cases u <;> fin_cases v <;>
      first | rfl | (exfalso; exact hij (e.injective (by simpa using huv))) |
        (exfalso; exact hij (e.injective (by simpa using huv)).symm)

private theorem emb2of3_zero {m : ℕ} (e : Fin 3 ↪ Fin m) (i j : Fin 3) (hij : i ≠ j) :
    emb2of3 e i j hij 0 = e i := rfl

private theorem emb2of3_one {m : ℕ} (e : Fin 3 ↪ Fin m) (i j : Fin 3) (hij : i ≠ j) :
    emb2of3 e i j hij 1 = e j := rfl

/-- Explicit 5-gate decomposition of `CC-R_Z(θ)` into 2-qubit gates (`C-R_Z` and `CNOT`):
`C-R_Z(θ/2)_{c1,t}, C-R_Z(θ/2)_{c2,t}, CNOT_{c1,c2}, C-R_Z(-θ/2)_{c2,t}, CNOT_{c1,c2}`. -/
noncomputable def ccRZToTwoQubit {m : ℕ} (θ : ℝ) (e : Fin 3 ↪ Fin m) : Circuit m :=
  [⟨2, ctrlGateRZ (θ / 2), emb2of3 e 0 2 (by decide)⟩,
   ⟨2, ctrlGateRZ (θ / 2), emb2of3 e 1 2 (by decide)⟩,
   ⟨2, Gate.cnot, emb2of3 e 0 1 (by decide)⟩,
   ⟨2, ctrlGateRZ (-(θ / 2)), emb2of3 e 1 2 (by decide)⟩,
   ⟨2, Gate.cnot, emb2of3 e 0 1 (by decide)⟩]

/-- Exact unitary equivalence: the 5-gate 2-qubit circuit `ccRZToTwoQubit θ e` implements
`PlacedGate.mk 3 (ccGateRZ θ) e` with zero error. -/
theorem ccRZToTwoQubit_matrix {m : ℕ} (θ : ℝ) (e : Fin 3 ↪ Fin m) :
    (Circuit.matrix (ccRZToTwoQubit θ e) : Matrix (BitString m) (BitString m) ℂ) =
      ((PlacedGate.mk 3 (ccGateRZ θ) e).matrix : Matrix (BitString m) (BitString m) ℂ) := by
  have heval : ∀ x : BitString m,
      Circuit.eval (ccRZToTwoQubit θ e) (Cslib.Quantum.ket x) =
        (PlacedGate.mk 3 (ccGateRZ θ) e).eval (Cslib.Quantum.ket x) := by
    intro x
    have hdiag_eval : ∀ (i j : Fin 3) (hij : i ≠ j) (ψ : ℝ) (z : BitString m),
        (PlacedGate.mk 2 (ctrlGateRZ ψ) (emb2of3 e i j hij)).eval (Cslib.Quantum.ket z) =
          (if z (e i) then
            Complex.exp (Complex.I * ((if z (e j) then ψ / 2 else -(ψ / 2) : ℝ) : ℂ))
          else 1) • Cslib.Quantum.ket z := by
      intro i j hij ψ z
      ext y
      rw [PlacedGate.eval_ket_apply, PlacedGate.matrix,
        placed_diag_matrix (emb2of3 e i j hij) (ctrlGateRZ ψ)
          (fun w => if w 0 then if w 1 then ψ / 2 else -(ψ / 2) else 0)
          (fun u v => by
            rw [ctrlGateRZ_apply]
            by_cases huv : u = v
            · subst huv; cases u 0 <;> simp
            · simp [huv])]
      rw [Matrix.diagonal_apply, WithLp.ofLp_smul, Pi.smul_apply, Cslib.Quantum.ket_apply,
        smul_eq_mul]
      by_cases hyz : y = z
      · subst hyz
        simp only [↓reduceIte, mul_one, Function.comp_apply, emb2of3_zero, emb2of3_one]
        by_cases hyi : y (e i) = true
        · simp only [hyi, ↓reduceIte]
          rfl
        · simp [hyi]
      · simp [hyz]
    have hcnot_eval : ∀ (h01 : (0 : Fin 3) ≠ 1) (z : BitString m),
        (PlacedGate.mk 2 Gate.cnot (emb2of3 e 0 1 h01)).eval (Cslib.Quantum.ket z) =
          Cslib.Quantum.ket (Function.update z (e 1) (z (e 1) ^^ z (e 0))) := by
      intro h01 z
      have hperm := PlacedGate.eval_ofPerm_ket
        ((Function.Involutive.toPerm (fun w : Fin 2 → Bool => Function.update w 1 (w 1 ^^ w 0))
          (fun w => by funext i; fin_cases i <;> simp [Function.update])))
        (emb2of3 e 0 1 h01) z
      rw [show Gate.cnot = Gate.ofPerm _ from rfl, hperm]
      congr 1
      funext w
      dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
      by_cases hw0 : w = e 0
      · subst hw0
        have h := Cslib.Quantum.splitEquiv_symm_apply_wire (emb2of3 e 0 1 h01)
          (Function.update (z ∘ emb2of3 e 0 1 h01) 1
            ((z ∘ emb2of3 e 0 1 h01) 1 ^^ (z ∘ emb2of3 e 0 1 h01) 0))
          (Cslib.Quantum.splitEquiv (emb2of3 e 0 1 h01) z).2 0
        have hne : e 0 ≠ e 1 := fun heq => h01 (e.injective heq)
        rw [emb2of3_zero] at h
        rw [h, Function.update_of_ne (by decide), Function.update_of_ne hne,
          Function.comp_apply, emb2of3_zero]
      · by_cases hw1 : w = e 1
        · subst hw1
          have h := Cslib.Quantum.splitEquiv_symm_apply_wire (emb2of3 e 0 1 h01)
            (Function.update (z ∘ emb2of3 e 0 1 h01) 1
              ((z ∘ emb2of3 e 0 1 h01) 1 ^^ (z ∘ emb2of3 e 0 1 h01) 0))
            (Cslib.Quantum.splitEquiv (emb2of3 e 0 1 h01) z).2 1
          rw [emb2of3_one] at h
          rw [h, Function.update_self, Function.update_self, Function.comp_apply,
            Function.comp_apply, emb2of3_one, emb2of3_zero]
        · have hnot : ¬∃ i, emb2of3 e 0 1 h01 i = w := by
            rintro ⟨i, hi⟩
            fin_cases i
            · change e 0 = w at hi; exact hw0 hi.symm
            · change e 1 = w at hi; exact hw1 hi.symm
          have h := Cslib.Quantum.splitEquiv_symm_apply_of_not (emb2of3 e 0 1 h01)
            (Function.update (z ∘ emb2of3 e 0 1 h01) 1
              ((z ∘ emb2of3 e 0 1 h01) 1 ^^ (z ∘ emb2of3 e 0 1 h01) 0))
            (Cslib.Quantum.splitEquiv (emb2of3 e 0 1 h01) z).2 w hnot
          rw [h, Cslib.Quantum.splitEquiv_apply_snd, Function.update_of_ne hw1]
    have hcc_eval : (PlacedGate.mk 3 (ccGateRZ θ) e).eval (Cslib.Quantum.ket x) =
        (if x (e 0) && x (e 1) then
          Complex.exp (Complex.I * ((if x (e 2) then θ / 2 else -(θ / 2) : ℝ) : ℂ))
        else 1) • Cslib.Quantum.ket x := by
      ext y
      rw [PlacedGate.eval_ket_apply, PlacedGate.matrix,
        placed_diag_matrix e (ccGateRZ θ)
          (fun w => if w 0 && w 1 then if w 2 then θ / 2 else -(θ / 2) else 0)
          (fun u v => by
            rw [ccGateRZ_apply]
            by_cases huv : u = v
            · subst huv; cases u 0 <;> cases u 1 <;> simp
            · simp [huv])]
      rw [Matrix.diagonal_apply, WithLp.ofLp_smul, Pi.smul_apply, Cslib.Quantum.ket_apply,
        smul_eq_mul]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, mul_one, Function.comp_apply]
        cases y (e 0) <;> cases y (e 1) <;> simp
      · simp [hyx]
    have hne01 : e 0 ≠ e 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (e.injective h)
    have hne21 : e 2 ≠ e 1 := fun h => (by decide : (2 : Fin 3) ≠ 1) (e.injective h)
    have hupd_inv :
        Function.update (Function.update x (e 1) (x (e 1) ^^ x (e 0))) (e 1)
          (Function.update x (e 1) (x (e 1) ^^ x (e 0)) (e 1) ^^
            Function.update x (e 1) (x (e 1) ^^ x (e 0)) (e 0)) = x := by
      funext w
      by_cases hw : w = e 1
      · subst hw
        simp [Function.update, hne01]
      · simp [Function.update, hw]
    simp only [ccRZToTwoQubit, Circuit.eval_cons, Circuit.eval_nil]
    rw [hdiag_eval 0 2 (by decide) (θ / 2) x, map_smul, map_smul, map_smul, map_smul,
      hdiag_eval 1 2 (by decide) (θ / 2) x, map_smul, map_smul, map_smul,
      hcnot_eval (by decide) x,
      hdiag_eval 1 2 (by decide) (-(θ / 2)), map_smul, hcnot_eval (by decide), hupd_inv,
      hcc_eval, smul_smul, smul_smul]
    congr 1
    simp only [Function.update_self, Function.update_of_ne hne21]
    cases hx0 : x (e 0) <;> cases hx1 : x (e 1) <;> cases hx2 : x (e 2)
    · simp
    · simp
    · simp only [Bool.xor_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul,
        ← Complex.exp_add]
      rw [← Complex.exp_zero]; congr 1; push_cast; ring
    · simp only [Bool.xor_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul,
        ← Complex.exp_add]
      rw [← Complex.exp_zero]; congr 1; push_cast; ring
    · simp only [Bool.false_xor, Bool.true_and, Bool.false_eq_true, ↓reduceIte, mul_one,
        ← Complex.exp_add]
      rw [← Complex.exp_zero]; congr 1; push_cast; ring
    · simp only [Bool.false_xor, Bool.true_and, Bool.false_eq_true, ↓reduceIte, mul_one,
        ← Complex.exp_add]
      rw [← Complex.exp_zero]; congr 1; push_cast; ring
    · simp only [Bool.true_xor, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        mul_one, ← Complex.exp_add]
      congr 1; push_cast; ring
    · simp only [Bool.true_xor, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        mul_one, ← Complex.exp_add]
      congr 1; push_cast; ring
  ext y x
  have h1 := congrArg (fun v : Cslib.Quantum.Qubits m => v.ofLp y) (heval x)
  simpa only [Circuit.eval, PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
    dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] using h1

/-- Elementary 1- and 2-qubit implementation of `SELECT`, replacing each `CC-R_Z` in
`selectCircuit` by its 5-gate 2-qubit decomposition `ccRZToTwoQubit`. -/
noncomputable def selectTwoQubitCircuit (d d' n : ℕ) (K h_k h_t a₀ δ_a b₀ δ_b : ℝ) :
    Circuit (d + d' + n) :=
  ((List.finRange d').flatMap fun b : Fin d' =>
      singleCtrlBlock d d' n b (h_t * (2 : ℝ) ^ (b : ℕ)) (-K * a₀ + b₀) (-K * δ_a + δ_b)) ++
    ((List.finRange d).flatMap fun a : Fin d =>
      (List.finRange d').flatMap fun b : Fin d' =>
        let θ_ab := h_t * h_k * (2 : ℝ) ^ ((a : ℕ) + (b : ℕ))
        let αI := a₀ + δ_a * (((2 : ℝ) ^ n - 1) / 2)
        ⟨2, ctrlGateP (-(θ_ab * αI)), embJL d d' n a b⟩ ::
          (List.finRange n).flatMap fun k : Fin n =>
            ccRZToTwoQubit (-(θ_ab * δ_a * (2 : ℝ) ^ (k : ℕ))) (embJLS d d' n a b k))

/-- `selectTwoQubitCircuit` computes the exact same unitary matrix as `selectCircuit` (hence
`selectOp`). -/
theorem selectTwoQubitCircuit_matrix_eq_selectOp (d d' n : ℕ) (K h_k h_t a₀ δ_a b₀ δ_b : ℝ) :
    (Circuit.matrix (selectTwoQubitCircuit d d' n K h_k h_t a₀ δ_a b₀ δ_b) :
        Matrix (BitString (d + d' + n)) (BitString (d + d' + n)) ℂ).submatrix
      (regEquiv d d' n) (regEquiv d d' n) =
      selectOp (d := d) (d' := d') K h_k h_t
        (apDiagMatrix (n := n) a₀ δ_a) (apDiagMatrix (n := n) b₀ δ_b) := by
  have heq : Circuit.matrix (selectTwoQubitCircuit d d' n K h_k h_t a₀ δ_a b₀ δ_b) =
      Circuit.matrix (selectCircuit d d' n K h_k h_t a₀ δ_a b₀ δ_b) := by
    have hflat : ∀ {α : Type} (l : List α) (C₁ C₂ : α → List (PlacedGate (d + d' + n))),
        (∀ x, Circuit.matrix (C₁ x) = Circuit.matrix (C₂ x)) →
        Circuit.matrix (l.flatMap C₁) = Circuit.matrix (l.flatMap C₂) := by
      intro α l C₁ C₂ h
      induction l with
      | nil => rfl
      | cons x t ih => simp [Circuit.matrix_append, h x, ih]
    rw [selectTwoQubitCircuit, selectCircuit, Circuit.matrix_append, Circuit.matrix_append]
    congr 1
    refine hflat (List.finRange d) _ _ fun a => hflat (List.finRange d') _ _ fun b => ?_
    simp only [doubleCtrlBlock, Circuit.matrix_cons]
    congr 1
    have hinner : ∀ l : List (Fin n),
        Circuit.matrix (l.flatMap fun k : Fin n =>
          ccRZToTwoQubit (-(h_t * h_k * (2 : ℝ) ^ ((a : ℕ) + (b : ℕ)) * δ_a * (2 : ℝ) ^ (k : ℕ)))
            (embJLS d d' n a b k)) =
        Circuit.matrix (l.map fun k : Fin n =>
          (⟨3, ccGateRZ (-(h_t * h_k * (2 : ℝ) ^ ((a : ℕ) + (b : ℕ)) * δ_a * (2 : ℝ) ^ (k : ℕ))),
            embJLS d d' n a b k⟩ : PlacedGate (d + d' + n))) := by
      intro l
      induction l with
      | nil => rfl
      | cons k t ih =>
        simp only [List.flatMap_cons, List.map_cons, Circuit.matrix_append, Circuit.matrix_cons, ih]
        congr 1
        exact Subtype.ext (ccRZToTwoQubit_matrix _ _)
    exact hinner (List.finRange n)
  rw [heq]
  exact selectCircuit_matrix_eq_selectOp d d' n K h_k h_t a₀ δ_a b₀ δ_b

/-- Exact gate count of `selectTwoQubitCircuit`: `d' * (n + 1) + d * d' * (5 * n + 1)`. -/
theorem selectTwoQubitCircuit_length (d d' n : ℕ) (K h_k h_t a₀ δ_a b₀ δ_b : ℝ) :
    (selectTwoQubitCircuit d d' n K h_k h_t a₀ δ_a b₀ δ_b).length =
      d' * (n + 1) + d * d' * (5 * n + 1) := by
  simp only [selectTwoQubitCircuit, List.length_append, List.length_flatMap, singleCtrlBlock,
    ccRZToTwoQubit, List.length_cons, List.length_nil, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-- Every gate in `selectTwoQubitCircuit` is a 1- or 2-qubit gate (`arity ≤ 2`). -/
theorem selectTwoQubitCircuit_max_arity (d d' n : ℕ) (K h_k h_t a₀ δ_a b₀ δ_b : ℝ)
    {g : PlacedGate (d + d' + n)}
    (hg : g ∈ selectTwoQubitCircuit d d' n K h_k h_t a₀ δ_a b₀ δ_b) :
    g.arity ≤ 2 := by
  simp only [selectTwoQubitCircuit, List.mem_append, List.mem_flatMap, singleCtrlBlock,
    ccRZToTwoQubit, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
  rcases hg with ⟨_, _, rfl | ⟨_, _, rfl⟩⟩ |
    ⟨_, _, _, _, rfl | ⟨_, _, rfl | rfl | rfl | rfl | rfl⟩⟩ <;> (dsimp only; omega)

/-! ### Section 4.1 & 4.2 & 4.5: Width `O(log N)` and Gate Complexity `O((log N)^3)` -/

/-- **Section 4.1 (`main.tex:487-488`) — Circuit Width Complexity**:
For an `N × N` QLT with `N = 2^n` and `d = d' = n`, the total circuit width `d + d' + n = 3n`
scales as `O(log N)`. -/
theorem qlt_circuit_width_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ((n + n + n : ℕ) : ℝ))
      (fun n : ℕ => Real.log ((2 ^ n : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3 / Real.log 2, Filter.eventually_atTop.mpr ⟨1, fun n _ => ?_⟩⟩
  have hlog : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hcancel : 3 / Real.log 2 * ((n : ℝ) * Real.log 2) = 3 * (n : ℝ) := by
    field_simp [hlog2.ne']
  rw [hcancel]
  push_cast
  linarith

/-- **Section 4.2 & 4.5 (`main.tex:171`, `main.tex:939-948`) — Polylogarithmic Gate Complexity**:
For `N = 2^n` and `d = d' = n`, the gate count `(selectCircuit n n n ...).length = (n + n^2)(n + 1)`
scales as `O((log N)^3)`. -/
theorem qlt_select_gate_complexity_isBigO (K h_k h_t a₀ δ_a b₀ δ_b : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (((selectCircuit n n n K h_k h_t a₀ δ_a b₀ δ_b).length : ℕ) : ℝ))
      (fun n : ℕ => (Real.log ((2 ^ n : ℕ) : ℝ)) ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 / (Real.log 2) ^ 3, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  rw [selectCircuit_length]
  have hlog : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcube : (((n + n * n) * (n + 1) : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ 3 := by
    push_cast
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hcancel : 4 / Real.log 2 ^ 3 * ((n : ℝ) * Real.log 2) ^ 3 = 4 * (n : ℝ) ^ 3 := by
    have hne : Real.log 2 ^ 3 ≠ 0 := pow_ne_zero 3 hlog2.ne'
    field_simp [hne]
  linarith

/-- **Elementary 2-Qubit Polylogarithmic Gate Complexity**:
Even after decomposing every doubly-controlled `R_Z` into 5 two-qubit gates, the elementary 1- and
2-qubit circuit `selectTwoQubitCircuit` has gate complexity `O((log N)^3)`. -/
theorem qlt_select_twoQubit_gate_complexity_isBigO (K h_k h_t a₀ δ_a b₀ δ_b : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ =>
        (((selectTwoQubitCircuit n n n K h_k h_t a₀ δ_a b₀ δ_b).length : ℕ) : ℝ))
      (fun n : ℕ => (Real.log ((2 ^ n : ℕ) : ℝ)) ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨8 / (Real.log 2) ^ 3, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  rw [selectTwoQubitCircuit_length]
  have hlog : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcube : ((n * (n + 1) + n * n * (5 * n + 1) : ℕ) : ℝ) ≤ 8 * (n : ℝ) ^ 3 := by
    push_cast
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hcancel : 8 / Real.log 2 ^ 3 * ((n : ℝ) * Real.log 2) ^ 3 = 8 * (n : ℝ) ^ 3 := by
    have hne : Real.log 2 ^ 3 ≠ 0 := pow_ne_zero 3 hlog2.ne'
    field_simp [hne]
  linarith

end Papers.arxiv_2512_17980
