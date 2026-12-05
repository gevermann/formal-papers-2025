module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05176.HenselGcdProg
public import Papers.arxiv_2511_05176.SplitClaims

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Linear-System Solver for the Split Algorithm

Formalizes the shared Step-3 linear-system predicate `IsSplitConSol` and the deterministic
linear-algebraic solver `splitConSolProg` in `FieldProg F`, reducing both `(U, V)` and
`(E, F_poly)` systems to homogeneous linear algebra over `F` via `bivarModXSubCPowProg`,
`polyModMonicPowProg`, and `solveHomogProg` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.IsSplitConSol`,
  `Papers.arxiv_2511_05176.isSplitConSol_splitParams_iff_U`,
  `Papers.arxiv_2511_05176.isSplitConSol_splitParams_iff_E`:
  unified Step-3 linear-system solution predicate and equivalences with `IsSplitSysUSol` and
  `IsSplitSysESol`.
* `Papers.arxiv_2511_05176.splitConSolProg`, `Papers.arxiv_2511_05176.splitConSolProg_spec`,
  `Papers.arxiv_2511_05176.cost_splitConSolProg`:
  deterministic homogeneous solver returning `some (U, V)` or `none` (proving non-existence) in
  at most `1000 * (M + D_U + dP + dXP + dq + 1) ^ 6` elementary field operations.

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  - Section 6.2, `\label{algo:split}` (Step 3 linear systems): `IsSplitConSol`,
    `isSplitConSol_splitParams_iff_U`, `isSplitConSol_splitParams_iff_E`, `splitConSolProg`,
    `splitConSolProg_spec`, `cost_splitConSolProg`.
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate
open scoped Polynomial Polynomial.Bivariate

universe u

/-! ### 1. Unified Linear-System Solution Predicate -/

section SplitSystemPredicate

variable {F : Type*} [CommRing F]

/-- Unified Step-3 linear-system solution predicate for `(U, V)` with modulus `(X - C α) ^ M`:
`V ≠ 0`, `U * q_t - V ∈ bivarXIdeal α M`, `U.natDegree ≤ D_U`, `V.natDegree ≤ dP - 1`,
`degX U ≤ M - 1`, and `degX V ≤ dXP`. -/
def IsSplitConSol (M D_U dP dXP : ℕ) (α : F) (q_t U V : F[X][Y]) : Prop :=
  V ≠ 0 ∧ U * q_t - V ∈ bivarXIdeal α M ∧ U.natDegree ≤ D_U ∧ V.natDegree ≤ dP - 1 ∧
    degX U ≤ M - 1 ∧ degX V ≤ dXP

theorem isSplitConSol_def {M D_U dP dXP : ℕ} {α : F} :
    IsSplitConSol (F := F) M D_U dP dXP α = fun q_t U V ↦
      V ≠ 0 ∧ U * q_t - V ∈ bivarXIdeal α M ∧ U.natDegree ≤ D_U ∧ V.natDegree ≤ dP - 1 ∧
        degX U ≤ M - 1 ∧ degX V ≤ dXP := by
  ext; rfl

@[simp, grind =]
theorem isSplitConSol_iff {M D_U dP dXP : ℕ} {α : F} {q_t U V : F[X][Y]} :
    IsSplitConSol M D_U dP dXP α q_t U V ↔
      V ≠ 0 ∧ U * q_t - V ∈ bivarXIdeal α M ∧ U.natDegree ≤ D_U ∧ V.natDegree ≤ dP - 1 ∧
        degX U ≤ M - 1 ∧ degX V ≤ dXP := Iff.rfl

/-- Equivalence between `IsSplitConSol` at
`(2 ^ splitRounds P, splitDegBound P, P.natDegree, degX P)` and `IsSplitSysUSol`. -/
theorem isSplitConSol_splitParams_iff_U (P : F[X][Y]) (α : F) (h_t U V : F[X][Y]) :
    IsSplitConSol (2 ^ splitRounds P) (splitDegBound P) P.natDegree (degX P) α h_t U V ↔
      IsSplitSysUSol P α h_t U V := by
  rw [isSplitConSol_iff, isSplitSysUSol_iff]

/-- Equivalence between `IsSplitConSol` at
`(2 ^ splitRounds P, splitDegBound P, P.natDegree, degX P)` and `IsSplitSysESol`. -/
theorem isSplitConSol_splitParams_iff_E (P : F[X][Y]) (α : F) (g_t E F_poly : F[X][Y]) :
    IsSplitConSol (2 ^ splitRounds P) (splitDegBound P) P.natDegree (degX P) α g_t E F_poly ↔
      IsSplitSysESol P α g_t E F_poly := by
  rw [isSplitConSol_iff, isSplitSysESol_iff]

end SplitSystemPredicate

/-! ### 2. Grid Decoding and Deterministic Step-3 Linear-System Solver -/

section SplitSysProgram

private lemma coeff_sum_fin_monomial' {R : Type*} [Semiring R] {n : ℕ} (f : Fin n → R) (m : ℕ) :
    (∑ i : Fin n, Polynomial.monomial i.1 (f i)).coeff m =
      if hm : m < n then f ⟨m, hm⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial_apply]
  by_cases hm : m < n <;> simp only [hm, ↓reduceDIte]
  · simp [Finset.sum_eq_single ⟨m, hm⟩ (fun _ _ h ↦ ite_eq_right_iff.mpr fun e ↦
      (h (Fin.ext e)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  · exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ a.isLt) hm

private noncomputable def bivarOfFinGrid {F : Type u} [Field F] {nx ny : ℕ}
    (c : Fin nx → Fin ny → F) : F[X][Y] :=
  ∑ j : Fin ny, Polynomial.monomial j.1 (∑ i : Fin nx, Polynomial.monomial i.1 (c i j))

private lemma coeff_coeff_bivarOfFinGrid {F : Type u} [Field F] {nx ny : ℕ}
    (c : Fin nx → Fin ny → F) (j i : ℕ) : ((bivarOfFinGrid c).coeff j).coeff i =
      if hj : j < ny then if hi : i < nx then c ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by
  rw [bivarOfFinGrid, coeff_sum_fin_monomial']
  by_cases hj : j < ny
  · simp only [hj, ↓reduceDIte]; exact coeff_sum_fin_monomial' _ i
  · simp [hj]

private lemma natDegree_bivarOfFinGrid_le {F : Type u} [Field F] {nx dY : ℕ}
    (c : Fin nx → Fin (dY + 1) → F) : (bivarOfFinGrid c).natDegree ≤ dY :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦
    AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ by
      rw [coeff_coeff_bivarOfFinGrid]; split_ifs with hj' <;> first | omega | rfl)

private lemma degX_bivarOfFinGrid_le {F : Type u} [Field F] {dX ny : ℕ}
    (c : Fin (dX + 1) → Fin ny → F) : degX (bivarOfFinGrid c) ≤ dX :=
  degX_le_iff.mpr fun j ↦ Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
    rw [coeff_coeff_bivarOfFinGrid]; split_ifs with hj hi' <;> first | omega | rfl

private lemma bivarOfFinGrid_coeff {F : Type u} [Field F] {nx ny : ℕ} (A : F[X][Y])
    (hdX : ∀ j, (A.coeff j).natDegree < nx ∨ A.coeff j = 0)
    (hdY : ∀ j, ny ≤ j → A.coeff j = 0) :
    bivarOfFinGrid (nx := nx) (ny := ny) (fun i j ↦ (A.coeff j.1).coeff i.1) = A := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦
    AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_))
  rw [coeff_coeff_bivarOfFinGrid]
  by_cases hj : j < ny
  · by_cases hi : i < nx <;> simp only [hj, hi, ↓reduceDIte]
    rcases hdX j with hlt | h0
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hlt.trans_le (by omega))).symm
    · simp [h0]
  · simp [hj, hdY j (by omega)]

private lemma bivarOfFinGrid_eq_zero_iff {F : Type u} [Field F] {nx ny : ℕ}
    (c : Fin nx → Fin ny → F) : bivarOfFinGrid c = 0 ↔ ∀ i j, c i j = 0 := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ AddMonoidAlgebra.ext (Finsupp.ext fun j ↦
    AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ by simp [coeff_coeff_bivarOfFinGrid, h]))⟩
  simpa [coeff_coeff_bivarOfFinGrid, i.isLt, j.isLt] using
    congrArg (fun p : F[X] ↦ p.coeff i.1) (congrArg (fun P : F[X][Y] ↦ P.coeff j.1) h)

private abbrev SplitSysVec (F : Type u) (M D_U dP dXP : ℕ) :=
  Fin ((D_U + 1) * M + (dP - 1 + 1) * (dXP + 1)) → F

private noncomputable def decodeSplitPair {F : Type u} [Field F] (M D_U dP dXP : ℕ)
    (x : SplitSysVec F M D_U dP dXP) : F[X][Y] × F[X][Y] :=
  (bivarOfFinGrid (nx := M) (ny := D_U + 1)
      fun i j ↦ x (finSumFinEquiv (Sum.inl (finProdFinEquiv (j, i)))),
   bivarOfFinGrid (nx := dXP + 1) (ny := dP - 1 + 1)
      fun i j ↦ x (finSumFinEquiv (Sum.inr (finProdFinEquiv (j, i)))))

private lemma decodeSplitPair_ne_zero_iff {F : Type u} [Field F] {M D_U dP dXP : ℕ}
    (x : SplitSysVec F M D_U dP dXP) :
    x ≠ 0 ↔ (decodeSplitPair M D_U dP dXP x).1 ≠ 0 ∨
      (decodeSplitPair M D_U dP dXP x).2 ≠ 0 := by
  rw [not_iff_comm, not_or, not_not, not_not, decodeSplitPair, bivarOfFinGrid_eq_zero_iff,
    bivarOfFinGrid_eq_zero_iff]
  refine ⟨fun ⟨hU, hV⟩ ↦ funext fun col ↦ ?_, fun hx ↦ ⟨fun _ _ ↦ by simp [hx],
    fun _ _ ↦ by simp [hx]⟩⟩
  rcases hcol : finSumFinEquiv.symm col with idxU | idxV
  · have := hU (finProdFinEquiv.symm idxU).2 (finProdFinEquiv.symm idxU).1
    rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply, ← hcol, finSumFinEquiv.apply_symm_apply]
      at this
  · have := hV (finProdFinEquiv.symm idxV).2 (finProdFinEquiv.symm idxV).1
    rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply, ← hcol, finSumFinEquiv.apply_symm_apply]
      at this

private noncomputable def splitRemTableProg {F : Type u} [Field F] (q_red : F[X][Y]) (α : F)
    (M dq : ℕ) : FieldProg F (List (List F[X])) :=
  FieldProg.listMapProg (fun ℓ : Fin (dq + 1) ↦
    FieldProg.listMapProg (fun i : Fin M ↦
      polyModMonicPowProg (Polynomial.monomial i.1 1 * q_red.coeff ℓ.1) α M (2 * M))
      (List.finRange M))
    (List.finRange (dq + 1))

private noncomputable def splitSysMatrix {F : Type u} [Field F] (remTable : List (List F[X]))
    (M D_U dP dXP dq : ℕ) :
    Matrix (Fin ((max (D_U + dq) (dP - 1) + 1) * M))
      (Fin ((D_U + 1) * M + (dP - 1 + 1) * (dXP + 1))) F :=
  let nY := max (D_U + dq) (dP - 1) + 1
  Matrix.of fun row col ↦
    let jk := finProdFinEquiv (m := nY) (n := M) |>.symm row
    let j := jk.1.1; let k := jk.2.1
    match finSumFinEquiv.symm col with
    | Sum.inl idxU =>
        let ji := finProdFinEquiv (m := D_U + 1) (n := M) |>.symm idxU
        let j₀ := ji.1.1; let i := ji.2.1
        if j₀ ≤ j ∧ j - j₀ ≤ dq then (((remTable.getD (j - j₀) []).getD i 0).coeff k)
        else 0
    | Sum.inr idxV =>
        let ji := finProdFinEquiv (m := dP - 1 + 1) (n := dXP + 1) |>.symm idxV
        if ji.1.1 = j ∧ ji.2.1 = k then -1 else 0

private lemma splitRemTableProg_eval {F : Type u} [Field F] [DecidableEq F] (q_red : F[X][Y])
    (α : F) (M dq : ℕ) (hdXq : degX q_red ≤ M - 1) (ℓ i : ℕ)
    (hℓ : ℓ < dq + 1) (hi : i < M) :
    ((splitRemTableProg q_red α M dq).eval.getD ℓ []).getD i 0 =
      (Polynomial.monomial i 1 * q_red.coeff ℓ) %ₘ ((Polynomial.X - Polynomial.C α) ^ M) := by
  simp only [splitRemTableProg, FieldProg.eval_listMapProg, List.getD_eq_getElem?_getD]
  have hlen1 : ((List.finRange (dq + 1)).map fun ℓ' : Fin (dq + 1) ↦
      (List.finRange M).map fun i' : Fin M ↦
        (polyModMonicPowProg
          (Polynomial.monomial i'.1 1 * q_red.coeff ℓ'.1) α M (2 * M)).eval)[ℓ]? =
      some ((List.finRange M).map fun i' : Fin M ↦
        (polyModMonicPowProg (Polynomial.monomial i'.1 1 * q_red.coeff ℓ) α M (2 * M)).eval) := by
    simp [hℓ]
  rw [hlen1, Option.getD_some]
  have hlen2 : ((List.finRange M).map fun i' : Fin M ↦
      (polyModMonicPowProg (Polynomial.monomial i'.1 1 * q_red.coeff ℓ) α M (2 * M)).eval)[i]? =
      some (polyModMonicPowProg (Polynomial.monomial i 1 * q_red.coeff ℓ) α M (2 * M)).eval := by
    simp [hi]
  rw [hlen2, Option.getD_some]
  have h1 : (Polynomial.monomial i (1 : F)).natDegree ≤ M :=
    (Polynomial.natDegree_monomial_le (1 : F)).trans (by omega)
  have h2 : (q_red.coeff ℓ).natDegree ≤ M :=
    ((coeff_natDegree_le_degX q_red ℓ).trans hdXq).trans (by omega)
  exact eval_polyModMonicPowProg _ α M (2 * M)
    (Polynomial.natDegree_mul_le.trans (by omega))

private lemma splitRemTableProg_cost {F : Type u} [Field F] [DecidableEq F] (q_red : F[X][Y])
    (α : F) (M dq : ℕ) :
    (splitRemTableProg q_red α M dq).cost ≤ (dq + 1) * (M * (10 * (3 * M + 1) ^ 3)) := by
  have houter := FieldProg.cost_listMapProg_le
    (fun ℓ : Fin (dq + 1) ↦
      FieldProg.listMapProg (fun i : Fin M ↦
        polyModMonicPowProg (Polynomial.monomial i.1 1 * q_red.coeff ℓ.1) α M (2 * M))
        (List.finRange M))
    (List.finRange (dq + 1)) (M * (10 * (3 * M + 1) ^ 3))
    (fun ℓ _ ↦ by
      have hinner := FieldProg.cost_listMapProg_le
        (fun i : Fin M ↦
          polyModMonicPowProg (Polynomial.monomial i.1 1 * q_red.coeff ℓ.1) α M (2 * M))
        (List.finRange M) (10 * (3 * M + 1) ^ 3)
        (fun i _ ↦ (cost_polyModMonicPowProg _ α M (2 * M)).trans
          (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 3)))
      simpa using hinner)
  simpa [splitRemTableProg] using houter

private lemma finset_sum_modByMonic {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) (m : F[X]) : (∑ a ∈ s, f a) %ₘ m = ∑ a ∈ s, f a %ₘ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]

private lemma C_mul_modByMonic_of_monic {F : Type*} [Field F] (c : F) (p : F[X]) {m : F[X]}
    (hm : m.Monic) : (Polynomial.C c * p) %ₘ m = Polynomial.C c * (p %ₘ m) := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  have hdiv := Polynomial.modByMonic_add_div p m
  have hsub : Polynomial.C c * p - Polynomial.C c * (p %ₘ m) = m * (Polynomial.C c * (p /ₘ m)) := by
    calc Polynomial.C c * p - Polynomial.C c * (p %ₘ m)
        = Polynomial.C c * (p %ₘ m + m * (p /ₘ m)) - Polynomial.C c * (p %ₘ m) := by rw [hdiv]
      _ = m * (Polynomial.C c * (p /ₘ m)) := by ring
  have heq : (Polynomial.C c * p) %ₘ m = (Polynomial.C c * (p %ₘ m)) %ₘ m :=
    Polynomial.modByMonic_eq_of_dvd_sub hm ⟨Polynomial.C c * (p /ₘ m), hsub⟩
  refine heq.trans ((Polynomial.modByMonic_eq_self_iff hm).mpr ?_)
  by_cases hc : c = 0
  · rw [hc, map_zero, zero_mul, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hm.ne_zero]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_C_mul hc]; exact Polynomial.degree_modByMonic_lt p hm

private lemma splitSys_U_coeff_mod {F : Type u} [Field F] (q_red : F[X][Y]) (α : F)
    (M D_U dq : ℕ) (hm_mon : ((Polynomial.X - Polynomial.C α) ^ M).Monic)
    (hdYq : q_red.natDegree ≤ dq) (remTable : List (List F[X]))
    (hrem : ∀ ℓ i, ℓ < dq + 1 → i < M → (remTable.getD ℓ []).getD i 0 =
      (Polynomial.monomial i 1 * q_red.coeff ℓ) %ₘ ((Polynomial.X - Polynomial.C α) ^ M))
    (cU : Fin M → Fin (D_U + 1) → F) (j : ℕ) :
    (((∑ j₀ : Fin (D_U + 1), Polynomial.monomial j₀.1
      (∑ i : Fin M, Polynomial.monomial i.1 (cU i j₀))) * q_red).coeff j) %ₘ
        ((Polynomial.X - Polynomial.C α) ^ M) =
      ∑ j₀ : Fin (D_U + 1), ∑ i : Fin M,
        if j₀.1 ≤ j ∧ j - j₀.1 ≤ dq then
          Polynomial.C (cU i j₀) * ((remTable.getD (j - j₀.1) []).getD i.1 0)
        else 0 := by
  classical
  have hcoeff_U : ((∑ j₀ : Fin (D_U + 1), Polynomial.monomial j₀.1
      (∑ i : Fin M, Polynomial.monomial i.1 (cU i j₀))) * q_red).coeff j =
      ∑ j₀ : Fin (D_U + 1), ∑ i : Fin M,
        if j₀.1 ≤ j ∧ j - j₀.1 ≤ dq then
          Polynomial.C (cU i j₀) * (Polynomial.monomial i.1 1 * q_red.coeff (j - j₀.1))
        else 0 := by
    rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [map_sum, Finset.sum_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmon_eq : Polynomial.monomial j₀.1 (Polynomial.monomial i.1 (cU i j₀)) =
        Polynomial.C (Polynomial.C (cU i j₀)) *
          Polynomial.monomial j₀.1 (Polynomial.monomial i.1 1) := by
      rw [Polynomial.C_mul_monomial, Polynomial.C_mul_monomial, mul_one]
    rw [hmon_eq, mul_assoc, Polynomial.coeff_C_mul]
    by_cases h1 : j₀.1 ≤ j
    · obtain ⟨ℓ, rfl⟩ : ∃ ℓ, j = ℓ + j₀.1 := ⟨j - j₀.1, by omega⟩
      rw [show (ℓ + j₀.1) - j₀.1 = ℓ by omega, Polynomial.coeff_monomial_mul]
      by_cases h3 : ℓ ≤ dq
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h3⟩ h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 h3,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q_red.natDegree < ℓ),
          mul_zero, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 h1, Polynomial.coeff_mul, Finset.sum_eq_zero,
        mul_zero]
      intro ⟨u, v⟩ huv; rw [Finset.mem_antidiagonal] at huv
      rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff.mpr fun e ↦ absurd e (by omega),
        zero_mul]
  rw [hcoeff_U, finset_sum_modByMonic]; refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  rw [finset_sum_modByMonic]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hj
  · rw [C_mul_modByMonic_of_monic _ _ hm_mon, hrem (j - j₀.1) i.1 (by omega) i.isLt]
  · simp

private lemma splitSys_sub_coeff_mod {F : Type u} [Field F]
    (q_red : F[X][Y]) (α : F) (M D_U dP dXP dq : ℕ) (hdXP : dXP < M)
    (hdYq : q_red.natDegree ≤ dq) (remTable : List (List F[X]))
    (hrem : ∀ ℓ i, ℓ < dq + 1 → i < M → (remTable.getD ℓ []).getD i 0 =
      (Polynomial.monomial i 1 * q_red.coeff ℓ) %ₘ ((Polynomial.X - Polynomial.C α) ^ M))
    (x : SplitSysVec F M D_U dP dXP) (j : ℕ) :
    (((decodeSplitPair M D_U dP dXP x).1 * q_red -
        (decodeSplitPair M D_U dP dXP x).2).coeff j) %ₘ ((Polynomial.X - Polynomial.C α) ^ M) =
      (∑ j₀ : Fin (D_U + 1), ∑ i : Fin M,
        if j₀.1 ≤ j ∧ j - j₀.1 ≤ dq then
          Polynomial.C (x (finSumFinEquiv (Sum.inl (finProdFinEquiv (j₀, i))))) *
            ((remTable.getD (j - j₀.1) []).getD i.1 0)
        else 0) - (decodeSplitPair M D_U dP dXP x).2.coeff j := by
  have hm_mon : ((Polynomial.X - Polynomial.C α) ^ M).Monic :=
    (Polynomial.monic_X_sub_C α).pow M
  have hm_deg : ((Polynomial.X - Polynomial.C α) ^ M).natDegree = M := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  set V := (decodeSplitPair M D_U dP dXP x).2
  have hV_degX : degX V ≤ dXP := degX_bivarOfFinGrid_le _
  have hV_mod : V.coeff j %ₘ ((Polynomial.X - Polynomial.C α) ^ M) = V.coeff j := by
    apply (Polynomial.modByMonic_eq_self_iff hm_mon).mpr
    by_cases hj0 : V.coeff j = 0
    · rw [hj0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hm_mon.ne_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hj0, Polynomial.degree_eq_natDegree hm_mon.ne_zero,
        hm_deg, Nat.cast_lt]
      exact ((coeff_natDegree_le_degX V j).trans hV_degX).trans_lt hdXP
  rw [Polynomial.coeff_sub, Polynomial.sub_modByMonic, hV_mod]
  exact congrArg (· - V.coeff j)
    (splitSys_U_coeff_mod q_red α M D_U dq hm_mon hdYq remTable hrem _ j)

private lemma splitSys_V_neg_coeff {F : Type u} [Field F] {dP dXP : ℕ}
    (cV : Fin (dXP + 1) → Fin (dP - 1 + 1) → F) (j k : ℕ) :
    -((bivarOfFinGrid cV).coeff j).coeff k =
      ∑ j₁ : Fin (dP - 1 + 1), ∑ i₁ : Fin (dXP + 1),
        (if j₁.1 = j ∧ i₁.1 = k then (-1 : F) else 0) * cV i₁ j₁ := by
  rw [coeff_coeff_bivarOfFinGrid cV j k]
  by_cases hj : j < dP - 1 + 1
  · by_cases hk : k < dXP + 1
    · simp only [hj, hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j, hj⟩ _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · rw [Finset.sum_eq_single ⟨k, hk⟩ _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), neg_one_mul]
        · intro i₁ _ hi₁
          rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.2) hi₁, zero_mul]
      · intro j₁ _ hj₁; rw [Finset.sum_eq_zero]; intro i₁ _
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.1) hj₁, zero_mul]
    · simp only [hj, hk, ↓reduceDIte, neg_zero]
      exact (Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun i₁ _ ↦ by
        have hne : ¬ (j₁.1 = j ∧ i₁.1 = k) := fun h ↦ hk (h.2 ▸ i₁.isLt)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]).symm
  · simp only [hj, ↓reduceDIte, neg_zero]
    exact (Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun i₁ _ ↦ by
      have hne : ¬ (j₁.1 = j ∧ i₁.1 = k) := fun h ↦ hj (h.1 ▸ j₁.isLt)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]).symm

private lemma splitSysMatrix_mulVec_row_eq {F : Type u} [Field F]
    (q_red : F[X][Y]) (α : F) (M D_U dP dXP dq : ℕ) (hdXP : dXP < M)
    (hdYq : q_red.natDegree ≤ dq) (remTable : List (List F[X]))
    (hrem : ∀ ℓ i, ℓ < dq + 1 → i < M → (remTable.getD ℓ []).getD i 0 =
      (Polynomial.monomial i 1 * q_red.coeff ℓ) %ₘ ((Polynomial.X - Polynomial.C α) ^ M))
    (x : SplitSysVec F M D_U dP dXP)
    (row : Fin ((max (D_U + dq) (dP - 1) + 1) * M)) :
    Matrix.mulVec (splitSysMatrix remTable M D_U dP dXP dq) x row =
      ((((decodeSplitPair M D_U dP dXP x).1 * q_red -
          (decodeSplitPair M D_U dP dXP x).2).coeff
        (((finProdFinEquiv (m := max (D_U + dq) (dP - 1) + 1) (n := M)).symm row).1.1)) %ₘ
          ((Polynomial.X - Polynomial.C α) ^ M)).coeff
        (((finProdFinEquiv (m := max (D_U + dq) (dP - 1) + 1) (n := M)).symm row).2.1) := by
  classical
  set jk := (finProdFinEquiv (m := max (D_U + dq) (dP - 1) + 1) (n := M)).symm row
  set j := jk.1.1; set k := jk.2.1
  rw [splitSys_sub_coeff_mod q_red α M D_U dP dXP dq hdXP hdYq remTable hrem x j,
    Polynomial.coeff_sub, sub_eq_add_neg, Polynomial.finsetSum_coeff]
  simp only [Matrix.mulVec, dotProduct, splitSysMatrix, Matrix.of_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1
  · rw [← (finProdFinEquiv (m := D_U + 1) (n := M)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.symm_apply_apply, jk, j, k]
    by_cases hj : j₀.1 ≤ j ∧ j - j₀.1 ≤ dq
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, ite_eq_left_iff.mpr fun h ↦ absurd hj h,
        Polynomial.coeff_C_mul, mul_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
        Polynomial.coeff_zero, zero_mul]
  · rw [← (finProdFinEquiv (m := dP - 1 + 1) (n := dXP + 1)).sum_comp, Fintype.sum_prod_type]
    rw [decodeSplitPair, splitSys_V_neg_coeff _ j k]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
    simp only [Equiv.symm_apply_apply, jk, j, k]

private lemma splitSysMatrix_mulVec_eq_zero_iff {F : Type u} [Field F]
    (q_red : F[X][Y]) (α : F) (M D_U dP dXP dq : ℕ) (hM : 1 ≤ M) (hdXP : dXP < M)
    (hdYq : q_red.natDegree ≤ dq) (remTable : List (List F[X]))
    (hrem : ∀ ℓ i, ℓ < dq + 1 → i < M → (remTable.getD ℓ []).getD i 0 =
      (Polynomial.monomial i 1 * q_red.coeff ℓ) %ₘ ((Polynomial.X - Polynomial.C α) ^ M))
    (x : SplitSysVec F M D_U dP dXP) :
    Matrix.mulVec (splitSysMatrix remTable M D_U dP dXP dq) x = 0 ↔
      let uv := decodeSplitPair M D_U dP dXP x
      uv.1 * q_red - uv.2 ∈ bivarXIdeal α M := by
  classical
  set m : F[X] := (Polynomial.X - Polynomial.C α) ^ M
  have hm_mon : m.Monic := (Polynomial.monic_X_sub_C α).pow M
  have hm_deg : m.natDegree = M := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hm_ne1 : m ≠ 1 := fun h1 ↦ by
    have := congr_arg Polynomial.natDegree h1
    rw [hm_deg, Polynomial.natDegree_one] at this; omega
  set nY := max (D_U + dq) (dP - 1) + 1
  set U := (decodeSplitPair M D_U dP dXP x).1
  set V := (decodeSplitPair M D_U dP dXP x).2
  have hV_degY : V.natDegree ≤ dP - 1 := natDegree_bivarOfFinGrid_le _
  have hV_degX : degX V ≤ dXP := degX_bivarOfFinGrid_le _
  have hU_degY : U.natDegree ≤ D_U := natDegree_bivarOfFinGrid_le _
  have hU_mul_deg : (U * q_red).natDegree ≤ D_U + dq :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hU_degY hdYq)
  have hrem_deg : ∀ ℓ i, ℓ < dq + 1 → i < M →
      (((remTable.getD ℓ []).getD i 0)).natDegree < M := fun ℓ i hℓ hi ↦ by
    rw [hrem ℓ i hℓ hi]; exact (Polynomial.natDegree_modByMonic_lt _ hm_mon hm_ne1).trans_eq hm_deg
  have hsub_mod := splitSys_sub_coeff_mod q_red α M D_U dP dXP dq hdXP hdYq remTable hrem x
  have hrow_eq := splitSysMatrix_mulVec_row_eq q_red α M D_U dP dXP dq hdXP hdYq remTable hrem x
  rw [mem_bivarXIdeal_iff, Polynomial.C_dvd_iff_dvd_coeff]
  refine ⟨fun h0 j ↦ ?_, fun hdvd ↦ funext fun row ↦ ?_⟩
  · rw [← Polynomial.modByMonic_eq_zero_iff_dvd hm_mon]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rw [Polynomial.coeff_zero]
    by_cases hj : j < nY
    · by_cases hk : k < M
      · have hr := congrFun h0 ((finProdFinEquiv (m := nY) (n := M)) (⟨j, hj⟩, ⟨k, hk⟩))
        rw [hrow_eq] at hr; simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using hr
      · have h1 : (∑ j₀ : Fin (D_U + 1), ∑ i : Fin M,
            if j₀.1 ≤ j ∧ j - j₀.1 ≤ dq then
              Polynomial.C (x (finSumFinEquiv (Sum.inl (finProdFinEquiv (j₀, i))))) *
                ((remTable.getD (j - j₀.1) []).getD i.1 0)
            else 0).coeff k = 0 := by
          rw [Polynomial.finsetSum_coeff]; refine Finset.sum_eq_zero fun j₀ _ ↦ ?_
          rw [Polynomial.finsetSum_coeff]; refine Finset.sum_eq_zero fun i _ ↦ ?_
          split_ifs with hcond
          · rw [Polynomial.coeff_C_mul,
              Polynomial.coeff_eq_zero_of_natDegree_lt ((hrem_deg _ _ (by omega) i.isLt).trans_le
                (by omega)), mul_zero]
          · rfl
        have h2 : (V.coeff j).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
          (((coeff_natDegree_le_degX V j).trans hV_degX).trans_lt (by omega))
        rw [hsub_mod j, Polynomial.coeff_sub, h1, h2, sub_zero]
    · have hU0 : (U * q_red).coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hV0 : V.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [Polynomial.coeff_sub, hU0, hV0, sub_zero, Polynomial.zero_modByMonic,
        Polynomial.coeff_zero]
  · rw [hrow_eq row, (Polynomial.modByMonic_eq_zero_iff_dvd hm_mon).mpr (hdvd _),
      Polynomial.coeff_zero]; rfl

/-- Deterministic Step-3 linear-system solver: finds a nonzero solution
`(U, V)` to `U * q_t ≡ V (mod (X - α)^M)` with `U.natDegree ≤ D_U`, `V.natDegree ≤ dP - 1`,
`degX U ≤ M - 1`, `degX V ≤ dXP`, or returns `none` if no such `(U, V)` exists. -/
noncomputable def splitConSolProg {F : Type u} [Field F] (q_t : F[X][Y]) (α : F)
    (M D_U dP dXP dq : ℕ) : FieldProg F (Option (F[X][Y] × F[X][Y])) :=
  if M = 0 then .pure none
  else
    (bivarModXSubCPowProg q_t α M dq dq).bind fun q_red ↦
      (splitRemTableProg q_red α M dq).bind fun remTable ↦
        (solveHomogProg (splitSysMatrix remTable M D_U dP dXP dq)).map fun optX ↦
          optX.map (decodeSplitPair M D_U dP dXP)

/-- Full correctness specification of `splitConSolProg` when `1 ≤ M`, `dXP < M`,
`evalBivarXRingHom α q_t ≠ 0`, `degX q_t ≤ dq`, and `q_t.natDegree ≤ dq`. -/
theorem splitConSolProg_spec {F : Type u} [Field F] [DecidableEq F] (q_t : F[X][Y]) (α : F)
    (M D_U dP dXP dq : ℕ) (hM : 1 ≤ M) (hdXP : dXP < M)
    (hq_ev : evalBivarXRingHom α q_t ≠ 0) (hdXq : degX q_t ≤ dq) (hdYq : q_t.natDegree ≤ dq) :
    match (splitConSolProg q_t α M D_U dP dXP dq).eval with
    | some (U, V) => IsSplitConSol M D_U dP dXP α q_t U V
    | none => ¬ ∃ U V : F[X][Y], IsSplitConSol M D_U dP dXP α q_t U V := by
  have hM0 : M ≠ 0 := by omega
  rw [splitConSolProg, ite_eq_right_iff.mpr fun h ↦ absurd h hM0, FieldProg.eval_bind]
  set q_red := (bivarModXSubCPowProg q_t α M dq dq).eval
  obtain ⟨hdvd_red, hdYq_red, hdXq_red⟩ := bivarModXSubCPowProg_spec q_t α M dq dq hdXq hdYq
  have hred_mem : q_t - q_red ∈ bivarXIdeal α M := mem_bivarXIdeal_iff.mpr hdvd_red
  have hred_degX : degX q_red ≤ M - 1 := hdXq_red hM
  have hred_degY : q_red.natDegree ≤ dq := hdYq_red.trans hdYq
  have hrem_spec : ∀ ℓ i, ℓ < dq + 1 → i < M →
      ((splitRemTableProg q_red α M dq).eval.getD ℓ []).getD i 0 =
        (Polynomial.monomial i 1 * q_red.coeff ℓ) %ₘ ((Polynomial.X - Polynomial.C α) ^ M) :=
    fun ℓ i hℓ hi ↦ splitRemTableProg_eval q_red α M dq hred_degX ℓ i hℓ hi
  set A := splitSysMatrix (splitRemTableProg q_red α M dq).eval M D_U dP dXP dq
  have hmul_iff := splitSysMatrix_mulVec_eq_zero_iff q_red α M D_U dP dXP dq hM hdXP hred_degY
    (splitRemTableProg q_red α M dq).eval hrem_spec
  have hsol_spec := solveHomogProg_spec A
  rw [FieldProg.eval_bind, FieldProg.eval_map]
  cases hev : (solveHomogProg A).eval with
  | some x =>
    rw [hev] at hsol_spec
    dsimp only [Option.map]
    set U := (decodeSplitPair M D_U dP dXP x).1
    set V := (decodeSplitPair M D_U dP dXP x).2
    have hUV_red : U * q_red - V ∈ bivarXIdeal α M := (hmul_iff x).mp hsol_spec.2
    have hUV_qt : U * q_t - V ∈ bivarXIdeal α M := by
      rw [show U * q_t - V = U * (q_t - q_red) + (U * q_red - V) by ring]
      exact add_mem (Ideal.mul_mem_left _ U hred_mem) hUV_red
    have hU_degX : degX U ≤ M - 1 := by
      refine degX_le_iff.mpr fun j₀ ↦ Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k₀ hk₀ ↦ ?_
      change ((bivarOfFinGrid (nx := M) (ny := D_U + 1) _).coeff j₀).coeff k₀ = 0
      rw [coeff_coeff_bivarOfFinGrid]
      split_ifs with hj₀ hklt <;> [omega; rfl; rfl]
    have hV0 : V ≠ 0 := ne_zero_right_of_mem_bivarXIdeal_of_ne_zero hM hq_ev hUV_qt hU_degX
      ((decodeSplitPair_ne_zero_iff x).mp hsol_spec.1)
    exact isSplitConSol_iff.mpr ⟨hV0, hUV_qt, natDegree_bivarOfFinGrid_le _,
      natDegree_bivarOfFinGrid_le _, hU_degX, degX_bivarOfFinGrid_le _⟩
  | none =>
    rw [hev] at hsol_spec
    dsimp only [Option.map]
    rintro ⟨U, V, hsol⟩
    rcases isSplitConSol_iff.mp hsol with ⟨hV0, hqt_mem, hU_degY, hV_degY, hU_degX, hV_degX⟩
    have hred_sol : U * q_red - V ∈ bivarXIdeal α M := by
      rw [show U * q_red - V = (U * q_t - V) - U * (q_t - q_red) by ring]
      exact sub_mem hqt_mem (Ideal.mul_mem_left _ U hred_mem)
    let x : SplitSysVec F M D_U dP dXP := fun col ↦ match finSumFinEquiv.symm col with
      | Sum.inl idxU =>
          let ji := (finProdFinEquiv (m := D_U + 1) (n := M)).symm idxU
          (U.coeff ji.1.1).coeff ji.2.1
      | Sum.inr idxV =>
          let ji := (finProdFinEquiv (m := dP - 1 + 1) (n := dXP + 1)).symm idxV
          (V.coeff ji.1.1).coeff ji.2.1
    have hx_dec : decodeSplitPair M D_U dP dXP x = (U, V) := by
      simp only [decodeSplitPair, x, Equiv.symm_apply_apply]
      refine Prod.ext (bivarOfFinGrid_coeff U ?_ ?_) (bivarOfFinGrid_coeff V ?_ ?_)
      · intro j; by_cases hj : U.coeff j = 0
        · exact Or.inr hj
        · exact Or.inl (((coeff_natDegree_le_degX U j).trans hU_degX).trans_lt (by omega))
      · intro j hj; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro j; exact Or.inl (((coeff_natDegree_le_degX V j).trans hV_degX).trans_lt (by omega))
      · intro j hj; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hx0 : x = 0 := hsol_spec x ((hmul_iff x).mpr (by rw [hx_dec]; exact hred_sol))
    have hV_eq : V = 0 := by
      have h2 : (decodeSplitPair M D_U dP dXP x).2 = V := congrArg Prod.snd hx_dec
      rw [← h2, hx0, decodeSplitPair]; exact (bivarOfFinGrid_eq_zero_iff _).mpr fun _ _ ↦ rfl
    exact hV0 hV_eq

private lemma cost_splitConSolProg_hc1 (dq M S : ℕ) (h2 : dq + 1 ≤ S) (h3 : dq + M + 1 ≤ S) :
    10 * (dq + 1) * (dq + M + 1) ^ 3 ≤ 80 * S ^ 4 := by
  have h : 10 * (dq + 1) * (dq + M + 1) ^ 3 ≤ 10 * S ^ 4 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 10 h2) (Nat.pow_le_pow_left h3 3)).trans_eq
      (by rw [mul_assoc, ← pow_succ'])
  exact h.trans (Nat.mul_le_mul_right _ (by decide : 10 ≤ 80))

private lemma cost_splitConSolProg_hc2 (dq M S : ℕ) (h2 : dq + 1 ≤ S) (h3 : M ≤ S)
    (h4 : 3 * M + 1 ≤ 3 * S) :
    (dq + 1) * (M * (10 * (3 * M + 1) ^ 3)) ≤ 270 * S ^ 5 := by
  calc (dq + 1) * (M * (10 * (3 * M + 1) ^ 3))
      ≤ S * (S * (10 * (3 * S) ^ 3)) :=
        Nat.mul_le_mul h2 (Nat.mul_le_mul h3
          (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left h4 3)))
    _ = 270 * S ^ 5 := by ring

private lemma cost_splitConSolProg_hc3_dim (M D_U dP dXP dq S : ℕ) (hS1 : 1 ≤ S)
    (hmax : max (D_U + dq) (dP - 1) + 1 ≤ S) (hM_le : M ≤ S) (hDU_le : D_U + 1 ≤ S)
    (hdP_le : dP - 1 + 1 ≤ S) (hdXP_le : dXP + 1 ≤ S) :
    5 * ((max (D_U + dq) (dP - 1) + 1) * M +
      ((D_U + 1) * M + (dP - 1 + 1) * (dXP + 1)) + 1) ^ 3 ≤ 625 * S ^ 6 := by
  have h1 : (max (D_U + dq) (dP - 1) + 1) * M ≤ S ^ 2 :=
    (Nat.mul_le_mul hmax hM_le).trans_eq (sq S).symm
  have h2 : (D_U + 1) * M ≤ S ^ 2 := (Nat.mul_le_mul hDU_le hM_le).trans_eq (sq S).symm
  have h3 : (dP - 1 + 1) * (dXP + 1) ≤ S ^ 2 :=
    (Nat.mul_le_mul hdP_le hdXP_le).trans_eq (sq S).symm
  have h4 : (1 : ℕ) ≤ S ^ 2 := (sq S).symm ▸ Nat.mul_le_mul hS1 hS1
  have hmn : (max (D_U + dq) (dP - 1) + 1) * M +
      ((D_U + 1) * M + (dP - 1 + 1) * (dXP + 1)) + 1 ≤ 5 * S ^ 2 := by omega
  exact (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hmn 3)).trans_eq (by ring)

/-- Deterministic operation-count bound for `splitConSolProg`: at most
`1000 * (M + D_U + dP + dXP + dq + 1) ^ 6` elementary field operations. -/
theorem cost_splitConSolProg {F : Type u} [Field F] [DecidableEq F] (q_t : F[X][Y]) (α : F)
    (M D_U dP dXP dq : ℕ) :
    (splitConSolProg q_t α M D_U dP dXP dq).cost ≤
      1000 * (M + D_U + dP + dXP + dq + 1) ^ 6 := by
  by_cases hM0 : M = 0
  · rw [splitConSolProg, ite_eq_left_iff.mpr fun h ↦ absurd hM0 h, FieldProg.cost_pure]
    exact Nat.zero_le _
  set S := M + D_U + dP + dXP + dq + 1
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hpow : ∀ {a b : ℕ}, a ≤ b → S ^ a ≤ S ^ b := fun h ↦ Nat.pow_le_pow_right hS1 h
  rw [splitConSolProg, ite_eq_right_iff.mpr fun h ↦ absurd h hM0, FieldProg.cost_bind,
    FieldProg.cost_bind, FieldProg.cost_map]
  have hc1 : (bivarModXSubCPowProg q_t α M dq dq).cost ≤ 80 * S ^ 4 :=
    (cost_bivarModXSubCPowProg q_t α M dq dq).trans
      (cost_splitConSolProg_hc1 dq M S (by dsimp [S]; omega) (by dsimp [S]; omega))
  set q_red := (bivarModXSubCPowProg q_t α M dq dq).eval
  have hc2 : (splitRemTableProg q_red α M dq).cost ≤ 270 * S ^ 5 :=
    (splitRemTableProg_cost q_red α M dq).trans
      (cost_splitConSolProg_hc2 dq M S (by dsimp [S]; omega) (by dsimp [S]; omega)
        (by dsimp [S]; omega))
  set A := splitSysMatrix (splitRemTableProg q_red α M dq).eval M D_U dP dXP dq
  have hmax : max (D_U + dq) (dP - 1) + 1 ≤ S := by
    rcases le_total (D_U + dq) (dP - 1) with h | h <;>
      [rw [max_eq_right h]; rw [max_eq_left h]] <;> dsimp [S] <;> omega
  have hc3 : (solveHomogProg A).cost ≤ 625 * S ^ 6 :=
    (cost_solveHomogProg A).trans (cost_splitConSolProg_hc3_dim M D_U dP dXP dq S hS1 hmax
      (by dsimp [S]; omega) (by dsimp [S]; omega) (by dsimp [S]; omega) (by dsimp [S]; omega))
  have hS46 : 80 * S ^ 4 ≤ 80 * S ^ 6 := Nat.mul_le_mul_left 80 (hpow (by decide : 4 ≤ 6))
  have hS56 : 270 * S ^ 5 ≤ 270 * S ^ 6 := Nat.mul_le_mul_left 270 (hpow (by decide : 5 ≤ 6))
  have hsum : 80 * S ^ 6 + (270 * S ^ 6 + 625 * S ^ 6) = 975 * S ^ 6 := by
    rw [← add_mul, ← add_mul]
  exact ((Nat.add_le_add (hc1.trans hS46)
    (Nat.add_le_add (hc2.trans hS56) hc3)).trans_eq hsum).trans
    (Nat.mul_le_mul_right _ (by decide : 975 ≤ 1000))

end SplitSysProgram

end Papers.arxiv_2511_05176
