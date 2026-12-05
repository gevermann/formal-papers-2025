module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Aalok Thakkar, "Stochastic
   Languages at Sub-stochastic Cost", arXiv:2510.19276, https://arxiv.org/abs/2510.19276.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2510_19276.Defs
public import Papers.arxiv_2510_19276.Spectral

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.Monoid

/-!
# Linear CRAs, Weighted Automata Equivalence, Trimming, and Spectral Convergence

Formalization of Section 4.2 (*Linear Cost Register Automata*, `main.tex:422-523`) of
*Stochastic Languages at Sub-stochastic Cost* (`arXiv:2510.19276`).

## Main definitions

* `Papers.arxiv_2510_19276.linearizeAffineCRA`, `linearCRAToWFA`, `wfaToLinearCRA`.
* `WFA.IsReachable`, `WFA.IsCoReachable`, `WFA.IsTrim`, `WFA.ActiveState`, `WFA.trim`.
* `acyclicTrimWFA`, `runningExampleWFA`.

## Main results

* `exists_linearCRA_of_affineCRA`, `exists_nonnegLinearCRA_of_nonnegAffineCRA`,
  `affineCRA_class_eq_linearCRA_class`, `nonnegAffineCRA_class_eq_nonnegLinearCRA_class`
  (`lemma:problem:linear`): exact equivalence between affine and linear CRAs (over `ℝ` and `ℝ≥0`).
* `exists_wfa_of_linearCRA`, `exists_linearCRA_of_wfa`, `linearCRA_class_eq_wfa_class`,
  `nonnegLinearCRA_class_eq_nonnegWFA_class` (`thm:linear-wa-equivalence`, Alur et al. 2013):
  exact equivalence between linear CRAs and weighted finite automata.
* `WFA.trim_series`, `WFA.trim_isTrim`, `WFA.exists_trim_equiv`: trimming preserves semantics and
  nonnegativity.
* `WFA.sum_series_length`, `WFA.hasSum_of_spectralRadius_lt_one`,
  `WFA.summable_iff_spectralRadius_lt_one_of_isTrim`: length-grouped mass formula and spectral
  convergence for arbitrary trimmed nonnegative WFAs (without assuming irreducibility).
* `exists_trim_not_irreducible`: concrete counterexample demonstrating that a trimmed nonnegative
  WFA need not be strongly connected / irreducible (`main.tex:474`).
* `runningExampleWFA_rowSums`, `runningExampleWFA_spectralRadius`, `runningExampleWFA_isStochastic`:
  exact verification of the running example (`main.tex:503-516`).
-/

public section

namespace Papers.arxiv_2510_19276

open Filter Finset Matrix Topology
open scoped BigOperators

/-! ### Lemma `lemma:problem:linear`: Affine CRAs coincide with Linear CRAs -/

section AffineLinearEquivalence

variable {α Q X : Type*}

/-- Every linear CRA is an affine CRA (with zero additive biases). -/
theorem CRA.IsLinear.isAffine [Fintype X] {A : CRA α Q X} (hA : A.IsLinear) : A.IsAffine := by
  rw [CRA.isLinear_iff, CRA.hasLinearUpdates_iff, CRA.hasLinearOutput_iff] at hA
  rcases hA with ⟨⟨M, hM⟩, ⟨c, hc⟩⟩
  rw [CRA.isAffine_iff, CRA.hasAffineUpdates_iff, CRA.hasAffineOutput_iff]
  exact ⟨⟨M, fun _ _ ↦ 0, fun q a x ↦ by simp [hM q a x]⟩,
    ⟨c, fun _ ↦ 0, fun q x ↦ by simp [hc q x]⟩⟩

/-- Every nonnegative linear CRA is a nonnegative affine CRA. -/
theorem CRA.IsNonnegLinear.isNonnegAffine [Fintype X] {A : CRA α Q X} (hA : A.IsNonnegLinear) :
    A.IsNonnegAffine := by
  rw [CRA.isNonnegLinear_iff] at hA
  rcases hA with ⟨hinit, M, c, hMnn, hcnn, hM, hc⟩
  rw [CRA.isNonnegAffine_iff]
  exact ⟨hinit, M, fun _ _ ↦ 0, c, fun _ ↦ 0, hMnn, fun _ _ _ ↦ le_rfl, hcnn, fun _ ↦ le_rfl,
    fun q a x ↦ by simp [hM q a x], fun q x ↦ by simp [hc q x]⟩

/-- Construct a linear CRA on `Option X` (adding a constant-`1` register `none`) from explicit
affine update and output coefficients (`lemma:problem:linear`, `main.tex:436-451`). -/
def linearizeAffineCRA [Fintype X] (A : CRA α Q X)
    (M : Q → α → Matrix X X ℝ) (b : Q → α → X → ℝ) (c : Q → X → ℝ) (d : Q → ℝ) :
    CRA α Q (Option X) where
  initState := A.initState
  initVal := Option.elim' 1 A.initVal
  trans := A.trans
  update q a y :=
    Matrix.of (fun r s : Option X ↦
      match r, s with
      | none, none => (1 : ℝ)
      | none, some _ => 0
      | some i, none => b q a i
      | some i, some j => M q a i j) *ᵥ y
  output q y := Option.elim' (d q) (c q) ⬝ᵥ y

private theorem linearizeAffineCRA_runFrom [Fintype X] (A : CRA α Q X)
    (M : Q → α → Matrix X X ℝ) (b : Q → α → X → ℝ) (c : Q → X → ℝ) (d : Q → ℝ)
    (hupd : ∀ q a x, A.update q a x = M q a *ᵥ x + b q a)
    (q : Q) (x : X → ℝ) (w : List α) :
    (linearizeAffineCRA A M b c d).runFrom q (Option.elim' 1 x) w =
      ((A.runFrom q x w).1, Option.elim' 1 (A.runFrom q x w).2) := by
  induction w generalizing q x with
  | nil => simp [CRA.runFrom_nil]
  | cons a w ih =>
    rw [CRA.runFrom_cons, CRA.runFrom_cons]
    have hstep : (linearizeAffineCRA A M b c d).update q a (Option.elim' 1 x) =
        Option.elim' 1 (A.update q a x) := by
      ext r
      cases r with
      | none =>
        simp [linearizeAffineCRA, mulVec, dotProduct, Fintype.sum_option]
      | some i =>
        rw [hupd q a x]
        simp [linearizeAffineCRA, mulVec, dotProduct, Fintype.sum_option, add_comm]
    rw [hstep]
    exact ih (A.trans q a) (A.update q a x)

private theorem linearizeAffineCRA_semantics [Fintype X] (A : CRA α Q X)
    (M : Q → α → Matrix X X ℝ) (b : Q → α → X → ℝ) (c : Q → X → ℝ) (d : Q → ℝ)
    (hupd : ∀ q a x, A.update q a x = M q a *ᵥ x + b q a)
    (hout : ∀ q x, A.output q x = c q ⬝ᵥ x + d q) :
    (linearizeAffineCRA A M b c d).semantics = A.semantics := by
  funext w
  rw [CRA.semantics_apply, CRA.semantics_apply, CRA.run_eq, CRA.run_eq]
  have hrun := linearizeAffineCRA_runFrom A M b c d hupd A.initState A.initVal w
  have hst : (linearizeAffineCRA A M b c d).initState = A.initState := rfl
  have hval : (linearizeAffineCRA A M b c d).initVal = Option.elim' 1 A.initVal := rfl
  rw [hst, hval, hrun, hout]
  change Option.elim' (d (A.runFrom A.initState A.initVal w).1)
      (c (A.runFrom A.initState A.initVal w).1) ⬝ᵥ
      Option.elim' 1 (A.runFrom A.initState A.initVal w).2 = _
  simp [dotProduct, Fintype.sum_option, add_comm]

/-- **Lemma `lemma:problem:linear`** (`main.tex:431-451`): every affine CRA admits a semantically
equivalent linear CRA with one additional constant-`1` register (`Option X`). -/
theorem exists_linearCRA_of_affineCRA [Fintype X] (A : CRA α Q X) (hA : A.IsAffine) :
    ∃ A' : CRA α Q (Option X), A'.IsLinear ∧ A'.semantics = A.semantics := by
  rw [CRA.isAffine_iff, CRA.hasAffineUpdates_iff, CRA.hasAffineOutput_iff] at hA
  rcases hA with ⟨⟨M, b, hupd⟩, ⟨c, d, hout⟩⟩
  refine ⟨linearizeAffineCRA A M b c d, ?_,
    linearizeAffineCRA_semantics A M b c d hupd hout⟩
  rw [CRA.isLinear_iff, CRA.hasLinearUpdates_iff, CRA.hasLinearOutput_iff]
  refine ⟨⟨fun q a ↦ Matrix.of fun r s : Option X ↦
      match r, s with
      | none, none => 1
      | none, some _ => 0
      | some i, none => b q a i
      | some i, some j => M q a i j,
      fun _ _ _ ↦ rfl⟩,
    ⟨fun q ↦ Option.elim' (d q) (c q), fun _ _ ↦ rfl⟩⟩

/-- Nonnegative version of **Lemma `lemma:problem:linear`**: every nonnegative affine CRA admits a
semantically equivalent nonnegative linear CRA on `Option X`. -/
theorem exists_nonnegLinearCRA_of_nonnegAffineCRA [Fintype X] (A : CRA α Q X)
    (hA : A.IsNonnegAffine) :
    ∃ A' : CRA α Q (Option X), A'.IsNonnegLinear ∧ A'.semantics = A.semantics := by
  rw [CRA.isNonnegAffine_iff] at hA
  rcases hA with ⟨hinit, M, b, c, d, hMnn, hbnn, hcnn, hdnn, hupd, hout⟩
  refine ⟨linearizeAffineCRA A M b c d, ?_,
    linearizeAffineCRA_semantics A M b c d hupd hout⟩
  rw [CRA.isNonnegLinear_iff]
  refine ⟨fun r ↦ by cases r with | none => exact zero_le_one | some i => exact hinit i,
    fun q a ↦ Matrix.of fun r s : Option X ↦
      match r, s with
      | none, none => 1
      | none, some _ => 0
      | some i, none => b q a i
      | some i, some j => M q a i j,
    fun q ↦ Option.elim' (d q) (c q),
    fun q a r s ↦ by
      cases r <;> cases s
      · exact zero_le_one
      · exact le_rfl
      · exact hbnn q a _
      · exact hMnn q a _ _,
    fun q r ↦ by cases r with | none => exact hdnn q | some i => exact hcnn q i,
    fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Reindexing the registers of a CRA along an equivalence `e : X ≃ X'`. -/
def CRA.reindexReg (A : CRA α Q X) {X' : Type*} (e : X ≃ X') : CRA α Q X' where
  initState := A.initState
  initVal i' := A.initVal (e.symm i')
  trans := A.trans
  update q a x' i' := A.update q a (fun i ↦ x' (e i)) (e.symm i')
  output q x' := A.output q (fun i ↦ x' (e i))

private theorem CRA.reindexReg_runFrom (A : CRA α Q X) {X' : Type*} (e : X ≃ X')
    (q : Q) (x : X → ℝ) (w : List α) :
    (A.reindexReg e).runFrom q (fun i' ↦ x (e.symm i')) w =
      ((A.runFrom q x w).1, fun i' ↦ (A.runFrom q x w).2 (e.symm i')) := by
  induction w generalizing q x with
  | nil => simp [CRA.runFrom_nil]
  | cons a w ih =>
    rw [CRA.runFrom_cons, CRA.runFrom_cons]
    have hupd : (A.reindexReg e).update q a (fun i' ↦ x (e.symm i')) =
        fun i' ↦ A.update q a x (e.symm i') := by
      ext i'; simp [CRA.reindexReg]
    rw [hupd]
    exact ih (A.trans q a) (A.update q a x)

private theorem CRA.reindexReg_semantics (A : CRA α Q X) {X' : Type*} (e : X ≃ X') :
    (A.reindexReg e).semantics = A.semantics := by
  funext w
  rw [CRA.semantics_apply, CRA.semantics_apply, CRA.run_eq, CRA.run_eq]
  change A.output ((A.reindexReg e).runFrom A.initState (fun i' ↦ A.initVal (e.symm i')) w).1
    (fun i ↦ ((A.reindexReg e).runFrom A.initState (fun i' ↦ A.initVal (e.symm i')) w).2 (e i)) = _
  rw [CRA.reindexReg_runFrom]
  simp

private theorem reindexReg_isLinear [Fintype X] {X' : Type*} [Fintype X']
    {A : CRA α Q X} (hA : A.IsLinear) (e : X ≃ X') : (A.reindexReg e).IsLinear := by
  rw [CRA.isLinear_iff, CRA.hasLinearUpdates_iff, CRA.hasLinearOutput_iff] at hA ⊢
  rcases hA with ⟨⟨M, hM⟩, ⟨c, hc⟩⟩
  refine ⟨⟨fun q a ↦ Matrix.of fun i' j' ↦ M q a (e.symm i') (e.symm j'), fun q a x' ↦ ?_⟩,
    ⟨fun q i' ↦ c q (e.symm i'), fun q x' ↦ ?_⟩⟩
  · ext i'
    change A.update q a (fun i ↦ x' (e i)) (e.symm i') = _
    rw [hM]
    simp only [mulVec, dotProduct, Matrix.of_apply]
    exact Fintype.sum_equiv e _ _ fun i ↦ by simp
  · change A.output q (fun i ↦ x' (e i)) = _
    rw [hc]
    simp only [dotProduct]
    exact Fintype.sum_equiv e _ _ fun i ↦ by simp

private theorem reindexReg_isNonnegLinear [Fintype X] {X' : Type*} [Fintype X']
    {A : CRA α Q X} (hA : A.IsNonnegLinear) (e : X ≃ X') : (A.reindexReg e).IsNonnegLinear := by
  rw [CRA.isNonnegLinear_iff] at hA ⊢
  rcases hA with ⟨hinit, M, c, hMnn, hcnn, hM, hc⟩
  refine ⟨fun i' ↦ hinit (e.symm i'),
    fun q a ↦ Matrix.of fun i' j' ↦ M q a (e.symm i') (e.symm j'),
    fun q i' ↦ c q (e.symm i'),
    fun q a i' j' ↦ hMnn q a _ _, fun q i' ↦ hcnn q _,
    fun q a x' ↦ ?_, fun q x' ↦ ?_⟩
  · ext i'
    change A.update q a (fun i ↦ x' (e i)) (e.symm i') = _
    rw [hM]
    simp only [mulVec, dotProduct, Matrix.of_apply]
    exact Fintype.sum_equiv e _ _ fun i ↦ by simp
  · change A.output q (fun i ↦ x' (e i)) = _
    rw [hc]
    simp only [dotProduct]
    exact Fintype.sum_equiv e _ _ fun i ↦ by simp

/-- **Lemma `lemma:problem:linear`** (`main.tex:431-434`): the class of quantitative languages
computed by finite-state affine CRAs coincides with that computed by finite-state linear CRAs. -/
theorem affineCRA_class_eq_linearCRA_class (f : QuantLang α) :
    (∃ (m k : ℕ) (A : CRA α (Fin m) (Fin k)), A.IsAffine ∧ A.semantics = f) ↔
      (∃ (m k : ℕ) (A : CRA α (Fin m) (Fin k)), A.IsLinear ∧ A.semantics = f) := by
  constructor
  · rintro ⟨m, k, A, hA, rfl⟩
    obtain ⟨A', hA', hsem⟩ := exists_linearCRA_of_affineCRA A hA
    let e : Option (Fin k) ≃ Fin (k + 1) :=
      Equiv.optionCongr (Equiv.refl _) |>.trans (finSuccEquiv k).symm
    exact ⟨m, k + 1, A'.reindexReg e, reindexReg_isLinear hA' e,
      (A'.reindexReg_semantics e).trans hsem⟩
  · rintro ⟨m, k, A, hA, rfl⟩
    exact ⟨m, k, A, hA.isAffine, rfl⟩

/-- Nonnegative version of **Lemma `lemma:problem:linear`**: nonnegative affine CRAs compute the
exact same quantitative languages as nonnegative linear CRAs. -/
theorem nonnegAffineCRA_class_eq_nonnegLinearCRA_class (f : QuantLang α) :
    (∃ (m k : ℕ) (A : CRA α (Fin m) (Fin k)), A.IsNonnegAffine ∧ A.semantics = f) ↔
      (∃ (m k : ℕ) (A : CRA α (Fin m) (Fin k)), A.IsNonnegLinear ∧ A.semantics = f) := by
  constructor
  · rintro ⟨m, k, A, hA, rfl⟩
    obtain ⟨A', hA', hsem⟩ := exists_nonnegLinearCRA_of_nonnegAffineCRA A hA
    let e : Option (Fin k) ≃ Fin (k + 1) :=
      Equiv.optionCongr (Equiv.refl _) |>.trans (finSuccEquiv k).symm
    exact ⟨m, k + 1, A'.reindexReg e, reindexReg_isNonnegLinear hA' e,
      (A'.reindexReg_semantics e).trans hsem⟩
  · rintro ⟨m, k, A, hA, rfl⟩
    exact ⟨m, k, A, hA.isNonnegAffine, rfl⟩

end AffineLinearEquivalence

/-! ### Theorem `thm:linear-wa-equivalence`: Linear CRAs coincide with Weighted Finite Automata -/

section LinearCRAWFAEquivalence

variable {α Q X : Type*}

/-- Convert a linear CRA with explicit update matrices `M` and output vectors `c` into a WFA on
state space `Q × X` (`thm:linear-wa-equivalence`, `main.tex:455-461`). -/
def linearCRAToWFA [DecidableEq Q] (A : CRA α Q X)
    (M : Q → α → Matrix X X ℝ) (c : Q → X → ℝ) : WFA α (Q × X) where
  lam p := if p.1 = A.initState then A.initVal p.2 else 0
  mu a p r := if r.1 = A.trans p.1 a then M p.1 a r.2 p.2 else 0
  gam p := c p.1 p.2

private theorem linearCRAToWFA_tail [Fintype Q] [DecidableEq Q] [Fintype X] (A : CRA α Q X)
    (M : Q → α → Matrix X X ℝ) (c : Q → X → ℝ)
    (hM : ∀ q a x, A.update q a x = M q a *ᵥ x) (hc : ∀ q x, A.output q x = c q ⬝ᵥ x)
    (w : List α) (q : Q) (x : X → ℝ) :
    ∑ i : X, x i * (linearCRAToWFA A M c).tail w (q, i) =
      A.output (A.runFrom q x w).1 (A.runFrom q x w).2 := by
  induction w generalizing q x with
  | nil =>
    rw [CRA.runFrom_nil, hc]
    simp [linearCRAToWFA, Cslib.Automata.Weighted.Rep.tail, dotProduct, mul_comm]
  | cons a w ih =>
    rw [CRA.runFrom_cons, hM q a x, ← ih (A.trans q a) (M q a *ᵥ x)]
    have htail : ∀ i : X, (linearCRAToWFA A M c).tail (a :: w) (q, i) =
        ∑ j : X, M q a j i * (linearCRAToWFA A M c).tail w (A.trans q a, j) := fun i ↦ by
      rw [Cslib.Automata.Weighted.Rep.tail]
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, linearCRAToWFA]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    simp_rw [htail, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

private theorem linearCRAToWFA_series [Fintype Q] [DecidableEq Q] [Fintype X] (A : CRA α Q X)
    (M : Q → α → Matrix X X ℝ) (c : Q → X → ℝ)
    (hM : ∀ q a x, A.update q a x = M q a *ᵥ x) (hc : ∀ q x, A.output q x = c q ⬝ᵥ x) :
    (linearCRAToWFA A M c).series = A.semantics := by
  funext w
  rw [CRA.semantics_apply, CRA.run_eq, ← linearCRAToWFA_tail A M c hM hc w A.initState A.initVal]
  simp only [Cslib.Automata.Weighted.Rep.series, dotProduct, Fintype.sum_prod_type, linearCRAToWFA]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Convert a WFA on state space `Q` into a single-state linear CRA with register set `Q`. -/
def wfaToLinearCRA [Fintype Q] (W : WFA α Q) : CRA α Unit Q where
  initState := ()
  initVal := W.lam
  trans _ _ := ()
  update _ a x := (W.mu a)ᵀ *ᵥ x
  output _ x := W.gam ⬝ᵥ x

private theorem wfaToLinearCRA_runFrom [Fintype Q] (W : WFA α Q) (w : List α) (x : Q → ℝ) :
    (wfaToLinearCRA W).output () ((wfaToLinearCRA W).runFrom () x w).2 = x ⬝ᵥ W.tail w := by
  induction w generalizing x with
  | nil =>
    rw [CRA.runFrom_nil]
    exact dotProduct_comm W.gam x
  | cons a w ih =>
    rw [CRA.runFrom_cons]
    change (wfaToLinearCRA W).output ()
      ((wfaToLinearCRA W).runFrom () ((W.mu a)ᵀ *ᵥ x) w).2 = _
    rw [ih ((W.mu a)ᵀ *ᵥ x)]
    rw [Cslib.Automata.Weighted.Rep.tail, ← vecMul_transpose, transpose_transpose,
      dotProduct_mulVec]

/-- The single-state linear CRA constructed from a WFA computes the exact same language. -/
theorem wfaToLinearCRA_semantics [Fintype Q] (W : WFA α Q) :
    (wfaToLinearCRA W).semantics = W.series := by
  funext w
  rw [CRA.semantics_apply, CRA.run_eq]
  exact wfaToLinearCRA_runFrom W w W.lam

/-- **Theorem `thm:linear-wa-equivalence`** (forward direction, `main.tex:455-461`): every linear
CRA admits a semantically equivalent WFA on `Q × X`. -/
theorem exists_wfa_of_linearCRA [Fintype Q] [Fintype X] (A : CRA α Q X) (hA : A.IsLinear) :
    ∃ W : WFA α (Q × X), W.series = A.semantics := by
  classical
  rw [CRA.isLinear_iff, CRA.hasLinearUpdates_iff, CRA.hasLinearOutput_iff] at hA
  rcases hA with ⟨⟨M, hM⟩, ⟨c, hc⟩⟩
  exact ⟨linearCRAToWFA A M c, linearCRAToWFA_series A M c hM hc⟩

/-- Nonnegative forward direction of **Theorem `thm:linear-wa-equivalence`**. -/
theorem exists_nonnegWFA_of_nonnegLinearCRA [Fintype Q] [Fintype X] (A : CRA α Q X)
    (hA : A.IsNonnegLinear) :
    ∃ W : WFA α (Q × X), W.IsNonneg ∧ W.series = A.semantics := by
  classical
  rw [CRA.isNonnegLinear_iff] at hA
  rcases hA with ⟨hinit, M, c, hMnn, hcnn, hM, hc⟩
  refine ⟨linearCRAToWFA A M c, ?_, linearCRAToWFA_series A M c hM hc⟩
  rw [WFA.isNonneg_iff]
  refine ⟨fun p ↦ by dsimp [linearCRAToWFA]; split_ifs; exacts [hinit p.2, le_rfl],
    fun a p r ↦ by dsimp [linearCRAToWFA]; split_ifs; exacts [hMnn p.1 a r.2 p.2, le_rfl],
    fun p ↦ hcnn p.1 p.2⟩

/-- **Theorem `thm:linear-wa-equivalence`** (reverse direction): every WFA admits a semantically
equivalent single-state linear CRA. -/
theorem exists_linearCRA_of_wfa [Fintype Q] (W : WFA α Q) :
    ∃ A : CRA α Unit Q, A.IsLinear ∧ A.semantics = W.series := by
  refine ⟨wfaToLinearCRA W, ?_, wfaToLinearCRA_semantics W⟩
  rw [CRA.isLinear_iff, CRA.hasLinearUpdates_iff, CRA.hasLinearOutput_iff]
  exact ⟨⟨fun _ a ↦ (W.mu a)ᵀ, fun _ _ _ ↦ rfl⟩, ⟨fun _ ↦ W.gam, fun _ _ ↦ rfl⟩⟩

/-- Nonnegative reverse direction of **Theorem `thm:linear-wa-equivalence`**. -/
theorem exists_nonnegLinearCRA_of_nonnegWFA [Fintype Q] (W : WFA α Q) (hW : W.IsNonneg) :
    ∃ A : CRA α Unit Q, A.IsNonnegLinear ∧ A.semantics = W.series := by
  rw [WFA.isNonneg_iff] at hW
  refine ⟨wfaToLinearCRA W, ?_, wfaToLinearCRA_semantics W⟩
  rw [CRA.isNonnegLinear_iff]
  exact ⟨hW.1, fun _ a ↦ (W.mu a)ᵀ, fun _ ↦ W.gam,
    fun _ a i j ↦ hW.2.1 a j i, fun _ ↦ hW.2.2, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- **Theorem `thm:linear-wa-equivalence`** (`main.tex:455-459`, Alur et al. 2013): the class of
functions computed by finite-state linear CRAs coincides with that computed by finite-state WFAs.
-/
theorem linearCRA_class_eq_wfa_class (f : QuantLang α) :
    (∃ (m k : ℕ) (A : CRA α (Fin m) (Fin k)), A.IsLinear ∧ A.semantics = f) ↔
      (∃ (n : ℕ) (W : WFA α (Fin n)), W.series = f) := by
  constructor
  · rintro ⟨m, k, A, hA, rfl⟩
    obtain ⟨W, hsem⟩ := exists_wfa_of_linearCRA A hA
    let e : Fin m × Fin k ≃ Fin (m * k) := finProdFinEquiv
    exact ⟨m * k, W.reindex e, (funext (W.reindex_series e)).trans hsem⟩
  · rintro ⟨n, W, rfl⟩
    obtain ⟨A, hA, hsem⟩ := exists_linearCRA_of_wfa W
    let A1 : CRA α (Fin 1) (Fin n) :=
      { initState := 0
        initVal := A.initVal
        trans := fun _ _ ↦ 0
        update := fun _ a ↦ A.update () a
        output := fun _ ↦ A.output () }
    refine ⟨1, n, A1, ?_, ?_⟩
    · rw [CRA.isLinear_iff, CRA.hasLinearUpdates_iff, CRA.hasLinearOutput_iff] at hA ⊢
      rcases hA with ⟨⟨M, hM⟩, ⟨c, hc⟩⟩
      exact ⟨⟨fun _ a ↦ M () a, fun _ a x ↦ hM () a x⟩, ⟨fun _ ↦ c (), fun _ x ↦ hc () x⟩⟩
    · funext w
      have hrun : ∀ (x : Fin n → ℝ) (u : List α),
          (A1.runFrom 0 x u).2 = (A.runFrom () x u).2 := by
        intro x u
        induction u generalizing x with
        | nil => simp
        | cons a u ih =>
          rw [CRA.runFrom_cons, CRA.runFrom_cons]
          exact ih (A.update () a x)
      rw [← hsem, CRA.semantics_apply, CRA.semantics_apply, CRA.run_eq, CRA.run_eq]
      exact congrArg (A.output ()) (hrun A.initVal w)

/-- Nonnegative version of **Theorem `thm:linear-wa-equivalence`**: nonnegative linear CRAs
compute precisely the rational nonnegative quantitative languages `IsRationalNonneg`. -/
theorem nonnegLinearCRA_class_eq_nonnegWFA_class (f : QuantLang α) :
    (∃ (m k : ℕ) (A : CRA α (Fin m) (Fin k)), A.IsNonnegLinear ∧ A.semantics = f) ↔
      IsRationalNonneg f := by
  rw [isRationalNonneg_iff]
  constructor
  · rintro ⟨m, k, A, hA, rfl⟩
    obtain ⟨W, hW, hsem⟩ := exists_nonnegWFA_of_nonnegLinearCRA A hA
    have hrat := isRationalNonneg_of_wfa W hW
    rw [isRationalNonneg_iff, hsem] at hrat
    exact hrat
  · rintro ⟨n, W, hW, rfl⟩
    obtain ⟨A, hA, hsem⟩ := exists_nonnegLinearCRA_of_nonnegWFA W hW
    let A1 : CRA α (Fin 1) (Fin n) :=
      { initState := 0
        initVal := A.initVal
        trans := fun _ _ ↦ 0
        update := fun _ a ↦ A.update () a
        output := fun _ ↦ A.output () }
    refine ⟨1, n, A1, ?_, ?_⟩
    · rw [CRA.isNonnegLinear_iff] at hA ⊢
      rcases hA with ⟨hinit, M, c, hMnn, hcnn, hM, hc⟩
      exact ⟨hinit, fun _ a ↦ M () a, fun _ ↦ c (), fun _ a ↦ hMnn () a, fun _ ↦ hcnn (),
        fun _ a x ↦ hM () a x, fun _ x ↦ hc () x⟩
    · funext w
      have hrun : ∀ (x : Fin n → ℝ) (u : List α),
          (A1.runFrom 0 x u).2 = (A.runFrom () x u).2 := by
        intro x u
        induction u generalizing x with
        | nil => simp
        | cons a u ih =>
          rw [CRA.runFrom_cons, CRA.runFrom_cons]
          exact ih (A.update () a x)
      rw [← hsem, CRA.semantics_apply, CRA.semantics_apply, CRA.run_eq, CRA.run_eq]
      exact congrArg (A.output ()) (hrun A.initVal w)

end LinearCRAWFAEquivalence

/-! ### WFA length-grouped mass, trimming, and spectral convergence (`main.tex:470-482`) -/

section WFATrimAndSpectral

variable {α Q : Type*}

/-- Entrywise nonnegativity of `W.totalMatrix` for a nonnegative WFA. -/
theorem WFA.totalMatrix_nonneg [Fintype α] {W : WFA α Q} (hW : W.IsNonneg) (p q : Q) :
    0 ≤ W.totalMatrix p q := by
  rw [WFA.isNonneg_iff] at hW
  rw [WFA.totalMatrix_apply]
  exact Finset.sum_nonneg fun a _ ↦ hW.2.1 a p q

/-- Summing `W.tail` over all words of length `n` equals `W.totalMatrix ^ n *ᵥ W.gam`. -/
theorem WFA.sum_tail_length [Fintype α] [Fintype Q] [DecidableEq Q] (W : WFA α Q) (n : ℕ) :
    ∑ v : Fin n → α, W.tail (List.ofFn v) = W.totalMatrix ^ n *ᵥ W.gam := by
  induction n with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
      ext v; simp [eq_iff_true_of_subsingleton]
    rw [huniq, Finset.sum_singleton, pow_zero, one_mulVec]
    rfl
  | succ n ih =>
    let e : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        left_inv := fun ⟨a, v⟩ ↦ by simp
        right_inv := fun v ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Fintype.sum_equiv e (fun p ↦ W.tail (List.ofFn (e p)))
      (fun v ↦ W.tail (List.ofFn v)) (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type]
    have hcons : ∀ (a : α) (v : Fin n → α),
        W.tail (List.ofFn (e (a, v))) = W.mu a *ᵥ W.tail (List.ofFn v) := fun a v ↦ by
      change W.tail (List.ofFn (Fin.cons a v)) = _
      rw [List.ofFn_succ]
      rfl
    simp_rw [hcons]
    ext q
    simp only [Finset.sum_apply, mulVec, dotProduct, pow_succ']
    calc ∑ a : α, ∑ v : Fin n → α, ∑ q' : Q, W.mu a q q' * W.tail (List.ofFn v) q'
        = ∑ a : α, ∑ q' : Q, W.mu a q q' * ∑ v : Fin n → α, W.tail (List.ofFn v) q' := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q' _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = ∑ q' : Q, (∑ a : α, W.mu a q q') * ((W.totalMatrix ^ n *ᵥ W.gam) q') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q' _ ↦ ?_
          have hih := congr_fun ih q'
          simp only [Finset.sum_apply] at hih
          rw [hih, ← Finset.sum_mul]
      _ = ∑ q' : Q, W.totalMatrix q q' * ∑ r : Q, (W.totalMatrix ^ n) q' r * W.gam r := by
          refine Finset.sum_congr rfl fun q' _ ↦ ?_
          rw [WFA.totalMatrix_apply]; rfl
      _ = ∑ r : Q, (W.totalMatrix * W.totalMatrix ^ n) q r * W.gam r := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]

/-- The total weight of all words of length `n` in a WFA equals
`W.lam ⬝ᵥ (W.totalMatrix ^ n *ᵥ W.gam)` (`main.tex:474`). -/
theorem WFA.sum_series_length [Fintype α] [Fintype Q] [DecidableEq Q] (W : WFA α Q) (n : ℕ) :
    ∑ v : Fin n → α, W.series (List.ofFn v) = W.lam ⬝ᵥ (W.totalMatrix ^ n *ᵥ W.gam) := by
  have hsum : ∑ v : Fin n → α, W.series (List.ofFn v) =
      W.lam ⬝ᵥ ∑ v : Fin n → α, W.tail (List.ofFn v) := by
    simp only [Cslib.Automata.Weighted.Rep.series, dotProduct, Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hsum, W.sum_tail_length n]

/-- A state `q` of a WFA is reachable if some initial state `p` with `W.lam p > 0` reaches `q`
with positive total path weight (`main.tex:470`). -/
def WFA.IsReachable [Fintype α] [Fintype Q] [DecidableEq Q] (W : WFA α Q) (q : Q) : Prop :=
  ∃ (k : ℕ) (p : Q), 0 < W.lam p ∧ 0 < (W.totalMatrix ^ k) p q

/-- A state `q` of a WFA is co-reachable if `q` reaches some final state `r` with `W.gam r > 0`
with positive total path weight (`main.tex:470`). -/
def WFA.IsCoReachable [Fintype α] [Fintype Q] [DecidableEq Q] (W : WFA α Q) (q : Q) : Prop :=
  ∃ (k : ℕ) (r : Q), 0 < (W.totalMatrix ^ k) q r ∧ 0 < W.gam r

/-- A WFA is trimmed if every state is both reachable and co-reachable (`main.tex:470`). -/
def WFA.IsTrim [Fintype α] [Fintype Q] [DecidableEq Q] (W : WFA α Q) : Prop :=
  ∀ q : Q, W.IsReachable q ∧ W.IsCoReachable q

theorem WFA.isTrim_iff [Fintype α] [Fintype Q] [DecidableEq Q] {W : WFA α Q} :
    W.IsTrim ↔ ∀ q : Q, W.IsReachable q ∧ W.IsCoReachable q := Iff.rfl

theorem WFA.isReachable_iff [Fintype α] [Fintype Q] [DecidableEq Q] {W : WFA α Q} {q : Q} :
    W.IsReachable q ↔ ∃ (k : ℕ) (p : Q), 0 < W.lam p ∧ 0 < (W.totalMatrix ^ k) p q := Iff.rfl

theorem WFA.isCoReachable_iff [Fintype α] [Fintype Q] [DecidableEq Q] {W : WFA α Q} {q : Q} :
    W.IsCoReachable q ↔ ∃ (k : ℕ) (r : Q), 0 < (W.totalMatrix ^ k) q r ∧ 0 < W.gam r := Iff.rfl

/-- Active (reachable and co-reachable) states of a WFA. -/
abbrev WFA.ActiveState [Fintype α] [Fintype Q] [DecidableEq Q] (W : WFA α Q) :=
  { q : Q // W.IsReachable q ∧ W.IsCoReachable q }

/-- Trimmed WFA obtained by restricting `W` to its active states (`main.tex:470`). -/
def WFA.trim [Fintype α] [Fintype Q] [DecidableEq Q] (W : WFA α Q) :
    WFA α W.ActiveState where
  lam q := W.lam q.1
  mu a p q := W.mu a p.1 q.1
  gam q := W.gam q.1

theorem WFA.trim_lam [Fintype α] [Fintype Q] [DecidableEq Q] (W : WFA α Q) (q : W.ActiveState) :
    W.trim.lam q = W.lam q.1 := by
  rw [WFA.trim]

theorem WFA.trim_mu [Fintype α] [Fintype Q] [DecidableEq Q] (W : WFA α Q) (a : α)
    (p q : W.ActiveState) : W.trim.mu a p q = W.mu a p.1 q.1 := by
  rw [WFA.trim]

theorem WFA.trim_gam [Fintype α] [Fintype Q] [DecidableEq Q] (W : WFA α Q) (q : W.ActiveState) :
    W.trim.gam q = W.gam q.1 := by
  rw [WFA.trim]

theorem WFA.trim_isNonneg [Fintype α] [Fintype Q] [DecidableEq Q] {W : WFA α Q}
    (hW : W.IsNonneg) : W.trim.IsNonneg := by
  rw [WFA.isNonneg_iff] at hW ⊢
  exact ⟨fun q ↦ hW.1 q.1, fun a p q ↦ hW.2.1 a p.1 q.1, fun q ↦ hW.2.2 q.1⟩

private theorem WFA.isReachable_step [Fintype α] [Fintype Q] [DecidableEq Q] {W : WFA α Q}
    (hW : W.IsNonneg) {p q : Q} (hp : W.IsReachable p) {k : ℕ}
    (hpos : 0 < (W.totalMatrix ^ k) p q) : W.IsReachable q := by
  rcases hp with ⟨m, p₀, hlam, hmp⟩
  refine ⟨m + k, p₀, hlam, ?_⟩
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos hmp hpos)
    (Finset.single_le_sum
      (fun r _ ↦ mul_nonneg (pow_nonneg_of_nonneg (W.totalMatrix_nonneg hW) m p₀ r)
        (pow_nonneg_of_nonneg (W.totalMatrix_nonneg hW) k r q))
      (Finset.mem_univ p))

private theorem WFA.isCoReachable_step [Fintype α] [Fintype Q] [DecidableEq Q] {W : WFA α Q}
    (hW : W.IsNonneg) {p q : Q} {k : ℕ} (hpos : 0 < (W.totalMatrix ^ k) p q)
    (hq : W.IsCoReachable q) : W.IsCoReachable p := by
  rcases hq with ⟨m, r₀, hqr, hgam⟩
  refine ⟨k + m, r₀, ?_, hgam⟩
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos hpos hqr)
    (Finset.single_le_sum
      (fun r _ ↦ mul_nonneg (pow_nonneg_of_nonneg (W.totalMatrix_nonneg hW) k p r)
        (pow_nonneg_of_nonneg (W.totalMatrix_nonneg hW) m r r₀))
      (Finset.mem_univ q))

private theorem WFA.tail_eq_zero_of_not_coReachable [Fintype α] [Fintype Q] [DecidableEq Q]
    {W : WFA α Q} (hW : W.IsNonneg) {q : Q} (hq : ¬W.IsCoReachable q) (w : List α) :
    W.tail w q = 0 := by
  have hW' := WFA.isNonneg_iff.mp hW
  have hle : W.tail w q ≤ (W.totalMatrix ^ w.length *ᵥ W.gam) q := by
    rw [← W.sum_tail_length w.length, Finset.sum_apply]
    let v : Fin w.length → α := fun i ↦ w[i]
    have hv : List.ofFn v = w := List.ofFn_getElem
    have hmem : W.tail (List.ofFn v) q ≤ ∑ u : Fin w.length → α, W.tail (List.ofFn u) q :=
      Finset.single_le_sum (fun u _ ↦ W.tail_nonneg hW _ q) (Finset.mem_univ v)
    rwa [hv] at hmem
  have hzero : (W.totalMatrix ^ w.length *ᵥ W.gam) q = 0 := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hm := pow_nonneg_of_nonneg (W.totalMatrix_nonneg hW) w.length q r
    have hg := hW'.2.2 r
    rcases hm.eq_or_lt with h1 | h1
    · rw [← h1, zero_mul]
    · rcases hg.eq_or_lt with h2 | h2
      · rw [← h2, mul_zero]
      · exact (hq ⟨w.length, r, h1, h2⟩).elim
  exact le_antisymm (hzero ▸ hle) (W.tail_nonneg hW w q)

/-- Powers of the trimmed transition matrix coincide entrywise with powers of the original
transition matrix on active states. -/
theorem WFA.trim_totalMatrix_pow [Fintype α] [Fintype Q] [DecidableEq Q]
    {W : WFA α Q} (hW : W.IsNonneg) [Fintype W.ActiveState]
    (k : ℕ) (p q : W.ActiveState) :
    (W.trim.totalMatrix ^ k) p q = (W.totalMatrix ^ k) p.1 q.1 := by
  induction k generalizing p q with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    by_cases h : p = q
    · subst h; simp
    · have hne : p.1 ≠ q.1 := fun h1 ↦ h (Subtype.ext h1)
      simp [h, hne]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hM1 : ∀ r s : W.ActiveState, W.trim.totalMatrix r s = W.totalMatrix r.1 s.1 :=
      fun r s ↦ by rw [WFA.totalMatrix_apply, WFA.totalMatrix_apply]; rfl
    simp_rw [ih, hM1]
    classical
    rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image (Subtype.val : W.ActiveState → Q)))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    · intro r _ hr
      have hm := pow_nonneg_of_nonneg (W.totalMatrix_nonneg hW) k p.1 r
      have h1 := W.totalMatrix_nonneg hW r q.1
      rcases hm.eq_or_lt with h1' | h1'
      · rw [← h1', zero_mul]
      · rcases h1.eq_or_lt with h2' | h2'
        · rw [← h2', mul_zero]
        · have hr_reach : W.IsReachable r := W.isReachable_step hW p.2.1 h1'
          have h1pow : 0 < (W.totalMatrix ^ 1) r q.1 := by simpa using h2'
          have hr_coreach : W.IsCoReachable r := W.isCoReachable_step hW h1pow q.2.2
          exact (hr (Finset.mem_image.mpr ⟨⟨r, hr_reach, hr_coreach⟩, Finset.mem_univ _, rfl⟩)).elim

/-- `W.trim` is indeed a trimmed WFA. -/
theorem WFA.trim_isTrim [Fintype α] [Fintype Q] [DecidableEq Q]
    {W : WFA α Q} (hW : W.IsNonneg) [Fintype W.ActiveState] : W.trim.IsTrim := by
  intro q
  constructor
  · rcases q.2.1 with ⟨k, p, hlam, hpos⟩
    have hp_reach : W.IsReachable p := ⟨0, p, hlam, by simp⟩
    have hp_coreach : W.IsCoReachable p := W.isCoReachable_step hW hpos q.2.2
    refine ⟨k, ⟨p, hp_reach, hp_coreach⟩, hlam, ?_⟩
    rw [W.trim_totalMatrix_pow hW k ⟨p, hp_reach, hp_coreach⟩ q]
    exact hpos
  · rcases q.2.2 with ⟨k, r, hpos, hgam⟩
    have hr_coreach : W.IsCoReachable r := ⟨0, r, by simp, hgam⟩
    have hr_reach : W.IsReachable r := W.isReachable_step hW q.2.1 hpos
    refine ⟨k, ⟨r, hr_reach, hr_coreach⟩, ?_, hgam⟩
    rw [W.trim_totalMatrix_pow hW k q ⟨r, hr_reach, hr_coreach⟩]
    exact hpos

/-- Trimming preserves the tail weights on all active states. -/
theorem WFA.trim_tail [Fintype α] [Fintype Q] [DecidableEq Q]
    {W : WFA α Q} (hW : W.IsNonneg) [Fintype W.ActiveState]
    (w : List α) (q : W.ActiveState) :
    W.trim.tail w q = W.tail w q.1 := by
  have hW' := WFA.isNonneg_iff.mp hW
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [Cslib.Automata.Weighted.Rep.tail, Cslib.Automata.Weighted.Rep.tail]
    simp only [mulVec, dotProduct]
    have hmu : ∀ r : W.ActiveState, W.trim.mu a q r = W.mu a q.1 r.1 := fun _ ↦ rfl
    simp_rw [hmu, ih]
    classical
    rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image (Subtype.val : W.ActiveState → Q)))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    · intro r _ hr
      rcases (hW'.2.1 a q.1 r).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]
      · have hMpos : 0 < (W.totalMatrix ^ 1) q.1 r := by
          rw [pow_one, WFA.totalMatrix_apply]
          exact lt_of_lt_of_le hpos
            (Finset.single_le_sum (fun b _ ↦ hW'.2.1 b q.1 r) (Finset.mem_univ a))
        have hr_reach : W.IsReachable r := W.isReachable_step hW q.2.1 hMpos
        by_cases hco : W.IsCoReachable r
        · exact (hr (Finset.mem_image.mpr ⟨⟨r, hr_reach, hco⟩, Finset.mem_univ _, rfl⟩)).elim
        · rw [W.tail_eq_zero_of_not_coReachable hW hco w, mul_zero]

/-- Trimming a nonnegative WFA preserves its quantitative language semantics (`main.tex:470`). -/
theorem WFA.trim_series [Fintype α] [Fintype Q] [DecidableEq Q]
    {W : WFA α Q} (hW : W.IsNonneg) [Fintype W.ActiveState] (w : List α) :
    W.trim.series w = W.series w := by
  have hW' := WFA.isNonneg_iff.mp hW
  simp only [Cslib.Automata.Weighted.Rep.series, dotProduct]
  have hlam : ∀ q : W.ActiveState, W.trim.lam q = W.lam q.1 := fun _ ↦ rfl
  simp_rw [hlam, W.trim_tail hW w]
  classical
  rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image (Subtype.val : W.ActiveState → Q)))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
  · intro q _ hq
    rcases (hW'.1 q).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · have hq_reach : W.IsReachable q := ⟨0, q, hpos, by simp⟩
      by_cases hco : W.IsCoReachable q
      · exact (hq (Finset.mem_image.mpr ⟨⟨q, hq_reach, hco⟩, Finset.mem_univ _, rfl⟩)).elim
      · rw [W.tail_eq_zero_of_not_coReachable hW hco w, mul_zero]

/-- Every finite-state nonnegative WFA admits an equivalent trimmed nonnegative WFA on `Fin n`. -/
theorem WFA.exists_trim_equiv [Fintype α] [Fintype Q] {W : WFA α Q} (hW : W.IsNonneg) :
    ∃ (n : ℕ) (W' : WFA α (Fin n)), W'.IsNonneg ∧ W'.IsTrim ∧ W'.series = W.series := by
  classical
  let e : W.ActiveState ≃ Fin (Fintype.card W.ActiveState) := Fintype.equivFin W.ActiveState
  refine ⟨Fintype.card W.ActiveState, W.trim.reindex e,
    W.trim.reindex_isNonneg (W.trim_isNonneg hW) e, ?_,
    funext fun w ↦ (W.trim.reindex_series e w).trans (W.trim_series hW w)⟩
  have hMpow : ∀ (k : ℕ) (i j : Fin (Fintype.card W.ActiveState)),
      ((W.trim.reindex e).totalMatrix ^ k) i j =
        (W.trim.totalMatrix ^ k) (e.symm i) (e.symm j) := by
    intro k
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, e.symm.injective.ne h]
    | succ k ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      have hstep : ∀ x, (W.trim.reindex e).totalMatrix x j =
          W.trim.totalMatrix (e.symm x) (e.symm j) := fun x ↦ by
        rw [WFA.totalMatrix_apply, WFA.totalMatrix_apply]
        exact Finset.sum_congr rfl fun a _ ↦ W.trim.reindex_mu e a x j
      simp_rw [ih, hstep]
      exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  intro q
  rcases W.trim_isTrim hW (e.symm q) with ⟨⟨k₁, p₁, hlam₁, hpos₁⟩, ⟨k₂, r₂, hpos₂, hgam₂⟩⟩
  refine ⟨⟨k₁, e p₁, ?_, ?_⟩, ⟨k₂, e r₂, ?_, ?_⟩⟩
  · rw [W.trim.reindex_lam]; simpa using hlam₁
  · rw [hMpow]; simpa using hpos₁
  · rw [hMpow]; simpa using hpos₂
  · rw [W.trim.reindex_gam]; simpa using hgam₂

/-- If a nonnegative WFA has `matrixSpectralRadius W.totalMatrix < 1`, its series converges to the
exact closed form `W.lam ⬝ᵥ ((1 - W.totalMatrix)⁻¹ *ᵥ W.gam)` (`main.tex:481`). -/
theorem WFA.hasSum_of_spectralRadius_lt_one [Fintype α] [Fintype Q] [DecidableEq Q]
    {W : WFA α Q} (hW : W.IsNonneg) (hr : matrixSpectralRadius W.totalMatrix < 1) :
    HasSum W.series (W.lam ⬝ᵥ ((1 - W.totalMatrix)⁻¹ *ᵥ W.gam)) := by
  have hW' := WFA.isNonneg_iff.mp hW
  have hMnn := W.totalMatrix_nonneg hW
  have hinv_nn : ∀ i j, 0 ≤ (1 - W.totalMatrix)⁻¹ i j :=
    ((matrixSpectralRadius_lt_one_iff_inv_nonneg hMnn).mp hr).2
  have hval_nn : 0 ≤ W.lam ⬝ᵥ ((1 - W.totalMatrix)⁻¹ *ᵥ W.gam) := by
    simp only [dotProduct, mulVec]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hW'.1 i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hinv_nn i j) (hW'.2.2 j))
  rw [hasSum_list_iff_hasSum_length (W.series_nonneg hW) hval_nn]
  simp_rw [W.sum_series_length]
  have hterm : ∀ k : ℕ, W.lam ⬝ᵥ (W.totalMatrix ^ k *ᵥ W.gam) =
      ∑ i : Q, ∑ j : Q, W.lam i * (W.totalMatrix ^ k) i j * W.gam j := fun k ↦ by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have hlim : W.lam ⬝ᵥ ((1 - W.totalMatrix)⁻¹ *ᵥ W.gam) =
      ∑ i : Q, ∑ j : Q, W.lam i * (1 - W.totalMatrix)⁻¹ i j * W.gam j := by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  simp_rw [hterm]
  rw [hlim]
  refine hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ ?_
  exact ((hasSum_pow_apply_of_matrixSpectralRadius_lt_one hMnn hr i j).mul_left
    (W.lam i)).mul_right (W.gam j)

/-- Converse of Neumann-series convergence for ANY trimmed nonnegative WFA (no irreducibility
needed): if `Summable W.series`, then `matrixSpectralRadius W.totalMatrix < 1`
(`main.tex:478-480`). -/
theorem WFA.spectralRadius_lt_one_of_summable_of_isTrim [Fintype α] [Fintype Q] [DecidableEq Q]
    {W : WFA α Q} (hW : W.IsNonneg) (htrim : W.IsTrim) (hsum : Summable W.series) :
    matrixSpectralRadius W.totalMatrix < 1 := by
  have hW' := WFA.isNonneg_iff.mp hW
  rcases isEmpty_or_nonempty Q with hE | hNE
  · exact matrixSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg (U := (1 : Matrix Q Q ℝ))
      (W.totalMatrix_nonneg hW) (Subsingleton.elim _ _) (fun i ↦ (IsEmpty.false i).elim)
  · have hlen : Summable (fun k : ℕ ↦ W.lam ⬝ᵥ (W.totalMatrix ^ k *ᵥ W.gam)) := by
      have h := (summable_list_iff_summable_length (W.series_nonneg hW)).mp hsum
      simpa only [W.sum_series_length] using h
    have hMnn := W.totalMatrix_nonneg hW
    have hentry0 : ∀ i j : Q, Tendsto (fun k : ℕ ↦ (W.totalMatrix ^ k) i j) atTop (𝓝 0) := by
      intro i j
      rcases (htrim i).1 with ⟨a, p, hlam, hpa⟩
      rcases (htrim j).2 with ⟨b, r, hjb, hgam⟩
      have hc : 0 < W.lam p * (W.totalMatrix ^ a) p i * ((W.totalMatrix ^ b) j r * W.gam r) :=
        mul_pos (mul_pos hlam hpa) (mul_pos hjb hgam)
      have hbound : ∀ k : ℕ, (W.totalMatrix ^ k) i j ≤
          (W.lam p * (W.totalMatrix ^ a) p i * ((W.totalMatrix ^ b) j r * W.gam r))⁻¹ *
            (W.lam ⬝ᵥ (W.totalMatrix ^ (a + k + b) *ᵥ W.gam)) := fun k ↦ by
        have hstep1 : (W.totalMatrix ^ a) p i * (W.totalMatrix ^ k) i j *
            (W.totalMatrix ^ b) j r ≤ (W.totalMatrix ^ (a + k + b)) p r := by
          rw [pow_add, pow_add, Matrix.mul_apply]
          have h1 : (W.totalMatrix ^ a) p i * (W.totalMatrix ^ k) i j ≤
              (W.totalMatrix ^ a * W.totalMatrix ^ k) p j := by
            rw [Matrix.mul_apply]
            exact Finset.single_le_sum
              (fun x _ ↦ mul_nonneg (pow_nonneg_of_nonneg hMnn a p x)
                (pow_nonneg_of_nonneg hMnn k x j))
              (Finset.mem_univ i)
          exact le_trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg_of_nonneg hMnn b j r))
            (Finset.single_le_sum
              (fun y _ ↦ mul_nonneg
                (Finset.sum_nonneg fun x _ ↦ mul_nonneg (pow_nonneg_of_nonneg hMnn a p x)
                  (pow_nonneg_of_nonneg hMnn k x y))
                (pow_nonneg_of_nonneg hMnn b y r))
              (Finset.mem_univ j))
        have hstep2 : W.lam p * (W.totalMatrix ^ (a + k + b)) p r * W.gam r ≤
            W.lam ⬝ᵥ (W.totalMatrix ^ (a + k + b) *ᵥ W.gam) := by
          simp only [dotProduct, mulVec]
          have hinner : (W.totalMatrix ^ (a + k + b)) p r * W.gam r ≤
              ∑ y : Q, (W.totalMatrix ^ (a + k + b)) p y * W.gam y :=
            Finset.single_le_sum
              (fun y _ ↦ mul_nonneg (pow_nonneg_of_nonneg hMnn (a + k + b) p y) (hW'.2.2 y))
              (Finset.mem_univ r)
          have houter := mul_le_mul_of_nonneg_left hinner (hW'.1 p)
          rw [← mul_assoc] at houter
          exact le_trans houter
            (Finset.single_le_sum
              (fun x _ ↦ mul_nonneg (hW'.1 x)
                (Finset.sum_nonneg fun y _ ↦
                  mul_nonneg (pow_nonneg_of_nonneg hMnn (a + k + b) x y) (hW'.2.2 y)))
              (Finset.mem_univ p))
        have hmul : W.lam p * (W.totalMatrix ^ a) p i * ((W.totalMatrix ^ b) j r * W.gam r) *
            (W.totalMatrix ^ k) i j ≤ W.lam ⬝ᵥ (W.totalMatrix ^ (a + k + b) *ᵥ W.gam) := by
          calc W.lam p * (W.totalMatrix ^ a) p i * ((W.totalMatrix ^ b) j r * W.gam r) *
                (W.totalMatrix ^ k) i j
              = W.lam p * ((W.totalMatrix ^ a) p i * (W.totalMatrix ^ k) i j *
                  (W.totalMatrix ^ b) j r) * W.gam r := by ring
            _ ≤ W.lam p * (W.totalMatrix ^ (a + k + b)) p r * W.gam r :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hstep1 (hW'.1 p)) (hW'.2.2 r)
            _ ≤ W.lam ⬝ᵥ (W.totalMatrix ^ (a + k + b) *ᵥ W.gam) := hstep2
        exact (le_inv_mul_iff₀ hc).mpr hmul
      have hshift : Tendsto (fun k : ℕ ↦ W.lam ⬝ᵥ (W.totalMatrix ^ (a + k + b) *ᵥ W.gam))
          atTop (𝓝 0) := by
        have hcomp : (fun k : ℕ ↦ W.lam ⬝ᵥ (W.totalMatrix ^ (a + k + b) *ᵥ W.gam)) =
            (fun m : ℕ ↦ W.lam ⬝ᵥ (W.totalMatrix ^ m *ᵥ W.gam)) ∘ (fun k ↦ k + (a + b)) := by
          ext k; simp only [Function.comp_apply]; congr 3; omega
        rw [hcomp]
        exact hlen.tendsto_atTop_zero.comp (tendsto_add_atTop_nat (a + b))
      have hupper : Tendsto (fun k : ℕ ↦
          (W.lam p * (W.totalMatrix ^ a) p i * ((W.totalMatrix ^ b) j r * W.gam r))⁻¹ *
            (W.lam ⬝ᵥ (W.totalMatrix ^ (a + k + b) *ᵥ W.gam))) atTop (𝓝 0) := by
        simpa [mul_zero] using hshift.const_mul _
      exact squeeze_zero (fun k ↦ pow_nonneg_of_nonneg hMnn k i j) hbound hupper
    have hrow0 : ∀ i : Q, Tendsto (fun k : ℕ ↦ ∑ j : Q, (W.totalMatrix ^ k) i j) atTop (𝓝 0) := by
      intro i
      have hgen : ∀ s : Finset Q,
          Tendsto (fun k : ℕ ↦ ∑ j ∈ s, (W.totalMatrix ^ k) i j) atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          simpa [add_zero] using (hentry0 i a).add ih
      exact hgen Finset.univ
    have hall : ∀ᶠ k : ℕ in atTop, ∀ i : Q, ∑ j : Q, (W.totalMatrix ^ k) i j < 1 := by
      rw [eventually_all]
      intro i
      exact (hrow0 i).eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hall
    exact matrixSpectralRadius_lt_one_of_pow_rowSum_lt hMnn (hN N le_rfl)

/-- **Spectral convergence characterization** (`main.tex:478-482`): a trimmed nonnegative WFA has
finite mass if and only if `matrixSpectralRadius W.totalMatrix < 1`. -/
theorem WFA.summable_iff_spectralRadius_lt_one_of_isTrim [Fintype α] [Fintype Q] [DecidableEq Q]
    {W : WFA α Q} (hW : W.IsNonneg) (htrim : W.IsTrim) :
    Summable W.series ↔ matrixSpectralRadius W.totalMatrix < 1 :=
  ⟨W.spectralRadius_lt_one_of_summable_of_isTrim hW htrim,
    fun hr ↦ (W.hasSum_of_spectralRadius_lt_one hW hr).summable⟩

end WFATrimAndSpectral

/-! ### Counterexample to `main.tex:474`: a trimmed WFA need not be irreducible -/

section TrimmedReducibleCounterexample

/-- Two-state acyclic WFA `q₀ --(1/2) a--> q₁` with `λ = (1, 0)` and `μ = (0, 1)`. -/
noncomputable def acyclicTrimWFA : WFA Unit (Fin 2) where
  lam := ![1, 0]
  mu _ := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0
  gam := ![0, 1]

/-- **Counterexample to `main.tex:474`**: `acyclicTrimWFA` is nonnegative, trimmed (both states are
reachable and co-reachable), and has finite mass, yet its combined transition matrix `M` is NOT
irreducible (hence the automaton is not strongly connected). -/
theorem exists_trim_not_irreducible :
    ∃ W : WFA Unit (Fin 2), W.IsNonneg ∧ W.IsTrim ∧ ¬W.totalMatrix.IsIrreducible := by
  have hnn : acyclicTrimWFA.IsNonneg := by
    rw [WFA.isNonneg_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [acyclicTrimWFA],
      fun _ i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [acyclicTrimWFA],
      fun i ↦ by fin_cases i <;> norm_num [acyclicTrimWFA]⟩
  refine ⟨acyclicTrimWFA, hnn, ?_, ?_⟩
  · have hM01 : acyclicTrimWFA.totalMatrix 0 1 = 1 / 2 := by
      simp [WFA.totalMatrix_apply, acyclicTrimWFA]
    intro q
    fin_cases q
    · refine ⟨⟨0, 0, by simp [acyclicTrimWFA], by simp⟩,
        ⟨1, 1, by rw [pow_one]; change 0 < acyclicTrimWFA.totalMatrix 0 1; rw [hM01]; norm_num,
          by simp [acyclicTrimWFA]⟩⟩
    · refine ⟨⟨1, 0, by simp [acyclicTrimWFA],
          by rw [pow_one]; change 0 < acyclicTrimWFA.totalMatrix 0 1; rw [hM01]; norm_num⟩,
        ⟨0, 1, by simp, by simp [acyclicTrimWFA]⟩⟩
  · intro hirr
    have hMnn := acyclicTrimWFA.totalMatrix_nonneg hnn
    obtain ⟨k, hk, hpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hMnn).mp hirr 1 0
    have hrow1 : ∀ j : Fin 2, acyclicTrimWFA.totalMatrix 1 j = 0 := fun j ↦ by
      fin_cases j <;> simp [WFA.totalMatrix_apply, acyclicTrimWFA]
    have hpow1 : ∀ m : ℕ, 0 < m → ∀ j : Fin 2, (acyclicTrimWFA.totalMatrix ^ m) 1 j = 0 := by
      intro m hm
      cases m with
      | zero => omega
      | succ m =>
        intro j
        rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [hrow1 r, zero_mul]
    linarith [hpow1 k hk 0]

end TrimmedReducibleCounterexample

/-! ### Running example (`main.tex:503-516`, Fig. 3) -/

section RunningExample

/-- The 3-state running-example WFA over `Fin 3` (`{a, b, c}`) whose combined transition matrix is
`M = [[0, 1/6, 1], [3/4, 1/4, 0], [0, 1/12, 1/2]]` (`main.tex:503-516`). -/
noncomputable def runningExampleWFA : WFA (Fin 3) (Fin 3) where
  lam := ![1, 0, 0]
  mu
    | 0 => Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 1 => 1 / 12
        | 1, 0 => 3 / 4
        | 1, 1 => 1 / 4
        | 2, 2 => 1 / 3
        | _, _ => 0
    | 1 => Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 1 => 1 / 12
        | 2, 2 => 1 / 6
        | _, _ => 0
    | 2 => Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 2 => 1
        | 2, 1 => 1 / 12
        | _, _ => 0
  gam := ![0, 0, 1 / 3]

theorem runningExampleWFA_isNonneg : runningExampleWFA.IsNonneg := by
  rw [WFA.isNonneg_iff]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num [runningExampleWFA],
    fun a i j ↦ by fin_cases a <;> fin_cases i <;> fin_cases j <;> norm_num [runningExampleWFA],
    fun i ↦ by fin_cases i <;> norm_num [runningExampleWFA]⟩

/-- The combined transition matrix `M_a + M_b + M_c` matches `main.tex:506-511`. -/
theorem runningExampleWFA_totalMatrix (i j : Fin 3) :
    runningExampleWFA.totalMatrix i j =
      match i.1, j.1 with
      | 0, 1 => (1 / 6 : ℝ)
      | 0, 2 => 1
      | 1, 0 => 3 / 4
      | 1, 1 => 1 / 4
      | 2, 1 => 1 / 12
      | 2, 2 => 1 / 2
      | _, _ => 0 := by
  rw [WFA.totalMatrix_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [runningExampleWFA]

/-- The row sums of `M` are `(7/6, 1, 7/12)` (`main.tex:513`). -/
theorem runningExampleWFA_rowSums :
    (fun i : Fin 3 ↦ ∑ j : Fin 3, runningExampleWFA.totalMatrix i j) =
      ![7 / 6, 1, 7 / 12] := by
  ext i
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp only [runningExampleWFA_totalMatrix] <;> norm_num

/-- The spectral radius of `M` is `3 / 4` (`main.tex:513`), witnessed by the strictly positive
right eigenvector `v = (1, 3/2, 1/2)`. -/
theorem runningExampleWFA_spectralRadius :
    matrixSpectralRadius runningExampleWFA.totalMatrix = 3 / 4 := by
  have hMnn := runningExampleWFA.totalMatrix_nonneg runningExampleWFA_isNonneg
  have hv_pos : ∀ i : Fin 3, (0 : ℝ) < (![1, 3 / 2, 1 / 2] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have heig : runningExampleWFA.totalMatrix *ᵥ ![1, 3 / 2, 1 / 2] =
      (3 / 4 : ℝ) • ![1, 3 / 2, 1 / 2] := by
    ext i
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp only [runningExampleWFA_totalMatrix] <;> norm_num
  exact matrixSpectralRadius_eq_of_mulVec_eq_smul hMnn (by norm_num) hv_pos heig

/-- The running-example WFA defines a normalized stochastic language of total mass `1`
(`main.tex:514-515`). -/
theorem runningExampleWFA_isStochastic : IsStochastic runningExampleWFA.series := by
  have hr : matrixSpectralRadius runningExampleWFA.totalMatrix < 1 := by
    rw [runningExampleWFA_spectralRadius]; norm_num
  have hsum := runningExampleWFA.hasSum_of_spectralRadius_lt_one runningExampleWFA_isNonneg hr
  have hsol : (1 - runningExampleWFA.totalMatrix) *ᵥ ![1, 1, 5 / 6] = runningExampleWFA.gam := by
    rw [sub_mulVec, one_mulVec]
    ext i
    simp only [Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp only [runningExampleWFA_totalMatrix] <;>
      simp [runningExampleWFA] <;> norm_num
  have hdet : IsUnit (1 - runningExampleWFA.totalMatrix).det :=
    isUnit_iff_ne_zero.mpr (det_one_sub_ne_zero_of_matrixSpectralRadius_lt_one
      (runningExampleWFA.totalMatrix_nonneg runningExampleWFA_isNonneg) hr)
  have hinv_vec : (1 - runningExampleWFA.totalMatrix)⁻¹ *ᵥ runningExampleWFA.gam =
      ![1, 1, 5 / 6] := by
    rw [← hsol, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  rw [hinv_vec] at hsum
  have hdot : runningExampleWFA.lam ⬝ᵥ (![1, 1, 5 / 6] : Fin 3 → ℝ) = 1 := by
    simp [dotProduct, Fin.sum_univ_three, runningExampleWFA]
  rw [hdot] at hsum
  exact isStochastic_mk (runningExampleWFA.series_nonneg runningExampleWFA_isNonneg) hsum

end RunningExample

end Papers.arxiv_2510_19276
