module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh,
   "RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic
   Programs", arXiv:2507.13776 (v1), https://arxiv.org/abs/2507.13776. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2507_13776.Examples
public import Papers.arxiv_2507_13776.Relaxations

/-!
# Benchmark Problem Formulations and Dolan–Moré Performance Profiles

Formalization of Section 5 of Di Hou, Tianyun Tang, and Kim-Chuan Toh, "RiNNAL+: a Riemannian ALM
Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic Programs" (`arXiv:2507.13776v1`,
`main.tex`), under standard Lean axioms.

## Main declarations

- **Binary integer quadratic programming (`(BIQ)` & `(BIQ-S)`)**: `BIQProblem`, `biqObj`,
  `biqFeasible`, `biqStrengthenedFeasible`, `biqOptVal`, `biqRealOptVal`, `biqStrengthenedOptVal`,
  `biqStrengthenedRealOptVal`, `biqStrengthenedToMBQP`, `biqOptVal_eq_biqStrengthenedOptVal`.
- **Dolan–Moré performance profiles**: `dolanMoreRatio`, `dolanMoreProfile`,
  `dolanMoreProfile_nonneg`, `dolanMoreProfile_le_one`, `dolanMoreProfile_mono`,
  `dolanMoreProfile_eq_zero_of_lt_one`, `sum_dolanMoreProfile_ge_one`.
- **Maximum stable set problem (`(θ_+)`)**: `maxStableSetFeasible`, `maxStableSetOptVal`,
  `maxStableSetRealOptVal`, `maxStableSetToQCQP`, `maxStableSetRealOptVal_eq_indepSet_sup`,
  `maxStableSetRealOptVal_eq_indepNum`.
- **Quadratic knapsack problem (`(QKP)` & `(QKP-S)`)**: `QKPProblem`,
  `QKPProblem.HasStandardAssumptions`, `qkpObj`, `qkpFeasible`, `qkpStrengthenedFeasible`,
  `qkpOptVal`, `qkpStrengthenedOptVal`, `qkpStrengthenedOptVal_le_qkpOptVal`,
  `qkpStrengthenedToMBQP`.
- **Cardinality-constrained MSSC (`(ccMSSC)`)**: `ccMSSCPairwiseDist`, `ccMSSCClusterSet`,
  `ccMSSCFeasible`, `ccMSSCObj`, `ccMSSCOptVal`, `ccMSSCToEqualityMBQP`,
  `ccMSSCOptVal_eq_smbqpOptVal`.
- **Sparse standard quadratic programming (`(SStQP)`)**: `sstqpObj`, `sstqpFeasible₁`,
  `sstqpFeasible₂`, `sstqpFeasible₃`, `sstqpLiteralFeasible₃`, `sstqpOptVal₁`, `sstqpOptVal₂`,
  `sstqpOptVal₃`, `sstqpLiteralOptVal₃`, `sstqp_equiv`, `sstqpReal_equiv`.
- **Quadratic minimum spanning tree problem (`(QMSTP)`)**: `crossesCutBool`, `qmstpCutEdges`,
  `qmstpTreeIndicatorFeasible`, `qmstpRelaxFeasible`, `qmstpObj`, `qmstpOptVal`,
  `qmstpRelaxOptVal`, `qmstpTreeIndicatorFeasible_subset_relax`,
  `qmstpRelaxOptVal_le_qmstpOptVal`, `spanningTree_mem_qmstpTreeIndicatorFeasible`.

## Source correspondence

From `main.tex` (`arXiv:2507.13776v1`):
- `\eqref{BIQ-MBQP}`, `\eqref{BIQ-SMBQP}`: `BIQProblem`, `biqOptVal`, `biqStrengthenedToMBQP`,
  `biqOptVal_eq_biqStrengthenedOptVal`.
- `Subsection~\ref{subsec-pp}`: `dolanMoreRatio`, `dolanMoreProfile`, and profile properties.
- `\eqref{prob-theta-v1}`: `maxStableSetFeasible`, `maxStableSetToQCQP`,
  `maxStableSetRealOptVal_eq_indepNum`.
- `\eqref{prob-qkp-v1}`, `\eqref{prob-qkp-v2}`: `QKPProblem`, `qkpStrengthenedToMBQP`,
  `qkpStrengthenedOptVal_le_qkpOptVal`.
- `\eqref{prob-ccMSCC-v1}`: `ccMSSCPairwiseDist`, `ccMSSCClusterSet`, `ccMSSCToEqualityMBQP`,
  `ccMSSCOptVal_eq_smbqpOptVal`.
- `\eqref{prob-sstqp-v1}`–`\eqref{prob-sstqp-v3}`: `sstqpObj`, `sstqpFeasible₁`–`sstqpFeasible₃`,
  `sstqpLiteralFeasible₃`, `sstqp_equiv`, `sstqpReal_equiv`.
- `\eqref{eq-QMSTP-org}`, `\eqref{eq-QMSTP-relax}`: `qmstpCutEdges`, `qmstpTreeIndicatorFeasible`,
  `qmstpRelaxFeasible`, `qmstpRelaxOptVal_le_qmstpOptVal`,
  `spanningTree_mem_qmstpTreeIndicatorFeasible`.

## Formalization notes

- Subsection 5.6 (`arXiv:2507.13776v1`, `main.tex`): the complementarity reformulation of
  Sparse StQP omits $e^\top x = 1$ and $x \in \mathbb{R}_+^m$ (`sstqpLiteralFeasible₃` vs
  `sstqpFeasible₃`).
-/

namespace Papers.arxiv_2507_13776

@[expose] public section

open Matrix

section PrivateHelpers

private lemma image_coe_ereal {α : Type*} (f : α → ℝ) (S : Set α) :
    ((fun x ↦ (f x : EReal)) '' S) = ((fun r : ℝ ↦ (r : EReal)) '' (f '' S)) := by
  ext z; simp [Set.mem_image]

private lemma sSup_neg_coe_ereal {α : Type*} (f : α → ℝ) (S : Set α) :
    sSup ((fun x ↦ (-f x : EReal)) '' S) = -sInf ((fun x ↦ (f x : EReal)) '' S) := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; exact EReal.neg_le_neg_iff.mpr (sInf_le ⟨x, hx, rfl⟩)
  · rw [EReal.neg_le]; refine le_sInf ?_; rintro _ ⟨x, hx, rfl⟩
    rw [EReal.neg_le]; exact le_sSup ⟨x, hx, rfl⟩

private lemma sInf_neg_coe_ereal {α : Type*} (f : α → ℝ) (S : Set α) :
    sInf ((fun x ↦ (-f x : EReal)) '' S) = -sSup ((fun x ↦ (f x : EReal)) '' S) := by
  have h := congrArg Neg.neg (sSup_neg_coe_ereal (fun x ↦ -f x) S)
  simpa [neg_neg] using h.symm

private lemma dotProduct_single_pair {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) (x : n → ℝ) :
    (∑ a : n, x a * ∑ b : n, (if i = a ∧ j = b then (1 : ℝ) else 0) * x b) = x i * x j := by
  rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [Ne.symm ha])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
    Finset.sum_eq_single j (fun b _ hb ↦ by simp [Ne.symm hb])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp

private lemma dotProduct_symmSingle_self {n : Type*} [Fintype n] (i : n) (x : n → ℝ) :
    x ⬝ᵥ ((Matrix.SymmFrobenius.symmSingle i i).toMatrix *ᵥ x) = x i * x i := by
  classical
  rw [Matrix.SymmFrobenius.toMatrix_symmSingle_self, dotProduct]
  simp only [Matrix.mulVec, dotProduct, Matrix.single_apply]
  exact dotProduct_single_pair i i x

private lemma dotProduct_half_symmSingle_of_ne {n : Type*} [Fintype n]
    {i j : n} (hij : i ≠ j) (x : n → ℝ) :
    x ⬝ᵥ (((1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle i j).toMatrix *ᵥ x) = x i * x j := by
  classical
  rw [map_smul, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.SymmFrobenius.toMatrix_symmSingle_of_ne hij, dotProduct]
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.single_apply, add_mul,
    Finset.sum_add_distrib, mul_add]
  rw [dotProduct_single_pair i j x, dotProduct_single_pair j i x]; ring

private lemma binary_eq_zero_or_one_iff {r : ℝ} : (r = 0 ∨ r = 1) ↔ r * r - r = 0 := by
  refine ⟨fun h ↦ by rcases h with rfl | rfl <;> ring, fun h ↦ ?_⟩
  rcases mul_eq_zero.mp (by linarith : r * (r - 1) = 0) with rfl | h1
  · exact .inl rfl
  · exact .inr (sub_eq_zero.mp h1)

private lemma sum_finProdFinEquiv_eq {a b : ℕ} (f : Fin (a * b) → ℝ) :
    (∑ u, f u) = ∑ p : Fin a × Fin b, f (finProdFinEquiv p) :=
  (finProdFinEquiv.sum_comp f).symm

end PrivateHelpers

/-! ### Binary Integer Quadratic Programming (`(BIQ)` and `(BIQ-S)`) -/

section BIQ

/-- Data of an unconstrained binary integer quadratic program `(BIQ)` over `{0, 1}^n`. -/
@[ext]
structure BIQProblem (n : ℕ) where
  /-- Symmetric quadratic cost matrix $Q \in \mathbb{S}^n$. -/
  Q : Matrix.SymmFrobenius (Fin n)
  /-- Linear cost vector $c \in \mathbb{R}^n$. -/
  c : Fin n → ℝ

/-- Quadratic objective function $x^\top Q x + 2 c^\top x$ of a `BIQProblem`. -/
def biqObj {n : ℕ} (prob : BIQProblem n) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (prob.Q.toMatrix *ᵥ x) + 2 * (prob.c ⬝ᵥ x)
/-- Pointwise evaluation formula for `biqObj`. -/
@[simp, grind =] lemma biqObj_apply {n : ℕ} (prob : BIQProblem n) (x : Fin n → ℝ) :
    biqObj prob x = x ⬝ᵥ (prob.Q.toMatrix *ᵥ x) + 2 * (prob.c ⬝ᵥ x) := rfl

/-- Binary feasible set $\{0, 1\}^n$ of `(BIQ)`. -/
def biqFeasible (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, x i = 0 ∨ x i = 1}
/-- Membership characterization for `biqFeasible`. -/
@[simp, grind =] lemma mem_biqFeasible_iff (n : ℕ) (x : Fin n → ℝ) :
    x ∈ biqFeasible n ↔ ∀ i, x i = 0 ∨ x i = 1 := .rfl

/-- Strengthened binary feasible set of `(BIQ-S)` appending the redundant bound $x \le e$. -/
def biqStrengthenedFeasible (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ≤ 1) ∧ ∀ i, x i = 0 ∨ x i = 1}
/-- Membership characterization for `biqStrengthenedFeasible`. -/
@[simp, grind =] lemma mem_biqStrengthenedFeasible_iff (n : ℕ) (x : Fin n → ℝ) :
    x ∈ biqStrengthenedFeasible n ↔ (∀ i, x i ≤ 1) ∧ ∀ i, x i = 0 ∨ x i = 1 := .rfl

/-- Extended-real optimal value of `(BIQ)`. -/
noncomputable def biqOptVal {n : ℕ} (prob : BIQProblem n) : EReal :=
  sInf ((fun x ↦ (biqObj prob x : EReal)) '' biqFeasible n)
/-- Real-valued optimal value of `(BIQ)`. -/
noncomputable def biqRealOptVal {n : ℕ} (prob : BIQProblem n) : ℝ :=
  sInf (biqObj prob '' biqFeasible n)
/-- Extended-real optimal value of `(BIQ-S)`. -/
noncomputable def biqStrengthenedOptVal {n : ℕ} (prob : BIQProblem n) : EReal :=
  sInf ((fun x ↦ (biqObj prob x : EReal)) '' biqStrengthenedFeasible n)
/-- Real-valued optimal value of `(BIQ-S)`. -/
noncomputable def biqStrengthenedRealOptVal {n : ℕ} (prob : BIQProblem n) : ℝ :=
  sInf (biqObj prob '' biqStrengthenedFeasible n)

/-- Embeds `(BIQ-S)` as an `MBQPProblem 0 n n` with $x \le e$ and $B = \mathrm{Fin}\,n$. -/
def biqStrengthenedToMBQP {n : ℕ} (prob : BIQProblem n) : MBQPProblem 0 n n where
  Q := prob.Q; c := prob.c; A := 0; G := 1; b := 0; d := 1; B := Finset.univ

/-- `biqStrengthenedToMBQP prob` always satisfies `MBQPProblem.HasStandardAssumptions`. -/
theorem biqStrengthenedToMBQP_hasStandardAssumptions {n : ℕ} (prob : BIQProblem n) :
    (biqStrengthenedToMBQP prob).HasStandardAssumptions := by
  rw [MBQPProblem.hasStandardAssumptions_iff]
  exact ⟨by simp [biqStrengthenedToMBQP], fun i ↦ Fin.elim0 i⟩

/-- Feasible set of `biqStrengthenedToMBQP prob` coincides with `biqStrengthenedFeasible n`. -/
theorem mbqpFeasible_biqStrengthenedToMBQP {n : ℕ} (prob : BIQProblem n) :
    mbqpFeasible (biqStrengthenedToMBQP prob) = biqStrengthenedFeasible n := by
  ext x; rw [mem_mbqpFeasible_iff, mem_biqStrengthenedFeasible_iff]
  simp only [biqStrengthenedToMBQP, Matrix.zero_mulVec, Matrix.one_mulVec, Finset.mem_univ,
    forall_true_left, Pi.le_def, Pi.one_apply, true_and]
  refine ⟨fun ⟨hle, hB, _⟩ ↦ ⟨hle, hB⟩, fun ⟨hle, hB⟩ ↦ ⟨hle, hB, fun i ↦ ?_⟩⟩
  rcases hB i with h0 | h1 <;> linarith

/-- Extended-real optimal value of `biqStrengthenedToMBQP prob` equals `biqStrengthenedOptVal`. -/
theorem mbqpOptVal_biqStrengthenedToMBQP {n : ℕ} (prob : BIQProblem n) :
    mbqpOptVal (biqStrengthenedToMBQP prob) = biqStrengthenedOptVal prob := by
  rw [mbqpOptVal_def, biqStrengthenedOptVal, mbqpFeasible_biqStrengthenedToMBQP]
  simp [mbqpObj_apply, biqObj_apply, biqStrengthenedToMBQP]

private lemma biqFeasible_eq_strengthened (n : ℕ) :
    biqFeasible n = biqStrengthenedFeasible n := by
  ext x; rw [mem_biqFeasible_iff, mem_biqStrengthenedFeasible_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rcases h i with h0 | h1 <;> linarith

/-- Extended-real optimal values of `(BIQ)` and `(BIQ-S)` coincide. -/
theorem biqOptVal_eq_biqStrengthenedOptVal {n : ℕ} (prob : BIQProblem n) :
    biqOptVal prob = biqStrengthenedOptVal prob := by
  rw [biqOptVal, biqStrengthenedOptVal, biqFeasible_eq_strengthened]
/-- Real-valued optimal values of `(BIQ)` and `(BIQ-S)` coincide. -/
theorem biqRealOptVal_eq_biqStrengthenedRealOptVal {n : ℕ} (prob : BIQProblem n) :
    biqRealOptVal prob = biqStrengthenedRealOptVal prob := by
  rw [biqRealOptVal, biqStrengthenedRealOptVal, biqFeasible_eq_strengthened]

end BIQ

/-! ### Dolan–Moré performance profiles -/

section DolanMore

/-- Dolan–Moré performance ratio $r_{i,j} = t_{i,j} / \min_l t_{l,j}$ for solver `i` on
problem `j`. -/
noncomputable def dolanMoreRatio {S P : ℕ} (t : Fin S → Fin P → ℝ)
    (i : Fin S) (j : Fin P) : ℝ :=
  t i j / (Finset.univ : Finset (Fin S)).inf' ⟨i, Finset.mem_univ i⟩ (fun l ↦ t l j)

/-- For strictly positive runtimes on problem `j`, every ratio satisfies `1 ≤ r_{i,j}`. -/
lemma one_le_dolanMoreRatio {S P : ℕ} (t : Fin S → Fin P → ℝ)
    (j : Fin P) (ht : ∀ l, 0 < t l j) (i : Fin S) : 1 ≤ dolanMoreRatio t i j := by
  rw [dolanMoreRatio]
  exact (one_le_div ((Finset.lt_inf'_iff _).mpr fun l _ ↦ ht l)).mpr
    (Finset.inf'_le _ (Finset.mem_univ i))

/-- Among `S > 0` solvers with strictly positive runtimes on problem `j`, at least one achieves
ratio `1`. -/
lemma exists_dolanMoreRatio_eq_one {S P : ℕ} (hS : 0 < S) (t : Fin S → Fin P → ℝ)
    (j : Fin P) (ht : ∀ l, 0 < t l j) : ∃ i : Fin S, dolanMoreRatio t i j = 1 := by
  let i₀ : Fin S := ⟨0, hS⟩
  obtain ⟨i, _, hi⟩ :=
    (Finset.univ : Finset (Fin S)).exists_mem_eq_inf' ⟨i₀, Finset.mem_univ i₀⟩ (fun l ↦ t l j)
  have hmin : (Finset.univ : Finset (Fin S)).inf' ⟨i, Finset.mem_univ i⟩ (t · j) = t i j := hi
  exact ⟨i, by rw [dolanMoreRatio, hmin, div_self (ht i).ne']⟩

/-- Dolan–Moré profile $f_i(\tau) = \frac{1}{P} \sum_{j=1}^P I_{[0,\tau]}(r_{i,j})$. -/
noncomputable def dolanMoreProfile {S P : ℕ} (t : Fin S → Fin P → ℝ)
    (i : Fin S) (τ : ℝ) : ℝ :=
  ((Finset.univ.filter fun j : Fin P ↦ dolanMoreRatio t i j ∈ Set.Icc 0 τ).card : ℝ) / P

/-- Every Dolan–Moré performance profile value is nonnegative. -/
theorem dolanMoreProfile_nonneg {S P : ℕ} (t : Fin S → Fin P → ℝ) (i : Fin S) (τ : ℝ) :
    0 ≤ dolanMoreProfile t i τ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every Dolan–Moré performance profile value is at most `1`. -/
theorem dolanMoreProfile_le_one {S P : ℕ} (t : Fin S → Fin P → ℝ) (i : Fin S) (τ : ℝ) :
    dolanMoreProfile t i τ ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin P)) _).trans_eq
    (Fintype.card_fin P)

/-- Dolan–Moré performance profiles are nondecreasing in the threshold `τ`. -/
theorem dolanMoreProfile_mono {S P : ℕ} (t : Fin S → Fin P → ℝ) (i : Fin S)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    dolanMoreProfile t i τ₁ ≤ dolanMoreProfile t i τ₂ := by
  rw [dolanMoreProfile, dolanMoreProfile]; gcongr with j

/-- For strictly positive runtimes and threshold `τ < 1`, the performance profile vanishes. -/
theorem dolanMoreProfile_eq_zero_of_lt_one {S P : ℕ} (t : Fin S → Fin P → ℝ)
    (ht : ∀ i j, 0 < t i j) (i : Fin S) {τ : ℝ} (hτ : τ < 1) :
    dolanMoreProfile t i τ = 0 := by
  have hempty :
      (Finset.univ.filter fun j : Fin P ↦ dolanMoreRatio t i j ∈ Set.Icc 0 τ) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ⟨_, hjτ⟩ ↦ by
      linarith [one_le_dolanMoreRatio t j (fun l ↦ ht l j) i]
  rw [dolanMoreProfile, hempty]; simp

/-- For `S, P > 0`, strictly positive runtimes, and `1 ≤ τ`, the solver profiles sum to at least
`1`. -/
theorem sum_dolanMoreProfile_ge_one {S P : ℕ} (hS : 0 < S) (hP : 0 < P)
    (t : Fin S → Fin P → ℝ) (ht : ∀ i j, 0 < t i j) {τ : ℝ} (hτ : 1 ≤ τ) :
    1 ≤ ∑ i : Fin S, dolanMoreProfile t i τ := by
  classical
  have hsum : ∑ i : Fin S, dolanMoreProfile t i τ =
      (∑ j : Fin P, ∑ i : Fin S,
        if dolanMoreRatio t i j ∈ Set.Icc 0 τ then (1 : ℝ) else 0) / P := by
    simp only [dolanMoreProfile, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [hsum, one_le_div (Nat.cast_pos.mpr hP)]
  calc (P : ℝ) = ∑ _j : Fin P, (1 : ℝ) := by simp
    _ ≤ ∑ j : Fin P, ∑ i : Fin S,
        if dolanMoreRatio t i j ∈ Set.Icc 0 τ then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      obtain ⟨i₀, hi₀⟩ := exists_dolanMoreRatio_eq_one hS t j (fun l ↦ ht l j)
      have hmem : dolanMoreRatio t i₀ j ∈ Set.Icc 0 τ := ⟨hi₀ ▸ zero_le_one, hi₀ ▸ hτ⟩
      simpa [hmem] using Finset.single_le_sum
        (f := fun i : Fin S ↦ if dolanMoreRatio t i j ∈ Set.Icc 0 τ then (1 : ℝ) else 0)
        (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i₀)

end DolanMore

/-! ### Maximum Stable Set Problem (`(θ_+)`) -/

section MaxStableSet

open scoped Pointwise

/-- Feasible set of the maximum stable set QCQP `(θ_+)` for a simple graph `G` on `Fin n`. -/
def maxStableSetFeasible {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ≤ 1) ∧ (∀ i j, G.Adj i j → x i * x j = 0) ∧ ∀ i, x i = 0 ∨ x i = 1}
/-- Membership characterization for `maxStableSetFeasible`. -/
@[simp, grind =] lemma mem_maxStableSetFeasible_iff {n : ℕ}
    (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    x ∈ maxStableSetFeasible G ↔
      (∀ i, x i ≤ 1) ∧ (∀ i j, G.Adj i j → x i * x j = 0) ∧ ∀ i, x i = 0 ∨ x i = 1 := .rfl

/-- Characterization of `maxStableSetFeasible G` restricting adjacency pairs to `i < j`. -/
lemma mem_maxStableSetFeasible_iff_lt {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    x ∈ maxStableSetFeasible G ↔
      (∀ i, x i ≤ 1) ∧ (∀ i j, i < j → G.Adj i j → x i * x j = 0) ∧
      ∀ i, x i = 0 ∨ x i = 1 := by
  rw [mem_maxStableSetFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h i j _ hadj ↦ h i j hadj, ?_⟩
  intro h i j hadj; rcases lt_trichotomy i j with hij | rfl | hij
  · exact h i j hij hadj
  · exact False.elim (G.loopless.irrefl i hadj)
  · rw [mul_comm]; exact h j i hij hadj.symm

/-- Extended-real optimal value of the maximum stable set problem on `G`. -/
noncomputable def maxStableSetOptVal {n : ℕ} (G : SimpleGraph (Fin n)) : EReal :=
  sSup ((fun x : Fin n → ℝ ↦ ((x ⬝ᵥ x : ℝ) : EReal)) '' maxStableSetFeasible G)
/-- Real-valued optimal value of the maximum stable set problem on `G`. -/
noncomputable def maxStableSetRealOptVal {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup ((fun x : Fin n → ℝ ↦ x ⬝ᵥ x) '' maxStableSetFeasible G)

/-- Symmetric basis matrix $\frac{1}{2}(E_{uv} + E_{vu})$ associated to an unordered pair
`e : Sym2 (Fin n)`. -/
noncomputable def sym2PairSymmSingle {n : ℕ} (e : Sym2 (Fin n)) : Matrix.SymmFrobenius (Fin n) :=
  Sym2.lift ⟨fun u v ↦ (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle u v,
    fun u v ↦ by dsimp only; rw [Matrix.SymmFrobenius.symmSingle_comm]⟩ e
/-- Evaluation of `sym2PairSymmSingle` on a pair `s(u, v)`. -/
@[simp] lemma sym2PairSymmSingle_mk {n : ℕ} (u v : Fin n) :
    sym2PairSymmSingle s(u, v) = (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle u v := rfl

/-- Encodes the maximum stable set problem on `G` as a minimization `QCQPProblem` with objective
$-x^\top x$. -/
noncomputable def maxStableSetToQCQP {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    QCQPProblem n (n + G.edgeFinset.card) n where
  Q := -Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
  c := 0
  ineqQuad := fun _ ↦ 0
  ineqLin := fun i j ↦ if j = i then 1 else 0
  ineqConst := fun _ ↦ -1
  eqQuad := fun r ↦ match finSumFinEquiv.symm r with
    | .inl i => Matrix.SymmFrobenius.symmSingle i i
    | .inr k => sym2PairSymmSingle (G.edgeFinset.equivFin.symm k).1
  eqLin := fun r j ↦ match finSumFinEquiv.symm r with
    | .inl i => if j = i then -1 else 0
    | .inr _ => 0
  eqConst := fun _ ↦ 0

private lemma maxStableSet_eqQuad_inr {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : Fin G.edgeFinset.card) :
    (maxStableSetToQCQP G).eqQuad (Fin.natAdd n k) =
      sym2PairSymmSingle (G.edgeFinset.equivFin.symm k).1 := by
  dsimp only [maxStableSetToQCQP]; rw [finSumFinEquiv_symm_apply_natAdd]

private lemma maxStableSet_eqLin_inr {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : Fin G.edgeFinset.card) :
    (maxStableSetToQCQP G).eqLin (Fin.natAdd n k) = 0 := by
  dsimp only [maxStableSetToQCQP]; rw [finSumFinEquiv_symm_apply_natAdd]; rfl

/-- The QCQP objective of `maxStableSetToQCQP G` evaluates to `-(x ⬝ᵥ x)`. -/
theorem qcqpObj_maxStableSetToQCQP {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (x : Fin n → ℝ) :
    qcqpObj (maxStableSetToQCQP G) x = -(x ⬝ᵥ x) := by
  rw [qcqpObj_apply]
  simp only [maxStableSetToQCQP, map_neg, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, zero_dotProduct, mul_zero, add_zero]

/-- The QCQP feasible set of `maxStableSetToQCQP G` equals `maxStableSetFeasible G`. -/
theorem qcqpFeasible_maxStableSetToQCQP {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    qcqpFeasible (maxStableSetToQCQP G) = maxStableSetFeasible G := by
  ext x; rw [mem_qcqpFeasible_iff, mem_maxStableSetFeasible_iff]
  have hineq : (∀ i, x ⬝ᵥ (((maxStableSetToQCQP G).ineqQuad i).toMatrix *ᵥ x) +
      (maxStableSetToQCQP G).ineqLin i ⬝ᵥ x + (maxStableSetToQCQP G).ineqConst i ≤ 0) ↔
      ∀ i, x i ≤ 1 := by
    refine forall_congr' fun i ↦ ?_; dsimp only [maxStableSetToQCQP]
    rw [map_zero, Matrix.zero_mulVec, dotProduct_zero, zero_add]
    simp only [dotProduct, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have heq : (∀ r, x ⬝ᵥ (((maxStableSetToQCQP G).eqQuad r).toMatrix *ᵥ x) +
      (maxStableSetToQCQP G).eqLin r ⬝ᵥ x + (maxStableSetToQCQP G).eqConst r = 0) ↔
      (∀ i, x i = 0 ∨ x i = 1) ∧ ∀ i j, G.Adj i j → x i * x j = 0 := by
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i j hadj ↦ ?_⟩, fun ⟨hB, hadj⟩ r ↦ ?_⟩
    · have hi := h (finSumFinEquiv (.inl i))
      simp only [maxStableSetToQCQP, Equiv.symm_apply_apply, add_zero] at hi
      rw [dotProduct_symmSingle_self] at hi
      exact binary_eq_zero_or_one_iff.mpr (by simpa [dotProduct, sub_eq_add_neg] using hi)
    · let k := G.edgeFinset.equivFin ⟨s(i, j), G.mem_edgeFinset.mpr hadj⟩
      have hij := h (finSumFinEquiv (.inr k))
      have hconst0 : (maxStableSetToQCQP G).eqConst (Fin.natAdd n k) = 0 := rfl
      rw [show finSumFinEquiv (.inr k) = Fin.natAdd n k from rfl,
        maxStableSet_eqQuad_inr, maxStableSet_eqLin_inr, hconst0,
        G.edgeFinset.equivFin.symm_apply_apply, sym2PairSymmSingle_mk, zero_dotProduct,
        add_zero, add_zero, dotProduct_half_symmSingle_of_ne hadj.ne x] at hij
      exact hij
    · rw [← finSumFinEquiv.apply_symm_apply r]
      rcases finSumFinEquiv.symm r with i | k
      · simp only [maxStableSetToQCQP, Equiv.symm_apply_apply, add_zero]
        rw [dotProduct_symmSingle_self]
        simpa [dotProduct, sub_eq_add_neg] using binary_eq_zero_or_one_iff.mp (hB i)
      · have hconst0 : (maxStableSetToQCQP G).eqConst (Fin.natAdd n k) = 0 := rfl
        rw [show finSumFinEquiv (.inr k) = Fin.natAdd n k from rfl,
          maxStableSet_eqQuad_inr, maxStableSet_eqLin_inr, hconst0]
        rcases hke : G.edgeFinset.equivFin.symm k with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ i j =>
          have hadj_ij : G.Adj i j := G.mem_edgeFinset.mp he
          rw [sym2PairSymmSingle_mk, zero_dotProduct, add_zero, add_zero,
            dotProduct_half_symmSingle_of_ne hadj_ij.ne x]
          exact hadj i j hadj_ij
  rw [hineq, heq]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩⟩

/-- `maxStableSetRealOptVal G` equals the negation of `qcqpRealOptVal (maxStableSetToQCQP G)`. -/
theorem maxStableSetRealOptVal_eq_neg_qcqpRealOptVal {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    maxStableSetRealOptVal G = -qcqpRealOptVal (maxStableSetToQCQP G) := by
  have himg : (fun x : Fin n → ℝ ↦ -(x ⬝ᵥ x)) '' maxStableSetFeasible G =
      -((fun x : Fin n → ℝ ↦ x ⬝ᵥ x) '' maxStableSetFeasible G) := by
    ext r; simp only [Set.mem_image, Set.mem_neg]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩
  rw [maxStableSetRealOptVal, qcqpRealOptVal_def, qcqpFeasible_maxStableSetToQCQP]
  simp_rw [qcqpObj_maxStableSetToQCQP]; rw [himg, Real.sInf_neg, neg_neg]

/-- The negated QCQP SDP relaxation value upper bounds `maxStableSetRealOptVal G`. -/
theorem maxStableSetRealOptVal_le_neg_qcqpSdpRealOptVal {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hBdd : BddBelow ((fun Y ↦ inner ℝ (qcqpCostMatrix (maxStableSetToQCQP G)) Y) ''
      qcqpSdpFeasible (maxStableSetToQCQP G))) :
    maxStableSetRealOptVal G ≤ -qcqpSdpRealOptVal (maxStableSetToQCQP G) := by
  have hFeas : (qcqpFeasible (maxStableSetToQCQP G)).Nonempty :=
    (qcqpFeasible_maxStableSetToQCQP G).symm ▸
      ⟨0, fun _ ↦ zero_le_one, fun _ _ _ ↦ mul_zero _, fun _ ↦ .inl rfl⟩
  rw [maxStableSetRealOptVal_eq_neg_qcqpRealOptVal, neg_le_neg_iff]
  exact qcqpSdpRealOptVal_le_qcqpRealOptVal (maxStableSetToQCQP G) hFeas hBdd

private lemma image_maxStableSetFeasible_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    ((fun x : Fin n → ℝ ↦ x ⬝ᵥ x) '' maxStableSetFeasible G) =
      ((fun S : Finset (Fin n) ↦ (S.card : ℝ)) ''
        {S : Finset (Fin n) | G.IsIndepSet (S : Set (Fin n))}) := by
  classical
  ext r; refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨_, hadj, hB⟩, rfl⟩
    set S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
    refine ⟨S, fun i hi j hj _ hadj_ij ↦ ?_, ?_⟩
    · simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
      have h := hadj i j hadj_ij
      rw [hi, hj, mul_one] at h
      exact one_ne_zero h
    · have hterm : ∀ i : Fin n, x i * x i = if i ∈ S then (1 : ℝ) else 0 := by
        intro i; by_cases hiS : i ∈ S
        · simp [hiS, (Finset.mem_filter.mp hiS).2]
        · simp [hiS, (hB i).resolve_right fun h1 ↦
            hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)]
      dsimp only; rw [dotProduct]; simp_rw [hterm]
      rw [Finset.sum_ite_mem (s := Finset.univ) (t := S) (f := fun _ : Fin n ↦ (1 : ℝ)),
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  · rintro ⟨S, hIndep, rfl⟩
    let x : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else 0
    refine ⟨x, ⟨fun i ↦ by by_cases hi : i ∈ S <;> simp [x, hi], fun i j hadj_ij ↦ ?_,
      fun i ↦ by by_cases hi : i ∈ S <;> simp [x, hi]⟩, ?_⟩
    · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · exact False.elim (hIndep hi hj hadj_ij.ne hadj_ij)
      · simp [x, hi, hj]
      · simp [x, hi, hj]
      · simp [x, hi, hj]
    · have hterm : ∀ i : Fin n, x i * x i = if i ∈ S then (1 : ℝ) else 0 :=
        fun i ↦ by dsimp only [x]; split_ifs <;> norm_num
      dsimp only; rw [dotProduct]; simp_rw [hterm]
      rw [Finset.sum_ite_mem (s := Finset.univ) (t := S) (f := fun _ : Fin n ↦ (1 : ℝ)),
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- `maxStableSetRealOptVal G` equals the supremum cardinality of independent sets of `G`. -/
theorem maxStableSetRealOptVal_eq_indepSet_sup {n : ℕ} (G : SimpleGraph (Fin n)) :
    maxStableSetRealOptVal G = sSup ((fun S : Finset (Fin n) ↦ (S.card : ℝ)) ''
      {S : Finset (Fin n) | G.IsIndepSet (S : Set (Fin n))}) := by
  rw [maxStableSetRealOptVal, image_maxStableSetFeasible_eq]

/-- `maxStableSetOptVal G` equals the `EReal` supremum cardinality of independent sets of `G`. -/
theorem maxStableSetOptVal_eq_indepSet_sup {n : ℕ} (G : SimpleGraph (Fin n)) :
    maxStableSetOptVal G = sSup ((fun S : Finset (Fin n) ↦ ((S.card : ℝ) : EReal)) ''
      {S : Finset (Fin n) | G.IsIndepSet (S : Set (Fin n))}) := by
  rw [maxStableSetOptVal, image_coe_ereal (fun x : Fin n → ℝ ↦ x ⬝ᵥ x),
    image_coe_ereal (fun S : Finset (Fin n) ↦ (S.card : ℝ)), image_maxStableSetFeasible_eq]

/-- `maxStableSetRealOptVal G` equals the independence number `G.indepNum` of `G`. -/
theorem maxStableSetRealOptVal_eq_indepNum {n : ℕ} (G : SimpleGraph (Fin n)) :
    maxStableSetRealOptVal G = (G.indepNum : ℝ) := by
  rw [maxStableSetRealOptVal_eq_indepSet_sup]
  obtain ⟨S₀, hS₀⟩ := G.maximumIndepSet_exists
  have hBdd : BddAbove ((fun S : Finset (Fin n) ↦ (S.card : ℝ)) ''
      {S : Finset (Fin n) | G.IsIndepSet (S : Set (Fin n))}) :=
    ⟨n, by rintro _ ⟨S, _, rfl⟩; exact Nat.cast_le.mpr (by simpa using S.card_le_univ)⟩
  refine le_antisymm (csSup_le ⟨_, ⟨∅, by simp, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨S, hS, rfl⟩; exact Nat.cast_le.mpr hS.card_le_indepNum
  · rw [← G.maximumIndepSet_card_eq_indepNum S₀ hS₀]
    exact le_csSup hBdd ⟨S₀, hS₀.isIndepSet, rfl⟩

end MaxStableSet

/-! ### Quadratic Knapsack Problem (`(QKP)` and `(QKP-S)`) -/

section QKP

/-- Data of a quadratic knapsack problem `(QKP)` on `Fin n → ℝ`. -/
@[ext]
structure QKPProblem (n : ℕ) where
  /-- Symmetric profit matrix $Q \in \mathbb{S}^n$. -/
  Q : Matrix.SymmFrobenius (Fin n)
  /-- Item weight vector $a \in \mathbb{R}^n$. -/
  a : Fin n → ℝ
  /-- Knapsack capacity $\tau \in \mathbb{R}$. -/
  tau : ℝ

/-- Standing assumptions for a `QKPProblem`: entrywise nonnegative `Q`, positive weights `a`,
and positive capacity `tau`. -/
def QKPProblem.HasStandardAssumptions {n : ℕ} (prob : QKPProblem n) : Prop :=
  IsNonnegMat prob.Q ∧ (∀ i, 0 < prob.a i) ∧ 0 < prob.tau
/-- Equivalence unfolding `QKPProblem.HasStandardAssumptions`. -/
@[simp, grind =] lemma QKPProblem.hasStandardAssumptions_iff {n : ℕ} (prob : QKPProblem n) :
    prob.HasStandardAssumptions ↔
      IsNonnegMat prob.Q ∧ (∀ i, 0 < prob.a i) ∧ 0 < prob.tau := .rfl

/-- Quadratic objective $x^\top Q x$ of a `QKPProblem`. -/
def qkpObj {n : ℕ} (prob : QKPProblem n) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (prob.Q.toMatrix *ᵥ x)
/-- Pointwise evaluation formula for `qkpObj`. -/
@[simp, grind =] lemma qkpObj_apply {n : ℕ} (prob : QKPProblem n) (x : Fin n → ℝ) :
    qkpObj prob x = x ⬝ᵥ (prob.Q.toMatrix *ᵥ x) := rfl

/-- Feasible set of `(QKP)`: $a^\top x \le \tau$, $x \le e$, and $x \in \{0, 1\}^n$. -/
def qkpFeasible {n : ℕ} (prob : QKPProblem n) : Set (Fin n → ℝ) :=
  {x | prob.a ⬝ᵥ x ≤ prob.tau ∧ (∀ i, x i ≤ 1) ∧ ∀ i, x i = 0 ∨ x i = 1}
/-- Membership characterization for `qkpFeasible`. -/
@[simp, grind =] lemma mem_qkpFeasible_iff {n : ℕ} (prob : QKPProblem n) (x : Fin n → ℝ) :
    x ∈ qkpFeasible prob ↔
      prob.a ⬝ᵥ x ≤ prob.tau ∧ (∀ i, x i ≤ 1) ∧ ∀ i, x i = 0 ∨ x i = 1 := .rfl

/-- Feasible set of the equality-constrained `(QKP-S)` variant: $a^\top x = \tau$, $x \le e$,
and $x \in \{0, 1\}^n$. -/
def qkpStrengthenedFeasible {n : ℕ} (prob : QKPProblem n) : Set (Fin n → ℝ) :=
  {x | prob.a ⬝ᵥ x = prob.tau ∧ (∀ i, x i ≤ 1) ∧ ∀ i, x i = 0 ∨ x i = 1}
/-- Membership characterization for `qkpStrengthenedFeasible`. -/
@[simp, grind =] lemma mem_qkpStrengthenedFeasible_iff {n : ℕ}
    (prob : QKPProblem n) (x : Fin n → ℝ) :
    x ∈ qkpStrengthenedFeasible prob ↔
      prob.a ⬝ᵥ x = prob.tau ∧ (∀ i, x i ≤ 1) ∧ ∀ i, x i = 0 ∨ x i = 1 := .rfl

/-- Extended-real maximum value of `(QKP)`. -/
noncomputable def qkpOptVal {n : ℕ} (prob : QKPProblem n) : EReal :=
  sSup ((fun x ↦ (qkpObj prob x : EReal)) '' qkpFeasible prob)
/-- Real-valued maximum value of `(QKP)`. -/
noncomputable def qkpRealOptVal {n : ℕ} (prob : QKPProblem n) : ℝ :=
  sSup (qkpObj prob '' qkpFeasible prob)
/-- Extended-real maximum value of `(QKP-S)`. -/
noncomputable def qkpStrengthenedOptVal {n : ℕ} (prob : QKPProblem n) : EReal :=
  sSup ((fun x ↦ (qkpObj prob x : EReal)) '' qkpStrengthenedFeasible prob)
/-- Real-valued maximum value of `(QKP-S)`. -/
noncomputable def qkpStrengthenedRealOptVal {n : ℕ} (prob : QKPProblem n) : ℝ :=
  sSup (qkpObj prob '' qkpStrengthenedFeasible prob)

/-- Every feasible point of `(QKP-S)` is feasible for `(QKP)`. -/
theorem qkpStrengthenedFeasible_subset_qkpFeasible {n : ℕ} (prob : QKPProblem n) :
    qkpStrengthenedFeasible prob ⊆ qkpFeasible prob :=
  fun _ ⟨heq, hle, hB⟩ ↦ ⟨heq.le, hle, hB⟩

/-- `(QKP-S)` provides an `EReal` lower bound on the maximum value of `(QKP)`. -/
theorem qkpStrengthenedOptVal_le_qkpOptVal {n : ℕ} (prob : QKPProblem n) :
    qkpStrengthenedOptVal prob ≤ qkpOptVal prob :=
  sSup_le_sSup (Set.image_mono (qkpStrengthenedFeasible_subset_qkpFeasible prob))

/-- Under nonempty `qkpStrengthenedFeasible prob`, `(QKP-S)` lower bounds `(QKP)` in `ℝ`. -/
theorem qkpStrengthenedRealOptVal_le_qkpRealOptVal {n : ℕ} (prob : QKPProblem n)
    (hFeas : (qkpStrengthenedFeasible prob).Nonempty) :
    qkpStrengthenedRealOptVal prob ≤ qkpRealOptVal prob := by
  have hfin : (qkpFeasible prob).Finite :=
    (Set.Finite.pi fun _ ↦ ({0, 1} : Set ℝ).toFinite).subset fun x ⟨_, _, hB⟩ i _ ↦ hB i
  exact csSup_le_csSup (hfin.image (qkpObj prob)).bddAbove (hFeas.image _)
    (Set.image_mono (qkpStrengthenedFeasible_subset_qkpFeasible prob))

/-- Reformulates `(QKP-S)` as a minimization `MBQPProblem 1 n n` with negated objective. -/
def qkpStrengthenedToMBQP {n : ℕ} (prob : QKPProblem n) : MBQPProblem 1 n n where
  Q := -prob.Q; c := 0; A := Matrix.of fun (_ : Fin 1) j ↦ prob.a j
  G := 1; b := fun _ ↦ prob.tau; d := 1; B := Finset.univ

/-- The MBQP objective of `qkpStrengthenedToMBQP prob` equals `-qkpObj prob x`. -/
theorem mbqpObj_qkpStrengthenedToMBQP {n : ℕ} (prob : QKPProblem n) (x : Fin n → ℝ) :
    mbqpObj (qkpStrengthenedToMBQP prob) x = -qkpObj prob x := by
  rw [mbqpObj_apply, qkpObj_apply]
  simp only [qkpStrengthenedToMBQP, map_neg, Matrix.neg_mulVec, dotProduct_neg, zero_dotProduct,
    mul_zero, add_zero]

/-- The feasible set of `qkpStrengthenedToMBQP prob` equals `qkpStrengthenedFeasible prob`. -/
theorem mbqpFeasible_qkpStrengthenedToMBQP {n : ℕ} (prob : QKPProblem n) :
    mbqpFeasible (qkpStrengthenedToMBQP prob) = qkpStrengthenedFeasible prob := by
  ext x; rw [mem_mbqpFeasible_iff, mem_qkpStrengthenedFeasible_iff]
  simp only [qkpStrengthenedToMBQP, funext_iff, Fin.forall_fin_one, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Matrix.one_mulVec, Finset.mem_univ, forall_true_left, Pi.le_def,
    Pi.one_apply]
  refine ⟨fun ⟨heq, hle, hB, _⟩ ↦ ⟨heq, hle, hB⟩, fun ⟨heq, hle, hB⟩ ↦ ⟨heq, hle, hB, fun i ↦ ?_⟩⟩
  rcases hB i with h0 | h1 <;> linarith

/-- The extended-real MBQP optimal value of `qkpStrengthenedToMBQP prob` equals
`-qkpStrengthenedOptVal prob`. -/
theorem mbqpOptVal_qkpStrengthenedToMBQP {n : ℕ} (prob : QKPProblem n) :
    mbqpOptVal (qkpStrengthenedToMBQP prob) = -qkpStrengthenedOptVal prob := by
  rw [mbqpOptVal_def, qkpStrengthenedOptVal, mbqpFeasible_qkpStrengthenedToMBQP]
  simp_rw [mbqpObj_qkpStrengthenedToMBQP]
  exact sInf_neg_coe_ereal (qkpObj prob) (qkpStrengthenedFeasible prob)

end QKP

/-! ### Cardinality-Constrained Minimum Sum-of-Squares Clustering (`(ccMSSC)`) -/

section CCMSSC

/-- Squared Euclidean pairwise distance $\|p_s - p_t\|^2$ between data points `p s` and `p t`. -/
noncomputable def ccMSSCPairwiseDist {m d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (s t : Fin m) : ℝ :=
  ‖p s - p t‖ ^ 2

/-- Symmetry of `ccMSSCPairwiseDist`. -/
lemma ccMSSCPairwiseDist_symm {m d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (s t : Fin m) :
    ccMSSCPairwiseDist p s t = ccMSSCPairwiseDist p t s := by
  rw [ccMSSCPairwiseDist, ccMSSCPairwiseDist, norm_sub_rev]

/-- Assignment constraint set of matrices `π` with row sums `1` and column sums `c j`. -/
def ccMSSCClusterSet (m : ℕ) {k : ℕ} (c : Fin k → ℕ) : Set (Matrix (Fin m) (Fin k) ℝ) :=
  {π | (∀ i : Fin m, ∑ j : Fin k, π i j = 1) ∧
    ∀ j : Fin k, ∑ i : Fin m, π i j = (c j : ℝ)}
/-- Membership characterization for `ccMSSCClusterSet`. -/
@[simp, grind =] lemma mem_ccMSSCClusterSet_iff (m : ℕ) {k : ℕ} (c : Fin k → ℕ)
    (π : Matrix (Fin m) (Fin k) ℝ) :
    π ∈ ccMSSCClusterSet m c ↔ (∀ i : Fin m, ∑ j : Fin k, π i j = 1) ∧
      ∀ j : Fin k, ∑ i : Fin m, π i j = (c j : ℝ) := .rfl

/-- Feasible set of `(ccMSSC)`: binary assignment matrices in `ccMSSCClusterSet m c` with
redundant upper bound `π i j ≤ 1`. -/
def ccMSSCFeasible (m : ℕ) {k : ℕ} (c : Fin k → ℕ) : Set (Matrix (Fin m) (Fin k) ℝ) :=
  {π | π ∈ ccMSSCClusterSet m c ∧ (∀ i j, π i j ≤ 1) ∧ ∀ i j, π i j = 0 ∨ π i j = 1}
/-- Membership characterization for `ccMSSCFeasible`. -/
@[simp, grind =] lemma mem_ccMSSCFeasible_iff (m : ℕ) {k : ℕ} (c : Fin k → ℕ)
    (π : Matrix (Fin m) (Fin k) ℝ) :
    π ∈ ccMSSCFeasible m c ↔
      π ∈ ccMSSCClusterSet m c ∧ (∀ i j, π i j ≤ 1) ∧ ∀ i j, π i j = 0 ∨ π i j = 1 := .rfl

/-- Clustering objective $\sum_j \frac{1}{c_j} \sum_{s,t} \|p_s - p_t\|^2 \pi_{sj} \pi_{tj}$ of
`(ccMSSC)`. -/
noncomputable def ccMSSCObj {m k d : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d))
    (c : Fin k → ℕ) (π : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  ∑ j : Fin k, (1 / (c j : ℝ)) * ∑ s : Fin m, ∑ t : Fin m,
    ccMSSCPairwiseDist p s t * π s j * π t j
/-- Pointwise evaluation formula for `ccMSSCObj`. -/
@[simp, grind =] lemma ccMSSCObj_apply {m k d : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d))
    (c : Fin k → ℕ) (π : Matrix (Fin m) (Fin k) ℝ) :
    ccMSSCObj p c π = ∑ j : Fin k, (1 / (c j : ℝ)) * ∑ s : Fin m, ∑ t : Fin m,
      ccMSSCPairwiseDist p s t * π s j * π t j := rfl

/-- Extended-real optimal value of `(ccMSSC)`. -/
noncomputable def ccMSSCOptVal {m k d : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d))
    (c : Fin k → ℕ) : EReal :=
  sInf ((fun π ↦ (ccMSSCObj p c π : EReal)) '' ccMSSCFeasible m c)
/-- Real-valued optimal value of `(ccMSSC)`. -/
noncomputable def ccMSSCRealOptVal {m k d : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d))
    (c : Fin k → ℕ) : ℝ :=
  sInf (ccMSSCObj p c '' ccMSSCFeasible m c)

/-- Block-diagonal symmetric quadratic cost matrix of `(ccMSSC)` indexed by `Fin (m * k)`. -/
noncomputable def ccMSSCQuadMat {m k d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℕ) :
    Matrix.SymmFrobenius (Fin (m * k)) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun u v ↦
      if (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 then
        (1 / (c (finProdFinEquiv.symm u).2 : ℝ)) *
          ccMSSCPairwiseDist p (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm v).1
      else 0)
    (by
      ext u v; simp only [Matrix.transpose_apply, Matrix.of_apply]
      split_ifs with h1 h2 h2
      · rw [h1, ccMSSCPairwiseDist_symm]
      · exact False.elim (h2 h1.symm)
      · exact False.elim (h1 h2.symm)
      · rfl)

/-- Reformulates `(ccMSSC)` as an `EqualityMBQPProblem (m + k) (m * k)` via `finProdFinEquiv`. -/
noncomputable def ccMSSCToEqualityMBQP {m k d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℕ) :
    EqualityMBQPProblem (m + k) (m * k) where
  Q := ccMSSCQuadMat p c
  c := 0
  A := Matrix.of fun r u ↦ match finSumFinEquiv.symm r with
    | .inl i₀ => if (finProdFinEquiv.symm u).1 = i₀ then 1 else 0
    | .inr j₀ => if (finProdFinEquiv.symm u).2 = j₀ then 1 else 0
  b := fun r ↦ match finSumFinEquiv.symm r with
    | .inl _ => 1
    | .inr j₀ => (c j₀ : ℝ)
  B := Finset.univ

private lemma ccMSSC_Q_apply {m k d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℕ)
    (s t : Fin m) (j j' : Fin k) :
    (ccMSSCToEqualityMBQP p c).Q.toMatrix (finProdFinEquiv (s, j)) (finProdFinEquiv (t, j')) =
      if j = j' then (1 / (c j : ℝ)) * ccMSSCPairwiseDist p s t else 0 := by
  dsimp only [ccMSSCToEqualityMBQP, ccMSSCQuadMat]
  rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply,
    finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

private lemma ccMSSC_A_castAdd {m k d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℕ)
    (i₀ i : Fin m) (j : Fin k) :
    (ccMSSCToEqualityMBQP p c).A (Fin.castAdd k i₀) (finProdFinEquiv (i, j)) =
      if i = i₀ then 1 else 0 := by
  dsimp only [ccMSSCToEqualityMBQP]
  rw [Matrix.of_apply, finSumFinEquiv_symm_apply_castAdd, finProdFinEquiv.symm_apply_apply (i, j)]

private lemma ccMSSC_A_natAdd {m k d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℕ)
    (j₀ : Fin k) (i : Fin m) (j : Fin k) :
    (ccMSSCToEqualityMBQP p c).A (Fin.natAdd m j₀) (finProdFinEquiv (i, j)) =
      if j = j₀ then 1 else 0 := by
  dsimp only [ccMSSCToEqualityMBQP]
  rw [Matrix.of_apply, finSumFinEquiv_symm_apply_natAdd, finProdFinEquiv.symm_apply_apply (i, j)]

private lemma ccMSSC_b_castAdd {m k d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℕ) (i₀ : Fin m) :
    (ccMSSCToEqualityMBQP p c).b (Fin.castAdd k i₀) = 1 := by
  dsimp only [ccMSSCToEqualityMBQP]; rw [finSumFinEquiv_symm_apply_castAdd]

private lemma ccMSSC_b_natAdd {m k d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℕ) (j₀ : Fin k) :
    (ccMSSCToEqualityMBQP p c).b (Fin.natAdd m j₀) = (c j₀ : ℝ) := by
  dsimp only [ccMSSCToEqualityMBQP]; rw [finSumFinEquiv_symm_apply_natAdd]

private lemma image_ccMSSC_eq_image_smbqp {m k d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℕ) :
    (ccMSSCObj p c '' ccMSSCFeasible m c) =
      (equalityMbqpObj (ccMSSCToEqualityMBQP p c) ''
        smbqpFeasible (ccMSSCToEqualityMBQP p c)) := by
  have hobj : ∀ x : Fin (m * k) → ℝ,
      equalityMbqpObj (ccMSSCToEqualityMBQP p c) x =
        ccMSSCObj p c (Matrix.of fun i j ↦ x (finProdFinEquiv (i, j))) := by
    intro x; rw [equalityMbqpObj_apply, ccMSSCObj_apply]
    have hc0 : (ccMSSCToEqualityMBQP p c).c = 0 := rfl
    rw [hc0, zero_dotProduct, mul_zero, add_zero]
    simp only [dotProduct, Matrix.mulVec]
    rw [sum_finProdFinEquiv_eq (a := m) (b := k), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [sum_finProdFinEquiv_eq (a := m) (b := k), Fintype.sum_prod_type, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Finset.mul_sum, ccMSSC_Q_apply, mul_ite, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single j (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hb h.symm))
      (fun hj ↦ False.elim (hj (Finset.mem_univ j))),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    dsimp only [Matrix.of_apply]; ring
  have hfeas : ∀ x : Fin (m * k) → ℝ,
      x ∈ smbqpFeasible (ccMSSCToEqualityMBQP p c) ↔
        Matrix.of (fun i j ↦ x (finProdFinEquiv (i, j))) ∈ ccMSSCFeasible m c := by
    intro x; rw [mem_smbqpFeasible_iff, mem_ccMSSCFeasible_iff, mem_ccMSSCClusterSet_iff]
    have hrow : ∀ i₀ : Fin m,
        ((ccMSSCToEqualityMBQP p c).A *ᵥ x) (Fin.castAdd k i₀) =
          ∑ j : Fin k, x (finProdFinEquiv (i₀, j)) := fun i₀ ↦ by
      rw [Matrix.mulVec, dotProduct, sum_finProdFinEquiv_eq (a := m) (b := k),
        Fintype.sum_prod_type, Finset.sum_comm]
      simp [ccMSSC_A_castAdd, eq_comm]
    have hcol : ∀ j₀ : Fin k,
        ((ccMSSCToEqualityMBQP p c).A *ᵥ x) (Fin.natAdd m j₀) =
          ∑ i : Fin m, x (finProdFinEquiv (i, j₀)) := fun j₀ ↦ by
      rw [Matrix.mulVec, dotProduct, sum_finProdFinEquiv_eq (a := m) (b := k),
        Fintype.sum_prod_type]
      simp [ccMSSC_A_natAdd, eq_comm]
    have hAx : ((ccMSSCToEqualityMBQP p c).A *ᵥ x = (ccMSSCToEqualityMBQP p c).b) ↔
        (∀ i : Fin m, ∑ j : Fin k, x (finProdFinEquiv (i, j)) = 1) ∧
        (∀ j : Fin k, ∑ i : Fin m, x (finProdFinEquiv (i, j)) = (c j : ℝ)) := by
      rw [funext_iff]; refine ⟨fun h ↦ ⟨fun i₀ ↦ ?_, fun j₀ ↦ ?_⟩, fun ⟨h1, h2⟩ r ↦ ?_⟩
      · have h' := h (Fin.castAdd k i₀); rwa [hrow, ccMSSC_b_castAdd] at h'
      · have h' := h (Fin.natAdd m j₀); rwa [hcol, ccMSSC_b_natAdd] at h'
      · rw [← finSumFinEquiv.apply_symm_apply r]
        rcases finSumFinEquiv.symm r with i₀ | j₀
        · exact (hrow i₀).trans ((h1 i₀).trans (ccMSSC_b_castAdd p c i₀).symm)
        · exact (hcol j₀).trans ((h2 j₀).trans (ccMSSC_b_natAdd p c j₀).symm)
    have hB : (∀ u ∈ (ccMSSCToEqualityMBQP p c).B, x u = 0 ∨ x u = 1) ↔
        ∀ i j, x (finProdFinEquiv (i, j)) = 0 ∨ x (finProdFinEquiv (i, j)) = 1 := by
      simp only [ccMSSCToEqualityMBQP, Finset.mem_univ, forall_true_left]
      refine ⟨fun h i j ↦ h (finProdFinEquiv (i, j)), fun h u ↦ ?_⟩
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective u; exact h i j
    rw [hAx, hB]; simp only [Matrix.of_apply]
    refine ⟨fun ⟨h1, _, h3, _⟩ ↦ ⟨h1, fun i j ↦ ?_, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun u _ ↦ ?_, h3, fun u ↦ ?_⟩⟩
    · rcases h3 i j with h0 | h1' <;> linarith
    · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective u; exact h2 i j
    · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective u
      rcases h3 i j with h0 | h1' <;> linarith
  ext r; refine ⟨?_, ?_⟩
  · rintro ⟨π, hπ, rfl⟩
    let x : Fin (m * k) → ℝ := fun u ↦ π (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
    have hxπ : Matrix.of (fun i j ↦ x (finProdFinEquiv (i, j))) = π := by
      ext i j; dsimp only [x, Matrix.of_apply]; rw [finProdFinEquiv.symm_apply_apply]
    refine ⟨x, (hfeas x).mpr (hxπ ▸ hπ), ?_⟩; rw [hobj x, hxπ]
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, (hfeas x).mp hx, (hobj x).symm⟩

/-- The extended-real optimal value of `(ccMSSC)` equals `smbqpOptVal` of its `(SMBQP-E)`
reformulation. -/
theorem ccMSSCOptVal_eq_smbqpOptVal {m k d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℕ) :
    ccMSSCOptVal p c = smbqpOptVal (ccMSSCToEqualityMBQP p c) := by
  rw [ccMSSCOptVal, smbqpOptVal_def, image_coe_ereal (ccMSSCObj p c),
    image_coe_ereal (equalityMbqpObj (ccMSSCToEqualityMBQP p c)), image_ccMSSC_eq_image_smbqp]

/-- The real-valued optimal value of `(ccMSSC)` equals `smbqpRealOptVal` of its `(SMBQP-E)`
reformulation. -/
theorem ccMSSCRealOptVal_eq_smbqpRealOptVal {m k d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℕ) :
    ccMSSCRealOptVal p c = smbqpRealOptVal (ccMSSCToEqualityMBQP p c) := by
  rw [ccMSSCRealOptVal, smbqpRealOptVal_def, image_ccMSSC_eq_image_smbqp]

end CCMSSC

/-! ### Sparse Standard Quadratic Programming (`(SStQP)`) -/

section SStQP

/-- Homogeneous quadratic objective $x^\top Q x$ of `(SStQP)`. -/
def sstqpObj {m : ℕ} (Q : Matrix.SymmFrobenius (Fin m)) (x : Fin m → ℝ) : ℝ :=
  x ⬝ᵥ (Q.toMatrix *ᵥ x)
/-- Pointwise evaluation formula for `sstqpObj`. -/
@[simp, grind =] lemma sstqpObj_apply {m : ℕ} (Q : Matrix.SymmFrobenius (Fin m)) (x : Fin m → ℝ) :
    sstqpObj Q x = x ⬝ᵥ (Q.toMatrix *ᵥ x) := rfl

/-- Sparse simplex feasible set of `(SStQP)`: $e^\top x = 1$, $\|x\|_0 \le \rho$, $x \ge 0$. -/
def sstqpFeasible₁ (m ρ : ℕ) : Set (Fin m → ℝ) :=
  {x | (∑ i, x i = 1) ∧ l0Norm x ≤ ρ ∧ ∀ i, 0 ≤ x i}
/-- Membership characterization for `sstqpFeasible₁`. -/
@[simp, grind =] lemma mem_sstqpFeasible₁_iff (m ρ : ℕ) (x : Fin m → ℝ) :
    x ∈ sstqpFeasible₁ m ρ ↔ (∑ i, x i = 1) ∧ l0Norm x ≤ ρ ∧ ∀ i, 0 ≤ x i := .rfl

/-- Big-M lifted feasible set of `(SStQP)` with binary indicator $u \in \{0, 1\}^m$. -/
def sstqpFeasible₂ (m ρ : ℕ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {xu | (∑ i, xu.1 i = 1) ∧ (∑ i, xu.2 i = (ρ : ℝ)) ∧ (∀ i, xu.1 i ≤ xu.2 i) ∧
    (∀ i, xu.2 i ≤ 1) ∧ (∀ i, 0 ≤ xu.1 i) ∧ ∀ i, xu.2 i = 0 ∨ xu.2 i = 1}
/-- Membership characterization for `sstqpFeasible₂`. -/
@[simp, grind =] lemma mem_sstqpFeasible₂_iff (m ρ : ℕ)
    (xu : (Fin m → ℝ) × (Fin m → ℝ)) :
    xu ∈ sstqpFeasible₂ m ρ ↔ (∑ i, xu.1 i = 1) ∧ (∑ i, xu.2 i = (ρ : ℝ)) ∧
      (∀ i, xu.1 i ≤ xu.2 i) ∧ (∀ i, xu.2 i ≤ 1) ∧ (∀ i, 0 ≤ xu.1 i) ∧
      ∀ i, xu.2 i = 0 ∨ xu.2 i = 1 := .rfl

/-- Complementarity lifted feasible set of `(SStQP)` with $v = e - u$, $x^\top v = 0$,
$e^\top v = m - \rho$, and simplex constraints on $x$. -/
def sstqpFeasible₃ (m ρ : ℕ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {xv | (∑ i, xv.1 i = 1) ∧ (xv.1 ⬝ᵥ xv.2 = 0) ∧ (∑ i, xv.2 i = (m : ℝ) - (ρ : ℝ)) ∧
    (∀ i, xv.1 i ≤ 1) ∧ (∀ i, 0 ≤ xv.1 i) ∧ (∀ i, 0 ≤ xv.2 i) ∧
    ∀ i, xv.2 i = 0 ∨ xv.2 i = 1}
/-- Membership characterization for `sstqpFeasible₃`. -/
@[simp, grind =] lemma mem_sstqpFeasible₃_iff (m ρ : ℕ)
    (xv : (Fin m → ℝ) × (Fin m → ℝ)) :
    xv ∈ sstqpFeasible₃ m ρ ↔ (∑ i, xv.1 i = 1) ∧ (xv.1 ⬝ᵥ xv.2 = 0) ∧
      (∑ i, xv.2 i = (m : ℝ) - (ρ : ℝ)) ∧ (∀ i, xv.1 i ≤ 1) ∧ (∀ i, 0 ≤ xv.1 i) ∧
      (∀ i, 0 ≤ xv.2 i) ∧ ∀ i, xv.2 i = 0 ∨ xv.2 i = 1 := .rfl

/-- Literal complementarity feasible set omitting $e^\top x = 1$ and $x \ge 0$. -/
def sstqpLiteralFeasible₃ (m ρ : ℕ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {xv | (xv.1 ⬝ᵥ xv.2 = 0) ∧ (∑ i, xv.2 i = (m : ℝ) - (ρ : ℝ)) ∧
    (∀ i, xv.1 i ≤ 1) ∧ (∀ i, 0 ≤ xv.2 i) ∧ ∀ i, xv.2 i = 0 ∨ xv.2 i = 1}
/-- Membership characterization for `sstqpLiteralFeasible₃`. -/
@[simp, grind =] lemma mem_sstqpLiteralFeasible₃_iff (m ρ : ℕ)
    (xv : (Fin m → ℝ) × (Fin m → ℝ)) :
    xv ∈ sstqpLiteralFeasible₃ m ρ ↔ (xv.1 ⬝ᵥ xv.2 = 0) ∧
      (∑ i, xv.2 i = (m : ℝ) - (ρ : ℝ)) ∧ (∀ i, xv.1 i ≤ 1) ∧ (∀ i, 0 ≤ xv.2 i) ∧
      ∀ i, xv.2 i = 0 ∨ xv.2 i = 1 := .rfl

/-- Extended-real optimal value of the sparse-simplex `(SStQP)` formulation. -/
noncomputable def sstqpOptVal₁ {m : ℕ} (Q : Matrix.SymmFrobenius (Fin m)) (ρ : ℕ) : EReal :=
  sInf ((fun x ↦ (sstqpObj Q x : EReal)) '' sstqpFeasible₁ m ρ)
/-- Real-valued optimal value of the sparse-simplex `(SStQP)` formulation. -/
noncomputable def sstqpRealOptVal₁ {m : ℕ} (Q : Matrix.SymmFrobenius (Fin m)) (ρ : ℕ) : ℝ :=
  sInf (sstqpObj Q '' sstqpFeasible₁ m ρ)
/-- Extended-real optimal value of the Big-M `(SStQP)` reformulation. -/
noncomputable def sstqpOptVal₂ {m : ℕ} (Q : Matrix.SymmFrobenius (Fin m)) (ρ : ℕ) : EReal :=
  sInf ((fun xu : (Fin m → ℝ) × (Fin m → ℝ) ↦ (sstqpObj Q xu.1 : EReal)) ''
    sstqpFeasible₂ m ρ)
/-- Real-valued optimal value of the Big-M `(SStQP)` reformulation. -/
noncomputable def sstqpRealOptVal₂ {m : ℕ} (Q : Matrix.SymmFrobenius (Fin m)) (ρ : ℕ) : ℝ :=
  sInf ((fun xu : (Fin m → ℝ) × (Fin m → ℝ) ↦ sstqpObj Q xu.1) '' sstqpFeasible₂ m ρ)
/-- Extended-real optimal value of the complementarity `(SStQP)` reformulation. -/
noncomputable def sstqpOptVal₃ {m : ℕ} (Q : Matrix.SymmFrobenius (Fin m)) (ρ : ℕ) : EReal :=
  sInf ((fun xv : (Fin m → ℝ) × (Fin m → ℝ) ↦ (sstqpObj Q xv.1 : EReal)) ''
    sstqpFeasible₃ m ρ)
/-- Real-valued optimal value of the complementarity `(SStQP)` reformulation. -/
noncomputable def sstqpRealOptVal₃ {m : ℕ} (Q : Matrix.SymmFrobenius (Fin m)) (ρ : ℕ) : ℝ :=
  sInf ((fun xv : (Fin m → ℝ) × (Fin m → ℝ) ↦ sstqpObj Q xv.1) '' sstqpFeasible₃ m ρ)
/-- Extended-real optimal value over `sstqpLiteralFeasible₃`. -/
noncomputable def sstqpLiteralOptVal₃ {m : ℕ}
    (Q : Matrix.SymmFrobenius (Fin m)) (ρ : ℕ) : EReal :=
  sInf ((fun xv : (Fin m → ℝ) × (Fin m → ℝ) ↦ (sstqpObj Q xv.1 : EReal)) ''
    sstqpLiteralFeasible₃ m ρ)
/-- Real-valued optimal value over `sstqpLiteralFeasible₃`. -/
noncomputable def sstqpLiteralRealOptVal₃ {m : ℕ}
    (Q : Matrix.SymmFrobenius (Fin m)) (ρ : ℕ) : ℝ :=
  sInf ((fun xv : (Fin m → ℝ) × (Fin m → ℝ) ↦ sstqpObj Q xv.1) ''
    sstqpLiteralFeasible₃ m ρ)

private lemma sstqpFeasible_images_eq (m ρ : ℕ) (hρ : ρ ≤ m) :
    sstqpFeasible₁ m ρ = projX (sstqpFeasible₂ m ρ) ∧
    projX (sstqpFeasible₂ m ρ) = projX (sstqpFeasible₃ m ρ) := by
  have h12 : sstqpFeasible₁ m ρ = projX (sstqpFeasible₂ m ρ) := by
    obtain ⟨hL0, _⟩ := example_L0_eq m ρ hρ
    ext x; rw [mem_sstqpFeasible₁_iff, mem_projX_iff]
    have hL0x := Set.ext_iff.mp hL0 x
    rw [mem_l0NormSet₁_iff, mem_projX_iff] at hL0x
    refine ⟨fun ⟨hsum, hl0, hx0⟩ ↦ ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hL0x.mp ⟨hx0, fun i ↦
        (Finset.single_le_sum (fun j _ ↦ hx0 j) (Finset.mem_univ i)).trans_eq hsum, hl0⟩
      rw [mem_l0BigMSet₂_iff] at hu
      exact ⟨u, hsum, hu.2.2.2.2.1, hu.2.2.2.1, hu.2.2.1, hu.1, hu.2.2.2.2.2⟩
    · rintro ⟨u, hsum, husum, hxu, hu1, hx0, huB⟩
      obtain ⟨_, _, hl0⟩ := hL0x.mpr ⟨u, hx0,
        fun i ↦ by rcases huB i with h0 | h1 <;> linarith, hu1, hxu, husum, huB⟩
      exact ⟨hsum, hl0, hx0⟩
  have h23 : projX (sstqpFeasible₂ m ρ) = projX (sstqpFeasible₃ m ρ) := by
    ext x; rw [mem_projX_iff, mem_projX_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hsum, husum, hxu, hu1, hx0, huB⟩
      dsimp only at hsum husum hxu hu1 hx0 huB
      refine ⟨fun i ↦ 1 - u i, hsum, ?_, by simp [Finset.sum_sub_distrib, husum],
        fun i ↦ (hxu i).trans (hu1 i), hx0, fun i ↦ sub_nonneg.mpr (hu1 i), fun i ↦ ?_⟩
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        rcases huB i with h0 | h1
        · simp [le_antisymm (by simpa [h0] using hxu i) (hx0 i)]
        · simp [h1]
      · rcases huB i with h0 | h1
        · exact .inr (by simp [h0])
        · exact .inl (by simp [h1])
    · rintro ⟨v, hsum, hxv, hvsum, hx1, hx0, hv0, hvB⟩
      dsimp only at hsum hxv hvsum hx1 hx0 hv0 hvB
      refine ⟨fun i ↦ 1 - v i, hsum, by simp [Finset.sum_sub_distrib, hvsum], fun i ↦ ?_,
        fun i ↦ sub_le_self 1 (hv0 i), hx0, fun i ↦ ?_⟩
      · have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg (hx0 j) (hv0 j)).mp hxv i (Finset.mem_univ i)
        rcases hvB i with h0 | h1
        · simp [h0, hx1 i]
        · simp [show x i = 0 by simpa [h1] using hi0, h1]
      · rcases hvB i with h0 | h1
        · exact .inr (by simp [h0])
        · exact .inl (by simp [h1])
  exact ⟨h12, h23⟩

/-- Exact equivalence of the three `(SStQP)` formulations for all `ρ ≤ m` in `EReal`. -/
theorem sstqp_equiv {m : ℕ} (Q : Matrix.SymmFrobenius (Fin m)) (ρ : ℕ) (hρ : ρ ≤ m) :
    sstqpOptVal₁ Q ρ = sstqpOptVal₂ Q ρ ∧ sstqpOptVal₂ Q ρ = sstqpOptVal₃ Q ρ := by
  obtain ⟨h12, h23⟩ := sstqpFeasible_images_eq m ρ hρ
  have himg : ∀ S : Set ((Fin m → ℝ) × (Fin m → ℝ)),
      ((fun xu : (Fin m → ℝ) × (Fin m → ℝ) ↦ (sstqpObj Q xu.1 : EReal)) '' S) =
        ((fun x ↦ (sstqpObj Q x : EReal)) '' projX S) := fun S ↦ by ext z; simp
  rw [sstqpOptVal₁, sstqpOptVal₂, sstqpOptVal₃,
    himg (sstqpFeasible₂ m ρ), himg (sstqpFeasible₃ m ρ), h12, h23]
  exact ⟨rfl, rfl⟩

/-- Exact equivalence of the three `(SStQP)` formulations for all `ρ ≤ m` in `ℝ`. -/
theorem sstqpReal_equiv {m : ℕ} (Q : Matrix.SymmFrobenius (Fin m)) (ρ : ℕ) (hρ : ρ ≤ m) :
    sstqpRealOptVal₁ Q ρ = sstqpRealOptVal₂ Q ρ ∧
    sstqpRealOptVal₂ Q ρ = sstqpRealOptVal₃ Q ρ := by
  obtain ⟨h12, h23⟩ := sstqpFeasible_images_eq m ρ hρ
  have himg : ∀ S : Set ((Fin m → ℝ) × (Fin m → ℝ)),
      ((fun xu : (Fin m → ℝ) × (Fin m → ℝ) ↦ sstqpObj Q xu.1) '' S) =
        (sstqpObj Q '' projX S) := fun S ↦ by ext z; simp
  rw [sstqpRealOptVal₁, sstqpRealOptVal₂, sstqpRealOptVal₃,
    himg (sstqpFeasible₂ m ρ), himg (sstqpFeasible₃ m ρ), h12, h23]
  exact ⟨rfl, rfl⟩

end SStQP

/-! ### Quadratic Minimum Spanning Tree Problem (`(QMSTP)`) -/

section QMSTP

/-- Boolean predicate deciding whether an unordered vertex pair `e` crosses the cut `S`. -/
def crossesCutBool {V : Type*} [DecidableEq V] (S : Finset V) (e : Sym2 V) : Bool :=
  Quot.lift (fun p : V × V ↦ (p.1 ∈ S && p.2 ∉ S) || (p.2 ∈ S && p.1 ∉ S))
    (fun _ _ h ↦ by cases h <;> simp [Bool.or_comm]) e

/-- `crossesCutBool S e = true` if and only if `e` has one endpoint in `S` and one outside `S`. -/
lemma crossesCutBool_eq_true_iff {V : Type*} [DecidableEq V] (S : Finset V) (e : Sym2 V) :
    crossesCutBool S e = true ↔ ∃ i ∈ S, ∃ j ∉ S, e = s(i, j) := by
  induction e using Sym2.ind with
  | _ u v =>
    change ((u ∈ S && v ∉ S) || (v ∈ S && u ∉ S)) = true ↔
      ∃ i ∈ S, ∃ j ∉ S, s(u, v) = s(i, j)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Sym2.eq_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
      · exact ⟨u, hu, v, hv, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨v, hv, u, hu, .inr ⟨rfl, rfl⟩⟩
    · rintro ⟨i, hi, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact .inl ⟨hi, hj⟩
      · exact .inr ⟨hi, hj⟩

/-- Finset $\partial S$ of edges of `G` crossing the cut determined by `S : Finset V`. -/
def qmstpCutEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset ↥G.edgeFinset :=
  Finset.univ.filter fun e ↦ crossesCutBool S e.1 = true
/-- Membership characterization for `qmstpCutEdges`. -/
@[simp, grind =] lemma mem_qmstpCutEdges_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (e : ↥G.edgeFinset) :
    e ∈ qmstpCutEdges G S ↔ ∃ i ∈ S, ∃ j ∉ S, e.1 = s(i, j) := by
  rw [qmstpCutEdges, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, crossesCutBool_eq_true_iff]

/-- Spanning-tree indicator polytope $\mathcal{T}$ of `(QMSTP)` enforcing all proper nonempty
cut-set inequalities. -/
def qmstpTreeIndicatorFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Set (↥G.edgeFinset → ℝ) :=
  {x | (∀ e, x e = 0 ∨ x e = 1) ∧
    (∑ e : ↥G.edgeFinset, x e = (Fintype.card V : ℝ) - 1) ∧
    ∀ S : Finset V, S.Nonempty → S ⊂ Finset.univ →
      1 ≤ ∑ e ∈ qmstpCutEdges G S, x e}
/-- Membership characterization for `qmstpTreeIndicatorFeasible`. -/
@[simp, grind =] lemma mem_qmstpTreeIndicatorFeasible_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ↥G.edgeFinset → ℝ) :
    x ∈ qmstpTreeIndicatorFeasible G ↔
      (∀ e, x e = 0 ∨ x e = 1) ∧
      (∑ e : ↥G.edgeFinset, x e = (Fintype.card V : ℝ) - 1) ∧
      ∀ S : Finset V, S.Nonempty → S ⊂ Finset.univ →
        1 ≤ ∑ e ∈ qmstpCutEdges G S, x e := .rfl

/-- Relaxed feasible set $\mathcal{T}'$ of `(QMSTP)` retaining only singleton cut-set
inequalities $|S| = 1$. -/
def qmstpRelaxFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Set (↥G.edgeFinset → ℝ) :=
  {x | (∀ e, x e ≤ 1) ∧ (∀ e, x e = 0 ∨ x e = 1) ∧
    (∑ e : ↥G.edgeFinset, x e = (Fintype.card V : ℝ) - 1) ∧
    ∀ S : Finset V, S ⊂ Finset.univ → S.card = 1 →
      1 ≤ ∑ e ∈ qmstpCutEdges G S, x e}
/-- Membership characterization for `qmstpRelaxFeasible`. -/
@[simp, grind =] lemma mem_qmstpRelaxFeasible_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ↥G.edgeFinset → ℝ) :
    x ∈ qmstpRelaxFeasible G ↔
      (∀ e, x e ≤ 1) ∧ (∀ e, x e = 0 ∨ x e = 1) ∧
      (∑ e : ↥G.edgeFinset, x e = (Fintype.card V : ℝ) - 1) ∧
      ∀ S : Finset V, S ⊂ Finset.univ → S.card = 1 →
        1 ≤ ∑ e ∈ qmstpCutEdges G S, x e := .rfl

/-- Quadratic edge-interaction objective $x^\top Q x$ of `(QMSTP)`. -/
def qmstpObj {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (Q : Matrix.SymmFrobenius ↥G.edgeFinset) (x : ↥G.edgeFinset → ℝ) : ℝ :=
  x ⬝ᵥ (Q.toMatrix *ᵥ x)
/-- Pointwise evaluation formula for `qmstpObj`. -/
@[simp, grind =] lemma qmstpObj_apply {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (Q : Matrix.SymmFrobenius ↥G.edgeFinset) (x : ↥G.edgeFinset → ℝ) :
    qmstpObj Q x = x ⬝ᵥ (Q.toMatrix *ᵥ x) := rfl

/-- Extended-real optimal value of `(QMSTP)` over `qmstpTreeIndicatorFeasible G`. -/
noncomputable def qmstpOptVal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Matrix.SymmFrobenius ↥G.edgeFinset) : EReal :=
  sInf ((fun x ↦ (qmstpObj Q x : EReal)) '' qmstpTreeIndicatorFeasible G)
/-- Real-valued optimal value of `(QMSTP)` over `qmstpTreeIndicatorFeasible G`. -/
noncomputable def qmstpRealOptVal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Matrix.SymmFrobenius ↥G.edgeFinset) : ℝ :=
  sInf (qmstpObj Q '' qmstpTreeIndicatorFeasible G)
/-- Extended-real optimal value of the singleton-cut relaxation `qmstpRelaxFeasible G`. -/
noncomputable def qmstpRelaxOptVal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Matrix.SymmFrobenius ↥G.edgeFinset) : EReal :=
  sInf ((fun x ↦ (qmstpObj Q x : EReal)) '' qmstpRelaxFeasible G)
/-- Real-valued optimal value of the singleton-cut relaxation `qmstpRelaxFeasible G`. -/
noncomputable def qmstpRelaxRealOptVal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Matrix.SymmFrobenius ↥G.edgeFinset) : ℝ :=
  sInf (qmstpObj Q '' qmstpRelaxFeasible G)

/-- The full spanning-tree feasible set $\mathcal{T}$ is contained in the singleton-cut
relaxation $\mathcal{T}'$. -/
theorem qmstpTreeIndicatorFeasible_subset_relax {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    qmstpTreeIndicatorFeasible G ⊆ qmstpRelaxFeasible G := by
  intro x ⟨hB, hsum, hcut⟩
  refine ⟨fun e ↦ ?_, hB, hsum, fun S hS_ssub hS_card ↦
    hcut S (Finset.card_pos.mp (by omega)) hS_ssub⟩
  rcases hB e with h0 | h1 <;> linarith

/-- The singleton-cut relaxation lower bounds `(QMSTP)` in `EReal`. -/
theorem qmstpRelaxOptVal_le_qmstpOptVal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Matrix.SymmFrobenius ↥G.edgeFinset) :
    qmstpRelaxOptVal G Q ≤ qmstpOptVal G Q :=
  sInf_le_sInf (Set.image_mono (qmstpTreeIndicatorFeasible_subset_relax G))

/-- Under nonemptiness of `qmstpTreeIndicatorFeasible G`, the singleton-cut relaxation lower
bounds `(QMSTP)` in `ℝ`. -/
theorem qmstpRelaxRealOptVal_le_qmstpRealOptVal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Matrix.SymmFrobenius ↥G.edgeFinset)
    (hFeas : (qmstpTreeIndicatorFeasible G).Nonempty) :
    qmstpRelaxRealOptVal G Q ≤ qmstpRealOptVal G Q := by
  have hfin : (qmstpRelaxFeasible G).Finite :=
    (Set.Finite.pi fun _ ↦ ({0, 1} : Set ℝ).toFinite).subset fun x ⟨_, hB, _⟩ e _ ↦ hB e
  exact csSup_le_csSup (α := ℝᵒᵈ) (hfin.image (qmstpObj Q)).bddBelow (hFeas.image _)
    (Set.image_mono (qmstpTreeIndicatorFeasible_subset_relax G))

/-- Edge indicator vector of a subgraph `T : G.Subgraph` over `↥G.edgeFinset`. -/
noncomputable def qmstpSubgraphIndicator {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : G.Subgraph) : ↥G.edgeFinset → ℝ := by
  classical
  exact fun e ↦ if e.1 ∈ T.edgeSet then 1 else 0

private lemma walk_exists_cut_edge {V : Type*} {G : SimpleGraph V} {T : G.Subgraph}
    (S : Finset V) {a b : T.verts} (p : T.coe.Walk a b) (ha : a.1 ∈ S) (hb : b.1 ∉ S) :
    ∃ u v : T.verts, T.coe.Adj u v ∧ u.1 ∈ S ∧ v.1 ∉ S := by
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons a c b hadj q ih =>
    by_cases hc : c.1 ∈ S
    · exact ih hc hb
    · exact ⟨a, c, hadj, ha, hc⟩

/-- Every spanning tree `T : G.Subgraph` (`T.IsSpanning` and `T.coe.IsTree`) has its edge
indicator in `qmstpTreeIndicatorFeasible G`. -/
theorem spanningTree_mem_qmstpTreeIndicatorFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : G.Subgraph)
    (hSpan : T.IsSpanning) (hTree : T.coe.IsTree) :
    qmstpSubgraphIndicator G T ∈ qmstpTreeIndicatorFeasible G := by
  classical
  rw [mem_qmstpTreeIndicatorFeasible_iff]
  refine ⟨fun e ↦ by dsimp only [qmstpSubgraphIndicator]; split_ifs <;> simp, ?_, ?_⟩
  · have hTreeEdges : T.edgeSet.ncard + 1 = Fintype.card V := by
      have h1 := hTree.ncard_edgeSet_add_one
      have h2 : T.coe.edgeSet.ncard = T.edgeSet.ncard := by
        rw [← T.image_coe_edgeSet_coe]
        exact (Set.ncard_image_of_injective T.coe.edgeSet
          (Sym2.map.injective Subtype.val_injective)).symm
      have h3 : Nat.card T.verts = Fintype.card V := by
        rw [hSpan.verts_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
      omega
    have hcard_eq : (Finset.univ.filter fun e : ↥G.edgeFinset ↦ e.1 ∈ T.edgeSet).card =
        T.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Fintype.card_coe, Nat.card_eq_fintype_card]
      exact Fintype.card_of_bijective (f := fun e :
          ↥(Finset.univ.filter fun e : ↥G.edgeFinset ↦ e.1 ∈ T.edgeSet) ↦
          (⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩ : ↥T.edgeSet))
        ⟨fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
          fun ⟨e, he⟩ ↦ ⟨⟨⟨e, G.mem_edgeFinset.mpr (T.edgeSet_subset he)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩, rfl⟩⟩
    have hsum_eq : (∑ e : ↥G.edgeFinset, qmstpSubgraphIndicator G T e) =
        ((Finset.univ.filter fun e : ↥G.edgeFinset ↦ e.1 ∈ T.edgeSet).card : ℝ) := by
      simp [qmstpSubgraphIndicator, Finset.sum_boole]
    rw [hsum_eq, hcard_eq]
    have hreal : (T.edgeSet.ncard : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast hTreeEdges
    linarith
  · intro S ⟨u, hu⟩ hS_ssub
    obtain ⟨v, hv⟩ : ∃ v : V, v ∉ S := by
      by_contra! hall; exact hS_ssub.ne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨p⟩ := hTree.connected ⟨u, hSpan u⟩ ⟨v, hSpan v⟩
    obtain ⟨a, b, hadj, ha, hb⟩ := walk_exists_cut_edge S p hu hv
    let e₀ : ↥G.edgeFinset := ⟨s(a.1, b.1), G.mem_edgeFinset.mpr (T.adj_sub hadj)⟩
    have hle := Finset.single_le_sum (f := qmstpSubgraphIndicator G T)
      (fun e _ ↦ by dsimp only [qmstpSubgraphIndicator]; split_ifs <;> norm_num)
      ((mem_qmstpCutEdges_iff G S e₀).mpr ⟨a.1, ha, b.1, hb, rfl⟩)
    have he₀_val : qmstpSubgraphIndicator G T e₀ = 1 := by
      dsimp only [qmstpSubgraphIndicator]
      rw [ite_eq_left_iff]; exact fun hnot ↦ False.elim (hnot hadj)
    linarith

end QMSTP

end

end Papers.arxiv_2507_13776
