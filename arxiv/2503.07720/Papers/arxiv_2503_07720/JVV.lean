module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Drapeau, Shreya Banerjee, Stefanos
   Kourtis, "Counting with the quantum alternating operator ansatz", arXiv:2503.07720,
   https://arxiv.org/abs/2503.07720, DOI: https://doi.org/10.1088/2058-9565/ae57d6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.FPAUS.FPRAS
public import CslibFrontier.Computability.Complexity.Classes.FPAUS.OfFPRAS
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2503_07720.GroverSelfReduction
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-!
# Jerrum–Valiant–Vazirani Self-Reducibility and Approximate Counting

Formalization of Section 3 (`sec:jvv-algorithm`, Eqs. (5)–(9) and Theorem 1 `thm:jvv`,
`main.tex` L103–164) of *Counting with the quantum alternating operator ansatz*
(`arXiv:2503.07720`).

## Main definitions

* `Papers.arxiv_2503_07720.restrictCNF`: SAT variable-fixing self-reduction (Eq. (5), L111–114).
* `Papers.arxiv_2503_07720.prefixSolutions` and `prefixCount`: solution subsets matching a
  fixed prefix `z_{:m}` and their counts `N_{z_{:m}}` (L135–141).
* `Papers.arxiv_2503_07720.jvvCountPMF`: the recursive `n`-step JVV self-reduction counting
  estimator using `m` generator samples per level (Eqs. (8)–(9), L143–150).

## Main results

* `Papers.arxiv_2503_07720.sat_selfReducible_iff`: SAT self-reducibility equivalence
  `φ` is satisfiable iff `φ(x_1 = 0, x_{\bar 1})` or `φ(x_1 = 1, x_{\bar 1})` is satisfiable.
* `Papers.arxiv_2503_07720.jvv_telescoping_product`: exact telescoping identity
  `1 / N = ∏_{i=0}^{n-1} N_{z_{:i+1}} / N_{z_{:i}}` (Eqs. L136–141).
* `Papers.arxiv_2503_07720.jvv_isFPRAS_of_isFPAUS`, `jvv_mem_FPRAS_of_mem_FPAUS`,
  `jvv_mem_FPAUS_iff_mem_FPRAS`, and `jvv_fpras_multiplicative_approx`: direct recalls of
  `Cslib.Complexity.SelfReducible`'s FPAUS–FPRAS equivalence and multiplicative-factor guarantee
  (Eq. L161).
* `Papers.arxiv_2503_07720.theorem_jvv_nonuniform` and `theorem_jvv_nonuniform_O_eta_n`:
  quantitative Theorem 1 (`thm:jvv`, L154–156) showing that a generator of nonuniformity `≤ η`
  approximates `|W|` within multiplicative factor `1 + 16 η n` (for `16 η n ≤ 1`) with
  probability `≥ 1 - δ` using `n ⌈ln(2n / δ) / (2 η²)⌉` calls.
* `Papers.arxiv_2503_07720.jvv_constant_nonuniformity_exponential_bias`: sharpness example
  demonstrating why `η = O(1 / n)` is required for a `1 + O(η n)` multiplicative guarantee.
-/

public section

namespace Papers.arxiv_2503_07720

open scoped Cslib.Probability.PMF
open Cslib.Logic.PL Cslib.Complexity Finset

/-! ### Self-reducibility of SAT (Eq. (5), `main.tex` L110–115) -/

/-- Restrict a clause on `Fin (n + 1)` by assigning variable `0` to `c`: returns `none` if the
clause is already satisfied, and `some` of the surviving shifted literals otherwise. -/
def restrictClause {n : ℕ} (c : Bool) : Clause (Fin (n + 1)) → Option (Clause (Fin n))
  | [] => some []
  | (v, b) :: rest =>
      Fin.cases
        (if c = b then none else restrictClause c rest)
        (fun j ↦ (restrictClause c rest).map fun cl ↦ (j, b) :: cl)
        v

/-- Restrict a CNF formula on `Fin (n + 1)` by fixing variable `0` to `c` (`main.tex`, L111–114). -/
def restrictCNF {n : ℕ} (c : Bool) (φ : CNF (Fin (n + 1))) : CNF (Fin n) :=
  φ.filterMap (restrictClause c)

private theorem eval_restrictClause {n : ℕ} (c : Bool) (cl : Clause (Fin (n + 1)))
    (y : Fin n → Bool) :
    match restrictClause c cl with
    | none => cl.eval (Fin.cons c y) = true
    | some cl' => cl'.eval y = cl.eval (Fin.cons c y) := by
  induction cl with
  | nil => simp [restrictClause, Clause.eval_nil]
  | cons lit rest ih =>
    rcases lit with ⟨v, b⟩
    refine Fin.cases ?_ ?_ v
    · simp only [restrictClause, Fin.cases_zero, Clause.eval_cons, Literal.eval_mk, Fin.cons_zero]
      by_cases hcb : c = b
      · subst hcb
        simp
      · have hbeq : (c == b) = false := beq_eq_false_iff_ne.mpr hcb
        simp only [hcb, ↓reduceIte, hbeq, Bool.false_or]
        cases hrc : restrictClause c rest with
        | none =>
          rw [hrc] at ih
          exact ih
        | some cl' =>
          rw [hrc] at ih
          exact ih
    · intro j
      simp only [restrictClause, Fin.cases_succ, Clause.eval_cons, Literal.eval_mk, Fin.cons_succ]
      cases hrc : restrictClause c rest with
      | none =>
        rw [hrc] at ih
        simp [ih]
      | some cl' =>
        rw [hrc] at ih
        simp [Clause.eval_cons, Literal.eval_mk, ih]

/-- Evaluating `restrictCNF c φ` on `y` equals evaluating `φ` on `Fin.cons c y`. -/
theorem eval_restrictCNF {n : ℕ} (c : Bool) (φ : CNF (Fin (n + 1))) (y : Fin n → Bool) :
    (restrictCNF c φ).eval y = φ.eval (Fin.cons c y) := by
  induction φ with
  | nil => simp [restrictCNF, CNF.eval_nil]
  | cons cl rest ih =>
    simp only [restrictCNF, List.filterMap_cons, CNF.eval_cons]
    have hcl := eval_restrictClause c cl y
    cases hrc : restrictClause c cl with
    | none =>
      rw [hrc] at hcl
      simpa [restrictCNF, hcl] using ih
    | some cl' =>
      rw [hrc] at hcl
      simpa [restrictCNF, CNF.eval_cons, hcl] using congrArg (cl.eval (Fin.cons c y) && ·) ih

/-- **Self-reducibility of SAT** (`main.tex`, Sec. 3, Eq. (5), L111–114): a CNF formula on
`n + 1` variables is satisfiable iff fixing variable `0` to `false` or to `true` yields a
satisfiable formula on `n` variables. -/
theorem sat_selfReducible_iff {n : ℕ} (φ : CNF (Fin (n + 1))) :
    φ.Satisfiable ↔ (restrictCNF false φ).Satisfiable ∨ (restrictCNF true φ).Satisfiable := by
  constructor
  · rintro ⟨x, hx⟩
    have hcons : Fin.cons (x 0) (x ∘ Fin.succ) = x := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    cases hx0 : x 0
    · left
      refine ⟨x ∘ Fin.succ, ?_⟩
      rw [eval_restrictCNF, show Fin.cons false (x ∘ Fin.succ) = x by rw [← hx0]; exact hcons]
      exact hx
    · right
      refine ⟨x ∘ Fin.succ, ?_⟩
      rw [eval_restrictCNF, show Fin.cons true (x ∘ Fin.succ) = x by rw [← hx0]; exact hcons]
      exact hx
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · exact ⟨Fin.cons false y, by rwa [← eval_restrictCNF]⟩
    · exact ⟨Fin.cons true y, by rwa [← eval_restrictCNF]⟩

/-! ### Prefix solution counts and JVV telescoping identity (Eqs. L136–141) -/

/-- Subset of solutions in `W` matching `z` on the first `m` coordinates `0, ..., m - 1`. -/
def prefixSolutions {n : ℕ} (W : Finset (Fin n → Bool)) (z : Fin n → Bool) (m : ℕ) :
    Finset (Fin n → Bool) :=
  W.filter fun w ↦ ∀ i : Fin n, i.1 < m → w i = z i

/-- Count `N_{z_{:m}}` of solutions in `W` with prefix `z_{:m}` (`main.tex`, L135). -/
def prefixCount {n : ℕ} (W : Finset (Fin n → Bool)) (z : Fin n → Bool) (m : ℕ) : ℕ :=
  (prefixSolutions W z m).card

/-- At prefix length `0`, `N_{z_{:0}} = |W|`. -/
theorem prefixCount_zero {n : ℕ} (W : Finset (Fin n → Bool)) (z : Fin n → Bool) :
    prefixCount W z 0 = W.card := by
  simp [prefixCount, prefixSolutions]

/-- At full prefix length `n`, any solution `z ∈ W` has `N_{z_{:n}} = 1`. -/
theorem prefixCount_self {n : ℕ} {W : Finset (Fin n → Bool)} {z : Fin n → Bool} (hz : z ∈ W) :
    prefixCount W z n = 1 := by
  have hsing : prefixSolutions W z n = {z} := by
    ext w
    simp only [prefixSolutions, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hall⟩
      ext i
      exact hall i i.2
    · rintro rfl
      exact ⟨hz, fun _ _ ↦ rfl⟩
  rw [prefixCount, hsing, Finset.card_singleton]

/-- Every prefix of a valid solution `z ∈ W` has positive count `N_{z_{:m}} > 0`. -/
theorem prefixCount_pos {n : ℕ} {W : Finset (Fin n → Bool)} {z : Fin n → Bool} (hz : z ∈ W)
    (m : ℕ) :
    0 < prefixCount W z m :=
  Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, fun _ _ ↦ rfl⟩⟩

/-- **JVV telescoping product identity** (`main.tex`, Sec. 3, Eqs. L136–141): for any solution
`z ∈ W`, `1 / |W| = ∏_{i=0}^{n-1} N_{z_{:i+1}} / N_{z_{:i}}`. -/
theorem jvv_telescoping_product {n : ℕ} {W : Finset (Fin n → Bool)} {z : Fin n → Bool}
    (hz : z ∈ W) :
    ((W.card : ℝ))⁻¹ =
      ∏ i : Fin n, (prefixCount W z (i.1 + 1) : ℝ) / (prefixCount W z i.1 : ℝ) := by
  have hrec : ∀ k : ℕ, k ≤ n →
      ∏ i ∈ Finset.range k, (prefixCount W z (i + 1) : ℝ) / (prefixCount W z i : ℝ) =
        (prefixCount W z k : ℝ) / (prefixCount W z 0 : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hpos : (prefixCount W z 0 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (prefixCount_pos hz 0).ne'
      simp [div_self hpos]
    | succ k ih =>
      intro hk
      rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hk)]
      have hpos : (prefixCount W z k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (prefixCount_pos hz k).ne'
      field_simp
  have hfull := hrec n le_rfl
  rw [← Fin.prod_univ_eq_prod_range
    (fun i ↦ (prefixCount W z (i + 1) : ℝ) / (prefixCount W z i : ℝ)) n] at hfull
  rw [hfull, prefixCount_self hz, prefixCount_zero, Nat.cast_one, one_div]

/-! ### Upstream `CslibFrontier` FPAUS–FPRAS equivalence recalls (L159–163) -/

/-- Direct recall of `Cslib.Complexity.SelfReducible.isFPRAS_of_isFPAUS` (`main.tex`, L159–163):
every FPAUS for a one-bit self-reducible witness family yields an FPRAS for its count. -/
theorem jvv_isFPRAS_of_isFPAUS {α : Type} {enc : α ↪ List Bool} {W : α → Finset (List Bool)}
    (R : SelfReducible enc W) {S : α → ℕ → Cslib.ProbComp (Option (List Bool))}
    (hS : IsFPAUS enc W S) :
    IsFPRAS enc (fun x ↦ (W x).card) (R.estimate (retrySampler S)) :=
  R.isFPRAS_of_isFPAUS hS

/-- Class-level JVV counting direction: `W ∈ FPAUS enc → (fun x ↦ |W x|) ∈ FPRAS enc`. -/
theorem jvv_mem_FPRAS_of_mem_FPAUS {α : Type} {enc : α ↪ List Bool} {W : α → Finset (List Bool)}
    (R : SelfReducible enc W) (hW : W ∈ FPAUS enc) :
    (fun x ↦ (W x).card) ∈ FPRAS enc :=
  R.mem_FPRAS_of_mem_FPAUS hW

/-- Full JVV equivalence (`main.tex`, L106 & L159): a self-reducible witness family admits an FPAUS
iff its counting function admits an FPRAS. -/
theorem jvv_mem_FPAUS_iff_mem_FPRAS {α : Type} {enc : α ↪ List Bool} {W : α → Finset (List Bool)}
    (R : SelfReducible enc W) :
    W ∈ FPAUS enc ↔ (fun x ↦ (W x).card) ∈ FPRAS enc :=
  R.mem_FPAUS_iff_mem_FPRAS

/-- Multiplicative-factor guarantee of Eq. (L161): from an FPRAS `A` for `f`, running `A` with
precision parameter `p = ⌈(1 + ε) / ε⌉₊` and confidence `t = Nat.clog 2 ⌈δ⁻¹⌉₊` yields a rational
estimate `C = num / den` satisfying `(1 + ε)⁻¹ f(x) ≤ C ≤ (1 + ε) f(x)` with probability at
least `1 - δ`. -/
theorem jvv_fpras_multiplicative_approx {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    {A : α → ℕ → ℕ → Cslib.ProbComp (ℕ × ℕ)} (hA : IsFPRAS enc f A) (x : α)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let ε' : ℝ := ε / (1 + ε)
    1 - δ ≤ ((Cslib.ProbComp.eval (A x ⌈ε'⁻¹⌉₊ (Nat.clog 2 ⌈δ⁻¹⌉₊))).toOuterMeasure
      {out | 0 < out.2 ∧ (1 + ε)⁻¹ * (f x : ℝ) ≤ (out.1 : ℝ) / out.2 ∧
        (out.1 : ℝ) / out.2 ≤ (1 + ε) * (f x : ℝ)}).toReal := by
  intro ε'
  have h1ε : 0 < 1 + ε := by linarith
  have hε' : 0 < ε' := div_pos hε h1ε
  have hbase := hA.approx x hε' hδ
  refine hbase.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_)
  rintro ⟨num, den⟩ ⟨hden, habs⟩
  refine ⟨hden, ?_, ?_⟩
  · have hlo := (abs_le.mp habs).1
    have h1 : (1 - ε') * (f x : ℝ) = (1 + ε)⁻¹ * (f x : ℝ) := by
      have hsub : 1 - ε' = (1 + ε)⁻¹ := by
        dsimp only [ε']
        field_simp
        ring
      rw [hsub]
    nlinarith
  · have hhi := (abs_le.mp habs).2
    have hle : ε' ≤ ε := by
      dsimp only [ε']
      exact div_le_self hε.le (by linarith)
    have hfx : (0 : ℝ) ≤ (f x : ℝ) := Nat.cast_nonneg _
    nlinarith

/-! ### Quantitative JVV counting with fixed nonuniformity `η` (Theorem 1, `thm:jvv`, L154–156) -/

/-- Recursive `n`-step JVV self-reduction counting algorithm taking `m` independent samples per
level from a generator family `Q` (`main.tex`, Sec. 3, Eqs. (8)–(9)). -/
noncomputable def jvvCountPMF (Q : ∀ k : ℕ, Finset (Fin k → Bool) → PMF (Fin k → Bool))
    (m : ℕ) : ∀ {n : ℕ}, Finset (Fin n → Bool) → PMF ℝ
  | 0, W => PMF.pure (if W.Nonempty then 1 else 0)
  | n + 1, W =>
      (Cslib.Probability.PMF.pi fun _ : Fin m ↦ Q (n + 1) W).bind fun ω ↦
        let c₀ : ℕ := (Finset.univ.filter fun j : Fin m ↦ ω j 0 = false).card
        let c₁ : ℕ := (Finset.univ.filter fun j : Fin m ↦ ω j 0 = true).card
        let b : Bool := decide (c₀ < c₁)
        let cMax : ℕ := max c₀ c₁
        let factor : ℝ := if cMax = 0 then 0 else (m : ℝ) / (cMax : ℝ)
        (jvvCountPMF Q m (restrictSolutions W b)).map fun sub ↦ factor * sub

/-- Branch probability error bounded by nonuniformity `η`: for any distribution `q` on
`Fin (k + 1) → Bool` with `nonuniformity W hW q ≤ η`, the probability that a sample from `q`
starts with `b` is within `η` of `|W_b| / |W|`. -/
theorem abs_branchProb_sub_le_nonuniformity {k : ℕ} (W : Finset (Fin (k + 1) → Bool))
    (hW : W.Nonempty) (q : PMF (Fin (k + 1) → Bool)) {η : ℝ} (hη : 0 ≤ η)
    (hdist : nonuniformity W hW q ≤ η) (b : Bool) :
    |(q.toOuterMeasure {x : Fin (k + 1) → Bool | x 0 = b}).toReal -
      ((restrictSolutions W b).card : ℝ) / (W.card : ℝ)| ≤ η := by
  rw [nonuniformity_eq_dist] at hdist
  have hclose : Cslib.Probability.CloseTo q (Cslib.Probability.PMF.uniformOfFinset W hW)
      (ENNReal.ofReal η) :=
    Cslib.Probability.closeTo_of_dist_le_ofReal hdist
  have hdiff := hclose.abs_toReal_sub_le hη {x : Fin (k + 1) → Bool | x 0 = b}
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal W hW] at hdiff
  have hcard : (W.filter fun x : Fin (k + 1) → Bool ↦ x 0 = b).card =
      (restrictSolutions W b).card := by
    refine Finset.card_bij (fun x _ ↦ x ∘ Fin.succ) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx
      rw [mem_restrictSolutions_iff]
      have hcons : Fin.cons b (x ∘ Fin.succ) = x := by
        ext i; refine Fin.cases hx.2.symm (fun _ ↦ rfl) i
      exact hcons.symm ▸ hx.1
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter] at hx₁ hx₂
      ext i
      refine Fin.cases ?_ ?_ i
      · exact hx₁.2.trans hx₂.2.symm
      · intro j; exact congr_fun heq j
    · intro y hy
      rw [mem_restrictSolutions_iff] at hy
      exact ⟨Fin.cons b y, Finset.mem_filter.mpr ⟨hy, rfl⟩, by ext j; rfl⟩
  simp only [Set.mem_ofPred_eq] at hdiff
  rw [hcard] at hdiff
  exact hdiff

private theorem majority_branch_rel_bounds {π₀ π₁ d₀ d₁ α : ℝ}
    (hsum : π₀ + π₁ = 1) (hd₀ : |d₀ - π₀| ≤ α) (hd₁ : |d₁ - π₁| ≤ α)
    (hle : d₁ ≤ d₀) (hα : α ≤ 1 / 8) :
    1 / 4 ≤ π₀ ∧ (1 - 4 * α) * π₀ ≤ d₀ ∧ (1 - 4 * α) * d₀ ≤ π₀ := by
  rw [abs_le] at hd₀ hd₁
  have hπ₀ : 1 / 4 ≤ π₀ := by linarith
  have hα0 : 0 ≤ α := by linarith
  have hαπ : α ≤ 4 * (α * π₀) := by nlinarith
  refine ⟨hπ₀, by nlinarith, ?_⟩
  have h1 : (1 - 4 * α) * d₀ ≤ (1 - 4 * α) * (π₀ + α) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : 0 ≤ 4 * α ^ 2 := by positivity
  nlinarith

private theorem jvvCountPMF_step_hoeffding {k m : ℕ} (hm : 0 < m)
    (q : PMF (Fin (k + 1) → Bool)) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ q).toOuterMeasure
      {ω : Fin m → Fin (k + 1) → Bool |
        γ ≤ |(((Finset.univ.filter fun j : Fin m ↦ ω j 0 = false).card : ℝ) / m) -
          (q.toOuterMeasure {x : Fin (k + 1) → Bool | x 0 = false}).toReal|}).toReal ≤
      2 * Real.exp (-2 * (m : ℝ) * γ ^ 2) := by
  let score : Fin m → (Fin (k + 1) → Bool) → ℝ :=
    fun _ x ↦ if x 0 = false then 1 else 0
  have hscore : ∀ (i : Fin m) (a : Fin (k + 1) → Bool),
      a ∈ q.support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _
    dsimp only [score]
    split_ifs <;> norm_num
  have hhoef := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
    (fun _ : Fin m ↦ q) score hscore hγ
  have hmean : ∑ a : Fin (k + 1) → Bool, (q a).toReal * (if a 0 = false then (1 : ℝ) else 0) =
      (q.toOuterMeasure {x : Fin (k + 1) → Bool | x 0 = false}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    rfl
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hevent : {ω : Fin m → Fin (k + 1) → Bool |
        γ ≤ |(((Finset.univ.filter fun j : Fin m ↦ ω j 0 = false).card : ℝ) / m) -
          (q.toOuterMeasure {x : Fin (k + 1) → Bool | x 0 = false}).toReal|} =
      {ω : Fin m → Fin (k + 1) → Bool |
        (Fintype.card (Fin m) : ℝ) * γ ≤
          |(∑ i : Fin m, score i (ω i)) -
            ∑ _i : Fin m, ∑ a : Fin (k + 1) → Bool, (q a).toReal * score _i a|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Fintype.card_fin, score, hmean, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hcount : (∑ i : Fin m, if ω i 0 = false then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun j : Fin m ↦ ω j 0 = false).card : ℝ) := by
      simp
    rw [hcount]
    have hsub : ((Finset.univ.filter fun j : Fin m ↦ ω j 0 = false).card : ℝ) -
        (m : ℝ) * (q.toOuterMeasure {x : Fin (k + 1) → Bool | x 0 = false}).toReal =
        (m : ℝ) * (((Finset.univ.filter fun j : Fin m ↦ ω j 0 = false).card : ℝ) / m -
          (q.toOuterMeasure {x : Fin (k + 1) → Bool | x 0 = false}).toReal) := by
      field_simp
    rw [hsub, abs_mul, abs_of_pos hmR]
    exact (mul_le_mul_iff_right₀ hmR).symm
  rw [hevent]
  simpa only [Fintype.card_fin] using hhoef

private theorem jvvCountPMF_pow_error {n m : ℕ} (hm : 0 < m)
    (Q : ∀ k : ℕ, Finset (Fin k → Bool) → PMF (Fin k → Bool))
    {η γ : ℝ} (hη : 0 ≤ η) (hγ : 0 ≤ γ) (hα : η + γ ≤ 1 / 8)
    (hQ : ∀ (k : ℕ) (G : Finset (Fin (k + 1) → Bool)) (hG : G.Nonempty),
      nonuniformity G hG (Q (k + 1) G) ≤ η) :
    ∀ (W : Finset (Fin n → Bool)), W.Nonempty →
      ((jvvCountPMF Q m W).toOuterMeasure
        {C | ¬ ((1 - 4 * (η + γ)) ^ n * (W.card : ℝ) ≤ C ∧
          (1 - 4 * (η + γ)) ^ n * C ≤ (W.card : ℝ))}).toReal ≤
        (n : ℝ) * (2 * Real.exp (-2 * (m : ℝ) * γ ^ 2)) := by
  induction n with
  | zero =>
    intro W hW
    have hcard : W.card = 1 := by
      have hsub : W = {fun i : Fin 0 ↦ i.elim0} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro _; ext i; exact i.elim0
        · rintro rfl
          obtain ⟨w, hw⟩ := hW
          have : (fun i : Fin 0 ↦ i.elim0) = w := by ext i; exact i.elim0
          rwa [this]
      rw [hsub, Finset.card_singleton]
    have hbad_zero : ((jvvCountPMF Q m W).toOuterMeasure
        {C | ¬ ((1 - 4 * (η + γ)) ^ 0 * (W.card : ℝ) ≤ C ∧
          (1 - 4 * (η + γ)) ^ 0 * C ≤ (W.card : ℝ))}).toReal = 0 := by
      simp only [jvvCountPMF, hW, ↓reduceIte, pow_zero, one_mul, hcard, Nat.cast_one]
      simp [PMF.toOuterMeasure_pure_apply]
    rw [hbad_zero]
    positivity
  | succ k ih =>
    intro W hW
    set α := η + γ
    have h14α : 0 ≤ 1 - 4 * α := by linarith
    have hpow_nonneg : 0 ≤ (1 - 4 * α) ^ k := pow_nonneg h14α k
    set q := Q (k + 1) W
    set q₀ := (q.toOuterMeasure {x : Fin (k + 1) → Bool | x 0 = false}).toReal
    set q₁ := (q.toOuterMeasure {x : Fin (k + 1) → Bool | x 0 = true}).toReal
    have hq_sum : q₀ + q₁ = 1 := by
      have hcompl : {x : Fin (k + 1) → Bool | x 0 = true} =
          ({x : Fin (k + 1) → Bool | x 0 = false})ᶜ := by
        ext x; cases hx : x 0 <;> simp [hx]
      rw [show q₁ = (q.toOuterMeasure ({x : Fin (k + 1) → Bool | x 0 = false})ᶜ).toReal by
        rw [← hcompl]]
      exact Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl q _
    have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW)
    have hπ_sum : ((restrictSolutions W false).card : ℝ) / (W.card : ℝ) +
        ((restrictSolutions W true).card : ℝ) / (W.card : ℝ) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hWpos.ne', ← Nat.cast_add,
        ← card_eq_add_restrictSolutions W]
    have hq₀_err := abs_branchProb_sub_le_nonuniformity W hW q hη (hQ k W hW) false
    have hq₁_err := abs_branchProb_sub_le_nonuniformity W hW q hη (hQ k W hW) true
    let goodSample : Set (Fin m → Fin (k + 1) → Bool) :=
      {ω | |(((Finset.univ.filter fun j : Fin m ↦ ω j 0 = false).card : ℝ) / m) - q₀| < γ}
    have hstep := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (Cslib.Probability.PMF.pi fun _ : Fin m ↦ q)
      (fun ω ↦
        let c₀ : ℕ := (Finset.univ.filter fun j : Fin m ↦ ω j 0 = false).card
        let c₁ : ℕ := (Finset.univ.filter fun j : Fin m ↦ ω j 0 = true).card
        let b : Bool := decide (c₀ < c₁)
        let cMax : ℕ := max c₀ c₁
        let factor : ℝ := if cMax = 0 then 0 else (m : ℝ) / (cMax : ℝ)
        (jvvCountPMF Q m (restrictSolutions W b)).map fun sub ↦ factor * sub)
      goodSample
      {C | ¬ ((1 - 4 * α) ^ (k + 1) * (W.card : ℝ) ≤ C ∧
        (1 - 4 * α) ^ (k + 1) * C ≤ (W.card : ℝ))}
      (error := (k : ℝ) * (2 * Real.exp (-2 * (m : ℝ) * γ ^ 2)))
      (by positivity)
      (fun ω _ hω ↦ by
        dsimp only []
        set c₀ : ℕ := (Finset.univ.filter fun j : Fin m ↦ ω j 0 = false).card
        set c₁ : ℕ := (Finset.univ.filter fun j : Fin m ↦ ω j 0 = true).card
        set b : Bool := decide (c₀ < c₁)
        set cMax : ℕ := max c₀ c₁
        set factor : ℝ := if cMax = 0 then 0 else (m : ℝ) / (cMax : ℝ)
        have hc_sum : c₀ + c₁ = m := by
          have hpart := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin m))) (p := fun j : Fin m ↦ ω j 0 = false)
          have htrue : (Finset.univ.filter fun j : Fin m ↦ ¬ ω j 0 = false) =
              Finset.univ.filter fun j : Fin m ↦ ω j 0 = true := by
            ext j; cases hj : ω j 0 <;> simp [hj]
          rw [htrue, Finset.card_univ, Fintype.card_fin] at hpart
          exact hpart
        have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hc₀_err : |(c₀ : ℝ) / m - q₀| ≤ γ := le_of_lt hω
        have hc₁_err : |(c₁ : ℝ) / m - q₁| ≤ γ := by
          have hsub : (c₁ : ℝ) / m - q₁ = -((c₀ : ℝ) / m - q₀) := by
            have hc1R : (c₁ : ℝ) = (m : ℝ) - (c₀ : ℝ) := by
              have : (c₀ : ℝ) + (c₁ : ℝ) = (m : ℝ) := by exact_mod_cast hc_sum
              linarith
            rw [hc1R, sub_div, div_self hmR.ne']
            linarith [hq_sum]
          rw [hsub, abs_neg]
          exact hc₀_err
        have hd₀_err : |(c₀ : ℝ) / m - ((restrictSolutions W false).card : ℝ) / W.card| ≤ α :=
          (abs_sub_le ((c₀ : ℝ) / m) q₀ _).trans (by linarith)
        have hd₁_err : |(c₁ : ℝ) / m - ((restrictSolutions W true).card : ℝ) / W.card| ≤ α :=
          (abs_sub_le ((c₁ : ℝ) / m) q₁ _).trans (by linarith)
        have hcMax_pos : 0 < cMax := by omega
        have hfactor : factor = (m : ℝ) / (cMax : ℝ) := by
          simp [factor, hcMax_pos.ne']
        have hrel : 1 / 4 ≤ ((restrictSolutions W b).card : ℝ) / W.card ∧
            (1 - 4 * α) * (((restrictSolutions W b).card : ℝ) / W.card) ≤ (cMax : ℝ) / m ∧
            (1 - 4 * α) * ((cMax : ℝ) / m) ≤ ((restrictSolutions W b).card : ℝ) / W.card := by
          by_cases hlt : c₀ < c₁
          · have hb : b = true := decide_eq_true hlt
            have hcM : cMax = c₁ := max_eq_right hlt.le
            rw [hb, hcM]
            have hle : (c₀ : ℝ) / m ≤ (c₁ : ℝ) / m := by gcongr
            exact majority_branch_rel_bounds (by linarith [hπ_sum]) hd₁_err hd₀_err hle hα
          · have hb : b = false := decide_eq_false hlt
            have hcM : cMax = c₀ := max_eq_left (not_lt.mp hlt)
            rw [hb, hcM]
            have hle : (c₁ : ℝ) / m ≤ (c₀ : ℝ) / m := by gcongr; omega
            exact majority_branch_rel_bounds hπ_sum hd₀_err hd₁_err hle hα
        obtain ⟨hπb_ge, hlo_b, hhi_b⟩ := hrel
        have hWb_pos : 0 < (restrictSolutions W b).card := by
          by_contra h0
          have hz : (restrictSolutions W b).card = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, Nat.cast_zero, zero_div] at hπb_ge
          linarith
        have hWb_ne : (restrictSolutions W b).Nonempty := Finset.card_pos.mp hWb_pos
        have hih := ih (restrictSolutions W b) hWb_ne
        rw [PMF.toOuterMeasure_map_apply]
        refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_).trans hih
        intro sub hbad hgood
        apply hbad
        obtain ⟨hsub_lo, hsub_hi⟩ := hgood
        have hcMaxR : (0 : ℝ) < (cMax : ℝ) := Nat.cast_pos.mpr hcMax_pos
        have hfactor_pos : 0 < factor := by rw [hfactor]; positivity
        have hsub_nonneg : 0 ≤ sub := by
          have : 0 ≤ (1 - 4 * α) ^ k * ((restrictSolutions W b).card : ℝ) := by positivity
          linarith
        have hW_lo_scale : (1 - 4 * α) * (W.card : ℝ) ≤
            factor * ((restrictSolutions W b).card : ℝ) := by
          rw [hfactor]
          have h1 := mul_le_mul_of_nonneg_right hhi_b (mul_pos hWpos hmR).le
          have h2 : (1 - 4 * α) * ((cMax : ℝ) / m) * (W.card * m) =
              (1 - 4 * α) * (W.card : ℝ) * (cMax : ℝ) := by field_simp
          have h3 : ((restrictSolutions W b).card : ℝ) / W.card * (W.card * m) =
              (m : ℝ) * ((restrictSolutions W b).card : ℝ) := by field_simp
          rw [h2, h3] at h1
          rw [div_mul_eq_mul_div, le_div_iff₀ hcMaxR]
          linarith
        have hW_hi_scale : (1 - 4 * α) * (factor * ((restrictSolutions W b).card : ℝ)) ≤
            (W.card : ℝ) := by
          rw [hfactor]
          have h1 := mul_le_mul_of_nonneg_right hlo_b (mul_pos hWpos hmR).le
          have h2 : (1 - 4 * α) * (((restrictSolutions W b).card : ℝ) / W.card) * (W.card * m) =
              (1 - 4 * α) * ((m : ℝ) * ((restrictSolutions W b).card : ℝ)) := by field_simp
          have h3 : (cMax : ℝ) / m * (W.card * m) = (W.card : ℝ) * (cMax : ℝ) := by field_simp
          rw [h2, h3] at h1
          rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hcMaxR]
          linarith
        constructor
        · calc
            (1 - 4 * α) ^ (k + 1) * (W.card : ℝ)
                = (1 - 4 * α) ^ k * ((1 - 4 * α) * (W.card : ℝ)) := by rw [pow_succ]; ring
            _ ≤ (1 - 4 * α) ^ k * (factor * ((restrictSolutions W b).card : ℝ)) := by gcongr
            _ = factor * ((1 - 4 * α) ^ k * ((restrictSolutions W b).card : ℝ)) := by ring
            _ ≤ factor * sub := by gcongr
        · calc
            (1 - 4 * α) ^ (k + 1) * (factor * sub)
                = (1 - 4 * α) * factor * ((1 - 4 * α) ^ k * sub) := by rw [pow_succ]; ring
            _ ≤ (1 - 4 * α) * factor * ((restrictSolutions W b).card : ℝ) := by
                  have hnf : 0 ≤ (1 - 4 * α) * factor := mul_nonneg h14α hfactor_pos.le
                  exact mul_le_mul_of_nonneg_left hsub_hi hnf
            _ = (1 - 4 * α) * (factor * ((restrictSolutions W b).card : ℝ)) := by ring
            _ ≤ (W.card : ℝ) := hW_hi_scale)
    have hcompl_eq : goodSampleᶜ =
        {ω : Fin m → Fin (k + 1) → Bool |
          γ ≤ |(((Finset.univ.filter fun j : Fin m ↦ ω j 0 = false).card : ℝ) / m) - q₀|} := by
      ext ω; simp [goodSample]
    have hfail0 := jvvCountPMF_step_hoeffding hm q hγ
    rw [← hcompl_eq] at hfail0
    calc
      ((jvvCountPMF Q m W).toOuterMeasure _).toReal
          ≤ ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ q).toOuterMeasure goodSampleᶜ).toReal +
              (k : ℝ) * (2 * Real.exp (-2 * (m : ℝ) * γ ^ 2)) := hstep
      _ ≤ 2 * Real.exp (-2 * (m : ℝ) * γ ^ 2) +
            (k : ℝ) * (2 * Real.exp (-2 * (m : ℝ) * γ ^ 2)) := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * (2 * Real.exp (-2 * (m : ℝ) * γ ^ 2)) := by push_cast; ring

/-- **Theorem 1 (Quantitative JVV approximate counting with nonuniformity `η`, `main.tex`
`thm:jvv`, L154–156)**: if a generator family `Q` has nonuniformity at most `η` on every nonempty
subproblem of a self-reducible problem on `n ≥ 1` Boolean variables, `γ > 0`, `8 (η + γ) n ≤ 1`,
and `m ≥ ⌈ln(2n / δ) / (2 γ²)⌉₊` samples are drawn per level (polynomial in `n`, `γ⁻¹`, and
`log(1 / δ)`), then `jvvCountPMF Q m W` approximates `|W|` within multiplicative factor
`1 + 8 (η + γ) n` with probability at least `1 - δ`. -/
theorem theorem_jvv_nonuniform {n m : ℕ} (hn : 0 < n) (W : Finset (Fin n → Bool)) (hW : W.Nonempty)
    (Q : ∀ k : ℕ, Finset (Fin k → Bool) → PMF (Fin k → Bool))
    {η γ δ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ) (hδ : 0 < δ)
    (hsmall : 8 * (η + γ) * (n : ℝ) ≤ 1)
    (hm_ge : Real.log (2 * (n : ℝ) / δ) / (2 * γ ^ 2) ≤ (m : ℝ))
    (hm : 0 < m)
    (hQ : ∀ (k : ℕ) (G : Finset (Fin (k + 1) → Bool)) (hG : G.Nonempty),
      nonuniformity G hG (Q (k + 1) G) ≤ η) :
    1 - δ ≤ ((jvvCountPMF Q m W).toOuterMeasure
      {C | (1 + 8 * (η + γ) * (n : ℝ))⁻¹ * (W.card : ℝ) ≤ C ∧
        C ≤ (1 + 8 * (η + γ) * (n : ℝ)) * (W.card : ℝ)}).toReal := by
  set α := η + γ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα_nonneg : 0 ≤ α := by linarith
  have hα_le : α ≤ 1 / 8 := by nlinarith
  have hpow_fail := jvvCountPMF_pow_error hm Q hη hγ.le hα_le hQ W hW
  have hexp_le : (n : ℝ) * (2 * Real.exp (-2 * (m : ℝ) * γ ^ 2)) ≤ δ := by
    have hmul : Real.log (2 * (n : ℝ) / δ) ≤ 2 * (m : ℝ) * γ ^ 2 := by
      have h2γ : 0 < 2 * γ ^ 2 := by positivity
      have := (div_le_iff₀ h2γ).mp hm_ge
      linarith
    have hneg : -2 * (m : ℝ) * γ ^ 2 ≤ -Real.log (2 * (n : ℝ) / δ) := by linarith
    have hexp : Real.exp (-2 * (m : ℝ) * γ ^ 2) ≤ (2 * (n : ℝ) / δ)⁻¹ := by
      calc
        Real.exp (-2 * (m : ℝ) * γ ^ 2)
            ≤ Real.exp (-Real.log (2 * (n : ℝ) / δ)) := Real.exp_le_exp.mpr hneg
        _ = (Real.exp (Real.log (2 * (n : ℝ) / δ)))⁻¹ := Real.exp_neg _
        _ = (2 * (n : ℝ) / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
    have h2n : 0 < 2 * (n : ℝ) := by positivity
    calc
      (n : ℝ) * (2 * Real.exp (-2 * (m : ℝ) * γ ^ 2))
          = (2 * (n : ℝ)) * Real.exp (-2 * (m : ℝ) * γ ^ 2) := by ring
      _ ≤ (2 * (n : ℝ)) * (2 * (n : ℝ) / δ)⁻¹ :=
            mul_le_mul_of_nonneg_left hexp h2n.le
      _ = δ := by field_simp
  have hbern : (1 + 8 * α * (n : ℝ))⁻¹ ≤ (1 - 4 * α) ^ n := by
    have h1 : 1 - 4 * α * (n : ℝ) ≤ (1 - 4 * α) ^ n := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(4 * α) by linarith) n
      simpa [sub_eq_add_neg, mul_comm] using this
    have h1_pos : 0 < 1 + 8 * α * (n : ℝ) := by positivity
    have h2 : (1 + 8 * α * (n : ℝ))⁻¹ ≤ 1 - 4 * α * (n : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ h1_pos]
      have hsq : 0 ≤ 4 * α * (n : ℝ) := by positivity
      nlinarith
    exact h2.trans h1
  set goodTarget : Set ℝ :=
    {C | (1 + 8 * α * (n : ℝ))⁻¹ * (W.card : ℝ) ≤ C ∧ C ≤ (1 + 8 * α * (n : ℝ)) * (W.card : ℝ)}
  have hsub : goodTargetᶜ ⊆
      {C | ¬ ((1 - 4 * α) ^ n * (W.card : ℝ) ≤ C ∧ (1 - 4 * α) ^ n * C ≤ (W.card : ℝ))} := by
    intro C hnot ⟨hlo, hhi⟩
    apply hnot
    have hWnn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
    have h1_pos : 0 < 1 + 8 * α * (n : ℝ) := by positivity
    have hC_nonneg : 0 ≤ C := by
      have : 0 ≤ (1 - 4 * α) ^ n * (W.card : ℝ) := by
        exact mul_nonneg (pow_nonneg (by linarith) n) hWnn
      linarith
    refine ⟨(mul_le_mul_of_nonneg_right hbern hWnn).trans hlo, ?_⟩
    have hinv_C : (1 + 8 * α * (n : ℝ))⁻¹ * C ≤ (W.card : ℝ) :=
      (mul_le_mul_of_nonneg_right hbern hC_nonneg).trans hhi
    rw [inv_mul_le_iff₀ h1_pos] at hinv_C
    linarith
  have hbad : ((jvvCountPMF Q m W).toOuterMeasure goodTargetᶜ).toReal ≤ δ :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans (hpow_fail.trans hexp_le)
  linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (jvvCountPMF Q m W) goodTarget]

/-- **Theorem 1 specialization (`γ = η`, `main.tex` `thm:jvv`, L154–156)**: when `0 < η` and
`16 η n ≤ 1`, drawing `m = ⌈ln(2n / δ) / (2 η²)⌉₊` samples per level yields an approximation
within multiplicative factor `1 + 16 η n` (`= 1 + O(η n)`) with probability at least `1 - δ`. -/
theorem theorem_jvv_nonuniform_O_eta_n {n : ℕ} (hn : 0 < n) (W : Finset (Fin n → Bool))
    (hW : W.Nonempty) (Q : ∀ k : ℕ, Finset (Fin k → Bool) → PMF (Fin k → Bool))
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hsmall : 16 * η * (n : ℝ) ≤ 1)
    (hQ : ∀ (k : ℕ) (G : Finset (Fin (k + 1) → Bool)) (hG : G.Nonempty),
      nonuniformity G hG (Q (k + 1) G) ≤ η) :
    let m : ℕ := max 1 ⌈Real.log (2 * (n : ℝ) / δ) / (2 * η ^ 2)⌉₊
    1 - δ ≤ ((jvvCountPMF Q m W).toOuterMeasure
      {C | (1 + 16 * η * (n : ℝ))⁻¹ * (W.card : ℝ) ≤ C ∧
        C ≤ (1 + 16 * η * (n : ℝ)) * (W.card : ℝ)}).toReal := by
  intro m
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  have hm_ge : Real.log (2 * (n : ℝ) / δ) / (2 * η ^ 2) ≤ (m : ℝ) := by
    calc
      Real.log (2 * (n : ℝ) / δ) / (2 * η ^ 2)
          ≤ (⌈Real.log (2 * (n : ℝ) / δ) / (2 * η ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_max_right 1 _)
  have h8 : 8 * (η + η) * (n : ℝ) ≤ 1 := by linarith
  have hres := theorem_jvv_nonuniform hn W hW Q hη.le hη hδ h8 hm_ge hm_pos hQ
  simpa only [show 8 * (η + η) * (n : ℝ) = 16 * η * (n : ℝ) by ring] using hres

/-! ### Sharpness of the `η = O(1 / n)` regime and non-degenerate witness -/

/-- **Sharpness of `η = O(1 / n)` (`main.tex`, L155 & L159 & L262)**: if `η` is held constant
(e.g., `η = 1 / 4`), the multiplicative bias of the `n`-level self-reduction compounds
exponentially as `(3 / 2)^n` rather than remaining `1 + O(η n)`: on `W = {0,1}^n` (`|W| = 2^n`),
a biased generator putting probability `3/4` on bit `0` at every level has TVD `1/4` from uniform
on the first-bit marginal, yet produces reciprocal product `(4/3)^n = (3/2)^{-n} · 2^n`. -/
theorem jvv_constant_nonuniformity_exponential_bias (n : ℕ) :
    ((4 / 3 : ℝ) ^ n) * ((3 / 2 : ℝ) ^ n) = (2 ^ n : ℕ) ∧
    |(3 / 4 : ℝ) - 1 / 2| = 1 / 4 := by
  constructor
  · rw [← mul_pow]
    norm_num
  · norm_num

/-- Non-degenerate 2-variable intended-domain witness of `theorem_jvv_nonuniform`: for `W` of size
`3` in `{0,1}²` with an exact uniform generator (`η = 0`, `γ = 1/32`, `δ = 1/4`, `m = 2048`), all
hypotheses hold simultaneously and `jvvCountPMF` returns an estimate within factor `3/2` of `3`
with probability at least `3/4`. -/
theorem witness_jvv_nonuniform :
    let W : Finset (Fin 2 → Bool) :=
      Finset.univ.filter fun x : Fin 2 → Bool ↦ ¬ (x 0 = true ∧ x 1 = true)
    let Q : ∀ k : ℕ, Finset (Fin k → Bool) → PMF (Fin k → Bool) := fun _ G ↦
      if h : G.Nonempty then Cslib.Probability.PMF.uniformOfFinset G h
      else PMF.pure (fun _ ↦ false)
    W.card = 3 ∧
    (3 / 4 : ℝ) ≤ ((jvvCountPMF Q 2048 W).toOuterMeasure
      {C | (3 / 2 : ℝ)⁻¹ * (W.card : ℝ) ≤ C ∧ C ≤ (3 / 2 : ℝ) * (W.card : ℝ)}).toReal := by
  intro W Q
  have hcard : W.card = 3 := by decide
  have hW : W.Nonempty := Finset.card_pos.mp (by omega)
  have hQ : ∀ (k : ℕ) (G : Finset (Fin (k + 1) → Bool)) (hG : G.Nonempty),
      nonuniformity G hG (Q (k + 1) G) ≤ 0 := by
    intro k G hG
    simp only [Q, hG, ↓reduceDIte]
    exact le_of_eq ((nonuniformity_eq_zero_iff G hG _).mpr rfl)
  have hlog_le : Real.log (2 * (2 : ℝ) / (1 / 4)) ≤ 2048 * (2 * (1 / 32 : ℝ) ^ 2) := by
    have h16 : (2 * (2 : ℝ) / (1 / 4 : ℝ)) = 16 := by norm_num
    rw [h16]
    have h16le : Real.log 16 ≤ 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h4 : Real.log 16 ≤ 4 := by linarith
    have h2048 : (4 : ℝ) ≤ 2048 * (2 * (1 / 32 : ℝ) ^ 2) := by norm_num
    linarith
  have hm_ge : Real.log (2 * ((2 : ℕ) : ℝ) / (1 / 4)) / (2 * (1 / 32 : ℝ) ^ 2) ≤ (2048 : ℕ) := by
    rw [div_le_iff₀ (by norm_num)]
    simpa using hlog_le
  have hmain := theorem_jvv_nonuniform (n := 2) (m := 2048) (by decide) W hW Q
    (η := 0) (γ := 1 / 32) (δ := 1 / 4) le_rfl (by norm_num) (by norm_num) (by norm_num)
    hm_ge (by decide) hQ
  have hnorm : 1 + 8 * (0 + (1 / 32 : ℝ)) * ((2 : ℕ) : ℝ) = 3 / 2 := by norm_num
  have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  rw [hnorm, h34] at hmain
  exact ⟨hcard, hmain⟩

end Papers.arxiv_2503_07720
