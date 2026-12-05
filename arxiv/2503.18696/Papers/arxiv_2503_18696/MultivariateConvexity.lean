module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Quantum Advantage in
   Testing (Local) Convexity and Monotonicity of Function", arXiv:2503.18696,
   https://arxiv.org/abs/2503.18696. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2503_18696.BlockEncoding
public import Papers.arxiv_2503_18696.UnivariateConvexity
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_18696.Amplification

/-!
# Multivariate Convexity Testing — Section 3, Lemma 5 & Appendix D (`arXiv:2503.18696`)

Unconditional formalization under standard Lean axioms of Section 3 (`sec: testingmultivariate`,
`main.tex:199-217`), Lemma 5 (`lemma: multivariatefunction`, `main.tex:209-212`), and Appendix D
(`sec: multivariatefunction`, `main.tex:404-406`) of Nghiem (`arXiv:2503.18696`).

## Main definitions

* `Papers.«arxiv-2503.18696».MultiPolyTerm`: a single multivariate monomial term
  `a_k x_1^{k_1} ... x_d^{k_d}` (`main.tex:203`).
* `Papers.«arxiv-2503.18696».evalMultiPoly`: evaluation of a `K`-term `d`-variate polynomial
  `f(x) = ∑_{k=1}^K a_k ∏_{j=1}^d x_j^{k_j}`.
* `Papers.«arxiv-2503.18696».multiPolyDiagMatrix`: diagonal matrix `∑_i f(x_i) |i⟩⟨i|`.
* `Papers.«arxiv-2503.18696».multiPolyTotalWeight`: coefficient `ℓ¹` norm `∑_k |a_k|`.

## Main results

* `sec3_standing_hypotheses_inhabited`: unconditional non-vacuity witness
  `f(x₁, x₂) = (x₁² + x₂²) / 4` on `[-1/2, 1/2]²`.
* `lemma_multivariatefunction_appendixD`: exact Appendix D (`main.tex:404-406`) construction of
  `(1 / K) • diag(f(x_i))` via Lemmas 7, 11, and 10.
* `lemma_multivariatefunction_weighted`: weighted LCU variant yielding
  `(1 / ∑ |a_k|) • diag(f(x_i))` for arbitrary real coefficients.
* `lemma_multivariatefunction_approx`: Lemma 5 (`main.tex:209-212`) combining weighted LCU with
  Lemma 12 (`exists_blockEncoding_amplify`) to block-encode `diag(f(x_i))` to accuracy `ε` with
  QSVT degree independent of the sample count `n`.
* `sec3_jensen_avg_eval`, `sec3_jensen_eval_avg_appendixD`: Section 3 Jensen amplitude pipeline.
* `refute_sec3_sign_claim`: explicit counterexample refuting the `diag(f(s), -f(s))` sign claim at
  `main.tex:217` for non-odd multivariate polynomials.
* `multivariate_jensen_of_convexOn`: multivariate Jensen's inequality on `[-1/2, 1/2]^d`.
-/

public section

namespace Papers.arxiv_2503_18696

open Matrix Complex Finset
open scoped Real

/-! ### Multivariate Polynomial Definitions & Non-Vacuity Witness (`main.tex:201-206`) -/

/-- A single monomial term `coeff * ∏ j, x j ^ (exps j)` of a `d`-variate polynomial
(`main.tex:203`). -/
@[ext]
structure MultiPolyTerm (d : ℕ) where
  /-- Real scalar coefficient `a_k` of the monomial term. -/
  coeff : ℝ
  /-- Nonnegative integer exponent vector `(k_1, ..., k_d)` of the monomial term. -/
  exps : Fin d → ℕ

/-- Evaluation of a `K`-term `d`-variate polynomial `f(x) = ∑ k, a_k ∏ j, x_j^{k_j}`
(`main.tex:203`). -/
def evalMultiPoly {d K : ℕ} (terms : Fin K → MultiPolyTerm d) (x : Fin d → ℝ) : ℝ :=
  ∑ k : Fin K, (terms k).coeff * ∏ j : Fin d, (x j) ^ (terms k).exps j

/-- Diagonal matrix `∑_i f(x_i) |i⟩⟨i|` evaluating `terms` across sample points `x · i`
(`main.tex:211`). -/
def multiPolyDiagMatrix {d K : ℕ} {ι_s : Type*} [DecidableEq ι_s]
    (terms : Fin K → MultiPolyTerm d) (x : Fin d → ι_s → ℝ) : Matrix ι_s ι_s ℂ :=
  Matrix.diagonal fun i ↦ (evalMultiPoly terms (fun j ↦ x j i) : ℂ)

/-- Total `ℓ¹` coefficient weight `∑_k |a_k|` of a `K`-term multivariate polynomial. -/
def multiPolyTotalWeight {d K : ℕ} (terms : Fin K → MultiPolyTerm d) : ℝ :=
  ∑ k : Fin K, |(terms k).coeff|

/-- The hypercube domain `mathscr{D} = [-1/2, 1/2]^d` (`main.tex:201`). -/
noncomputable def multiDomain (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)

/-- Standing witness bivariate polynomial `f(x₁, x₂) = (1/4) x₁² + (1/4) x₂²`. -/
noncomputable def bivariateQuadraticTerms : Fin 2 → MultiPolyTerm 2 :=
  fun k ↦ if k = 0 then ⟨1 / 4, ![2, 0]⟩ else ⟨1 / 4, ![0, 2]⟩

theorem evalMultiPoly_bivariateQuadratic (x : Fin 2 → ℝ) :
    evalMultiPoly bivariateQuadraticTerms x = (1 / 4) * (x 0 ^ 2 + x 1 ^ 2) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [evalMultiPoly, Fin.sum_univ_two, bivariateQuadraticTerms, Fin.isValue, ↓reduceIte,
    h10, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one, one_mul]
  ring

/-- Unconditional non-vacuity witness for Section 3's standing hypotheses:
`f(x₁, x₂) = (1/4)(x₁² + x₂²)` is convex on `[-1/2, 1/2]²`, satisfies `|f(x)| ≤ 1/2` on
`[-1/2, 1/2]²`, has `|a_k| ≤ 1`, and has positive `ℓ¹` weight. -/
theorem sec3_standing_hypotheses_inhabited :
    ConvexOn ℝ (multiDomain 2) (evalMultiPoly bivariateQuadraticTerms) ∧
    (∀ x ∈ multiDomain 2, |evalMultiPoly bivariateQuadraticTerms x| ≤ 1 / 2) ∧
    (∀ k : Fin 2, |(bivariateQuadraticTerms k).coeff| ≤ 1) ∧
    0 < multiPolyTotalWeight bivariateQuadraticTerms := by
  have hconv_dom : Convex ℝ (multiDomain 2) :=
    convex_pi fun _ _ ↦ convex_Icc (-1 / 2 : ℝ) (1 / 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨hconv_dom, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rw [evalMultiPoly_bivariateQuadratic, evalMultiPoly_bivariateQuadratic,
      evalMultiPoly_bivariateQuadratic]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq0 : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
      have : a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2 =
          a * b * (x 0 - y 0) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        subst ha'; ring
      have hnn : 0 ≤ a * b * (x 0 - y 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    have hsq1 : (a * x 1 + b * y 1) ^ 2 ≤ a * x 1 ^ 2 + b * y 1 ^ 2 := by
      have : a * x 1 ^ 2 + b * y 1 ^ 2 - (a * x 1 + b * y 1) ^ 2 =
          a * b * (x 1 - y 1) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        subst ha'; ring
      have hnn : 0 ≤ a * b * (x 1 - y 1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    linarith
  · intro x hx
    rw [evalMultiPoly_bivariateQuadratic]
    have hx0 := hx 0 (Set.mem_univ _)
    have hx1 := hx 1 (Set.mem_univ _)
    have h0 : |x 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx0.1], hx0.2⟩
    have h1 : |x 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx1.1], hx1.2⟩
    have h0sq : x 0 ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
    have h1sq : x 1 ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
    have hnn : 0 ≤ (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by positivity
    rw [abs_of_nonneg hnn]
    linarith
  · intro k
    fin_cases k <;> simp [bivariateQuadraticTerms] <;> norm_num
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [multiPolyTotalWeight, Fin.sum_univ_two, bivariateQuadraticTerms, Fin.isValue,
      ↓reduceIte, h10]
    norm_num

/-! ### Fixed-Depth Iterated Lemma 7 Products on Diagonal Matrices -/

private theorem exists_blockEncoding_diag_finProd {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a) :
    ∀ (m : ℕ) (U : Fin m → Matrix.unitaryGroup (ι_a × ι_s) ℂ) (v : Fin m → ι_s → ℝ),
      (∀ t : Fin m, IsExactBlockEncoding a₀ (U t) (Matrix.diagonal fun i ↦ (v t i : ℂ))) →
      ∃ W : Matrix.unitaryGroup ((Fin m → ι_a) × ι_s) ℂ,
        IsExactBlockEncoding (fun _ ↦ a₀) W
          (Matrix.diagonal fun i ↦ ((∏ t : Fin m, v t i : ℝ) : ℂ))
  | 0, _, _, _ => by
    refine ⟨1, isExactBlockEncoding_of_entry_eq fun i j ↦ ?_⟩
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  | m + 1, U, v, hU => by
    obtain ⟨Wrest, hWrest⟩ := exists_blockEncoding_diag_finProd a₀ m
      (fun t ↦ U t.succ) (fun t ↦ v t.succ) (fun t ↦ hU t.succ)
    have hprod := exists_blockEncoding_mul (hU 0) hWrest
    let eCons : (Fin (m + 1) → ι_a) ≃ ι_a × (Fin m → ι_a) :=
      { toFun := fun f ↦ (f 0, fun t ↦ f t.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ by
          ext t; refine Fin.cases rfl (fun _ ↦ rfl) t
        right_inv := fun ⟨a, g⟩ ↦ by ext <;> simp }
    let W : Matrix.unitaryGroup ((Fin (m + 1) → ι_a) × ι_s) ℂ :=
      unitaryReindex (Equiv.prodCongr eCons (Equiv.refl ι_s)) (blockProductUnitary (U 0) Wrest)
    refine ⟨W, isExactBlockEncoding_of_entry_eq fun i j ↦ ?_⟩
    have heq : W.1 ((fun _ : Fin (m + 1) ↦ a₀), i) ((fun _ : Fin (m + 1) ↦ a₀), j) =
        (blockProductUnitary (U 0) Wrest).1
          ((a₀, fun _ : Fin m ↦ a₀), i) ((a₀, fun _ : Fin m ↦ a₀), j) := by
      simp [W, unitaryReindex_apply, eCons]
    rw [heq, hprod.entry_eq i j, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Fin.prod_univ_succ, Complex.ofReal_mul]
    · simp [hij]

private theorem list_finRange_map_sum : ∀ {d : ℕ} (g : Fin d → ℕ),
    ((List.finRange d).map g).sum = ∑ j : Fin d, g j
  | 0, _ => by simp
  | d + 1, g => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    congr 1

private theorem list_finRange_map_prod : ∀ {d : ℕ} (g : Fin d → ℝ),
    ((List.finRange d).map g).prod = ∏ j : Fin d, g j
  | 0, _ => by simp
  | d + 1, g => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, Fin.prod_univ_succ]
    congr 1

private theorem list_flatMap_replicate_length {α : Type*} (e : α → ℕ) :
    ∀ l : List α, (l.flatMap fun a ↦ List.replicate (e a) a).length = (l.map e).sum
  | [] => by simp
  | a :: l => by
    simp [List.flatMap_cons, List.length_append, List.length_replicate,
      list_flatMap_replicate_length e l]

private theorem list_flatMap_replicate_prod {α : Type*} (e : α → ℕ) (f : α → ℝ) :
    ∀ l : List α,
      ((l.flatMap fun a ↦ List.replicate (e a) a).map f).prod = (l.map fun a ↦ f a ^ e a).prod
  | [] => by simp
  | a :: l => by
    simp [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, list_flatMap_replicate_prod e f l]

private theorem fin_prod_list_padded {α : Type*} (f : α → ℝ) (L : List α) :
    ∀ (M : ℕ), L.length ≤ M →
      (∏ t : Fin M, if h : t.val < L.length then f (L[t.val]'h) else 1) = (L.map f).prod := by
  intro M hle
  induction M generalizing L with
  | zero =>
    have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    subst hL; simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    by_cases hlt : L.length ≤ m
    · have hlast : ¬ (m < L.length) := by omega
      simp only [Fin.val_last, hlast, ↓reduceDIte, mul_one, Fin.val_castSucc]
      exact ih L hlt
    · have hlen : L.length = m + 1 := by omega
      have hne : L ≠ [] := by intro h; simp [h] at hlen
      have hdrop_len : (L.dropLast).length = m := by
        rw [List.length_dropLast, hlen]; omega
      have hsplit : L = L.dropLast ++ [L.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hlast_val : L[m]'(by omega) = L.getLast hne := by
        rw [List.getLast_eq_getElem]
        congr 1; omega
      have hprefix : ∀ t : Fin m,
          (if h : t.val < L.length then f (L[t.val]'h) else 1) =
          if h : t.val < (L.dropLast).length then f ((L.dropLast)[t.val]'h) else 1 := by
        intro t
        have ht1 : t.val < L.length := by omega
        have ht2 : t.val < (L.dropLast).length := by omega
        simp only [ht1, ht2, ↓reduceDIte]
        congr 1
        exact (List.getElem_dropLast (xs := L) (i := t.val) ht2).symm
      simp only [Fin.val_last, show m < L.length by omega, ↓reduceDIte, hlast_val,
        Fin.val_castSucc]
      rw [Finset.prod_congr rfl fun t _ ↦ hprefix t, ih L.dropLast hdrop_len.le]
      conv_rhs => rw [hsplit, List.map_append, List.prod_append]
      simp

/-- Padded fixed-depth monomial block encoding: given exact block encodings `U j` of `diag(x j)`
and an exponent vector `e : Fin d → ℕ` with `∑ j, e j ≤ M`, builds an exact block encoding of
`diag(∏ j, (x j i) ^ e j)` with ancilla type `Fin M → ι_a` independent of `e`. -/
private theorem exists_blockEncoding_monomial_padded {d : ℕ} {ι_a ι_s : Type*} [Fintype ι_a]
    [Fintype ι_s] [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a)
    (x : Fin d → ι_s → ℝ) (U : Fin d → Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hU : ∀ j : Fin d, IsExactBlockEncoding a₀ (U j) (sampleDiagMatrix (x j)))
    {M : ℕ} (e : Fin d → ℕ) (he : ∑ j : Fin d, e j ≤ M) :
    ∃ W : Matrix.unitaryGroup ((Fin M → ι_a) × ι_s) ℂ,
      IsExactBlockEncoding (fun _ ↦ a₀) W
        (Matrix.diagonal fun i ↦ ((∏ j : Fin d, (x j i) ^ e j : ℝ) : ℂ)) := by
  let L : List (Fin d) := (List.finRange d).flatMap fun j ↦ List.replicate (e j) j
  have hLlen : L.length = ∑ j : Fin d, e j := by
    rw [list_flatMap_replicate_length, list_finRange_map_sum]
  let Us : Fin M → Matrix.unitaryGroup (ι_a × ι_s) ℂ :=
    fun t ↦ if h : t.val < L.length then U (L[t.val]'h) else 1
  let vs : Fin M → ι_s → ℝ :=
    fun t i ↦ if h : t.val < L.length then x (L[t.val]'h) i else 1
  have hUs : ∀ t : Fin M,
      IsExactBlockEncoding a₀ (Us t) (Matrix.diagonal fun i ↦ (vs t i : ℂ)) := by
    intro t
    dsimp only [Us, vs]
    split_ifs with h
    · simpa [sampleDiagMatrix_eq] using hU (L[t.val]'h)
    · exact isExactBlockEncoding_of_entry_eq fun i j ↦ by
        simp [Matrix.one_apply, Matrix.diagonal_apply]
  obtain ⟨W, hW⟩ := exists_blockEncoding_diag_finProd a₀ M Us vs hUs
  refine ⟨W, ?_⟩
  convert hW using 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    congr 1
    have h1 := fin_prod_list_padded (fun j : Fin d ↦ x j i) L M (by omega)
    have h2 : (L.map fun j : Fin d ↦ x j i).prod = ∏ j : Fin d, (x j i) ^ e j := by
      dsimp only [L]
      rw [list_flatMap_replicate_prod, list_finRange_map_prod]
    exact h2.symm.trans h1.symm
  · simp [hij]

/-! ### Appendix D & Lemma 5 (`lemma: multivariatefunction`, `main.tex:209-212, 404-406`) -/

/-- **Appendix D construction** (`sec: multivariatefunction`, `main.tex:404-406`):
Given exact block encodings `U j` of `diag(x_{j,1}, ..., x_{j,n})` for `j : Fin d` and a `K`-term
multivariate polynomial (`K ≥ 1`) with `|a_k| ≤ 1`, combining Lemma 7 (monomial products),
Lemma 11 (coefficient scaling `a_k`), and Lemma 10 (equal-weight LCU) produces an **exact** block
encoding of `(1 / K) • diag(f(x_i))` with ancilla count depending only on `K`, `maxDeg`, and `ι_a`
(independent of the sample dimension `n`). -/
theorem lemma_multivariatefunction_appendixD {d K : ℕ} (hK : 0 < K)
    {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s] [DecidableEq ι_a] [DecidableEq ι_s]
    (a₀ : ι_a) (x : Fin d → ι_s → ℝ)
    (U : Fin d → Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hU : ∀ j : Fin d, IsExactBlockEncoding a₀ (U j) (sampleDiagMatrix (x j)))
    (terms : Fin K → MultiPolyTerm d) (hcoeff : ∀ k : Fin K, |(terms k).coeff| ≤ 1) :
    let M : ℕ := Finset.univ.sup fun k : Fin K ↦ ∑ j : Fin d, (terms k).exps j
    ∃ V : Matrix.unitaryGroup ((Fin K × (Bool × (Fin M → ι_a))) × ι_s) ℂ,
      IsExactBlockEncoding (⟨0, hK⟩, (false, fun _ ↦ a₀)) V
        (((K : ℝ) : ℂ)⁻¹ • multiPolyDiagMatrix terms x) := by
  intro M
  have hexists : ∀ k : Fin K,
      ∃ Wk : Matrix.unitaryGroup ((Bool × (Fin M → ι_a)) × ι_s) ℂ,
        IsExactBlockEncoding (false, fun _ ↦ a₀) Wk
          (((terms k).coeff : ℂ) •
            Matrix.diagonal fun i ↦ ((∏ j : Fin d, (x j i) ^ (terms k).exps j : ℝ) : ℂ)) := by
    intro k
    have hle : ∑ j : Fin d, (terms k).exps j ≤ M :=
      Finset.le_sup (f := fun k' : Fin K ↦ ∑ j : Fin d, (terms k').exps j) (Finset.mem_univ k)
    obtain ⟨W0, hW0⟩ := exists_blockEncoding_monomial_padded a₀ x U hU (terms k).exps hle
    exact ⟨_, exists_blockEncoding_scale_real hW0 (hcoeff k)⟩
  choose Ws hWs using hexists
  obtain ⟨V, hV⟩ := exists_blockEncoding_lcu_signs hK (false, fun _ ↦ a₀) Ws
    (fun k ↦ ((terms k).coeff : ℂ) •
      Matrix.diagonal fun i ↦ ((∏ j : Fin d, (x j i) ^ (terms k).exps j : ℝ) : ℂ))
    hWs (fun _ ↦ true)
  refine ⟨V, ?_⟩
  convert hV using 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [multiPolyDiagMatrix, evalMultiPoly, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      Matrix.sum_apply, ↓reduceIte, one_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  · simp [multiPolyDiagMatrix, hij]

/-- **Weighted-LCU multivariate polynomial block encoding**: for arbitrary real coefficients
`a_k` with positive `ℓ¹` norm `W = ∑_k |a_k| > 0` (without requiring `|a_k| ≤ 1`), combining
Lemma 7 with weighted Lemma 10 (`exists_blockEncoding_lcu_weighted`) produces an **exact** block
encoding of `(1 / W) • diag(f(x_i))`. -/
theorem lemma_multivariatefunction_weighted {d K : ℕ} (hK : 0 < K)
    {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s] [DecidableEq ι_a] [DecidableEq ι_s]
    (a₀ : ι_a) (x : Fin d → ι_s → ℝ)
    (U : Fin d → Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hU : ∀ j : Fin d, IsExactBlockEncoding a₀ (U j) (sampleDiagMatrix (x j)))
    (terms : Fin K → MultiPolyTerm d) (hW : 0 < multiPolyTotalWeight terms) :
    let M : ℕ := Finset.univ.sup fun k : Fin K ↦ ∑ j : Fin d, (terms k).exps j
    ∃ V : Matrix.unitaryGroup ((Fin K × (Fin M → ι_a)) × ι_s) ℂ,
      IsExactBlockEncoding (⟨0, hK⟩, fun _ ↦ a₀) V
        (((multiPolyTotalWeight terms : ℝ) : ℂ)⁻¹ • multiPolyDiagMatrix terms x) := by
  intro M
  have hexists : ∀ k : Fin K,
      ∃ Wk : Matrix.unitaryGroup ((Fin M → ι_a) × ι_s) ℂ,
        IsExactBlockEncoding (fun _ ↦ a₀) Wk
          (Matrix.diagonal fun i ↦ ((∏ j : Fin d, (x j i) ^ (terms k).exps j : ℝ) : ℂ)) := by
    intro k
    have hle : ∑ j : Fin d, (terms k).exps j ≤ M :=
      Finset.le_sup (f := fun k' : Fin K ↦ ∑ j : Fin d, (terms k').exps j) (Finset.mem_univ k)
    exact exists_blockEncoding_monomial_padded a₀ x U hU (terms k).exps hle
  choose Ws hWs using hexists
  obtain ⟨V, hV⟩ := exists_blockEncoding_lcu_weighted ⟨0, hK⟩ (fun _ ↦ a₀) Ws
    (fun k ↦ Matrix.diagonal fun i ↦ ((∏ j : Fin d, (x j i) ^ (terms k).exps j : ℝ) : ℂ))
    hWs (fun k ↦ (terms k).coeff) hW
  refine ⟨V, ?_⟩
  convert hV using 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [multiPolyDiagMatrix, evalMultiPoly, multiPolyTotalWeight, Matrix.smul_apply,
      Matrix.diagonal_apply_eq, Matrix.sum_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul]
  · simp [multiPolyDiagMatrix, hij]

/-- **Lemma 5** (`lemma: multivariatefunction`, `main.tex:209-212`):
Given exact block encodings `U j` of `diag(x_{j,i})` (`j : Fin d`), a `K`-term polynomial `terms`
satisfying `|f(x_i)| ≤ 1/2` at all sample points and total coefficient weight `W > 1`, combining
`lemma_multivariatefunction_weighted` with uniform singular value amplification (Lemma 12,
`exists_blockEncoding_amplify`) removes the `1 / W` subnormalization to arbitrary precision
`ε ∈ (0, 1/2)` with QSVT degree `O(W log(W / ε))` independent of the sample count `n`. -/
theorem lemma_multivariatefunction_approx {d K : ℕ} (hK : 0 < K)
    {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s] [DecidableEq ι_a] [DecidableEq ι_s]
    (a₀ : ι_a) (x : Fin d → ι_s → ℝ)
    (U : Fin d → Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hU : ∀ j : Fin d, IsExactBlockEncoding a₀ (U j) (sampleDiagMatrix (x j)))
    (terms : Fin K → MultiPolyTerm d)
    (hW : 1 < multiPolyTotalWeight terms)
    (hf_bound : ∀ i : ι_s, |evalMultiPoly terms (fun j ↦ x j i)| ≤ 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let M : ℕ := Finset.univ.sup fun k : Fin K ↦ ∑ j : Fin d, (terms k).exps j
    let W : ℝ := multiPolyTotalWeight terms
    ∃ (deg : ℕ) (Uamp : Matrix.unitaryGroup ((Bool × (Fin K × (Fin M → ι_a))) × ι_s) ℂ),
      deg % 2 = 1 ∧
      (deg : ℝ) ≤ 203 * (W / (1 / 4)) * Real.log (W / ε) ∧
      IsBlockEncoding 1 ε (false, (⟨0, hK⟩, fun _ ↦ a₀)) Uamp (multiPolyDiagMatrix terms x) := by
  intro M W
  have hWpos : 0 < W := lt_trans zero_lt_one hW
  obtain ⟨V, hV⟩ := lemma_multivariatefunction_weighted hK a₀ x U hU terms hWpos
  have hnorm : matOpNorm (multiPolyDiagMatrix terms x) ≤ 1 - 1 / 4 := by
    rw [multiPolyDiagMatrix, matOpNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [hf_bound i]
  have hV' : IsExactBlockEncoding (⟨0, hK⟩, fun _ ↦ a₀) V
      (((W⁻¹ : ℝ) : ℂ) • multiPolyDiagMatrix terms x) := by
    simpa [W, Complex.ofReal_inv] using hV
  exact exists_blockEncoding_amplify (⟨0, hK⟩, fun _ ↦ a₀) hW (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) hε0 hε1 hnorm V hV'

/-! ### Section 3 Jensen Pipeline & Sign Discrepancy (`main.tex:213-217`) -/

/-- Section 3 Jensen average-of-evaluations (`main.tex:213`): combining an exact block encoding of
`multiPolyDiagMatrix terms x` with Lemma 4 (`lemma_detaillambdax`) yields an exact block encoding
of `(∑_i λ_i f(x_i)) (|0⟩⟨0| - |1⟩⟨1|)`. -/
theorem sec3_jensen_avg_eval {d K : ℕ} {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a) (s₀ : ι_s)
    (terms : Fin K → MultiPolyTerm d) (x : Fin d → ι_s → ℝ)
    (lam : ι_s → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i)
    (Uf : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hUf : IsExactBlockEncoding a₀ Uf (multiPolyDiagMatrix terms x))
    (Ulam : Matrix.unitaryGroup ι_s ℂ)
    (hUlam : ∀ i, Ulam.1 i s₀ = (Real.sqrt (lam i) : ℂ)) :
    ∃ W : Matrix.unitaryGroup ((ι_a × ι_s) × Bool) ℂ,
      IsExactBlockEncoding (a₀, s₀) W
        (((∑ i : ι_s, lam i * evalMultiPoly terms (fun j ↦ x j i) : ℝ) : ℂ) •
          Cslib.Quantum.pauliZ) := by
  have hUf' : IsExactBlockEncoding a₀ Uf
      (sampleDiagMatrix fun i ↦ evalMultiPoly terms fun j ↦ x j i) := by
    rwa [sampleDiagMatrix_eq]
  exact ⟨_, lemma_detaillambdax a₀ s₀ (fun i ↦ evalMultiPoly terms (fun j ↦ x j i)) lam hlam_nn
    Uf hUf' Ulam hUlam⟩

/-- Section 3 Jensen evaluation-at-average (`main.tex:215-217`):
Using Lemma 4 on each coordinate `j : Fin d` yields `s_j • pauliZ = diag(s_j, -s_j)` where
`s_j = ∑_i λ_i x_{j,i}`; applying Appendix D (`lemma_multivariatefunction_appendixD`) produces an
exact block encoding of `(1 / K) • diag(f(s), f(-s))`, whose action on `|anc₀⟩ ⊗ |0⟩` extracts the
exact amplitude `(1 / K) f(∑_i λ_i x_i)` on `|anc₀, 0⟩` with orthogonal garbage. -/
theorem sec3_jensen_eval_avg_appendixD {d K : ℕ} (hK : 0 < K)
    {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s] [DecidableEq ι_a] [DecidableEq ι_s]
    (a₀ : ι_a) (s₀ : ι_s)
    (x : Fin d → ι_s → ℝ) (lam : ι_s → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i)
    (U : Fin d → Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hU : ∀ j : Fin d, IsExactBlockEncoding a₀ (U j) (sampleDiagMatrix (x j)))
    (Ulam : Matrix.unitaryGroup ι_s ℂ)
    (hUlam : ∀ i, Ulam.1 i s₀ = (Real.sqrt (lam i) : ℂ))
    (terms : Fin K → MultiPolyTerm d) (hcoeff : ∀ k : Fin K, |(terms k).coeff| ≤ 1) :
    let s : Fin d → ℝ := fun j ↦ ∑ i : ι_s, lam i * x j i
    let M : ℕ := Finset.univ.sup fun k : Fin K ↦ ∑ j : Fin d, (terms k).exps j
    let anc₀ : Fin K × (Bool × (Fin M → ι_a × ι_s)) := (⟨0, hK⟩, (false, fun _ ↦ (a₀, s₀)))
    ∃ (V : Matrix.unitaryGroup ((Fin K × (Bool × (Fin M → ι_a × ι_s))) × Bool) ℂ)
      (garbage : EuclideanSpace ℂ ((Fin K × (Bool × (Fin M → ι_a × ι_s))) × Bool)),
      (∀ b, garbage.ofLp (anc₀, b) = 0) ∧
      Matrix.toEuclideanCLM (n := (Fin K × (Bool × (Fin M → ι_a × ι_s))) × Bool) (𝕜 := ℂ) V.1
        (Cslib.Quantum.ket (anc₀, false)) =
        ((((K : ℝ) : ℂ)⁻¹ * (evalMultiPoly terms s : ℂ)) • Cslib.Quantum.ket (anc₀, false)) +
          garbage ∧
      inner ℂ
        ((((K : ℝ) : ℂ)⁻¹ * (evalMultiPoly terms s : ℂ)) • Cslib.Quantum.ket (anc₀, false))
        garbage = 0 := by
  intro s M anc₀
  let coords : Fin d → Bool → ℝ := fun j b ↦ if b = false then s j else -s j
  let Wj : Fin d → Matrix.unitaryGroup ((ι_a × ι_s) × Bool) ℂ :=
    fun j ↦
      unitaryKronecker
        (unitaryKronecker (1 : Matrix.unitaryGroup ι_a ℂ) (star Ulam) * U j *
          unitaryKronecker (1 : Matrix.unitaryGroup ι_a ℂ) Ulam)
        ⟨Cslib.Quantum.pauliZ, Cslib.Quantum.pauliZ_mem_unitaryGroup⟩
  have hWj : ∀ j : Fin d, IsExactBlockEncoding (a₀, s₀) (Wj j) (sampleDiagMatrix (coords j)) := by
    intro j
    have h4 := lemma_detaillambdax a₀ s₀ (x j) lam hlam_nn (U j) (hU j) Ulam hUlam
    convert h4 using 1
    ext b c
    cases b <;> cases c <;> simp [sampleDiagMatrix_eq, coords, s, Cslib.Quantum.pauliZ_apply]
  obtain ⟨V, hV⟩ := lemma_multivariatefunction_appendixD hK (a₀, s₀) coords Wj hWj terms hcoeff
  obtain ⟨garbage, hgarb0, hact, horth⟩ :=
    isExactBlockEncoding_action_orthogonal hV (Cslib.Quantum.ket false)
  have hinit : (WithLp.toLp 2 fun p : (Fin K × (Bool × (Fin M → ι_a × ι_s))) × Bool ↦
      if p.1 = anc₀ then (Cslib.Quantum.ket false).ofLp p.2 else 0) =
      Cslib.Quantum.ket (anc₀, false) := by
    ext ⟨a, b⟩
    by_cases ha : a = anc₀ <;> by_cases hb : b = false <;>
      simp [Cslib.Quantum.ket_apply, ha, hb]
  have hsig : (WithLp.toLp 2 fun p : (Fin K × (Bool × (Fin M → ι_a × ι_s))) × Bool ↦
      if p.1 = anc₀ then
        ((((K : ℝ) : ℂ)⁻¹ • multiPolyDiagMatrix terms coords) *ᵥ
          (Cslib.Quantum.ket false).ofLp) p.2
      else 0) =
      (((K : ℝ) : ℂ)⁻¹ * (evalMultiPoly terms s : ℂ)) • Cslib.Quantum.ket (anc₀, false) := by
    ext ⟨a, b⟩
    have hcoords0 : (fun j : Fin d ↦ coords j false) = s := by ext j; simp [coords]
    by_cases ha : a = anc₀ <;> by_cases hb : b = false <;>
      simp [Cslib.Quantum.ket_apply, multiPolyDiagMatrix, Matrix.smul_mulVec,
        Matrix.mulVec_diagonal, hcoords0, ha, hb]
  refine ⟨V, garbage, hgarb0, ?_, ?_⟩
  · rwa [hinit, hsig] at hact
  · rwa [hsig] at horth

/-- **Sign discrepancy at `main.tex:217`**: applying Lemma 5 / Appendix D to
`diag(s_j, -s_j)` yields `diag(f(s), f(-s))`, NOT `f(s) • pauliZ = diag(f(s), -f(s))` for non-odd
multivariate polynomials; refuted on the standing convex witness `f(x₁, x₂) = (x₁² + x₂²) / 4` at
`s = (1/2, 0)`. -/
theorem refute_sec3_sign_claim :
    let s : Fin 2 → ℝ := ![1 / 2, 0]
    let coords : Fin 2 → Bool → ℝ := fun j b ↦ if b = false then s j else -s j
    multiPolyDiagMatrix bivariateQuadraticTerms coords ≠
      (evalMultiPoly bivariateQuadraticTerms s : ℂ) • Cslib.Quantum.pauliZ := by
  intro s coords h
  have h11 := congr_fun (congr_fun h true) true
  simp only [multiPolyDiagMatrix, Matrix.diagonal_apply_eq, Matrix.smul_apply,
    Cslib.Quantum.pauliZ_apply, ↓reduceIte, smul_eq_mul, mul_neg, mul_one] at h11
  have hre := congr_arg Complex.re h11
  simp only [Complex.ofReal_re, Complex.neg_re] at hre
  rw [evalMultiPoly_bivariateQuadratic, evalMultiPoly_bivariateQuadratic] at hre
  simp only [coords, s, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hre
  norm_num at hre

/-- Multivariate Jensen's inequality on `mathscr{D} = [-1/2, 1/2]^d` (`main.tex:201`). -/
theorem multivariate_jensen_of_convexOn {d : ℕ} {ι : Type*} [Fintype ι]
    (f : (Fin d → ℝ) → ℝ) (hconv : ConvexOn ℝ (multiDomain d) f)
    (x : ι → Fin d → ℝ) (lam : ι → ℝ)
    (hx : ∀ i, x i ∈ multiDomain d) (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∑ i : ι, lam i = 1) :
    f (∑ i : ι, lam i • x i) ≤ ∑ i : ι, lam i * f (x i) := by
  simpa [smul_eq_mul] using
    hconv.map_sum_le (t := Finset.univ) (fun i _ ↦ hlam0 i) hlam1 (fun i _ ↦ hx i)

end Papers.arxiv_2503_18696
