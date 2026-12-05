module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Llorenç Balada Gaggioli, Didier Henrion,
   Milan Korda, "Global optimization of low-rank polynomials", arXiv:2512.08394,
   https://arxiv.org/abs/2512.08394. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.DenseLasserre
public import PaperLib.Optimization.SumOfSquares.CorrelativeSparseHierarchy

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Low-Rank Polynomials, Recursive Lifting, and the LRPOP Hierarchy

This module formalizes the foundational definitions and basic properties of the Low-Rank
Polynomial Optimization (LRPOP) hierarchy from *Global optimization of low-rank polynomials*
(`arXiv:2512.08394`, Sections 1 and 3):

1. **Canonical polyadic (CP) low-rank polynomials**: embedding univariate polynomials into
   `MvPolynomial (Fin n) ℝ`, rank-one separable products `cpTerm`, rank-`r` CP decompositions
   `cpPoly r n fFactors`, and evaluation formulas.
2. **Recursive lifting variables and equality constraints**: the lifted variable index type
   `LiftedVar r n = Fin n ⊕ (Fin r × Fin n)` representing `(x_1, …, x_n)` and auxiliary
   variables `(t_{1,1}, …, t_{r,n})`, the recursive lifting polynomials `lrLiftEq`, the lifted
   objective `lrLiftedObj`, the lifted feasible locus `liftedFeasible`, the canonical lifting map
   `liftPoint`, and equivalence of the lifted POP optimal value with the original POP optimal
   value `popOptVal (cpPoly r n fFactors) g`.
3. **LRPOP primal moment `(P^{LR}_k)` and dual SOS `(D^{LR}_k)` relaxations**:
   `IsLRMomentFeasible`, `lrMomentVal`, `IsLRSOSFeasible`, and `lrSOSVal`, together with weak
   duality (`lrSOS_le_lrMoment`, `lrSOSVal_le_lrMomentVal`, `lrSOSVal_le_popOptVal`,
   `lrMomentVal_le_popOptVal`) and relaxation-order monotonicity.

## Main declarations

- `Papers.«arxiv-2512.08394».univarLift`, `Papers.«arxiv-2512.08394».cpTerm`,
  `Papers.«arxiv-2512.08394».cpPoly`, `Papers.«arxiv-2512.08394».HasCPRankLe`.
- `Papers.«arxiv-2512.08394».LiftedVar`, `Papers.«arxiv-2512.08394».xVar`,
  `Papers.«arxiv-2512.08394».tVar`, `Papers.«arxiv-2512.08394».liftXPoly`,
  `Papers.«arxiv-2512.08394».lrLiftEq`, `Papers.«arxiv-2512.08394».lrLiftedObj`,
  `Papers.«arxiv-2512.08394».liftedFeasible`, `Papers.«arxiv-2512.08394».liftPoint`,
  `Papers.«arxiv-2512.08394».mem_liftedFeasible_iff`,
  `Papers.«arxiv-2512.08394».liftedOptVal`,
  `Papers.«arxiv-2512.08394».liftedOptVal_eq_popOptVal`.
- `Papers.«arxiv-2512.08394».IsLRMomentFeasible`, `Papers.«arxiv-2512.08394».lrMomentVal`,
  `Papers.«arxiv-2512.08394».IsLRSOSFeasible`, `Papers.«arxiv-2512.08394».lrSOSVal`,
  `Papers.«arxiv-2512.08394».lrSOSVal_le_lrMomentVal`,
  `Papers.«arxiv-2512.08394».lrSOSVal_le_popOptVal`,
  `Papers.«arxiv-2512.08394».lrMomentVal_le_popOptVal`.

## Source correspondence

Corresponds to `Full_draft.tex` (`arXiv:2512.08394`):
- Section 1 (`lines 106–113`): `univarLift`, `cpTerm`, `cpPoly`, `HasCPRankLe`.
- Section 3 (`\label{eq:lrpop-pop}`, `lines 261–270`): `LiftedVar`, `xVar`, `tVar`, `liftXPoly`,
  `lrLiftEq`, `lrLiftedObj`, `liftedFeasible`, `liftPoint`, `mem_liftedFeasible_iff`,
  `liftedOptVal`, `liftedOptVal_eq_popOptVal`.
- Section 3 (`\label{eq:lrmom-sdp}`, `\label{eq:lrpop-sdp}`, `lines 423–450`):
  `IsLRMomentFeasible`, `lrMomentVal`, `IsLRSOSFeasible`, `lrSOSVal`,
  `lrSOSVal_le_lrMomentVal`, `lrSOSVal_le_popOptVal`, `lrMomentVal_le_popOptVal`
  (formalized with `≤ 2 * k` equality-multiplier degree matching Section 3.5 `line 618` rather than
  strict `< 2 * k` in Equations 16–17, which agrees asymptotically as `k → ∞`).
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares

namespace Papers.arxiv_2512_08394

/-! ### Low-Rank (Canonical Polyadic) Polynomials -/

section LowRankPoly

/-- Embed a univariate real polynomial `p : Polynomial ℝ` into `MvPolynomial σ ℝ` as a polynomial in
variable `i : σ`. -/
noncomputable def univarLift {σ : Type*} (i : σ) (p : Polynomial ℝ) : MvPolynomial σ ℝ :=
  Polynomial.aeval (X i) p

/-- Definitional formula for `univarLift`. -/
theorem univarLift_def {σ : Type*} (i : σ) (p : Polynomial ℝ) :
    univarLift i p = Polynomial.aeval (X i) p := rfl

/-- Evaluating `univarLift i p` at `x : σ → ℝ` equals univariate evaluation `p.eval (x i)`. -/
@[simp, grind =] theorem eval_univarLift {σ : Type*} (i : σ) (p : Polynomial ℝ) (x : σ → ℝ) :
    eval x (univarLift i p) = p.eval (x i) := by
  rw [univarLift_def]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

/-- The total degree of `univarLift i p` is at most `p.natDegree`. -/
theorem totalDegree_univarLift_le {σ : Type*} (i : σ) (p : Polynomial ℝ) :
    (univarLift i p).totalDegree ≤ p.natDegree := by
  rw [univarLift_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hs
  obtain ⟨k, hk, hsk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hle : s.sum (fun _ e => e) ≤
      (MvPolynomial.C (p.coeff k) * MvPolynomial.X i ^ k).totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hsk)
  refine hle.trans ((MvPolynomial.totalDegree_mul _ _).trans ?_)
  rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]
  exact Polynomial.le_natDegree_of_mem_supp k hk

/-- A rank-one separable polynomial `∏ i : Fin n, fFactors i (x_i)` in `n` variables. -/
noncomputable def cpTerm (n : ℕ) (fFactors : Fin n → Polynomial ℝ) : MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n, univarLift i (fFactors i)

/-- Definitional formula for `cpTerm`. -/
theorem cpTerm_def (n : ℕ) (fFactors : Fin n → Polynomial ℝ) :
    cpTerm n fFactors = ∏ i : Fin n, univarLift i (fFactors i) := rfl

/-- Evaluating `cpTerm n fFactors` at `x : Fin n → ℝ` yields `∏ i, (fFactors i).eval (x i)`. -/
@[simp, grind =] theorem eval_cpTerm (n : ℕ) (fFactors : Fin n → Polynomial ℝ) (x : Fin n → ℝ) :
    eval x (cpTerm n fFactors) = ∏ i : Fin n, (fFactors i).eval (x i) := by
  simp [cpTerm_def, map_prod]

/-- A rank-`r` canonical polyadic (CP) polynomial `∑ l : Fin r, ∏ i : Fin n, fFactors l i (x_i)`. -/
noncomputable def cpPoly (r n : ℕ) (fFactors : Fin r → Fin n → Polynomial ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ l : Fin r, cpTerm n (fFactors l)

/-- Definitional formula for `cpPoly`. -/
theorem cpPoly_def (r n : ℕ) (fFactors : Fin r → Fin n → Polynomial ℝ) :
    cpPoly r n fFactors = ∑ l : Fin r, cpTerm n (fFactors l) := rfl

/-- Evaluating `cpPoly r n fFactors` at `x : Fin n → ℝ` yields
`∑ l : Fin r, ∏ i : Fin n, (fFactors l i).eval (x i)`. -/
@[simp, grind =] theorem eval_cpPoly (r n : ℕ) (fFactors : Fin r → Fin n → Polynomial ℝ)
    (x : Fin n → ℝ) :
    eval x (cpPoly r n fFactors) = ∑ l : Fin r, ∏ i : Fin n, (fFactors l i).eval (x i) := by
  simp [cpPoly_def]

/-- Predicate asserting that `f : MvPolynomial (Fin n) ℝ` admits a canonical polyadic decomposition
of rank at most `r`. -/
def HasCPRankLe (r n : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ fFactors : Fin r → Fin n → Polynomial ℝ, f = cpPoly r n fFactors

/-- Definitional formula for `HasCPRankLe`. -/
theorem hasCPRankLe_def (r n : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    HasCPRankLe r n f = (∃ fFactors : Fin r → Fin n → Polynomial ℝ, f = cpPoly r n fFactors) := rfl

/-- Characterization of `HasCPRankLe`. -/
@[simp, grind =] theorem hasCPRankLe_iff {r n : ℕ} {f : MvPolynomial (Fin n) ℝ} :
    HasCPRankLe r n f ↔ ∃ fFactors : Fin r → Fin n → Polynomial ℝ, f = cpPoly r n fFactors :=
  Iff.rfl

/-- Predicate asserting that `f : MvPolynomial (Fin n) ℝ` is separable (rank-one,
`Full_draft.tex:114`). -/
def IsSeparablePoly (n : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ fFactors : Fin n → Polynomial ℝ, f = cpTerm n fFactors

/-- Definitional formula for `IsSeparablePoly`. -/
theorem isSeparablePoly_def (n : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    IsSeparablePoly n f = (∃ fFactors : Fin n → Polynomial ℝ, f = cpTerm n fFactors) := rfl

/-- Every `cpTerm n fFactors` satisfies `IsSeparablePoly n`. -/
theorem isSeparablePoly_cpTerm (n : ℕ) (fFactors : Fin n → Polynomial ℝ) :
    IsSeparablePoly n (cpTerm n fFactors) :=
  ⟨fFactors, rfl⟩

/-- `IsSeparablePoly n f` is equivalent to `HasCPRankLe 1 n f`. -/
theorem isSeparablePoly_iff_hasCPRankLe_one {n : ℕ} {f : MvPolynomial (Fin n) ℝ} :
    IsSeparablePoly n f ↔ HasCPRankLe 1 n f := by
  constructor
  · rintro ⟨fFactors, rfl⟩
    refine ⟨fun _ ↦ fFactors, ?_⟩
    simp [cpPoly_def]
  · rintro ⟨fFactors, rfl⟩
    refine ⟨fFactors 0, ?_⟩
    simp [cpPoly_def]

/-- Every `cpPoly r n fFactors` satisfies `HasCPRankLe r n`. -/
theorem hasCPRankLe_cpPoly (r n : ℕ) (fFactors : Fin r → Fin n → Polynomial ℝ) :
    HasCPRankLe r n (cpPoly r n fFactors) :=
  ⟨fFactors, rfl⟩

/-- Total degree of a rank-one product `cpTerm n fFactors` when each factor has degree `≤ d`. -/
theorem totalDegree_cpTerm_le {n d : ℕ} {fFactors : Fin n → Polynomial ℝ}
    (hdeg : ∀ i : Fin n, (fFactors i).natDegree ≤ d) :
    (cpTerm n fFactors).totalDegree ≤ n * d := by
  rw [cpTerm_def]
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
  calc ∑ i : Fin n, (univarLift i (fFactors i)).totalDegree
      ≤ ∑ _ : Fin n, d :=
        Finset.sum_le_sum fun i _ ↦ (totalDegree_univarLift_le i (fFactors i)).trans (hdeg i)
    _ = n * d := by simp

/-- Total degree of `cpPoly r n fFactors` is at most `n * d` when each univariate factor has
degree at most `d` (`Full_draft.tex:641, 860`). -/
theorem totalDegree_cpPoly_le {r n d : ℕ} {fFactors : Fin r → Fin n → Polynomial ℝ}
    (hdeg : ∀ l i, (fFactors l i).natDegree ≤ d) :
    (cpPoly r n fFactors).totalDegree ≤ n * d := by
  rw [cpPoly_def]
  exact (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans
    (Finset.sup_le fun l _ ↦ totalDegree_cpTerm_le (hdeg l))

/-- Zero polynomial has CP rank at most `0`. -/
theorem hasCPRankLe_zero (n : ℕ) : HasCPRankLe 0 n 0 :=
  ⟨Fin.elim0, by simp [cpPoly_def]⟩

/-- Subadditivity of CP rank bounds under polynomial addition. -/
theorem hasCPRankLe_add {r₁ r₂ n : ℕ} {f₁ f₂ : MvPolynomial (Fin n) ℝ}
    (h₁ : HasCPRankLe r₁ n f₁) (h₂ : HasCPRankLe r₂ n f₂) :
    HasCPRankLe (r₁ + r₂) n (f₁ + f₂) := by
  obtain ⟨F₁, rfl⟩ := h₁
  obtain ⟨F₂, rfl⟩ := h₂
  refine ⟨Fin.addCases F₁ F₂, ?_⟩
  rw [cpPoly_def, cpPoly_def, cpPoly_def, Fin.sum_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right]

/-- Monotonicity of `HasCPRankLe` in `r` when `0 < n`. -/
theorem hasCPRankLe_mono {r₁ r₂ n : ℕ} (hn : 0 < n) (hr : r₁ ≤ r₂)
    {f : MvPolynomial (Fin n) ℝ} (hf : HasCPRankLe r₁ n f) :
    HasCPRankLe r₂ n f := by
  have hzero_pad : HasCPRankLe (r₂ - r₁) n 0 := by
    refine ⟨fun _ _ ↦ 0, ?_⟩
    have hterm0 : cpTerm n (fun _ : Fin n ↦ (0 : Polynomial ℝ)) = 0 := by
      rw [cpTerm_def]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp [univarLift_def])
    simp [cpPoly_def, hterm0]
  have hsum := hasCPRankLe_add hf hzero_pad
  rwa [add_zero, Nat.add_sub_of_le hr] at hsum

/-- Every monomial in `n ≥ 1` variables is separable (`IsSeparablePoly`). -/
theorem isSeparablePoly_monomial {n : ℕ} (hn : 0 < n) (s : Fin n →₀ ℕ) (c : ℝ) :
    IsSeparablePoly n (monomial s c) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let F : Fin n → Polynomial ℝ := fun i ↦
    if i = i₀ then Polynomial.C c * Polynomial.X ^ s i else Polynomial.X ^ s i
  refine ⟨F, ?_⟩
  rw [MvPolynomial.monomial_eq,
    Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun i _ ↦ pow_zero (X i)),
    ← Finset.mul_prod_erase Finset.univ (fun i : Fin n ↦ X i ^ s i) (Finset.mem_univ i₀),
    cpTerm_def,
    ← Finset.mul_prod_erase Finset.univ (fun i : Fin n ↦ univarLift i (F i)) (Finset.mem_univ i₀)]
  have h0 : univarLift i₀ (F i₀) = C c * X i₀ ^ s i₀ := by
    simp [F, univarLift_def]
  have hrest : ∏ x ∈ Finset.univ.erase i₀, univarLift x (F x) =
      ∏ x ∈ Finset.univ.erase i₀, X x ^ s x := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    simp [F, hne, univarLift_def]
  rw [h0, hrest, mul_assoc]

/-- **Existence of Finite CP Decomposition (`Full_draft.tex:261`)**: every polynomial in `n ≥ 1`
variables admits a canonical polyadic decomposition of some finite rank `r`. -/
theorem exists_hasCPRankLe {n : ℕ} (hn : 0 < n) (f : MvPolynomial (Fin n) ℝ) :
    ∃ r : ℕ, HasCPRankLe r n f := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    exact ⟨1, isSeparablePoly_iff_hasCPRankLe_one.mp (isSeparablePoly_monomial hn s c)⟩
  | add p q hp hq =>
    obtain ⟨r₁, hr₁⟩ := hp
    obtain ⟨r₂, hr₂⟩ := hq
    exact ⟨r₁ + r₂, hasCPRankLe_add hr₁ hr₂⟩

/-- **Canonical Polyadic (Tensor) Rank (`Full_draft.tex:114`)**: the smallest `r : ℕ` for which
`f : MvPolynomial (Fin n) ℝ` (`0 < n`) admits a rank-`r` CP decomposition. -/
noncomputable def cpRank {n : ℕ} (hn : 0 < n) (f : MvPolynomial (Fin n) ℝ) : ℕ := by
  classical
  exact Nat.find (exists_hasCPRankLe hn f)

/-- `f` admits a CP decomposition of rank `cpRank hn f`. -/
theorem hasCPRankLe_cpRank {n : ℕ} (hn : 0 < n) (f : MvPolynomial (Fin n) ℝ) :
    HasCPRankLe (cpRank hn f) n f := by
  classical
  dsimp only [cpRank]
  exact Nat.find_spec (exists_hasCPRankLe hn f)

/-- Minimality of `cpRank`: whenever `HasCPRankLe r n f`, we have `cpRank hn f ≤ r`. -/
theorem cpRank_le_of_hasCPRankLe {r n : ℕ} (hn : 0 < n) {f : MvPolynomial (Fin n) ℝ}
    (hf : HasCPRankLe r n f) :
    cpRank hn f ≤ r := by
  classical
  dsimp only [cpRank]
  exact Nat.find_min' (exists_hasCPRankLe hn f) hf

/-- Non-separability witness: `X 0 + X 1` in `2` variables does not have CP rank `≤ 1`. -/
theorem not_hasCPRankLe_one_X_zero_add_X_one :
    ¬ HasCPRankLe 1 2 (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) := by
  intro h
  obtain ⟨F, hF⟩ := isSeparablePoly_iff_hasCPRankLe_one.mpr h
  have h00 := congrArg (eval (![0, 0] : Fin 2 → ℝ)) hF
  have h10 := congrArg (eval (![1, 0] : Fin 2 → ℝ)) hF
  have h01 := congrArg (eval (![0, 1] : Fin 2 → ℝ)) hF
  simp only [map_add, eval_X, eval_cpTerm, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_zero] at h00 h10 h01
  rcases mul_eq_zero.mp h00.symm with hp0 | hq0
  · rw [hp0] at h01
    norm_num at h01
  · rw [hq0] at h10
    norm_num at h10

/-- Exact tensor-rank witness: `cpRank (X 0 + X 1) = 2` in `MvPolynomial (Fin 2) ℝ`. -/
theorem cpRank_X_zero_add_X_one :
    cpRank (by decide : 0 < 2) (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) = 2 := by
  have hle : cpRank (by decide : 0 < 2) (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) ≤ 2 := by
    refine cpRank_le_of_hasCPRankLe (by decide) (hasCPRankLe_add (r₁ := 1) (r₂ := 1) ?_ ?_)
    · exact isSeparablePoly_iff_hasCPRankLe_one.mp
        ⟨![Polynomial.X, 1], by simp [cpTerm_def, Fin.prod_univ_two, univarLift_def]⟩
    · exact isSeparablePoly_iff_hasCPRankLe_one.mp
        ⟨![1, Polynomial.X], by simp [cpTerm_def, Fin.prod_univ_two, univarLift_def]⟩
  have hnot1 : ¬ cpRank (by decide : 0 < 2) (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) ≤ 1 := by
    intro hle1
    exact not_hasCPRankLe_one_X_zero_add_X_one
      (hasCPRankLe_mono (by decide) hle1 (hasCPRankLe_cpRank (by decide) _))
  omega

end LowRankPoly

/-! ### Recursive Lifting Variables, Equality Constraints, and Lifted POP -/

section LiftedPOP

/-- Variable index type `Fin n ⊕ (Fin r × Fin n)` for the lifted polynomial optimization problem,
comprising the `n` original decision variables `x_i` (`Sum.inl i`) and the `r * n` auxiliary
lifting variables `t_{l,i}` (`Sum.inr (l, i)`). -/
abbrev LiftedVar (r n : ℕ) : Type := Fin n ⊕ (Fin r × Fin n)

/-- Original decision variable `x_i` in `LiftedVar r n`. -/
abbrev xVar {r n : ℕ} (i : Fin n) : LiftedVar r n := Sum.inl i

/-- Auxiliary lifting variable `t_{l, i}` in `LiftedVar r n`. -/
abbrev tVar {r n : ℕ} (l : Fin r) (i : Fin n) : LiftedVar r n := Sum.inr (l, i)

/-- Canonical `ℝ`-algebra embedding of `MvPolynomial (Fin n) ℝ` into the lifted polynomial ring
`MvPolynomial (LiftedVar r n) ℝ` via `x_i ↦ xVar i`. -/
noncomputable def liftXPoly {r n : ℕ} :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (LiftedVar r n) ℝ :=
  MvPolynomial.rename xVar

/-- Definitional formula for `liftXPoly`. -/
theorem liftXPoly_def {r n : ℕ} :
    (liftXPoly : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (LiftedVar r n) ℝ) =
      MvPolynomial.rename xVar := rfl

/-- Evaluating `liftXPoly p` at `z : LiftedVar r n → ℝ` equals `eval (z ∘ xVar) p`. -/
@[simp, grind =] theorem eval_liftXPoly {r n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (z : LiftedVar r n → ℝ) :
    eval z (liftXPoly p) = eval (fun i : Fin n ↦ z (xVar i)) p := by
  rw [liftXPoly_def, MvPolynomial.eval_rename]
  rfl

/-- Total degree of `liftXPoly p` equals `p.totalDegree`. -/
@[simp] theorem totalDegree_liftXPoly {r n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (liftXPoly (r := r) p).totalDegree = p.totalDegree := by
  classical
  refine le_antisymm (MvPolynomial.totalDegree_rename_le xVar p) (Finset.sup_le fun s hs ↦ ?_)
  have hs' : s.mapDomain xVar ∈ (liftXPoly (r := r) p).support := by
    rw [mem_support_iff, liftXPoly_def,
      MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
    exact mem_support_iff.mp hs
  exact (Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).symm.trans_le
    (MvPolynomial.le_totalDegree hs')

/-- Recursive lifting equality polynomial `h_{l, i}(x, t)` for rank component `l : Fin r` and
variable index `i : Fin n`:
- `h_{l, 0} = t_{l, 0} - f_{l, 0}(x_0)`,
- `h_{l, k + 1} = t_{l, k + 1} - t_{l, k} * f_{l, k + 1}(x_{k + 1})`. -/
noncomputable def lrLiftEq {r n : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (l : Fin r) (i : Fin n) : MvPolynomial (LiftedVar r n) ℝ :=
  match i with
  | ⟨0, hi⟩ => X (tVar l ⟨0, hi⟩) - univarLift (xVar ⟨0, hi⟩) (fFactors l ⟨0, hi⟩)
  | ⟨k + 1, hi⟩ =>
    X (tVar l ⟨k + 1, hi⟩) -
      X (tVar l ⟨k, Nat.lt_of_succ_lt hi⟩) * univarLift (xVar ⟨k + 1, hi⟩) (fFactors l ⟨k + 1, hi⟩)

/-- Definitional formula for `lrLiftEq` at `i = ⟨0, hi⟩`. -/
theorem lrLiftEq_zero {r n : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (l : Fin r) (hi : 0 < n) :
    lrLiftEq fFactors l ⟨0, hi⟩ =
      X (tVar l ⟨0, hi⟩) - univarLift (xVar ⟨0, hi⟩) (fFactors l ⟨0, hi⟩) := rfl

/-- Definitional formula for `lrLiftEq` at `i = ⟨k + 1, hi⟩`. -/
theorem lrLiftEq_succ {r n : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (l : Fin r) (k : ℕ) (hi : k + 1 < n) :
    lrLiftEq fFactors l ⟨k + 1, hi⟩ =
      X (tVar l ⟨k + 1, hi⟩) -
        X (tVar l ⟨k, Nat.lt_of_succ_lt hi⟩) *
          univarLift (xVar ⟨k + 1, hi⟩) (fFactors l ⟨k + 1, hi⟩) := rfl

/-- Evaluation formula for `lrLiftEq` at `i = ⟨0, hi⟩`. -/
@[simp] theorem eval_lrLiftEq_zero {r n : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (l : Fin r) (hi : 0 < n) (z : LiftedVar r n → ℝ) :
    eval z (lrLiftEq fFactors l ⟨0, hi⟩) =
      z (tVar l ⟨0, hi⟩) - (fFactors l ⟨0, hi⟩).eval (z (xVar ⟨0, hi⟩)) := by
  simp [lrLiftEq]

/-- Evaluation formula for `lrLiftEq` at `i = ⟨k + 1, hi⟩`. -/
@[simp] theorem eval_lrLiftEq_succ {r n : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (l : Fin r) (k : ℕ) (hi : k + 1 < n) (z : LiftedVar r n → ℝ) :
    eval z (lrLiftEq fFactors l ⟨k + 1, hi⟩) =
      z (tVar l ⟨k + 1, hi⟩) -
        z (tVar l ⟨k, Nat.lt_of_succ_lt hi⟩) *
          (fFactors l ⟨k + 1, hi⟩).eval (z (xVar ⟨k + 1, hi⟩)) := by
  simp [lrLiftEq]

/-- Total degree bound on `lrLiftEq fFactors l i` when `(fFactors l i).natDegree ≤ d` and `1 ≤ d`:
each lifting polynomial has total degree at most `d + 1`. -/
theorem totalDegree_lrLiftEq_le {r n d : ℕ} (hd : 1 ≤ d)
    {fFactors : Fin r → Fin n → Polynomial ℝ} (hdeg : ∀ l i, (fFactors l i).natDegree ≤ d)
    (l : Fin r) (i : Fin n) :
    (lrLiftEq fFactors l i).totalDegree ≤ d + 1 := by
  rcases i with ⟨_ | k, hi⟩
  · dsimp only [lrLiftEq]
    rw [sub_eq_add_neg, show -(univarLift (xVar ⟨0, hi⟩) (fFactors l ⟨0, hi⟩)) =
      (-1 : ℝ) • univarLift (xVar ⟨0, hi⟩) (fFactors l ⟨0, hi⟩) by simp]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]
      omega
    · have h0 := hdeg l ⟨0, hi⟩
      exact (MvPolynomial.totalDegree_smul_le _ _).trans
        ((totalDegree_univarLift_le _ _).trans (by omega))
  · dsimp only [lrLiftEq]
    rw [sub_eq_add_neg, show -(X (tVar l ⟨k, Nat.lt_of_succ_lt hi⟩) *
      univarLift (xVar ⟨k + 1, hi⟩) (fFactors l ⟨k + 1, hi⟩)) =
      (-1 : ℝ) • (X (tVar l ⟨k, Nat.lt_of_succ_lt hi⟩) *
        univarLift (xVar ⟨k + 1, hi⟩) (fFactors l ⟨k + 1, hi⟩)) by simp]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]
      omega
    · refine (MvPolynomial.totalDegree_smul_le _ _).trans
        ((MvPolynomial.totalDegree_mul _ _).trans ?_)
      rw [MvPolynomial.totalDegree_X]
      have := totalDegree_univarLift_le (xVar (r := r) ⟨k + 1, hi⟩) (fFactors l ⟨k + 1, hi⟩)
      have := hdeg l ⟨k + 1, hi⟩
      omega

/-- The lifted objective polynomial `∑ l : Fin r, t_{l, n - 1}` for `n ≥ 1` (and `C r` for
`n = 0`, matching the empty product `∏ i : Fin 0, f_{l, i}(x_i) = 1`). -/
noncomputable def lrLiftedObj (r n : ℕ) : MvPolynomial (LiftedVar r n) ℝ :=
  if hn : 0 < n then ∑ l : Fin r, X (tVar l ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) else C (r : ℝ)

/-- Definitional formula for `lrLiftedObj` when `0 < n`. -/
theorem lrLiftedObj_of_pos {r n : ℕ} (hn : 0 < n) :
    lrLiftedObj r n = ∑ l : Fin r, X (tVar l ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  simp [lrLiftedObj, hn]

/-- The lifted semialgebraic feasible set
`K' = {(x, t) ∈ ℝ^n × ℝ^{rn} | g_j(x) ≥ 0, h_{l, i}(x, t) = 0}`. -/
def liftedFeasible {r n m : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : Set (LiftedVar r n → ℝ) :=
  {z : LiftedVar r n → ℝ |
    (fun i : Fin n ↦ z (xVar i)) ∈ popFeasible g ∧
      ∀ (l : Fin r) (i : Fin n), eval z (lrLiftEq fFactors l i) = 0}

/-- Definitional formula for `liftedFeasible`. -/
theorem liftedFeasible_def {r n m : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    liftedFeasible fFactors g =
      {z : LiftedVar r n → ℝ |
        (fun i : Fin n ↦ z (xVar i)) ∈ popFeasible g ∧
          ∀ (l : Fin r) (i : Fin n), eval z (lrLiftEq fFactors l i) = 0} := rfl

/-- Canonical lifting of a point `x : Fin n → ℝ` to `LiftedVar r n → ℝ` setting
`t_{l, i} = ∏_{k ≤ i} f_{l, k}(x_k)`. -/
noncomputable def liftPoint {r n : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (x : Fin n → ℝ) : LiftedVar r n → ℝ
  | Sum.inl i => x i
  | Sum.inr (l, i) => ∏ k ∈ Finset.univ.filter (· ≤ i), (fFactors l k).eval (x k)

@[simp] theorem liftPoint_xVar {r n : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    liftPoint fFactors x (xVar i) = x i := rfl

private lemma finset_filter_le_zero {n : ℕ} (hi : 0 < n) :
    (Finset.univ.filter fun k : Fin n ↦ k ≤ ⟨0, hi⟩) = {⟨0, hi⟩} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
    Fin.le_iff_val_le_val]
  omega

private lemma finset_filter_le_succ {n k : ℕ} (hi : k + 1 < n) :
    (Finset.univ.filter fun j : Fin n ↦ j ≤ ⟨k + 1, hi⟩) =
      insert ⟨k + 1, hi⟩ (Finset.univ.filter fun j : Fin n ↦ j ≤ ⟨k, Nat.lt_of_succ_lt hi⟩) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
    Fin.le_iff_val_le_val]
  omega

private lemma finset_filter_le_last {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter fun j : Fin n ↦ j ≤ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) = Finset.univ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact Nat.le_sub_one_of_lt j.2

/-- Every point `z : LiftedVar r n → ℝ` satisfying the recursive lifting equations
`eval z (lrLiftEq fFactors l i) = 0` is uniquely determined on `tVar l i` by `z ∘ xVar` via
`liftPoint`. -/
theorem eq_liftPoint_of_forall_eval_lrLiftEq {r n : ℕ}
    {fFactors : Fin r → Fin n → Polynomial ℝ} {z : LiftedVar r n → ℝ}
    (hh : ∀ (l : Fin r) (i : Fin n), eval z (lrLiftEq fFactors l i) = 0) :
    z = liftPoint fFactors (fun i : Fin n ↦ z (xVar i)) := by
  ext v
  rcases v with i | ⟨l, ⟨k, hi⟩⟩
  · rfl
  · induction k with
    | zero =>
      have h0 := hh l ⟨0, hi⟩
      rw [eval_lrLiftEq_zero, sub_eq_zero] at h0
      simp only [liftPoint, finset_filter_le_zero hi, Finset.prod_singleton]
      exact h0
    | succ k ih =>
      have hk := hh l ⟨k + 1, hi⟩
      rw [eval_lrLiftEq_succ, sub_eq_zero] at hk
      have hnotMem : (⟨k + 1, hi⟩ : Fin n) ∉
          Finset.univ.filter fun j : Fin n ↦ j ≤ ⟨k, Nat.lt_of_succ_lt hi⟩ := by
        simp
      simp only [liftPoint, finset_filter_le_succ hi, Finset.prod_insert hnotMem]
      rw [hk, ih (Nat.lt_of_succ_lt hi), mul_comm]
      rfl

/-- `liftPoint fFactors x` satisfies every recursive lifting equation `lrLiftEq fFactors l i`. -/
theorem eval_lrLiftEq_liftPoint {r n : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (x : Fin n → ℝ) (l : Fin r) (i : Fin n) :
    eval (liftPoint fFactors x) (lrLiftEq fFactors l i) = 0 := by
  rcases i with ⟨_ | k, hi⟩
  · rw [eval_lrLiftEq_zero, sub_eq_zero]
    simp [liftPoint, finset_filter_le_zero hi]
  · rw [eval_lrLiftEq_succ, sub_eq_zero]
    have hnotMem : (⟨k + 1, hi⟩ : Fin n) ∉
        Finset.univ.filter fun j : Fin n ↦ j ≤ ⟨k, Nat.lt_of_succ_lt hi⟩ := by
      simp
    simp only [liftPoint, finset_filter_le_succ hi, Finset.prod_insert hnotMem]
    ring

/-- Characterization of membership in `liftedFeasible fFactors g`. -/
@[simp, grind =] theorem mem_liftedFeasible_iff {r n m : ℕ}
    {fFactors : Fin r → Fin n → Polynomial ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {z : LiftedVar r n → ℝ} :
    z ∈ liftedFeasible fFactors g ↔
      (fun i : Fin n ↦ z (xVar i)) ∈ popFeasible g ∧
        z = liftPoint fFactors (fun i : Fin n ↦ z (xVar i)) := by
  refine ⟨fun ⟨hg, hh⟩ ↦ ⟨hg, eq_liftPoint_of_forall_eval_lrLiftEq hh⟩, fun ⟨hg, hz⟩ ↦ ⟨hg, ?_⟩⟩
  rw [hz]
  exact eval_lrLiftEq_liftPoint fFactors _

/-- For `x ∈ popFeasible g`, `liftPoint fFactors x` belongs to `liftedFeasible fFactors g`. -/
theorem liftPoint_mem_liftedFeasible {r n m : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    {g : Fin m → MvPolynomial (Fin n) ℝ} {x : Fin n → ℝ} (hx : x ∈ popFeasible g) :
    liftPoint fFactors x ∈ liftedFeasible fFactors g :=
  mem_liftedFeasible_iff.mpr ⟨hx, rfl⟩

/-- Evaluating `lrLiftedObj r n` at `liftPoint fFactors x` equals `eval x (cpPoly r n fFactors)`. -/
@[simp] theorem eval_lrLiftedObj_liftPoint {r n : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (x : Fin n → ℝ) :
    eval (liftPoint fFactors x) (lrLiftedObj r n) = eval x (cpPoly r n fFactors) := by
  dsimp only [lrLiftedObj]
  split_ifs with hn
  · simp [map_sum, liftPoint, finset_filter_le_last hn]
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    simp

/-- Evaluating `lrLiftedObj r n` at any lifted feasible point `z ∈ liftedFeasible fFactors g` equals
`eval (z ∘ xVar) (cpPoly r n fFactors)`. -/
theorem eval_lrLiftedObj_of_mem_liftedFeasible {r n m : ℕ}
    {fFactors : Fin r → Fin n → Polynomial ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {z : LiftedVar r n → ℝ} (hz : z ∈ liftedFeasible fFactors g) :
    eval z (lrLiftedObj r n) = eval (fun i : Fin n ↦ z (xVar i)) (cpPoly r n fFactors) := by
  conv_lhs => rw [(mem_liftedFeasible_iff.mp hz).2]
  exact eval_lrLiftedObj_liftPoint fFactors _

/-- Optimal value of the lifted polynomial optimization problem over `liftedFeasible fFactors g`. -/
noncomputable def liftedOptVal {r n m : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : ℝ :=
  sInf ((fun z ↦ eval z (lrLiftedObj r n)) '' liftedFeasible fFactors g)

/-- Definitional formula for `liftedOptVal`. -/
theorem liftedOptVal_def {r n m : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    liftedOptVal fFactors g =
      sInf ((fun z ↦ eval z (lrLiftedObj r n)) '' liftedFeasible fFactors g) := rfl

/-- The lifted POP optimal value equals the original POP optimal value
`popOptVal (cpPoly r n fFactors) g`. -/
theorem liftedOptVal_eq_popOptVal {r n m : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    liftedOptVal fFactors g = popOptVal (cpPoly r n fFactors) g := by
  rw [liftedOptVal_def, popOptVal_def]
  congr 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun i ↦ z (xVar i), (mem_liftedFeasible_iff.mp hz).1,
      (eval_lrLiftedObj_of_mem_liftedFeasible hz).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨liftPoint fFactors x, liftPoint_mem_liftedFeasible fFactors hx,
      eval_lrLiftedObj_liftPoint fFactors x⟩

end LiftedPOP

/-! ### LRPOP Primal Moment `(P^{LR}_k)` and Dual SOS `(D^{LR}_k)` Relaxations -/

section LRPOPHierarchy

variable {r n : ℕ} {ι : Type*}

/-- Primal LRPOP moment feasibility `(P^{LR}_k)` at relaxation order `k` over a clique decomposition
`I : ι → Finset (LiftedVar r n)` with clique-assigned inequalities `g_a` and lifting equalities
`h_a`. -/
def IsLRMomentFeasible (k : ℕ) (I : ι → Finset (LiftedVar r n)) {J H : ι → Type*}
    (g_a : ∀ a, J a → MvPolynomial (I a) ℝ) (h_a : ∀ a, H a → MvPolynomial (I a) ℝ)
    (L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ) : Prop :=
  IsSparseEqMomentFeasible k I g_a h_a L

/-- Definitional formula for `IsLRMomentFeasible`. -/
theorem isLRMomentFeasible_def (k : ℕ) (I : ι → Finset (LiftedVar r n)) {J H : ι → Type*}
    (g_a : ∀ a, J a → MvPolynomial (I a) ℝ) (h_a : ∀ a, H a → MvPolynomial (I a) ℝ)
    (L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ) :
    IsLRMomentFeasible k I g_a h_a L = IsSparseEqMomentFeasible k I g_a h_a L := rfl

/-- Primal LRPOP moment relaxation value `p^{LR}_k`. -/
noncomputable def lrMomentVal [Fintype ι] (k : ℕ) (I : ι → Finset (LiftedVar r n))
    {J H : ι → Type*} (g_a : ∀ a, J a → MvPolynomial (I a) ℝ)
    (h_a : ∀ a, H a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ) : ℝ :=
  sparseEqMomentVal k I g_a h_a f_a

/-- Definitional formula for `lrMomentVal`. -/
theorem lrMomentVal_def [Fintype ι] (k : ℕ) (I : ι → Finset (LiftedVar r n))
    {J H : ι → Type*} (g_a : ∀ a, J a → MvPolynomial (I a) ℝ)
    (h_a : ∀ a, H a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ) :
    lrMomentVal k I g_a h_a f_a = sparseEqMomentVal k I g_a h_a f_a := rfl

/-- Dual LRPOP sum-of-squares feasibility `(D^{LR}_k)` at relaxation order `k`. -/
def IsLRSOSFeasible [Fintype ι] {J H : ι → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (H a)]
    (k : ℕ) (I : ι → Finset (LiftedVar r n)) (g_a : ∀ a, J a → MvPolynomial (I a) ℝ)
    (h_a : ∀ a, H a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ) (lam : ℝ) : Prop :=
  IsSparseEqSOSFeasible k I g_a h_a f_a lam

/-- Definitional formula for `IsLRSOSFeasible`. -/
theorem isLRSOSFeasible_def [Fintype ι] {J H : ι → Type*} [∀ a, Fintype (J a)]
    [∀ a, Fintype (H a)] (k : ℕ) (I : ι → Finset (LiftedVar r n))
    (g_a : ∀ a, J a → MvPolynomial (I a) ℝ) (h_a : ∀ a, H a → MvPolynomial (I a) ℝ)
    (f_a : ∀ a, MvPolynomial (I a) ℝ) (lam : ℝ) :
    IsLRSOSFeasible k I g_a h_a f_a lam = IsSparseEqSOSFeasible k I g_a h_a f_a lam := rfl

/-- Dual LRPOP sum-of-squares relaxation value `λ^{LR}_k`. -/
noncomputable def lrSOSVal [Fintype ι] {J H : ι → Type*} [∀ a, Fintype (J a)]
    [∀ a, Fintype (H a)] (k : ℕ) (I : ι → Finset (LiftedVar r n))
    (g_a : ∀ a, J a → MvPolynomial (I a) ℝ) (h_a : ∀ a, H a → MvPolynomial (I a) ℝ)
    (f_a : ∀ a, MvPolynomial (I a) ℝ) : ℝ :=
  sparseEqSOSVal k I g_a h_a f_a

/-- Definitional formula for `lrSOSVal`. -/
theorem lrSOSVal_def [Fintype ι] {J H : ι → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (H a)]
    (k : ℕ) (I : ι → Finset (LiftedVar r n)) (g_a : ∀ a, J a → MvPolynomial (I a) ℝ)
    (h_a : ∀ a, H a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ) :
    lrSOSVal k I g_a h_a f_a = sparseEqSOSVal k I g_a h_a f_a := rfl

/-- Weak duality between LRPOP dual SOS value `λ^{LR}_k` and primal moment value `p^{LR}_k`. -/
theorem lrSOSVal_le_lrMomentVal [Fintype ι] [Nonempty ι] {k : ℕ}
    {I : ι → Finset (LiftedVar r n)} {J H : ι → Type*} [∀ a, Fintype (J a)]
    [∀ a, Fintype (H a)] (g_a : ∀ a, J a → MvPolynomial (I a) ℝ)
    (h_a : ∀ a, H a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ)
    (hf_deg : ∀ a, polyHalfDegree (f_a a) ≤ k)
    (hSOS_ne : ∃ lam, IsLRSOSFeasible k I g_a h_a f_a lam)
    (hMom_ne : ∃ L, IsLRMomentFeasible k I g_a h_a L) :
    lrSOSVal k I g_a h_a f_a ≤ lrMomentVal k I g_a h_a f_a :=
  sparseEqSOSVal_le_sparseEqMomentVal hf_deg hSOS_ne hMom_ne

/-- Every LRPOP dual SOS lower bound is at most `popOptVal (cpPoly r n fFactors) g` whenever the
clique-decomposed problem represents `(fFactors, g)` and `popFeasible g` is nonempty. -/
theorem lrSOSVal_le_popOptVal [Fintype ι] {m k : ℕ}
    {fFactors : Fin r → Fin n → Polynomial ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {I : ι → Finset (LiftedVar r n)} {J H : ι → Type*} [∀ a, Fintype (J a)]
    [∀ a, Fintype (H a)] {g_a : ∀ a, J a → MvPolynomial (I a) ℝ}
    {h_a : ∀ a, H a → MvPolynomial (I a) ℝ} {f_a : ∀ a, MvPolynomial (I a) ℝ}
    (hf_rep : ∑ a, cliqueLift I a (f_a a) = lrLiftedObj r n)
    (hfeas_sub : ∀ z ∈ liftedFeasible fFactors g, z ∈ sparseEqFeasible I g_a h_a)
    (hne : (popFeasible g).Nonempty)
    (hSOS_ne : ∃ lam, IsLRSOSFeasible k I g_a h_a f_a lam) :
    lrSOSVal k I g_a h_a f_a ≤ popOptVal (cpPoly r n fFactors) g := by
  rw [← liftedOptVal_eq_popOptVal fFactors g, liftedOptVal_def]
  obtain ⟨lam₀, hlam₀⟩ := hSOS_ne
  obtain ⟨x₀, hx₀⟩ := hne
  refine csSup_le ⟨lam₀, hlam₀⟩ fun lam hlam ↦
    le_csInf ⟨eval (liftPoint fFactors x₀) (lrLiftedObj r n), liftPoint fFactors x₀,
      liftPoint_mem_liftedFeasible fFactors hx₀, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [← hf_rep]
  exact sparseEqSOS_le_eval_of_mem_sparseEqFeasible hlam (hfeas_sub z hz)

/-- Every LRPOP primal moment relaxation value bounds `popOptVal (cpPoly r n fFactors) g` from
below whenever the clique-decomposed problem represents `(fFactors, g)` and `popFeasible g` is
nonempty. -/
theorem lrMomentVal_le_popOptVal [Fintype ι] {m k : ℕ}
    {fFactors : Fin r → Fin n → Polynomial ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {I : ι → Finset (LiftedVar r n)} {J H : ι → Type*}
    {g_a : ∀ a, J a → MvPolynomial (I a) ℝ} {h_a : ∀ a, H a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ}
    (hg_deg : ∀ a j, polyHalfDegree (g_a a j) ≤ k)
    (hf_rep : ∑ a, cliqueLift I a (f_a a) = lrLiftedObj r n)
    (hfeas_sub : ∀ z ∈ liftedFeasible fFactors g, z ∈ sparseEqFeasible I g_a h_a)
    (hbdd : BddBelow {val : ℝ | ∃ L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ,
      IsLRMomentFeasible k I g_a h_a L ∧ val = ∑ a, L a (f_a a)})
    (hne : (popFeasible g).Nonempty) :
    lrMomentVal k I g_a h_a f_a ≤ popOptVal (cpPoly r n fFactors) g := by
  rw [← liftedOptVal_eq_popOptVal fFactors g, liftedOptVal_def]
  obtain ⟨x₀, hx₀⟩ := hne
  refine le_csInf ⟨eval (liftPoint fFactors x₀) (lrLiftedObj r n), liftPoint fFactors x₀,
    liftPoint_mem_liftedFeasible fFactors hx₀, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [← hf_rep]
  exact sparseEqMomentVal_le_eval_of_mem_sparseEqFeasible hg_deg hbdd (hfeas_sub z hz)

/-- Monotonicity of `lrSOSVal` in the relaxation order `k`. -/
theorem lrSOSVal_mono [Fintype ι] {J H : ι → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (H a)]
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {I : ι → Finset (LiftedVar r n)}
    {g_a : ∀ a, J a → MvPolynomial (I a) ℝ} {h_a : ∀ a, H a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ}
    (hne : ∃ lam, IsLRSOSFeasible k₁ I g_a h_a f_a lam)
    (hbdd : BddAbove {lam : ℝ | IsLRSOSFeasible k₂ I g_a h_a f_a lam}) :
    lrSOSVal k₁ I g_a h_a f_a ≤ lrSOSVal k₂ I g_a h_a f_a :=
  sparseEqSOSVal_mono hk hne hbdd

/-- Monotonicity of `lrMomentVal` in the relaxation order `k`. -/
theorem lrMomentVal_mono [Fintype ι] {J H : ι → Type*} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {I : ι → Finset (LiftedVar r n)} {g_a : ∀ a, J a → MvPolynomial (I a) ℝ}
    {h_a : ∀ a, H a → MvPolynomial (I a) ℝ} {f_a : ∀ a, MvPolynomial (I a) ℝ}
    (hg₁ : ∀ a j, polyHalfDegree (g_a a j) ≤ k₁)
    (hne : ∃ L, IsLRMomentFeasible k₂ I g_a h_a L)
    (hbdd : BddBelow {val : ℝ | ∃ L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ,
      IsLRMomentFeasible k₁ I g_a h_a L ∧ val = ∑ a, L a (f_a a)}) :
    lrMomentVal k₁ I g_a h_a f_a ≤ lrMomentVal k₂ I g_a h_a f_a :=
  sparseEqMomentVal_mono hk hg₁ hne hbdd

/-- Point evaluation at any lifted feasible point `z ∈ sparseEqFeasible I g_a h_a` produces an
order-`k` LRPOP moment-feasible functional family whenever `polyHalfDegree (g_a a j) ≤ k`. -/
theorem isLRMomentFeasible_eval {k : ℕ} {I : ι → Finset (LiftedVar r n)} {J H : ι → Type*}
    {g_a : ∀ a, J a → MvPolynomial (I a) ℝ} {h_a : ∀ a, H a → MvPolynomial (I a) ℝ}
    (hg : ∀ a j, polyHalfDegree (g_a a j) ≤ k) {z : LiftedVar r n → ℝ}
    (hz : z ∈ sparseEqFeasible I g_a h_a) :
    IsLRMomentFeasible k I g_a h_a (fun a ↦ (aeval (fun v : I a ↦ z v.1)).toLinearMap) :=
  isSparseEqMomentFeasible_eval hg hz

/-- Monotonicity of `IsLRMomentFeasible` from higher relaxation order `k₂` to `k₁ ≤ k₂`. -/
theorem IsLRMomentFeasible.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {I : ι → Finset (LiftedVar r n)}
    {J H : ι → Type*} {g_a : ∀ a, J a → MvPolynomial (I a) ℝ}
    {h_a : ∀ a, H a → MvPolynomial (I a) ℝ} {L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ}
    (hg₁ : ∀ a j, polyHalfDegree (g_a a j) ≤ k₁)
    (hL : IsLRMomentFeasible k₂ I g_a h_a L) :
    IsLRMomentFeasible k₁ I g_a h_a L :=
  IsSparseEqMomentFeasible.mono hk hg₁ hL

/-- Monotonicity of `IsLRSOSFeasible` from order `k₁` to `k₂ ≥ k₁`. -/
theorem IsLRSOSFeasible.mono [Fintype ι] {J H : ι → Type*} [∀ a, Fintype (J a)]
    [∀ a, Fintype (H a)] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {I : ι → Finset (LiftedVar r n)}
    {g_a : ∀ a, J a → MvPolynomial (I a) ℝ} {h_a : ∀ a, H a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ} {lam : ℝ}
    (hSOS : IsLRSOSFeasible k₁ I g_a h_a f_a lam) :
    IsLRSOSFeasible k₂ I g_a h_a f_a lam :=
  IsSparseEqSOSFeasible.mono hk hSOS

/-- **Comparison with Dense Moment Relaxation (`Full_draft.tex:247`)**: pulling back any dense
order-`k` moment functional on `LiftedVar r n` shows `lrMomentVal k ≤ L_dense (lrLiftedObj r n)`. -/
theorem lrMomentVal_le_dense [Fintype ι] {k : ℕ} {I : ι → Finset (LiftedVar r n)}
    {J H : ι → Type*} {g_a : ∀ a, J a → MvPolynomial (I a) ℝ}
    {h_a : ∀ a, H a → MvPolynomial (I a) ℝ} {f_a : ∀ a, MvPolynomial (I a) ℝ}
    (hg : ∀ a j, polyHalfDegree (g_a a j) ≤ k)
    (hf_rep : ∑ a, cliqueLift I a (f_a a) = lrLiftedObj r n)
    (hbdd : BddBelow {val : ℝ | ∃ L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ,
      IsLRMomentFeasible k I g_a h_a L ∧ val = ∑ a, L a (f_a a)})
    {L_dense : MvPolynomial (LiftedVar r n) ℝ →ₗ[ℝ] ℝ} (hL1 : L_dense 1 = 1)
    (hM : (momentMatrix k L_dense).PosSemidef)
    (hLoc : ∀ a j, (localizingMatrix (k - polyHalfDegree (g_a a j))
      (cliqueLift I a (g_a a j)) L_dense).PosSemidef)
    (hEq : ∀ a e (p : MvPolynomial (LiftedVar r n) ℝ),
      p.totalDegree + (cliqueLift I a (h_a a e)).totalDegree ≤ 2 * k →
      L_dense (p * cliqueLift I a (h_a a e)) = 0) :
    lrMomentVal k I g_a h_a f_a ≤ L_dense (lrLiftedObj r n) := by
  rw [← hf_rep]
  exact sparseEqMomentVal_le_dense hg hbdd hL1 hM hLoc hEq

end LRPOPHierarchy

end Papers.arxiv_2512_08394
