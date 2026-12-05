module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yumou Fei and Renato Ferreira Pinto Jr., "On the Spectral Expansion of Monotone Subsets of the
Hypercube", arXiv:2505.02685v2 (submitted 2026-07-03, updated 2026-07-07),
https://arxiv.org/abs/2505.02685. Original paper copyright (c) 2025-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import Papers.arxiv_2505_02685.Defs

/-!
# The Hypercube Random Walk Censored to a Monotone Subset

Transition matrix, stationary distribution, reversibility, laziness, primitivity, Dirichlet energy,
spectral gap equivalences, and discrete total-variation mixing-time bounds for the lazy random walk
on $\{0, 1\}^n$ censored to a subset $A \subseteq \{0, 1\}^n$.

## Main declarations

- `uniformSubsetDist`, `isProbDist_uniformSubsetDist`,
  `l2Var_uniformSubsetDist_eq_subsetVar`: uniform probability distribution
  $\pi_A(x) = 1 / |A|$ on a finite subset $A$ and identification of `ProbabilityTheory.l2Var` with
  `subsetVar`.
- `censoredWalkMatrix`, `censoredMixingTime`,
  `censoredMixingTime_eq_zero_of_card_le_one`: transition matrix $P_A$ of the lazy
  hypercube walk censored to $A$ and its discrete $1/4$-total-variation mixing time
  $t_{\mathrm{mix}}$.
- `isStochasticMatrix_censoredWalkMatrix`,
  `isSymm_censoredWalkMatrix`,
  `isReversibleMeasure_censoredWalkMatrix`,
  `isStationaryMeasure_censoredWalkMatrix`,
  `half_le_censoredWalkMatrix_diag`,
  `isPrimitive_censoredWalkMatrix`,
  `isIrreducible_censoredWalkMatrix`: row-stochasticity, symmetry, detailed
  balance, stationarity, diagonal dominance $P_A(x, x) \ge 1 / 2$, primitivity, and irreducibility
  on nonempty upper sets $A \subseteq \{0, 1\}^n$.
- `dirichletEnergy_censoredWalkMatrix`,
  `spectralGap_censoredWalkMatrix_eq`,
  `absSpectralGap_censoredWalkMatrix_eq`,
  `censoredMixingTime_le_of_spectralGap_ge`: exact bridges from
  `Matrix.dirichletEnergy`, `Matrix.spectralGap`, and `Matrix.absSpectralGap` to
  `censoredEnergy` and `censoredSpectralGap`, together with the
  relaxation-time upper bound $t_{\mathrm{mix}} \le \gamma^{-1} \log(4 \cdot 2^n \mu(A))$.

## Source correspondence

- Section 1 of `main.tex`:
  - Censored random walk and mixing time (`\label{thm:intro-mixing-time}` setup):
    `uniformSubsetDist`, `censoredWalkMatrix`,
    `censoredMixingTime`, `isStochasticMatrix_censoredWalkMatrix`,
    `isReversibleMeasure_censoredWalkMatrix`,
    `isPrimitive_censoredWalkMatrix`.
  - Section 1.1 spectral gap and Markov-chain mixing bridge (`\label{thm:main}` to
    `\label{thm:intro-mixing-time}` reduction):
    `dirichletEnergy_censoredWalkMatrix`,
    `spectralGap_censoredWalkMatrix_eq`,
    `absSpectralGap_censoredWalkMatrix_eq`,
    `censoredMixingTime_le_of_spectralGap_ge`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02685

open BooleanFunction

open scoped BigOperators Matrix

noncomputable section

/-! ### 1. Uniform Stationary Distribution on a Finite Subset -/

section UniformSubsetDist
variable {α : Type*}

/-- Uniform probability mass vector $\pi_A(x) := 1 / |A|$ on a finite subset $A$. -/
def uniformSubsetDist (A : Finset α) : A → ℝ :=
  fun _ ↦ 1 / (A.card : ℝ)

lemma uniformSubsetDist_def (A : Finset α) :
    uniformSubsetDist A = fun _ ↦ 1 / (A.card : ℝ) := rfl

@[simp, grind =] lemma uniformSubsetDist_apply (A : Finset α) (x : A) :
    uniformSubsetDist A x = 1 / (A.card : ℝ) := rfl

/-- On a nonempty finite subset $A$, `uniformSubsetDist` is a probability
distribution. -/
theorem isProbDist_uniformSubsetDist {A : Finset α} (hA : A.Nonempty) :
    ProbabilityTheory.IsProbDist (uniformSubsetDist A) := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun _ ↦ by simp only [uniformSubsetDist_apply]; positivity, ?_⟩
  simp only [uniformSubsetDist_apply, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul]
  exact mul_one_div_cancel hpos.ne'

lemma uniformSubsetDist_pos {A : Finset α} (hA : A.Nonempty) (x : A) :
    0 < uniformSubsetDist A x := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [uniformSubsetDist_apply]
  exact one_div_pos.mpr hpos

/-- Minimum entry of `uniformSubsetDist` on a nonempty finite subset $A$. -/
lemma inf'_uniformSubsetDist {A : Finset α} (hA : A.Nonempty) :
    (Finset.univ : Finset A).inf' (Finset.univ_nonempty_iff.mpr hA.to_subtype)
      (uniformSubsetDist A) = 1 / (A.card : ℝ) :=
  Finset.inf'_const (Finset.univ_nonempty_iff.mpr hA.to_subtype) _

/-- Stationary variance `ProbabilityTheory.l2Var` with respect to
`uniformSubsetDist` coincides with `subsetVar`. -/
theorem l2Var_uniformSubsetDist_eq_subsetVar {A : Finset α} (hA : A.Nonempty) (f : A → ℝ) :
    ProbabilityTheory.l2Var (uniformSubsetDist A) f = subsetVar A f := by
  rw [ProbabilityTheory.l2Var_def, ProbabilityTheory.l2Inner_def, ProbabilityTheory.l2Inner_def,
    subsetVar_eq_subsetExpect_sq_sub hA f, subsetExpect_def, subsetExpect_def]
  have h1 : (∑ x : A, uniformSubsetDist A x * (f x * f x)) = (∑ x : A, f x ^ 2) / (A.card : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [uniformSubsetDist_apply]; ring
  have h2 : (∑ x : A, uniformSubsetDist A x * (f x * 1)) = (∑ x : A, f x) / (A.card : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [uniformSubsetDist_apply]; ring
  rw [h1, h2]

end UniformSubsetDist

/-! ### 2. Censored Random Walk Matrix and Discrete Mixing Time -/

section CensoredWalkMatrix
variable {n : ℕ}

private lemma flipCoord_ne_self (i : Fin n) (z : Fin n → Bool) : flipCoord i z ≠ z := by
  intro h
  have hi := congr_fun h i
  rw [flipCoord_same] at hi
  cases z i <;> simp at hi

private lemma flipCoord_right_injective (z : Fin n → Bool) :
    Function.Injective (fun i : Fin n ↦ flipCoord i z) := by
  intro i j hij
  by_contra hne
  have hi := congr_fun hij i
  dsimp only at hi
  rw [flipCoord_same, flipCoord_of_ne z hne] at hi
  cases z i <;> simp at hi

/-- Transition matrix $P_A \in M_A(\mathbb{R})$ of the lazy random walk on $\{0, 1\}^n$ censored to
$A \subseteq \{0, 1\}^n$ (equal to the identity matrix when $n = 0$). -/
def censoredWalkMatrix (A : Finset (Fin n → Bool)) : Matrix A A ℝ :=
  if n = 0 then 1
  else Matrix.of fun x y : A ↦
    (1 / (n : ℝ)) * ∑ i : Fin n,
      if flipCoord i x.1 ∈ A then
        ((if y = x then (1 / 2 : ℝ) else 0) + (if y.1 = flipCoord i x.1 then (1 / 2 : ℝ) else 0))
      else (if y = x then 1 else 0)

lemma censoredWalkMatrix_def (A : Finset (Fin n → Bool)) :
    censoredWalkMatrix A =
      if n = 0 then 1
      else Matrix.of fun x y : A ↦
        (1 / (n : ℝ)) * ∑ i : Fin n,
          if flipCoord i x.1 ∈ A then
            ((if y = x then (1 / 2 : ℝ) else 0) +
              (if y.1 = flipCoord i x.1 then (1 / 2 : ℝ) else 0))
          else (if y = x then 1 else 0) := rfl

@[simp] lemma censoredWalkMatrix_zero (A : Finset (Fin 0 → Bool)) :
    censoredWalkMatrix (n := 0) A = 1 := by
  simp [censoredWalkMatrix_def]

/-- Diagonal entry formula for `censoredWalkMatrix` when $0 < n$. -/
theorem censoredWalkMatrix_apply_diag (hn : 0 < n) (A : Finset (Fin n → Bool)) (x : A) :
    censoredWalkMatrix A x x =
      (1 / (n : ℝ)) * ∑ i : Fin n, if flipCoord i x.1 ∈ A then (1 / 2 : ℝ) else 1 := by
  simp only [censoredWalkMatrix_def, hn.ne', ↓reduceIte, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : x.1 ≠ flipCoord i x.1 := (flipCoord_ne_self i x.1).symm
  by_cases hmem : flipCoord i x.1 ∈ A
  · simp [hmem, hne]
  · simp [hmem]

/-- Off-diagonal sum formula for `censoredWalkMatrix` when $0 < n$ and $x \ne y$. -/
theorem censoredWalkMatrix_apply_of_ne (hn : 0 < n) (A : Finset (Fin n → Bool)) {x y : A}
    (hxy : x ≠ y) :
    censoredWalkMatrix A x y =
      (1 / (2 * (n : ℝ))) * ∑ i : Fin n, if y.1 = flipCoord i x.1 then 1 else 0 := by
  simp only [censoredWalkMatrix_def, hn.ne', ↓reduceIte, Matrix.of_apply]
  rw [show (1 / (2 * (n : ℝ))) = (1 / (n : ℝ)) * (1 / 2 : ℝ) by ring, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hyx : y ≠ x := hxy.symm
  by_cases hmem : flipCoord i x.1 ∈ A
  · simp only [hmem, ↓reduceIte, hyx, zero_add]
    split_ifs <;> ring
  · have hneq : y.1 ≠ flipCoord i x.1 := fun heq ↦ hmem (heq ▸ y.2)
    simp [hmem, hyx, hneq]

/-- Off-diagonal adjacency characterization for `censoredWalkMatrix` when $0 < n$
and $x \ne y$: equals $1 / (2n)$ if $y$ differs from $x$ in one coordinate, and $0$ otherwise. -/
theorem censoredWalkMatrix_apply_of_ne_eq_ite (hn : 0 < n) (A : Finset (Fin n → Bool)) {x y : A}
    (hxy : x ≠ y) :
    censoredWalkMatrix A x y =
      by classical exact if ∃ i : Fin n, y.1 = flipCoord i x.1 then 1 / (2 * (n : ℝ)) else 0 := by
  classical
  rw [censoredWalkMatrix_apply_of_ne hn A hxy]
  split_ifs with hex
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hi
      have hne : y.1 ≠ flipCoord i x.1 := fun h ↦
        hi (flipCoord_right_injective x.1 (h.symm.trans hi₀))
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ i₀) hm
  · push Not at hex
    simp [hex]

/-- Transition probability to an uncensored hypercube neighbor $x^{\oplus i} \in A$ equals
$1 / (2n)$. -/
theorem censoredWalkMatrix_apply_flipCoord (A : Finset (Fin n → Bool)) (x : A) (i : Fin n)
    (h : flipCoord i x.1 ∈ A) :
    censoredWalkMatrix A x ⟨flipCoord i x.1, h⟩ = 1 / (2 * (n : ℝ)) := by
  have hn : 0 < n := i.pos
  have hxy : x ≠ ⟨flipCoord i x.1, h⟩ := fun heq ↦
    flipCoord_ne_self i x.1 (congr_arg Subtype.val heq).symm
  rw [censoredWalkMatrix_apply_of_ne_eq_ite hn A hxy]
  classical
  have hex : ∃ j : Fin n, (⟨flipCoord i x.1, h⟩ : A).1 = flipCoord j x.1 := ⟨i, rfl⟩
  simp [hex]

/-- Standard $1/4$-total-variation mixing time $t_{\mathrm{mix}} := t_{\mathrm{mix}}(1 / 4)$ of
`censoredWalkMatrix` with respect to `uniformSubsetDist`. -/
noncomputable def censoredMixingTime (A : Finset (Fin n → Bool)) : ℕ :=
  (censoredWalkMatrix A).mixingTime (uniformSubsetDist A) (1 / 4)

lemma censoredMixingTime_def (A : Finset (Fin n → Bool)) :
    censoredMixingTime A = (censoredWalkMatrix A).mixingTime (uniformSubsetDist A) (1 / 4) := rfl

/-- When $|A| \le 1$, the censored random walk has mixing time $t_{\mathrm{mix}} = 0$. -/
theorem censoredMixingTime_eq_zero_of_card_le_one {A : Finset (Fin n → Bool)} (hA1 : A.card ≤ 1) :
    censoredMixingTime A = 0 := by
  rw [censoredMixingTime_def]
  refine Nat.eq_zero_of_le_zero (Matrix.mixingTime_le_of_le (t := 0) ?_)
  refine Matrix.maxTvDist_le_of_forall (by norm_num) fun ν hν ↦ ?_
  obtain ⟨x₀⟩ := hν.nonempty
  have hsub : Subsingleton A :=
    Fintype.card_le_one_iff_subsingleton.mp (by rwa [Fintype.card_coe])
  have hcard1 : A.card = 1 := by
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x₀.1, x₀.2⟩
    omega
  have huniv : (Finset.univ : Finset A) = {x₀} := by
    ext x; simp [Subsingleton.elim x x₀]
  have hν_eq : ν x₀ = 1 := by
    have hs := hν.sum_eq_one
    rwa [huniv, Finset.sum_singleton] at hs
  have heq : ν ᵥ* (censoredWalkMatrix A) ^ 0 = uniformSubsetDist A := by
    ext x
    rw [pow_zero, Matrix.vecMul_one, Subsingleton.elim x x₀, hν_eq, uniformSubsetDist_apply,
      hcard1, Nat.cast_one, div_one]
  rw [heq, ProbabilityTheory.tvDistVec_self]
  norm_num

end CensoredWalkMatrix

/-! ### 3. Stochasticity, Symmetry, Reversibility, Laziness, and Primitivity -/

section MarkovProperties
variable {n : ℕ}

/-- Every entry of `censoredWalkMatrix` is non-negative. -/
theorem censoredWalkMatrix_nonneg (A : Finset (Fin n → Bool)) (x y : A) :
    0 ≤ censoredWalkMatrix A x y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [censoredWalkMatrix_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  · simp only [censoredWalkMatrix_def, hn.ne', ↓reduceIte, Matrix.of_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    split_ifs <;> norm_num

/-- `censoredWalkMatrix` is row-stochastic for every subset
$A \subseteq \{0, 1\}^n$. -/
theorem isStochasticMatrix_censoredWalkMatrix (A : Finset (Fin n → Bool)) :
    ProbabilityTheory.IsStochasticMatrix (censoredWalkMatrix A) := by
  refine ⟨censoredWalkMatrix_nonneg A, fun x ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [censoredWalkMatrix_zero]
    exact ProbabilityTheory.isStochasticMatrix_one.row_sum x
  · simp only [censoredWalkMatrix_def, hn.ne', ↓reduceIte, Matrix.of_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin n,
        (∑ y : A,
          if flipCoord i x.1 ∈ A then
            ((if y = x then (1 / 2 : ℝ) else 0) +
              (if y.1 = flipCoord i x.1 then (1 / 2 : ℝ) else 0))
          else (if y = x then 1 else 0)) = 1 := fun i ↦ by
      by_cases hmem : flipCoord i x.1 ∈ A
      · simp only [hmem, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        have hsub : (∑ y : A, if y.1 = flipCoord i x.1 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
          have heq : (fun y : A ↦ if y.1 = flipCoord i x.1 then (1 / 2 : ℝ) else 0) =
              fun y : A ↦ if y = ⟨flipCoord i x.1, hmem⟩ then (1 / 2 : ℝ) else 0 := by
            ext y; simp [Subtype.ext_iff]
          rw [heq, Finset.sum_ite_eq']
          simp
        rw [hsub]
        norm_num
      · simp [hmem]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact one_div_mul_cancel hnR

/-- `censoredWalkMatrix` is symmetric. -/
theorem isSymm_censoredWalkMatrix (A : Finset (Fin n → Bool)) :
    (censoredWalkMatrix A).IsSymm := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [censoredWalkMatrix_zero]
    exact Matrix.isSymm_one
  · rw [Matrix.IsSymm.ext_iff]
    intro x y
    by_cases hxy : x = y
    · subst hxy; rfl
    · rw [censoredWalkMatrix_apply_of_ne hn A (Ne.symm hxy),
        censoredWalkMatrix_apply_of_ne hn A hxy]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : x.1 = flipCoord i y.1 ↔ y.1 = flipCoord i x.1 :=
        ⟨fun h ↦ by rw [h, flipCoord_flipCoord], fun h ↦ by rw [h, flipCoord_flipCoord]⟩
      simp only [hiff]

/-- `censoredWalkMatrix` satisfies detailed balance with respect to
`uniformSubsetDist`. -/
theorem isReversibleMeasure_censoredWalkMatrix (A : Finset (Fin n → Bool)) :
    ProbabilityTheory.IsReversibleMeasure (censoredWalkMatrix A) (uniformSubsetDist A) := by
  rw [ProbabilityTheory.isReversibleMeasure_iff]
  intro x y
  rw [uniformSubsetDist_apply, uniformSubsetDist_apply,
    Matrix.IsSymm.ext_iff.mp (isSymm_censoredWalkMatrix A) y x]

/-- `uniformSubsetDist` is stationary for `censoredWalkMatrix`. -/
theorem isStationaryMeasure_censoredWalkMatrix (A : Finset (Fin n → Bool)) :
    ProbabilityTheory.IsStationaryMeasure (censoredWalkMatrix A) (uniformSubsetDist A) :=
  (isReversibleMeasure_censoredWalkMatrix A).isStationaryMeasure
    (isStochasticMatrix_censoredWalkMatrix A)

/-- Laziness lower bound: every diagonal entry of `censoredWalkMatrix` is at least
$1 / 2$. -/
theorem half_le_censoredWalkMatrix_diag (A : Finset (Fin n → Bool)) (x : A) :
    (1 / 2 : ℝ) ≤ censoredWalkMatrix A x x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [censoredWalkMatrix_zero, Matrix.one_apply_eq]
    norm_num
  · rw [censoredWalkMatrix_apply_diag hn]
    have hsum : (∑ _i : Fin n, (1 / 2 : ℝ)) ≤
        ∑ i : Fin n, if flipCoord i x.1 ∈ A then (1 / 2 : ℝ) else 1 :=
      Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnR.ne']

/-- On any nonempty upper set $A \subseteq \{0, 1\}^n$, `censoredWalkMatrix` is
primitive. -/
theorem isPrimitive_censoredWalkMatrix {A : Finset (Fin n → Bool)}
    (hmono : IsUpperSet (A : Set (Fin n → Bool))) (hA : A.Nonempty) :
    (censoredWalkMatrix A).IsPrimitive := by
  let P := censoredWalkMatrix A
  have hP_nn : ∀ x y : A, 0 ≤ P x y := censoredWalkMatrix_nonneg A
  obtain ⟨z₀, hz₀⟩ := hA
  let topVec : Fin n → Bool := fun _ ↦ true
  have htop : topVec ∈ A := hmono (fun _ ↦ Bool.le_true _) hz₀
  let topA : A := ⟨topVec, htop⟩
  let falseCoords (x : A) : Finset (Fin n) := Finset.univ.filter fun i ↦ x.1 i = false
  have hreach_top : ∀ (m : ℕ) (x : A), (falseCoords x).card ≤ m → 0 < (P ^ m) x topA := by
    intro m
    induction m with
    | zero =>
      intro x hx0
      have hemp : falseCoords x = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hx0)
      have hx_eq : x = topA := by
        apply Subtype.ext; funext i
        by_contra hne
        have hfalse : x.1 i = false := by cases h : x.1 i <;> simp_all [topA, topVec]
        have hmem : i ∈ falseCoords x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfalse⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty i hmem
      rw [hx_eq, pow_zero, Matrix.one_apply_eq]
      exact zero_lt_one
    | succ m ih =>
      intro x hxm
      by_cases hx_top : x = topA
      · subst hx_top
        have htop0 : (falseCoords topA).card ≤ m := by
          have hemp : falseCoords topA = ∅ := by ext i; simp [falseCoords, topA, topVec]
          simp [hemp]
        have hdiag_pos : 0 < (P ^ 1) topA topA := by
          rw [pow_one]
          linarith [half_le_censoredWalkMatrix_diag A topA]
        exact Matrix.pow_apply_add_pos_of_pos hP_nn (ih topA htop0) hdiag_pos
      · have hex : (falseCoords x).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          apply hx_top
          apply Subtype.ext; funext i
          by_contra hne
          have hfalse : x.1 i = false := by cases h : x.1 i <;> simp_all [topA, topVec]
          have hmem : i ∈ falseCoords x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfalse⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty i hmem
        obtain ⟨i, hi_mem⟩ := hex
        have hxi : x.1 i = false := (Finset.mem_filter.mp hi_mem).2
        have hx_le : x.1 ≤ flipCoord i x.1 := fun j ↦ by
          by_cases hj : j = i
          · subst hj; rw [hxi]; exact Bool.false_le _
          · rw [flipCoord_of_ne x.1 hj]
        have hflip_mem : flipCoord i x.1 ∈ A := hmono hx_le x.2
        let x' : A := ⟨flipCoord i x.1, hflip_mem⟩
        have hfc_eq : falseCoords x' = (falseCoords x).erase i := by
          ext j
          simp only [falseCoords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hj : j = i
          · subst hj; simp [x', flipCoord_same, hxi]
          · simp [hj, x', flipCoord_of_ne x.1 hj]
        have hcard_x' : (falseCoords x').card ≤ m := by
          have hpos_fc : 1 ≤ (falseCoords x).card := Finset.card_pos.mpr ⟨i, hi_mem⟩
          have herase := Finset.card_erase_of_mem hi_mem
          rw [hfc_eq, herase]
          omega
        have hstep_pos : 0 < (P ^ 1) x x' := by
          rw [pow_one]
          change 0 < censoredWalkMatrix A x ⟨flipCoord i x.1, hflip_mem⟩
          rw [censoredWalkMatrix_apply_flipCoord]
          have hn : 0 < n := i.pos
          positivity
        rw [show m + 1 = 1 + m by omega]
        exact Matrix.pow_apply_add_pos_of_pos hP_nn hstep_pos (ih x' hcard_x')
  have hto_top : ∀ x : A, 0 < (P ^ n) x topA := fun x ↦
    hreach_top n x ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  have hsymm_pow : ∀ k : ℕ, (P ^ k).IsSymm := fun k ↦ by
    induction k with
    | zero => rw [pow_zero]; exact Matrix.isSymm_one
    | succ k ih =>
      have hPsymm : P.IsSymm := isSymm_censoredWalkMatrix A
      rw [Matrix.IsSymm, pow_succ', Matrix.transpose_mul, ih.eq, hPsymm.eq]
      exact (pow_succ P k).symm.trans (pow_succ' P k)
  have hfrom_top : ∀ y : A, 0 < (P ^ n) topA y := fun y ↦ by
    rw [← Matrix.IsSymm.ext_iff.mp (hsymm_pow n) topA y]
    exact hto_top y
  refine ⟨hP_nn, 2 * n + 1, by positivity, fun x y ↦ ?_⟩
  rw [show 2 * n + 1 = (n + n) + 1 by omega]
  have h2n : 0 < (P ^ (n + n)) x y :=
    Matrix.pow_apply_add_pos_of_pos hP_nn (hto_top x) (hfrom_top y)
  have hyy : 0 < (P ^ 1) y y := by
    rw [pow_one]
    linarith [half_le_censoredWalkMatrix_diag A y]
  exact Matrix.pow_apply_add_pos_of_pos hP_nn h2n hyy

/-- On any nonempty upper set $A \subseteq \{0, 1\}^n$, `censoredWalkMatrix` is
irreducible. -/
theorem isIrreducible_censoredWalkMatrix {A : Finset (Fin n → Bool)}
    (hmono : IsUpperSet (A : Set (Fin n → Bool))) (hA : A.Nonempty) :
    (censoredWalkMatrix A).IsIrreducible :=
  (isPrimitive_censoredWalkMatrix hmono hA).isIrreducible

end MarkovProperties

/-! ### 4. Dirichlet Energy, Spectral Gap, and Mixing-Time Bridges -/

section SpectralAndMixingBridges
variable {n : ℕ}

/-- Matrix Dirichlet energy of `censoredWalkMatrix` equals $(1 / n)$ times
`censoredEnergy` when $0 < n$ and $A$ is nonempty. -/
theorem dirichletEnergy_censoredWalkMatrix (hn : 0 < n) {A : Finset (Fin n → Bool)}
    (hA : A.Nonempty) (f : A → ℝ) :
    (censoredWalkMatrix A).dirichletEnergy (uniformSubsetDist A) f =
      (1 / (n : ℝ)) * censoredEnergy A f := by
  have hcard_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [Matrix.dirichletEnergy_eq_half_sum_sq_sub (isStochasticMatrix_censoredWalkMatrix A)
    (isStationaryMeasure_censoredWalkMatrix A)]
  have hinner : ∀ x : A,
      (∑ y : A, censoredWalkMatrix A x y * (f x - f y) ^ 2) =
        (1 / (2 * (n : ℝ))) * ∑ i : Fin n,
          if h : flipCoord i x.1 ∈ A then (f x - f ⟨flipCoord i x.1, h⟩) ^ 2 else 0 := by
    intro x
    simp only [censoredWalkMatrix_def, hn.ne', ↓reduceIte, Matrix.of_apply, mul_assoc,
      ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, show (1 / (2 * (n : ℝ))) = (1 / (n : ℝ)) * (1 / 2 : ℝ) by ring,
      mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hmem : flipCoord i x.1 ∈ A
    · simp only [hmem, ↓reduceIte, ↓reduceDIte, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      have hdiag : (∑ y : A, if y = x then (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0) = 0 := by
        rw [Finset.sum_ite_eq']; simp
      have hoff : (∑ y : A,
          if y.1 = flipCoord i x.1 then (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0) =
          (1 / 2 : ℝ) * (f x - f ⟨flipCoord i x.1, hmem⟩) ^ 2 := by
        have heq : (fun y : A ↦
            if y.1 = flipCoord i x.1 then (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0) =
            fun y : A ↦
              if y = ⟨flipCoord i x.1, hmem⟩ then (1 / 2 : ℝ) * (f x - f y) ^ 2 else 0 := by
          ext y; simp [Subtype.ext_iff]
        rw [heq, Finset.sum_ite_eq']
        simp
      rw [hdiag, zero_add, hoff]
    · simp only [hmem, ↓reduceIte, ↓reduceDIte, mul_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp
  have hsum_eq :
      (∑ x : A, ∑ y : A, uniformSubsetDist A x * censoredWalkMatrix A x y * (f x - f y) ^ 2) =
        ∑ x : A, (1 / (A.card : ℝ)) * ((1 / (2 * (n : ℝ))) * ∑ i : Fin n,
          if h : flipCoord i x.1 ∈ A then (f x - f ⟨flipCoord i x.1, h⟩) ^ 2 else 0) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [show (∑ y : A, uniformSubsetDist A x * censoredWalkMatrix A x y * (f x - f y) ^ 2) =
        uniformSubsetDist A x * ∑ y : A, censoredWalkMatrix A x y * (f x - f y) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _,
        hinner x, uniformSubsetDist_apply]
  rw [hsum_eq, censoredEnergy_def, subsetExpect_def]
  apply mul_left_cancel₀ hcard_ne
  simp_rw [← Finset.mul_sum]
  field_simp [hcard_ne]
  ring

/-- Algebraic spectral gap of `censoredWalkMatrix` coincides with
`censoredSpectralGap` whenever $|A| \ge 2$. -/
theorem spectralGap_censoredWalkMatrix_eq {A : Finset (Fin n → Bool)} (hA2 : 2 ≤ A.card) :
    (censoredWalkMatrix A).spectralGap = censoredSpectralGap A := by
  have hn : 0 < n := pos_of_two_le_card_boolCube hA2
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hnt : Nontrivial A :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  have hiff : ∀ γ : ℝ, γ ≤ (censoredWalkMatrix A).spectralGap ↔ γ ≤ censoredSpectralGap A := by
    intro γ
    rw [Matrix.le_spectralGap_iff_forall_mul_l2Var_le (isStochasticMatrix_censoredWalkMatrix A)
        (isReversibleMeasure_censoredWalkMatrix A) (isProbDist_uniformSubsetDist hA)
        (uniformSubsetDist_pos hA),
      le_censoredSpectralGap_iff hA2]
    refine forall_congr' fun f ↦ ?_
    rw [l2Var_uniformSubsetDist_eq_subsetVar hA f, dirichletEnergy_censoredWalkMatrix hn hA f,
      one_div_mul_eq_div, le_div_iff₀ hnR]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Absolute spectral gap of `censoredWalkMatrix` coincides with
`censoredSpectralGap` whenever $|A| \ge 2$. -/
theorem absSpectralGap_censoredWalkMatrix_eq {A : Finset (Fin n → Bool)} (hA2 : 2 ≤ A.card) :
    (censoredWalkMatrix A).absSpectralGap = censoredSpectralGap A := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  rw [Matrix.absSpectralGap_eq_spectralGap_of_half_le_diag
      (isStochasticMatrix_censoredWalkMatrix A) (isReversibleMeasure_censoredWalkMatrix A)
      (isProbDist_uniformSubsetDist hA) (uniformSubsetDist_pos hA)
      (half_le_censoredWalkMatrix_diag A),
    spectralGap_censoredWalkMatrix_eq hA2]

/-- Relaxation-time mixing bound for the censored hypercube walk on an upper set
$A \subseteq \{0, 1\}^n$ with $|A| \ge 2$: if $0 < \gamma \le \gamma(H_A)$, then
$t_{\mathrm{mix}} \le \gamma^{-1} \log(4 \cdot 2^n \mu(A))$. -/
theorem censoredMixingTime_le_of_spectralGap_ge {A : Finset (Fin n → Bool)}
    (hmono : IsUpperSet (A : Set (Fin n → Bool))) (hA2 : 2 ≤ A.card) {γ : ℝ}
    (hγ_pos : 0 < γ) (hγ : γ ≤ censoredSpectralGap A) :
    (censoredMixingTime A : ℝ) ≤
      (1 / γ) * Real.log (4 * (2 : ℝ) ^ n * cubeDensity A) := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hneA : Nonempty A := hA.to_subtype
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hmix := Matrix.mixingTime_le_relaxationTime_mul_log_inv_mul_of_le_one
    (isStochasticMatrix_censoredWalkMatrix A)
    (isPrimitive_censoredWalkMatrix hmono hA)
    (isReversibleMeasure_censoredWalkMatrix A)
    (isProbDist_uniformSubsetDist hA)
    (ε := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  rw [← censoredMixingTime_def, inf'_uniformSubsetDist hA, Matrix.relaxationTime_def,
    absSpectralGap_censoredWalkMatrix_eq hA2] at hmix
  have harg : ((1 / 4 : ℝ) * (1 / (A.card : ℝ)))⁻¹ = 4 * (2 : ℝ) ^ n * cubeDensity A := by
    rw [mul_assoc 4, ← card_eq_two_pow_mul_cubeDensity A]
    field_simp [hcard_pos.ne']
  rw [harg] at hmix
  have h1le : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ n * cubeDensity A := by
    rw [mul_assoc 4, ← card_eq_two_pow_mul_cubeDensity A]
    have h2 : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA2
    linarith
  have hlog_nn : 0 ≤ Real.log (4 * (2 : ℝ) ^ n * cubeDensity A) := Real.log_nonneg h1le
  exact hmix.trans (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hγ_pos hγ) hlog_nn)

end SpectralAndMixingBridges

end

end Papers.arxiv_2505_02685
