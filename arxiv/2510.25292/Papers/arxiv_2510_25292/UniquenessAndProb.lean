module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Leonardo De Novellis,
   "Identifying Kronecker product factorizations", arXiv:2510.25292,
   https://arxiv.org/abs/2510.25292, DOI: https://doi.org/10.1016/j.laa.2026.07.016. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25292.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Uniqueness, Compatible-Pair Bounds, Random Factorizability, and Maximal Matrices

Formalizes the structural, uniqueness, probabilistic, and maximality results of
`Article.tex` (`arXiv:2510.25292`), Sections 2–3, under standard
Lean axioms.

## Main declarations

* `isDecomposable_iff_exists_pair`, `isPrimeMatrix_of_compatiblePairs_empty`,
  `isPrimeMatrix_of_prime`: prime-dimension primality (`Article.tex:220`) and length-2
  reduction of decomposability.
* `hasPairFactorization_unique`, `hasFactorization_unique`, `kroneckerReindex_smul_inv_smul`,
  `real_kronecker_nonunique`: uniqueness of fixed-size binary factorizations
  (`\label{lem: uniqueness}`, `Article.tex:228-251`) and the real-matrix scaling non-uniqueness
  witness (`Article.tex:253`).
* `card_compatiblePairs`, `card_compatiblePairs_le_two_mul_sqrt`,
  `erratum_compatiblePairs_not_le_sqrt`: exact divisor-formula count (`Article.tex:354-361`),
  the repaired bound `2 * Nat.sqrt n`, and the `n = 12` refutation of `|\mathcal{C}| ≤ √n`
  (`Article.tex:506`).
* `iidBernoulliMatrixMeasure`, `iidBernoulliMatrixMeasure_singleton`,
  `iidBernoulliMatrixMeasure_set`, `card_hasPairFactorization`,
  `random_matrix_factorizability`, `random_matrix_factorizability_real`,
  `erratum_random_matrix_fin_four`: i.i.d. `Be(1/2)` product measure, exact factorizable counts,
  repaired union bound, and the `n = 4` refutation
  of `n₁^1 + n₂^2` (`Article.tex:368, 372`).
* `identity_isMaximalMatrix`, `allOnes_isMaximalMatrix`, `hasPairFactorization_basisMatrix`,
  `maximal_basis_matrix`: maximality of `I`, the all-ones matrix, and decomposable basis matrices
  (`\label{lem: maximal_basis_matrix}`, `Article.tex:381, 393-408`).

## Source correspondence

Formalizes `Article.tex` (`arXiv:2510.25292`), L215–410 and L506.

## Formalization Notes

* `erratum_compatiblePairs_not_le_sqrt`: `Article.tex:506` claims `|\mathcal{C}| ≤ √n`; at
  `n = 12`, `|\mathcal{C}| = 4 > √12`. The true bound `card_compatiblePairs_le_two_mul_sqrt` is
  `2 * Nat.sqrt n`.
* `erratum_random_matrix_fin_four`: `Article.tex:368, 372` write `2^{n_1^1 + n_2^2}` instead of
  `2^{n_1^2 + n_2^2}`; at `n = 4`, `(iidBernoulliMatrixMeasure 4).real {A | IsDecomposable A}`
  is `226 / 65536 > 64 / 65536`.
-/

public section

namespace Papers.arxiv_2510_25292

open Matrix PaperLib.Matrix

section PrimalityAndDecomposability

private theorem pos_kronDim_of_forall_pos {α : Type*}
    (fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) α)) (hpos : ∀ f ∈ fs, 0 < f.1) :
    0 < kronDim fs := by
  rw [kronDim_eq_prod]
  exact List.prod_pos fun m hm ↦ by
    rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
    exact hpos f hf

/-- A binary matrix `A` is decomposable iff it admits a length-2 factorization for some
compatible pair `(n₁, n₂) ∈ compatiblePairs n`. -/
theorem isDecomposable_iff_exists_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    IsDecomposable A ↔ ∃ p ∈ compatiblePairs n, HasPairFactorization A p.1 p.2 := by
  constructor
  · intro hdec
    rw [isDecomposable_def] at hdec
    rcases hdec with ⟨ns, hlen, hgt, hfac⟩
    rw [hasFactorization_def] at hfac
    rcases hfac with ⟨fs, hmap, hfs⟩
    rcases fs with _ | ⟨⟨m₁, B₁⟩, fs⟩
    · subst hmap; simp at hlen
    rcases fs with _ | ⟨⟨m₂, B₂⟩, rest⟩
    · simp [← hmap] at hlen
    have hm₁ : 1 < m₁ := hgt m₁ (by rw [← hmap]; simp)
    have hm₂ : 1 < m₂ := hgt m₂ (by rw [← hmap]; simp)
    have hrest_pos : ∀ f ∈ rest, 0 < f.1 := fun f hf ↦ by
      have hf' : f.1 ∈ ns := by
        rw [← hmap]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hf))
      exact lt_trans Nat.zero_lt_one (hgt f.1 hf')
    have hdim_pos : 0 < kronDim rest := pos_kronDim_of_forall_pos rest hrest_pos
    have htail_gt : 1 < kronDim (⟨m₂, B₂⟩ :: rest) := by
      rw [kronDim_eq_prod, List.map_cons, List.prod_cons, ← kronDim_eq_prod]
      exact lt_of_lt_of_le hm₂ (Nat.le_mul_of_pos_right m₂ hdim_pos)
    have hpair := hasPairFactorization_of_cons hfs
    rw [hasPairFactorization_def] at hpair
    rcases hpair with ⟨hmul, A₁, A₂, eqA⟩
    refine ⟨(m₁, kronDim (⟨m₂, B₂⟩ :: rest)), mem_compatiblePairs_iff.mpr ⟨hmul, hm₁, htail_gt⟩,
      ?_⟩
    rw [hasPairFactorization_def]
    exact ⟨hmul, A₁, A₂, eqA⟩
  · rintro ⟨p, hp, hpair⟩
    obtain ⟨_, h1, h2⟩ := mem_compatiblePairs_iff.mp hp
    rw [isDecomposable_def]
    refine ⟨[p.1, p.2], by simp, ?_, (hasFactorization_pair_iff A p.1 p.2).mpr hpair⟩
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> assumption

/-- Every binary matrix of dimension `n` with `compatiblePairs n = ∅` is prime. -/
theorem isPrimeMatrix_of_compatiblePairs_empty {n : ℕ} (h : compatiblePairs n = ∅)
    (A : Matrix (Fin n) (Fin n) BoolSemifield) : IsPrimeMatrix A := by
  rw [isPrimeMatrix_def, isDecomposable_iff_exists_pair, h]
  simp

/-- A prime dimension `n` has no compatible pairs. -/
theorem compatiblePairs_eq_empty_of_prime {n : ℕ} (hn : n.Prime) : compatiblePairs n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨hmul, h1, h2⟩ := mem_compatiblePairs_iff.mp hp
  have hdvd : p.1 ∣ n := ⟨p.2, hmul.symm⟩
  rcases hn.eq_one_or_self_of_dvd p.1 hdvd with h1' | hn'
  · omega
  · rw [hn'] at hmul
    have hp2 : p.2 = 1 := Nat.mul_left_cancel hn.pos (by simpa using hmul)
    omega

/-- Every binary matrix of prime dimension `n` is prime (`Article.tex:220`). -/
theorem isPrimeMatrix_of_prime {n : ℕ} (hn : n.Prime)
    (A : Matrix (Fin n) (Fin n) BoolSemifield) : IsPrimeMatrix A :=
  isPrimeMatrix_of_compatiblePairs_empty (compatiblePairs_eq_empty_of_prime hn) A

end PrimalityAndDecomposability

section Uniqueness

private theorem exists_ne_zero_entry {m : ℕ} {A : Matrix (Fin m) (Fin m) BoolSemifield}
    (hA : A ≠ 0) : ∃ i j : Fin m, A i j = 1 := by
  by_contra h
  push Not at h
  exact hA (Matrix.ext fun i j ↦ BoolSemifield.ne_one_iff_eq_zero.mp (h i j))

private theorem kroneckerReindex_inj_of_ne_zero {n₁ n₂ : ℕ}
    {A₁ A₁' : Matrix (Fin n₁) (Fin n₁) BoolSemifield}
    {A₂ A₂' : Matrix (Fin n₂) (Fin n₂) BoolSemifield}
    (hKne : kroneckerReindex A₁ A₂ ≠ 0)
    (hK : kroneckerReindex A₁ A₂ = kroneckerReindex A₁' A₂') :
    A₁ = A₁' ∧ A₂ = A₂' := by
  have hKne' : kroneckerReindex A₁' A₂' ≠ 0 := hK ▸ hKne
  have hA1 : A₁ ≠ 0 := fun h ↦ hKne (by simp [h])
  have hA2 : A₂ ≠ 0 := fun h ↦ hKne (by simp [h])
  have hA2' : A₂' ≠ 0 := fun h ↦ hKne' (by simp [h])
  have hentry : ∀ i₁ j₁ : Fin n₁, ∀ i₂ j₂ : Fin n₂,
      A₁ i₁ j₁ * A₂ i₂ j₂ = A₁' i₁ j₁ * A₂' i₂ j₂ := fun i₁ j₁ i₂ j₂ ↦ by
    have hpt := congrArg (fun M ↦ M (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))) hK
    rw [kroneckerReindex_apply_finProdFinEquiv, kroneckerReindex_apply_finProdFinEquiv] at hpt
    exact hpt
  obtain ⟨i₂₀, j₂₀, h20⟩ := exists_ne_zero_entry hA2
  obtain ⟨i₂', j₂', h2'⟩ := exists_ne_zero_entry hA2'
  have hleft : A₁ = A₁' := by
    apply Matrix.ext
    intro i₁ j₁
    by_cases hblock : ∃ i₂ j₂ : Fin n₂, A₁ i₁ j₁ * A₂ i₂ j₂ ≠ 0
    · obtain ⟨i₂, j₂, hnz⟩ := hblock
      have hmul1 : A₁ i₁ j₁ * A₂ i₂ j₂ = 1 := BoolSemifield.ne_zero_iff_eq_one.mp hnz
      have hmul2 : A₁' i₁ j₁ * A₂' i₂ j₂ = 1 := (hentry i₁ j₁ i₂ j₂).symm.trans hmul1
      rcases BoolSemifield.eq_zero_or_eq_one (A₁ i₁ j₁) with ha | ha; · simp [ha] at hmul1
      rcases BoolSemifield.eq_zero_or_eq_one (A₁' i₁ j₁) with ha' | ha'; · simp [ha'] at hmul2
      exact ha.trans ha'.symm
    · push Not at hblock
      have ha : A₁ i₁ j₁ = 0 := by simpa [h20] using hblock i₂₀ j₂₀
      have ha' : A₁' i₁ j₁ = 0 := by
        simpa [h2'] using (hentry i₁ j₁ i₂' j₂').symm.trans (hblock i₂' j₂')
      exact ha.trans ha'.symm
  have hright : A₂ = A₂' := by
    obtain ⟨i₁₀, j₁₀, h10⟩ := exists_ne_zero_entry hA1
    have h10' : A₁' i₁₀ j₁₀ = 1 := hleft ▸ h10
    exact Matrix.ext fun i₂ j₂ ↦ by simpa [h10, h10'] using hentry i₁₀ j₁₀ i₂ j₂
  exact ⟨hleft, hright⟩

private theorem reindex_finCongr_inj {m n : ℕ} {α : Type*} (h : m = n)
    {M N : Matrix (Fin m) (Fin m) α}
    (hMN : Matrix.reindex (finCongr h) (finCongr h) M =
      Matrix.reindex (finCongr h) (finCongr h) N) : M = N := by
  subst h
  simpa [reindex_finCongr_rfl] using hMN

/-- Uniqueness of length-2 binary Kronecker factorization (`\label{lem: uniqueness}`, pair case).
-/
theorem hasPairFactorization_unique {n n₁ n₂ : ℕ}
    (h : n₁ * n₂ = n) {A : Matrix (Fin n) (Fin n) BoolSemifield} (hA : A ≠ 0)
    {A₁ A₁' : Matrix (Fin n₁) (Fin n₁) BoolSemifield}
    {A₂ A₂' : Matrix (Fin n₂) (Fin n₂) BoolSemifield}
    (h1 : A = Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex A₁ A₂))
    (h2 : A = Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex A₁' A₂')) :
    A₁ = A₁' ∧ A₂ = A₂' := by
  have hK : kroneckerReindex A₁ A₂ = kroneckerReindex A₁' A₂' :=
    reindex_finCongr_inj h (h1.symm.trans h2)
  have hKne : kroneckerReindex A₁ A₂ ≠ 0 := fun h0 ↦ hA (by rw [h1, h0]; rfl)
  exact kroneckerReindex_inj_of_ne_zero hKne hK

private theorem reindex_kroneckerReindex_right {α : Type*} [Mul α] {m k₁ k₂ n : ℕ}
    (hk : k₁ = k₂) (hm : m * k₁ = n) (hm' : m * k₂ = n)
    (B : Matrix (Fin m) (Fin m) α) (R : Matrix (Fin k₁) (Fin k₁) α) :
    Matrix.reindex (finCongr hm) (finCongr hm) (kroneckerReindex B R) =
      Matrix.reindex (finCongr hm') (finCongr hm')
        (kroneckerReindex B (Matrix.reindex (finCongr hk) (finCongr hk) R)) := by
  subst hk
  rw [reindex_finCongr_rfl]

/-- Uniqueness of fixed-size multi-factor binary Kronecker factorization for any nonzero matrix
`A ∈ 𝔹^{n × n} \ {0}` (`\label{lem: uniqueness}`, `Article.tex:228-251`). -/
theorem hasFactorization_unique (ns : List ℕ) (hpos : ∀ m ∈ ns, 0 < m) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) BoolSemifield} (hA : A ≠ 0)
    {fs fs' : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield)}
    (hmap : fs.map Sigma.fst = ns) (hmap' : fs'.map Sigma.fst = ns)
    (hfs : IsFactorization A fs) (hfs' : IsFactorization A fs') :
    fs = fs' := by
  induction ns generalizing n A fs fs' with
  | nil =>
    rw [List.map_eq_nil_iff] at hmap hmap'
    exact hmap.trans hmap'.symm
  | cons m ks ih =>
    rcases fs with _ | ⟨⟨m₁, B⟩, rest⟩
    · simp at hmap
    rcases fs' with _ | ⟨⟨m₂, B'⟩, rest'⟩
    · simp at hmap'
    simp only [List.map_cons, List.cons.injEq] at hmap hmap'
    obtain ⟨hm1, hrest⟩ := hmap
    obtain ⟨hm2, hrest'⟩ := hmap'
    subst hm1
    subst hm2
    have hks_pos : ∀ k ∈ ks, 0 < k := fun k hk ↦ hpos k (by simp [hk])
    have hdim : kronDim rest = ks.prod := by rw [kronDim_eq_prod, hrest]
    have hdim' : kronDim rest' = ks.prod := by rw [kronDim_eq_prod, hrest']
    rw [isFactorization_def] at hfs hfs'
    rcases hfs with ⟨hprod1, eqA1⟩
    rcases hfs' with ⟨hprod2, eqA2⟩
    have hm1' : m₂ * kronDim rest = n := by
      simpa only [kronDim_eq_prod, List.map_cons, List.prod_cons] using hprod1
    have hmks : m₂ * ks.prod = n := by rw [← hdim]; exact hm1'
    let T : Matrix (Fin ks.prod) (Fin ks.prod) BoolSemifield :=
      Matrix.reindex (finCongr hdim) (finCongr hdim) (kronProd rest)
    let T' : Matrix (Fin ks.prod) (Fin ks.prod) BoolSemifield :=
      Matrix.reindex (finCongr hdim') (finCongr hdim') (kronProd rest')
    have eqA1' :
        A = Matrix.reindex (finCongr hmks) (finCongr hmks) (kroneckerReindex B T) := by
      rw [eqA1, kronProd_cons]
      exact reindex_kroneckerReindex_right hdim hprod1 hmks B (kronProd rest)
    have eqA2' :
        A = Matrix.reindex (finCongr hmks) (finCongr hmks) (kroneckerReindex B' T') := by
      rw [eqA2, kronProd_cons]
      exact reindex_kroneckerReindex_right hdim' hprod2 hmks B' (kronProd rest')
    obtain ⟨hB, hT⟩ := hasPairFactorization_unique hmks hA eqA1' eqA2'
    have hTne : T ≠ 0 := fun h0 ↦ hA (by rw [eqA1', h0, kroneckerReindex_zero_right]; rfl)
    have hrest_fact : IsFactorization T rest := by rw [isFactorization_def]; exact ⟨hdim, rfl⟩
    have hrest'_fact : IsFactorization T rest' := by rw [isFactorization_def]; exact ⟨hdim', hT⟩
    have htail : rest = rest' := ih hks_pos hTne hrest hrest' hrest_fact hrest'_fact
    rw [hB, htail]

/-- Scaling indeterminacy of the real (or field-valued) Kronecker product (`Article.tex:253`):
`(c • X) ⊗ (c⁻¹ • Y) = X ⊗ Y` for `c ≠ 0`. -/
theorem kroneckerReindex_smul_inv_smul {n₁ n₂ : ℕ} {α : Type*} [Field α]
    (c : α) (hc : c ≠ 0) (X : Matrix (Fin n₁) (Fin n₁) α) (Y : Matrix (Fin n₂) (Fin n₂) α) :
    kroneckerReindex (c • X) (c⁻¹ • Y) = kroneckerReindex X Y := by
  rw [PaperLib.Matrix.smul_kroneckerReindex, PaperLib.Matrix.kroneckerReindex_smul, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

/-- Real-matrix non-uniqueness counterexample (`Article.tex:253`): scaling by `1 / 2` and `2`
produces distinct factorizations of `1 : Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem real_kronecker_nonunique :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ)
      (X X' : Matrix (Fin 2) (Fin 2) ℝ) (Y Y' : Matrix (Fin 2) (Fin 2) ℝ),
      A ≠ 0 ∧
      A = Matrix.reindex (finCongr (by decide : 2 * 2 = 4)) (finCongr (by decide : 2 * 2 = 4))
        (kroneckerReindex X Y) ∧
      A = Matrix.reindex (finCongr (by decide : 2 * 2 = 4)) (finCongr (by decide : 2 * 2 = 4))
        (kroneckerReindex X' Y') ∧
      X ≠ X' ∧ Y ≠ Y' := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Y : Matrix (Fin 2) (Fin 2) ℝ := 1
  let e : Fin (2 * 2) ≃ Fin 4 := finCongr (by decide : 2 * 2 = 4)
  refine ⟨Matrix.reindex e e (kroneckerReindex X Y), X, (1 / 2 : ℝ) • X, Y, (2 : ℝ) • Y,
    ?_, rfl, ?_, ?_, ?_⟩
  · intro h0
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) h0
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply] at h00
    rw [PaperLib.Matrix.kroneckerReindex_one_one] at h00
    simp at h00
  · have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [PaperLib.Matrix.smul_kroneckerReindex, PaperLib.Matrix.kroneckerReindex_smul, smul_smul,
      hhalf, one_smul]
  · intro hX
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hX
    simp only [X, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    norm_num at h00
  · intro hY
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hY
    simp only [Y, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    norm_num at h00

end Uniqueness

section CompatiblePairsBounds

private theorem image_fst_compatiblePairs {n : ℕ} (hn : n ≠ 0) :
    (compatiblePairs n).image Prod.fst = n.divisors \ {1, n} := by
  ext d
  simp only [Finset.mem_image, mem_compatiblePairs_iff, Prod.exists, Finset.mem_sdiff,
    Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨a, b, ⟨hmul, h1, h2⟩, hab⟩
    subst hab
    refine ⟨⟨⟨b, hmul.symm⟩, hn⟩, Nat.ne_of_gt h1, ?_⟩
    intro hdn
    rw [hdn] at hmul
    have hb1 : b = 1 := Nat.mul_left_cancel (Nat.pos_of_ne_zero hn) (by simpa using hmul)
    omega
  · rintro ⟨⟨⟨k, hk⟩, _⟩, hd1, hdn⟩
    have hd_pos : 0 < d :=
      Nat.pos_of_ne_zero fun h0 ↦ by subst h0; rw [zero_mul] at hk; exact hn hk
    have hk_pos : 0 < k :=
      Nat.pos_of_ne_zero fun h0 ↦ by subst h0; rw [mul_zero] at hk; exact hn hk
    have h1d : 1 < d := Nat.lt_of_le_of_ne hd_pos (Ne.symm hd1)
    have h1k : 1 < k :=
      Nat.lt_of_le_of_ne hk_pos fun h1k ↦ hdn (by simpa [← h1k] using hk.symm)
    exact ⟨d, k, ⟨hk.symm, h1d, h1k⟩, rfl⟩

/-- Exact cardinality of the set of compatible pairs (`Article.tex:354-361`):
`|𝒞| = ∏_{p ∣ n} (v_p(n) + 1) - 2`. -/
theorem card_compatiblePairs {n : ℕ} (hn : n ≠ 0) :
    (compatiblePairs n).card = (∏ p ∈ n.primeFactors, (n.factorization p + 1)) - 2 := by
  have hinj : Set.InjOn Prod.fst (compatiblePairs n : Set (ℕ × ℕ)) := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, mem_compatiblePairs_iff] at hp hq
    have hp1 : 0 < p.1 := by omega
    have h2 : p.2 = q.2 :=
      Nat.mul_left_cancel hp1 (hp.1.trans hq.1.symm |>.trans (by rw [hpq]))
    exact Prod.ext hpq h2
  have hcard1 : (compatiblePairs n).card = (n.divisors \ {1, n}).card := by
    rw [← Finset.card_image_of_injOn hinj, image_fst_compatiblePairs hn]
  rw [hcard1, ← Nat.card_divisors hn]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | hxn
      · exact Nat.one_mem_divisors.mpr hn
      · rw [hxn]
        exact Nat.mem_divisors_self n hn
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hn1.symm]

/-- Divisor count bound `d(n) ≤ 2 * Nat.sqrt n` for every `n : ℕ`. -/
theorem card_divisors_le_two_mul_sqrt (n : ℕ) : n.divisors.card ≤ 2 * Nat.sqrt n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let S : Finset ℕ := Finset.Icc 1 (Nat.sqrt n)
  have hsub : n.divisors ⊆ S ∪ S.image (fun k ↦ n / k) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rcases hd with ⟨hdvd, _⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hn (by simpa [h0] using hdvd)
    have hq_pos : 0 < n / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hd_pos
    have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
    rcases Nat.le_sqrt_of_eq_mul hmul with hle | hle
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd_pos, hle⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n / d, ?_, ?_⟩)
      · exact Finset.mem_Icc.mpr ⟨hq_pos, hle⟩
      · calc
          n / (n / d) = (d * (n / d)) / (n / d) := by rw [← hmul]
          _ = d := Nat.mul_div_left d hq_pos
  have hcardS : S.card = Nat.sqrt n := by simp [S]
  calc
    n.divisors.card ≤ (S ∪ S.image (fun k ↦ n / k)).card := Finset.card_le_card hsub
    _ ≤ S.card + (S.image (fun k ↦ n / k)).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * Nat.sqrt n := by omega

/-- Repaired upper bound on the number of compatible pairs: `|𝒞| ≤ 2 * Nat.sqrt n`. -/
theorem card_compatiblePairs_le_two_mul_sqrt (n : ℕ) :
    (compatiblePairs n).card ≤ 2 * Nat.sqrt n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [compatiblePairs_def]
    simp
  have hle : (compatiblePairs n).card ≤ n.divisors.card := by
    rw [card_compatiblePairs hn, Nat.card_divisors hn]
    exact Nat.sub_le _ 2
  exact hle.trans (card_divisors_le_two_mul_sqrt n)

/-- Refutation of the prose claim `|𝒞| ≤ √n` at `Article.tex:506`: for `n = 12`, there are `4`
compatible pairs `(2, 6), (3, 4), (4, 3), (6, 2)`, whereas `√12 < 4`. -/
theorem erratum_compatiblePairs_not_le_sqrt :
    (compatiblePairs 12).card = 4 ∧ Real.sqrt (12 : ℝ) < ((compatiblePairs 12).card : ℝ) := by
  have hcard : (compatiblePairs 12).card = 4 := by
    rw [compatiblePairs_def]
    decide
  refine ⟨hcard, ?_⟩
  rw [hcard]
  norm_num [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 4)]

end CompatiblePairsBounds

section RandomFactorizability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Discrete measurable space on `BoolSemifield` used for the i.i.d. `Be(1/2)` binary matrix
measure. -/
scoped instance instMeasurableSpaceBoolSemifield : MeasurableSpace BoolSemifield := ⊤

/-- Witness that `BoolSemifield` has the discrete measurable space. -/
scoped instance instDiscreteMeasurableSpaceBoolSemifield :
    DiscreteMeasurableSpace BoolSemifield :=
  ⟨fun _ ↦ trivial⟩

/-- Discrete measurable singleton class on `Matrix (Fin n) (Fin n) BoolSemifield`. -/
scoped instance instMeasurableSingletonClassBoolMatrix (n : ℕ) :
    MeasurableSingletonClass (Matrix (Fin n) (Fin n) BoolSemifield) where
  measurableSet_singleton A := by
    have h : ({A} : Set (Matrix (Fin n) (Fin n) BoolSemifield)) =
        ⋂ p : Fin n × Fin n,
          (fun M : Matrix (Fin n) (Fin n) BoolSemifield ↦ M p.1 p.2) ⁻¹' {A p.1 p.2} := by
      ext M
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage, Matrix.ext_iff,
        Prod.forall]
    rw [h]
    exact MeasurableSet.iInter fun p ↦ Matrix.measurable_apply (MeasurableSet.of_discrete)

/-- Measurable equivalence identifying flattened entry functions `Fin n × Fin n → BoolSemifield`
with `n × n` matrices over `BoolSemifield`. -/
def matrixEntryMeasurableEquiv (n : ℕ) :
    (Fin n × Fin n → BoolSemifield) ≃ᵐ Matrix (Fin n) (Fin n) BoolSemifield where
  toEquiv := (Equiv.curry (Fin n) (Fin n) BoolSemifield).trans Matrix.of
  measurable_toFun := Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply

@[simp]
theorem matrixEntryMeasurableEquiv_apply (n : ℕ) (f : Fin n × Fin n → BoolSemifield) :
    matrixEntryMeasurableEquiv n f = Matrix.of (fun i j ↦ f (i, j)) := by rfl

@[simp]
theorem matrixEntryMeasurableEquiv_symm_apply (n : ℕ)
    (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    (matrixEntryMeasurableEquiv n).symm A = fun p ↦ A p.1 p.2 := by rfl

private noncomputable def fairBernoulliBool : Measure BoolSemifield :=
  bernoulliMeasure (1 : BoolSemifield) 0 ⟨1 / 2, by norm_num, by norm_num⟩

private theorem fairBernoulliBool_singleton (b : BoolSemifield) :
    fairBernoulliBool {b} = (2 : ℝ≥0∞)⁻¹ := by
  have hs : MeasurableSet ({b} : Set BoolSemifield) := MeasurableSet.of_discrete
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ((1 / 2 : NNReal) : ℝ≥0∞) := by norm_num
  rcases BoolSemifield.eq_zero_or_eq_one b with rfl | rfl
  · have h1 : (1 : BoolSemifield) ∉ ({0} : Set BoolSemifield) := by decide
    have h0 : (0 : BoolSemifield) ∈ ({0} : Set BoolSemifield) := rfl
    rw [fairBernoulliBool, bernoulliMeasure_apply_of_notMem_of_mem _ hs h1 h0,
      hhalf, ENNReal.coe_inj]
    ext
    simp [unitInterval.coe_symm_eq]
    norm_num
  · have h1 : (1 : BoolSemifield) ∈ ({1} : Set BoolSemifield) := rfl
    have h0 : (0 : BoolSemifield) ∉ ({1} : Set BoolSemifield) := by decide
    rw [fairBernoulliBool, bernoulliMeasure_apply_of_mem_of_notMem _ hs h1 h0,
      hhalf, ENNReal.coe_inj]
    ext
    norm_num

/-- Product probability measure of i.i.d. `Be(1/2)` entries on
`Matrix (Fin n) (Fin n) BoolSemifield` (`lem: random_matrix_factorizability`,
`Article.tex:364-373`). -/
noncomputable def iidBernoulliMatrixMeasure (n : ℕ) :
    Measure (Matrix (Fin n) (Fin n) BoolSemifield) :=
  (Measure.pi fun _ : Fin n × Fin n ↦ fairBernoulliBool).map (matrixEntryMeasurableEquiv n)

theorem iidBernoulliMatrixMeasure_def (n : ℕ) :
    iidBernoulliMatrixMeasure n =
      (Measure.pi fun _ : Fin n × Fin n ↦
        bernoulliMeasure (1 : BoolSemifield) 0 ⟨1 / 2, by norm_num, by norm_num⟩).map
        (matrixEntryMeasurableEquiv n) := by rfl

/-- `iidBernoulliMatrixMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureIidBernoulliMatrixMeasure (n : ℕ) :
    IsProbabilityMeasure (iidBernoulliMatrixMeasure n) := by
  rw [iidBernoulliMatrixMeasure]
  have : IsProbabilityMeasure fairBernoulliBool := by
    rw [fairBernoulliBool]; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff
    (matrixEntryMeasurableEquiv n).measurable.aemeasurable).mpr inferInstance

/-- Every binary matrix `A ∈ 𝔹^{n × n}` has measure `(2 ^ (n ^ 2))⁻¹` under
`iidBernoulliMatrixMeasure n`. -/
theorem iidBernoulliMatrixMeasure_singleton (n : ℕ)
    (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    iidBernoulliMatrixMeasure n {A} = ((2 : ℝ≥0∞) ^ (n ^ 2))⁻¹ := by
  have : IsProbabilityMeasure fairBernoulliBool := by
    rw [fairBernoulliBool]; infer_instance
  rw [iidBernoulliMatrixMeasure, (matrixEntryMeasurableEquiv n).map_apply]
  have hpre :
      (matrixEntryMeasurableEquiv n) ⁻¹' {A} = {(matrixEntryMeasurableEquiv n).symm A} := by
    ext f
    exact (matrixEntryMeasurableEquiv n).toEquiv.eq_symm_apply.symm
  rw [hpre, Measure.pi_singleton]
  simp only [fairBernoulliBool_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]
  rw [← sq, ENNReal.inv_pow]

/-- Any finite subset `S ⊆ 𝔹^{n × n}` has measure `S.card / 2 ^ (n ^ 2)`. -/
theorem iidBernoulliMatrixMeasure_set (n : ℕ)
    (S : Finset (Matrix (Fin n) (Fin n) BoolSemifield)) :
    iidBernoulliMatrixMeasure n (S : Set (Matrix (Fin n) (Fin n) BoolSemifield)) =
      (S.card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n ^ 2) := by
  rw [← sum_measure_singleton]
  simp [iidBernoulliMatrixMeasure_singleton, div_eq_mul_inv]

/-- Real-valued probability of any finite set `S ⊆ 𝔹^{n × n}` under
`iidBernoulliMatrixMeasure n`. -/
theorem iidBernoulliMatrixMeasure_set_real (n : ℕ)
    (S : Finset (Matrix (Fin n) (Fin n) BoolSemifield)) :
    (iidBernoulliMatrixMeasure n).real (S : Set (Matrix (Fin n) (Fin n) BoolSemifield)) =
      (S.card : ℝ) / (2 : ℝ) ^ (n ^ 2) := by
  rw [Measure.real, iidBernoulliMatrixMeasure_set, ENNReal.toReal_div]
  simp

private theorem card_boolMatrix (n : ℕ) :
    Fintype.card (Matrix (Fin n) (Fin n) BoolSemifield) = 2 ^ (n ^ 2) := by
  change Fintype.card (Fin n → Fin n → BoolSemifield) = 2 ^ (n ^ 2)
  simp [BoolSemifield.card_eq_two, ← pow_mul, sq]

/-- Exact number of `(n₁, n₂)`-factorizable matrices in `𝔹^{n × n}` for `n₁ * n₂ = n`:
`1 + (2 ^ (n₁ ^ 2) - 1) * (2 ^ (n₂ ^ 2) - 1)` (correcting `2^{n_1^1 + n_2^2}` in
`Article.tex:368, 372`). -/
theorem card_hasPairFactorization {n n₁ n₂ : ℕ} (h : n₁ * n₂ = n) :
    (@Finset.filter (Matrix (Fin n) (Fin n) BoolSemifield)
      (fun A ↦ HasPairFactorization A n₁ n₂) (Classical.decPred _) Finset.univ).card =
      1 + (2 ^ (n₁ ^ 2) - 1) * (2 ^ (n₂ ^ 2) - 1) := by
  classical
  let S : Finset (Matrix (Fin n) (Fin n) BoolSemifield) :=
    @Finset.filter (Matrix (Fin n) (Fin n) BoolSemifield)
      (fun A ↦ HasPairFactorization A n₁ n₂) (Classical.decPred _) Finset.univ
  change S.card = _
  have hzero : (0 : Matrix (Fin n) (Fin n) BoolSemifield) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hasPairFactorization_def]
    exact ⟨h, 0, 0, by simp⟩
  let S₁ : Finset (Matrix (Fin n₁) (Fin n₁) BoolSemifield) := Finset.univ.erase 0
  let S₂ : Finset (Matrix (Fin n₂) (Fin n₂) BoolSemifield) := Finset.univ.erase 0
  let f : Matrix (Fin n₁) (Fin n₁) BoolSemifield × Matrix (Fin n₂) (Fin n₂) BoolSemifield →
      Matrix (Fin n) (Fin n) BoolSemifield :=
    fun p ↦ Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex p.1 p.2)
  have hbij : Finset.image f (S₁ ×ˢ S₂) = S.erase 0 := by
    ext A
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
      true_and, Prod.exists, S, S₁, S₂, Finset.mem_filter, hasPairFactorization_def]
    constructor
    · rintro ⟨A₁, A₂, ⟨hA1, hA2⟩, rfl⟩
      refine ⟨?_, h, A₁, A₂, rfl⟩
      intro h0
      have h0' : Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex A₁ A₂) =
          Matrix.reindex (finCongr h) (finCongr h) 0 := by simpa [f] using h0
      rcases (kroneckerReindex_eq_zero_iff A₁ A₂).mp (reindex_finCongr_inj h h0') with h1 | h2
      · exact hA1 h1
      · exact hA2 h2
    · rintro ⟨hAne, h', A₁, A₂, rfl⟩
      have hK : kroneckerReindex A₁ A₂ ≠ 0 := fun h0 ↦ hAne (by simp [h0])
      exact ⟨A₁, A₂, ⟨fun h0 ↦ hK (by rw [h0, kroneckerReindex_zero_left]),
        fun h0 ↦ hK (by rw [h0, kroneckerReindex_zero_right])⟩, rfl⟩
  have hinj : Set.InjOn f ((S₁ ×ˢ S₂ : Finset _) : Set _) := by
    rintro ⟨A₁, A₂⟩ hp ⟨A₁', A₂'⟩ _ hfeq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
      S₁, S₂] at hp
    have hKne : kroneckerReindex A₁ A₂ ≠ 0 := by
      rw [ne_eq, kroneckerReindex_eq_zero_iff]; exact not_or.mpr hp
    obtain ⟨h1, h2⟩ := kroneckerReindex_inj_of_ne_zero hKne (reindex_finCongr_inj h hfeq)
    exact Prod.ext h1 h2
  have hS1 : S₁.card = 2 ^ (n₁ ^ 2) - 1 := by simp [S₁, Finset.card_erase_of_mem, card_boolMatrix]
  have hS2 : S₂.card = 2 ^ (n₂ ^ 2) - 1 := by simp [S₂, Finset.card_erase_of_mem, card_boolMatrix]
  have hcard_erase : (S.erase 0).card = (2 ^ (n₁ ^ 2) - 1) * (2 ^ (n₂ ^ 2) - 1) := by
    rw [← hbij, Finset.card_image_of_injOn hinj, Finset.card_product, hS1, hS2]
  have hsplit := Finset.card_erase_add_one hzero
  omega

/-- Upper bound `#{A | HasPairFactorization A n₁ n₂} ≤ 2 ^ (n₁ ^ 2 + n₂ ^ 2)`. -/
theorem card_hasPairFactorization_le {n n₁ n₂ : ℕ} (h : n₁ * n₂ = n) :
    (@Finset.filter (Matrix (Fin n) (Fin n) BoolSemifield)
      (fun A ↦ HasPairFactorization A n₁ n₂) (Classical.decPred _) Finset.univ).card ≤
      2 ^ (n₁ ^ 2 + n₂ ^ 2) := by
  rw [card_hasPairFactorization h, pow_add]
  have ha : 1 ≤ 2 ^ (n₁ ^ 2) := Nat.one_le_pow _ _ (by decide)
  have hb : 1 ≤ 2 ^ (n₂ ^ 2) := Nat.one_le_pow _ _ (by decide)
  calc
    1 + (2 ^ (n₁ ^ 2) - 1) * (2 ^ (n₂ ^ 2) - 1)
      ≤ 2 ^ (n₂ ^ 2) + (2 ^ (n₁ ^ 2) - 1) * (2 ^ (n₂ ^ 2) - 1) := Nat.add_le_add_right hb _
    _ ≤ 2 ^ (n₂ ^ 2) + (2 ^ (n₁ ^ 2) - 1) * 2 ^ (n₂ ^ 2) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)) _
    _ = (1 + (2 ^ (n₁ ^ 2) - 1)) * 2 ^ (n₂ ^ 2) := by rw [add_mul, one_mul]
    _ = 2 ^ (n₁ ^ 2) * 2 ^ (n₂ ^ 2) := by rw [Nat.add_sub_cancel' ha]

/-- Union bound for random binary matrix factorizability
(`\label{lem: random_matrix_factorizability}` with the corrected exponent `n₁^2 + n₂^2` in place
of `n₁^1 + n₂^2`). -/
theorem random_matrix_factorizability (n : ℕ) :
    iidBernoulliMatrixMeasure n {A | IsDecomposable A} ≤
      ∑ p ∈ compatiblePairs n, (2 : ℝ≥0∞) ^ (p.1 ^ 2 + p.2 ^ 2) / (2 : ℝ≥0∞) ^ (n ^ 2) := by
  classical
  have hset : {A : Matrix (Fin n) (Fin n) BoolSemifield | IsDecomposable A} =
      ⋃ p ∈ compatiblePairs n, {A | HasPairFactorization A p.1 p.2} := by
    ext A; simp [isDecomposable_iff_exists_pair]
  rw [hset]
  refine (measure_biUnion_finset_le (compatiblePairs n) _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  let S : Finset (Matrix (Fin n) (Fin n) BoolSemifield) :=
    @Finset.filter (Matrix (Fin n) (Fin n) BoolSemifield)
      (fun A ↦ HasPairFactorization A p.1 p.2) (Classical.decPred _) Finset.univ
  have hS : {A : Matrix (Fin n) (Fin n) BoolSemifield | HasPairFactorization A p.1 p.2} =
      (S : Set _) := by ext A; simp [S]
  rw [hS, iidBernoulliMatrixMeasure_set]
  exact ENNReal.div_le_div_right
    (by exact_mod_cast card_hasPairFactorization_le (mem_compatiblePairs_iff.mp hp).1) _

/-- Real-valued union bound for random binary matrix factorizability. -/
theorem random_matrix_factorizability_real (n : ℕ) :
    (iidBernoulliMatrixMeasure n).real {A | IsDecomposable A} ≤
      ∑ p ∈ compatiblePairs n, (2 : ℝ) ^ (p.1 ^ 2 + p.2 ^ 2) / (2 : ℝ) ^ (n ^ 2) := by
  have hne : ∑ p ∈ compatiblePairs n,
      (2 : ℝ≥0∞) ^ (p.1 ^ 2 + p.2 ^ 2) / (2 : ℝ≥0∞) ^ (n ^ 2) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun p _ ↦ ENNReal.div_ne_top (by simp) (by simp)
  have hle := ENNReal.toReal_mono hne (random_matrix_factorizability n)
  rw [ENNReal.toReal_sum (fun p _ ↦ ENNReal.div_ne_top (by simp) (by simp))] at hle
  simpa [Measure.real, ENNReal.toReal_div] using hle

/-- Refutation of the literal exponent `n₁^1 + n₂^2` at `Article.tex:368, 372`: for `n = 4`,
the true factorizability probability is `226 / 65536`, strictly exceeding the literal bound
`64 / 65536`. -/
theorem erratum_random_matrix_fin_four :
    (iidBernoulliMatrixMeasure 4).real {A | IsDecomposable A} = 226 / 65536 ∧
      (∑ p ∈ compatiblePairs 4,
        (2 : ℝ) ^ (p.1 ^ 1 + p.2 ^ 2) / (2 : ℝ) ^ (4 ^ 2)) = 64 / 65536 ∧
      (∑ p ∈ compatiblePairs 4,
        (2 : ℝ) ^ (p.1 ^ 1 + p.2 ^ 2) / (2 : ℝ) ^ (4 ^ 2)) <
        (iidBernoulliMatrixMeasure 4).real {A | IsDecomposable A} := by
  classical
  have hcp : compatiblePairs 4 = {(2, 2)} := by rw [compatiblePairs_def]; decide
  let S : Finset (Matrix (Fin 4) (Fin 4) BoolSemifield) :=
    @Finset.filter (Matrix (Fin 4) (Fin 4) BoolSemifield)
      (fun A ↦ HasPairFactorization A 2 2) (Classical.decPred _) Finset.univ
  have hset : {A : Matrix (Fin 4) (Fin 4) BoolSemifield | IsDecomposable A} = (S : Set _) := by
    ext A; simp [S, isDecomposable_iff_exists_pair, hcp]
  have hprob : (iidBernoulliMatrixMeasure 4).real {A | IsDecomposable A} = 226 / 65536 := by
    rw [hset, iidBernoulliMatrixMeasure_set_real,
      card_hasPairFactorization (by decide : 2 * 2 = 4)]
    norm_num
  have hbad : (∑ p ∈ compatiblePairs 4,
      (2 : ℝ) ^ (p.1 ^ 1 + p.2 ^ 2) / (2 : ℝ) ^ (4 ^ 2)) = 64 / 65536 := by rw [hcp]; norm_num
  refine ⟨hprob, hbad, ?_⟩
  rw [hprob, hbad]; norm_num

end RandomFactorizability

section MaximalMatrices

/-- The identity matrix `1 ∈ 𝔹^{n × n}` is maximal whenever `compatiblePairs n` is nonempty
(`Article.tex:381`). -/
theorem identity_isMaximalMatrix {n : ℕ} (h : (compatiblePairs n).Nonempty) :
    IsMaximalMatrix (1 : Matrix (Fin n) (Fin n) BoolSemifield) := by
  have hpair : ∀ p ∈ compatiblePairs n,
      HasPairFactorization (1 : Matrix (Fin n) (Fin n) BoolSemifield) p.1 p.2 := by
    intro p hp
    rw [hasPairFactorization_def]
    refine ⟨(mem_compatiblePairs_iff.mp hp).1, 1, 1, ?_⟩
    rw [PaperLib.Matrix.kroneckerReindex_one_one]
    ext i j; simp [Matrix.one_apply]
  rcases h with ⟨p₀, hp₀⟩
  rw [isMaximalMatrix_def]
  exact ⟨(isDecomposable_iff_exists_pair 1).mpr ⟨p₀, hp₀, hpair p₀ hp₀⟩, hpair⟩

/-- The all-ones matrix in `𝔹^{n × n}` is maximal whenever `compatiblePairs n` is nonempty
(`Article.tex:381`). -/
theorem allOnes_isMaximalMatrix {n : ℕ} (h : (compatiblePairs n).Nonempty) :
    IsMaximalMatrix (Matrix.of fun _ _ : Fin n ↦ (1 : BoolSemifield)) := by
  have hpair : ∀ p ∈ compatiblePairs n,
      HasPairFactorization (Matrix.of fun _ _ : Fin n ↦ (1 : BoolSemifield)) p.1 p.2 := by
    intro p hp
    rw [hasPairFactorization_def]
    refine ⟨(mem_compatiblePairs_iff.mp hp).1, Matrix.of fun _ _ ↦ 1,
      Matrix.of fun _ _ ↦ 1, ?_⟩
    ext i j; simp [PaperLib.Matrix.kroneckerReindex_apply]
  rcases h with ⟨p₀, hp₀⟩
  rw [isMaximalMatrix_def]
  exact ⟨(isDecomposable_iff_exists_pair _).mpr ⟨p₀, hp₀, hpair p₀ hp₀⟩, hpair⟩

/-- Constructive splitting of any basis matrix `E_{ij}` along `n₁ * n₂ = n` using Euclidean
division (`Fin.divNat` and `Fin.modNat`, `Article.tex:398-406`). -/
theorem basisMatrix_eq_reindex_kroneckerReindex {n n₁ n₂ : ℕ} (h : n₁ * n₂ = n)
    (i j : Fin n) :
    basisMatrix i j =
      Matrix.reindex (finCongr h) (finCongr h)
        (kroneckerReindex
          (basisMatrix ((finCongr h).symm i).divNat ((finCongr h).symm j).divNat)
          (basisMatrix ((finCongr h).symm i).modNat ((finCongr h).symm j).modNat)) := by
  rw [kroneckerReindex_basisMatrix]
  have hi : finProdFinEquiv
      (((finCongr h).symm i).divNat, ((finCongr h).symm i).modNat) = (finCongr h).symm i :=
    finProdFinEquiv.apply_symm_apply ((finCongr h).symm i)
  have hj : finProdFinEquiv
      (((finCongr h).symm j).divNat, ((finCongr h).symm j).modNat) = (finCongr h).symm j :=
    finProdFinEquiv.apply_symm_apply ((finCongr h).symm j)
  rw [hi, hj]
  ext r c
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, basisMatrix_apply,
    Equiv.symm_apply_eq, Equiv.apply_symm_apply]

/-- Every basis matrix `E_{ij}` admits an `(n₁, n₂)` factorization whenever `n₁ * n₂ = n`. -/
theorem hasPairFactorization_basisMatrix {n n₁ n₂ : ℕ} (h : n₁ * n₂ = n) (i j : Fin n) :
    HasPairFactorization (basisMatrix i j) n₁ n₂ := by
  rw [hasPairFactorization_def]
  exact ⟨h, _, _, basisMatrix_eq_reindex_kroneckerReindex h i j⟩

/-- Every decomposable basis matrix `E_{ij}` is maximal
(`\label{lem: maximal_basis_matrix}`, `Article.tex:393-408`). -/
theorem maximal_basis_matrix {n : ℕ} (i j : Fin n)
    (hdec : IsDecomposable (basisMatrix i j)) :
    IsMaximalMatrix (basisMatrix i j) := by
  rw [isMaximalMatrix_def]
  exact ⟨hdec, fun p hp ↦ hasPairFactorization_basisMatrix (mem_compatiblePairs_iff.mp hp).1 i j⟩

end MaximalMatrices

end Papers.arxiv_2510_25292
