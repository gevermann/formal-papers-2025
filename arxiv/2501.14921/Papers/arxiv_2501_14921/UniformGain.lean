module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana G. F. Souza, Sueli I. R. Costa,
   "Achieving uniform side information gain with multilevel lattice codes over the ring of
   integers", arXiv:2501.14921 (v1), https://arxiv.org/abs/2501.14921. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14921.CRTLatticeIndexCode

/-!
# CRT Lattice Index Coding with Uniform Side Information Gain

This module formalizes under standard Lean axioms Section V (through Example 2 and Table I) of
Juliana G. F. Souza and Sueli I. R. Costa, *"Achieving uniform side information gain with
multilevel lattice codes over the ring of integers"* (`arXiv:2501.14921v1`); Remark 3 and
Figure 3 are formalized in `Papers.arxiv_2501_14921.GaussianRemark`:
1. **Canonical-basis CRT lattice index codes**: `canonicalBasisCode` with a common canonical
   generator $\mathbf{e}_{l_0}$, achieving $d_0 = 1$, $d_S = \prod_{j \in S} p_j$,
   $R_S = \frac{k}{n} \log_2(d_S / d_0)$, and uniform gain
   $\Gamma(\mathcal{C}, S) = \frac{n}{k} \cdot 20 \log_{10} 2$ ($\to 20 \log_{10} 2$ for
   $k = n - 1$), wired directly to `crtSideInfoGain` and `crtOverallSideInfoGain`.
2. **Sum-of-$N$-squares rank-$1$ cyclic codes**: `cyclicGeneratorCode`, squared-norm divisibility
   by $q$ when $\sum_{i=1}^N x_i^2 = q$, minimum distance $\sqrt{q}$ for both the code and its
   Construction A lattice, congruence invariance, and the two four-square decompositions of
   $q = 133 = 7 \cdot 19$ with both sign choices $\lambda_1 = \pm 1, \lambda_2 = \pm 3$.
3. **Cartesian-product codes, uniform gain for sum-of-$N$-squares CRT codes, and $q = 561$**:
   `intBlockGenerator`, `blockGenerator`, `cartesianCyclicCode`, generator rank
   `codeMinGenRank = m`, CRT subcode lattice decomposition,
   $d_S = (\prod_{j \in S} p_j) \sqrt{\prod_{j \in S^c} p_j}$, $R_S = \frac{2}{N} \log_2(d_S/d_0)$,
   uniform gain $\Gamma(\mathcal{C}, S) = \frac{N}{2} \cdot 20 \log_{10} 2$ wired to
   `crtSideInfoGain` and `crtOverallSideInfoGain`, and the explicit $p = (3, 11, 17)$,
   $q = 561 = 13^2 + 14^2 + 14^2$ table across all non-trivial index sets $S$.

## Main declarations
- Section V.1: `canonicalBasisCode`, `card_canonicalBasisCode`, `codeMinDist_canonicalBasisCode`,
  `minNorm_constructionALattice_canonicalBasisCode`, `minNorm_crtSubcodeLattice_canonicalBasis`,
  `sideInfoRate_canonicalBasis_eq_mul_logb_div`, `sideInfoGain_canonicalBasis`,
  `hasUniformSideInfoGain_canonicalBasis`, `overallSideInfoGain_canonicalBasis`,
  `crtSideInfoGain_canonicalBasis`, `crtOverallSideInfoGain_canonicalBasis`,
  `tendsto_canonicalBasis_gain_sub_one`, `nonvacuity_canonicalBasis_code`,
  `canonicalBasis_sub_one_gain_tendsto`.
- Section V.2: `cyclicGeneratorCode`, `dvd_sum_sq_of_mem_cyclicGeneratorCode`,
  `codeMinDist_cyclicGeneratorCode`, `minNorm_constructionALattice_cyclicGeneratorCode`,
  `cyclicGeneratorCode_eq_of_isUnit_smul`, `mem_cyclicGeneratorCode_intCast_iff`,
  `forall_mem_cyclicGeneratorCode_iff`, `example1_four_square_decompositions`,
  `not_exists_example1_bad_decomposition`, `example1_good_decomposition_minDist`,
  `example1_crtCode_and_both_signs`.
- Section V.3: `intBlockGenerator`, `blockGenerator`, `cartesianCyclicCode`,
  `cartesianCyclicCodeEquivPi`, `codeMinDist_cartesianCyclicCode`,
  `minNorm_constructionALattice_cartesianCyclicCode`, `card_cartesianCyclicCode`,
  `finrank_cartesianCyclicCode`, `codeMinGenRank_cartesianCyclicCode`,
  `HasSubsetSumSquaresCongruence`, `minNorm_constructionPiALattice_cartesianCyclicCode`,
  `minNorm_crtSubcodeLattice_cartesianCyclicCode`,
  `sideInfoRate_cartesianCyclicCode_eq_two_div_mul_logb`, `sideInfoGain_cartesianCyclicCode`,
  `hasUniformSideInfoGain_cartesianCyclicCode`, `overallSideInfoGain_cartesianCyclicCode`,
  `crtSideInfoGain_cartesianCyclicCode`, `crtOverallSideInfoGain_cartesianCyclicCode`,
  `example2_hasSubsetSumSquaresCongruence`, `example2_table_values`, `example2_overall_gain`.

## Source correspondence
- Section V, lines 411–428: `canonicalBasisCode`, `minNorm_crtSubcodeLattice_canonicalBasis`,
  `sideInfoGain_canonicalBasis`, `crtSideInfoGain_canonicalBasis`,
  `crtOverallSideInfoGain_canonicalBasis`, `tendsto_canonicalBasis_gain_sub_one`,
  `nonvacuity_canonicalBasis_code`, `canonicalBasis_sub_one_gain_tendsto`.
- Lemma 1, Equation (8), Example 1
  (lines 438–456): `codeMinDist_cyclicGeneratorCode`, `example1_four_square_decompositions`,
  `not_exists_example1_bad_decomposition`, `example1_good_decomposition_minDist`,
  `example1_crtCode_and_both_signs`.
- Remark 2, Theorem 1, Example 2, Table I (lines 458–528): `cartesianCyclicCode`,
  `cartesianCyclicCodeEquivPi`, `codeMinGenRank_cartesianCyclicCode`,
  `minNorm_crtSubcodeLattice_cartesianCyclicCode`, `sideInfoGain_cartesianCyclicCode`,
  `crtSideInfoGain_cartesianCyclicCode`, `crtOverallSideInfoGain_cartesianCyclicCode`,
  `hasUniformSideInfoGain_cartesianCyclicCode`, `example2_table_values`, `example2_overall_gain`.

## Source discrepancy notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2501_14921
open EuclideanGeometry Function MeasureTheory Metric Module Set Submodule
open scoped BigOperators Pointwise RealInnerProductSpace Topology
private theorem nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) h; simp at h0⟩
private theorem one_lt_prod_nat_of_nonempty {ι : Type*} (s : Finset ι) {f : ι → ℕ}
    (hf : ∀ i ∈ s, 1 < f i) (hs : s.Nonempty) : 1 < ∏ i ∈ s, f i := by
  classical
  obtain ⟨i₀, hi₀⟩ := hs; rw [← Finset.mul_prod_erase s f hi₀]
  have h1 : 1 < f i₀ := hf i₀ hi₀
  have h2 : 1 ≤ ∏ i ∈ s.erase i₀, f i :=
    Finset.one_le_prod fun i hi ↦ (hf i (Finset.mem_of_mem_erase hi)).le
  nlinarith
/-! ### Section V.1: Canonical Basis Construction Achieving the Same-Rank Upper Bound -/
section CanonicalBasisConstruction
/-- Linear code over $\mathbb{Z}_q^n$ generated by $\{\mathbf{e}_l \mid l \in J\}$. -/
def canonicalBasisCode (q : ℕ) {n : ℕ} (J : Finset (Fin n)) :
    Submodule (ZMod q) (Fin n → ZMod q) :=
  Submodule.span (ZMod q) ((fun l : Fin n ↦ Pi.single l (1 : ZMod q)) '' (J : Set (Fin n)))
/-- Definitional unfolding of `canonicalBasisCode`. -/
theorem canonicalBasisCode_def (q : ℕ) {n : ℕ} (J : Finset (Fin n)) :
    canonicalBasisCode q J = Submodule.span (ZMod q)
      ((fun l : Fin n ↦ Pi.single l (1 : ZMod q)) '' (J : Set (Fin n))) := by rfl
/-- For $l \in J$, the canonical basis vector $\mathbf{e}_l$ belongs to `canonicalBasisCode q J`. -/
theorem single_one_mem_canonicalBasisCode (q : ℕ) {n : ℕ} {J : Finset (Fin n)} {l : Fin n}
    (hl : l ∈ J) : Pi.single l (1 : ZMod q) ∈ canonicalBasisCode q J :=
  Submodule.subset_span ⟨l, hl, rfl⟩
/-- $c \in \mathrm{canonicalBasisCode}\ q\ J$ if and only if $c_i = 0$ for all $i \notin J$. -/
@[simp, grind =]
theorem mem_canonicalBasisCode_iff {q n : ℕ} {J : Finset (Fin n)} {c : Fin n → ZMod q} :
    c ∈ canonicalBasisCode q J ↔ ∀ i ∉ J, c i = 0 := by
  constructor
  · intro hc; refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨l, hl, rfl⟩ i hi; exact Pi.single_eq_of_ne (by rintro rfl; exact hi hl) 1
    · intro i _; rfl
    · intro x y _ _ hx hy i hi; simp [hx i hi, hy i hi]
    · intro a x _ hx i hi; simp [hx i hi]
  · intro hc
    have hsum : ∑ l ∈ J, c l • Pi.single l (1 : ZMod q) = c := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; by_cases hi : i ∈ J
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; rw [Pi.single_eq_of_ne (Ne.symm hli), mul_zero]
        · intro hi'; exact (hi' hi).elim
      · rw [hc i hi]; refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [Pi.single_eq_of_ne (by rintro rfl; exact hi hl), mul_zero]
    rw [← hsum]; exact Submodule.sum_mem _ fun l hl ↦
      Submodule.smul_mem _ (c l) (single_one_mem_canonicalBasisCode q hl)
/-- Linear equivalence between `canonicalBasisCode q J` and `J → ZMod q`. -/
def canonicalBasisCodeEquiv (q : ℕ) {n : ℕ} (J : Finset (Fin n)) :
    canonicalBasisCode q J ≃ₗ[ZMod q] (J → ZMod q) where
  toFun c l := c.1 l.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun i ↦ if hi : i ∈ J then w ⟨i, hi⟩ else 0,
    mem_canonicalBasisCode_iff.mpr fun i hi ↦ dite_eq_right hi⟩
  left_inv c := by
    ext i; dsimp only; by_cases hi : i ∈ J
    · exact dite_eq_left hi
    · rw [dite_eq_right hi, (mem_canonicalBasisCode_iff.mp c.2 i hi)]
  right_inv w := by ext ⟨i, hi⟩; exact dite_eq_left hi
/-- Cardinality of `canonicalBasisCode q J`: $|\mathcal{C}| = q^{|J|}$. -/
theorem card_canonicalBasisCode (q : ℕ) [NeZero q] {n : ℕ} (J : Finset (Fin n)) :
    Nat.card (canonicalBasisCode q J) = q ^ J.card := by
  rw [Nat.card_congr (canonicalBasisCodeEquiv q J).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_coe]
/-- The $\mathrm{ZMod}\ p$-rank (`Module.finrank`) of `canonicalBasisCode p J` equals $|J|$. -/
@[simp] theorem finrank_canonicalBasisCode (p : ℕ) [Fact (Nat.Prime p)] {n : ℕ}
    (J : Finset (Fin n)) : Module.finrank (ZMod p) (canonicalBasisCode p J) = J.card := by
  rw [LinearEquiv.finrank_eq (canonicalBasisCodeEquiv p J), Module.finrank_pi, Fintype.card_coe]
/-- Every nonzero integer vector $z \in \mathbb{Z}^n$ has Euclidean norm at least $1$. -/
theorem one_le_norm_intToEuclidean_of_ne_zero {n : ℕ} {z : Fin n → ℤ} (hz : z ≠ 0) :
    1 ≤ ‖intToEuclidean z‖ := by
  have hne : ∃ i : Fin n, z i ≠ 0 := by by_contra! h; exact hz (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  have hsq_pos : (1 : ℝ) ≤ (z i₀ : ℝ) ^ 2 := by
    have : 0 < (z i₀) ^ 2 := sq_pos_of_ne_zero hi₀
    exact_mod_cast (by omega : (1 : ℤ) ≤ (z i₀) ^ 2)
  have hsum : (1 : ℝ) ≤ ‖intToEuclidean z‖ ^ 2 := by
    rw [norm_intToEuclidean_sq]
    exact hsq_pos.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (z i : ℝ)) (Finset.mem_univ i₀))
  nlinarith [norm_nonneg (intToEuclidean z)]
/-- Every nonzero codeword $c \in \mathbb{Z}_q^n$ has centered Euclidean norm at least $1$. -/
theorem one_le_codewordNorm_of_ne_zero {q n : ℕ} {c : Fin n → ZMod q} (hc : c ≠ 0) :
    1 ≤ codewordNorm c :=
  codewordNorm_def c ▸ one_le_norm_intToEuclidean_of_ne_zero (centeredInclusion_eq_zero.not.mpr hc)
/-- Every nontrivial code $\mathcal{C} \le \mathbb{Z}_q^n$ ($q \ne 0$) has `1 ≤ codeMinDist C`. -/
theorem one_le_codeMinDist {q n : ℕ} [NeZero q]
    {C : Submodule (ZMod q) (Fin n → ZMod q)} (hC : C ≠ ⊥) : 1 ≤ codeMinDist C := by
  obtain ⟨c, _, hc0, hnorm⟩ := exists_mem_ne_zero_codewordNorm_eq_codeMinDist hC
  exact hnorm ▸ one_le_codewordNorm_of_ne_zero hc0
/-- The Euclidean norm of a standard basis vector `intToEuclidean (Pi.single l 1)` is $1$. -/
@[simp] theorem norm_intToEuclidean_single_one {n : ℕ} (l : Fin n) :
    ‖intToEuclidean (Pi.single l (1 : ℤ))‖ = 1 := by
  have hsq : ‖intToEuclidean (Pi.single l (1 : ℤ))‖ ^ 2 = 1 := by
    rw [norm_intToEuclidean_sq, Finset.sum_eq_single l]
    · simp
    · intro i _ hil; rw [Pi.single_eq_of_ne hil]; simp
    · intro hl; exact (hl (Finset.mem_univ l)).elim
  nlinarith [norm_nonneg (intToEuclidean (Pi.single l (1 : ℤ)))]
/-- For $q > 1$, the canonical basis codeword $\mathbf{e}_l \in \mathbb{Z}_q^n$ is nonzero. -/
theorem single_one_ne_zero {q n : ℕ} (hq : 1 < q) (l : Fin n) :
    (Pi.single l (1 : ZMod q) : Fin n → ZMod q) ≠ 0 := by
  have : Fact (1 < q) := ⟨hq⟩; intro h
  have hl : (Pi.single l (1 : ZMod q) : Fin n → ZMod q) l = (0 : Fin n → ZMod q) l := congrFun h l
  rw [Pi.single_eq_same, Pi.zero_apply] at hl; exact one_ne_zero hl
/-- For $q > 1$, the centered Euclidean norm of $\mathbf{e}_l \in \mathbb{Z}_q^n$ is $1$. -/
@[simp] theorem codewordNorm_single_one {q n : ℕ} (hq : 1 < q) (l : Fin n) :
    codewordNorm (Pi.single l (1 : ZMod q)) = 1 := by
  refine le_antisymm ?_ (one_le_codewordNorm_of_ne_zero (single_one_ne_zero hq l))
  rw [codewordNorm_def, ← norm_intToEuclidean_single_one l]
  refine norm_intToEuclidean_centeredInclusion_le ?_
  ext i; rw [modReduction_apply]; by_cases hil : i = l <;> [subst hil; skip] <;> simp [*]
/-- If $q > 1$ and $\mathbf{e}_l \in \mathcal{C}$, then $d_{\min}(\mathcal{C}) = 1$. -/
theorem codeMinDist_eq_one_of_single_one_mem {q n : ℕ} (hq : 1 < q)
    {C : Submodule (ZMod q) (Fin n → ZMod q)} {l : Fin n} (hl : Pi.single l (1 : ZMod q) ∈ C) :
    codeMinDist C = 1 := by
  have : NeZero q := ⟨by omega⟩
  have hC : C ≠ ⊥ := fun hbot ↦
    single_one_ne_zero hq l (Submodule.mem_bot (R := ZMod q).mp (hbot ▸ hl))
  exact le_antisymm ((codeMinDist_le_codewordNorm hl (single_one_ne_zero hq l)).trans_eq
    (codewordNorm_single_one hq l)) (one_le_codeMinDist hC)
/-- If $q > 1$ and $\mathbf{e}_l \in \mathcal{C}$, then $d_{\min}(\Lambda_A(\mathcal{C})) = 1$. -/
theorem minNorm_constructionALattice_eq_one_of_single_one_mem {q n : ℕ} (hq : 1 < q)
    {C : Submodule (ZMod q) (Fin n → ZMod q)} {l : Fin n} (hl : Pi.single l (1 : ZMod q) ∈ C) :
    ZLattice.minNorm (constructionALattice C) = 1 := by
  have : NeZero q := ⟨by omega⟩
  have hC : C ≠ ⊥ := fun hbot ↦
    single_one_ne_zero hq l (Submodule.mem_bot (R := ZMod q).mp (hbot ▸ hl))
  rw [minNorm_constructionALattice hC, codeMinDist_eq_one_of_single_one_mem hq hl,
    min_eq_left (by exact_mod_cast hq.le)]
/-- For $q > 1$ and nonempty $J$, $d_{\min}(\mathrm{canonicalBasisCode}\ q\ J) = 1$. -/
@[simp] theorem codeMinDist_canonicalBasisCode {q n : ℕ} (hq : 1 < q) {J : Finset (Fin n)}
    (hJ : J.Nonempty) : codeMinDist (canonicalBasisCode q J) = 1 := by
  obtain ⟨l, hl⟩ := hJ
  exact codeMinDist_eq_one_of_single_one_mem hq (single_one_mem_canonicalBasisCode q hl)
/-- For $q > 1$ and nonempty $J$, $d_{\min}(\Lambda_A(\mathrm{canonicalBasisCode}\ q\ J)) = 1$. -/
@[simp] theorem minNorm_constructionALattice_canonicalBasisCode {q n : ℕ} (hq : 1 < q)
    {J : Finset (Fin n)} (hJ : J.Nonempty) :
    ZLattice.minNorm (constructionALattice (canonicalBasisCode q J)) = 1 := by
  obtain ⟨l, hl⟩ := hJ
  exact minNorm_constructionALattice_eq_one_of_single_one_mem hq
    (single_one_mem_canonicalBasisCode q hl)
/-- If $l_0 \in \bigcap_{j=1}^r J_j$, then $\mathbf{e}_{l_0}$ belongs to the CRT combined code. -/
theorem single_one_mem_crtCode_canonicalBasisCode {r n : ℕ} (p : Fin r → ℕ)
    (J : Fin r → Finset (Fin n)) {l₀ : Fin n} (hl₀ : ∀ j : Fin r, l₀ ∈ J j) :
    Pi.single l₀ (1 : ZMod (prodMod p)) ∈ crtCode p (fun j ↦ canonicalBasisCode (p j) (J j)) := by
  rw [mem_crtCode_iff]; intro j
  have hproj : crtProj p n (Pi.single l₀ (1 : ZMod (prodMod p))) j =
      Pi.single l₀ (1 : ZMod (p j)) := by
    ext i; rw [crtProj_apply]; by_cases hi : i = l₀ <;> [subst hi; skip] <;> simp [*, map_one]
  rw [hproj]; exact single_one_mem_canonicalBasisCode (p j) (hl₀ j)
/-- Reconstructing the all-$\mathbf{e}_{l_0}$ tuple under $\Psi$ yields $\mathbf{e}_{l_0}$. -/
theorem crtReconstruct_single_one {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p)) (l₀ : Fin n) :
    crtReconstruct p (fun j ↦ Pi.single l₀ (1 : ZMod (p j))) =
      Pi.single l₀ (1 : ZMod (prodMod p)) := by
  conv_rhs => rw [← crtReconstruct_crtProj hp (Pi.single l₀ (1 : ZMod (prodMod p)))]
  congr 1; ext j i; rw [crtProj_apply]; by_cases hi : i = l₀ <;> [subst hi; skip] <;>
    simp [*, map_one]
/-- When $r > 0$, $p_j > 1$, and $l_0 \in \bigcap_j J_j$, `codeMinDist` of the CRT code is $1$. -/
theorem codeMinDist_crtCode_canonicalBasisCode {r n : ℕ} (hr : 0 < r) {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, 1 < p j) (J : Fin r → Finset (Fin n)) {l₀ : Fin n}
    (hl₀ : ∀ j : Fin r, l₀ ∈ J j) :
    codeMinDist (crtCode p (fun j ↦ canonicalBasisCode (p j) (J j))) = 1 := by
  have hprod : 1 < prodMod p := by
    rw [prodMod_def]
    exact one_lt_prod_nat_of_nonempty Finset.univ (fun j _ ↦ hp j) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  exact codeMinDist_eq_one_of_single_one_mem hprod
    (single_one_mem_crtCode_canonicalBasisCode p J hl₀)
/-- When $r > 0$, $p_j > 1$, and $l_0 \in \bigcap_j J_j$, $d_0 = d_{\min}(\Lambda_{\pi_A}) = 1$. -/
theorem minNorm_constructionPiALattice_canonicalBasis {r n : ℕ} (hr : 0 < r) {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, 1 < p j) (J : Fin r → Finset (Fin n)) {l₀ : Fin n}
    (hl₀ : ∀ j : Fin r, l₀ ∈ J j) :
    ZLattice.minNorm (constructionPiALattice p (fun j ↦ canonicalBasisCode (p j) (J j))) = 1 := by
  have hprod : 1 < prodMod p := by
    rw [prodMod_def]
    exact one_lt_prod_nat_of_nonempty Finset.univ (fun j _ ↦ hp j) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  rw [constructionPiALattice_def]
  exact minNorm_constructionALattice_eq_one_of_single_one_mem hprod
    (single_one_mem_crtCode_canonicalBasisCode p J hl₀)
/-- Pairwise coprime factors dividing $d \in \mathbb{Z}$ have product dividing $d$. -/
theorem prod_intCast_dvd_of_forall_dvd {r : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) {S : Finset (Fin r)} {d : ℤ}
    (hd : ∀ j ∈ S, (p j : ℤ) ∣ d) : ((∏ j ∈ S, p j : ℕ) : ℤ) ∣ d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : p a ∣ d.natAbs := Int.natCast_dvd.mp (hd a (Finset.mem_insert_self a S'))
    have hS'_dvd : (∏ j ∈ S', p j) ∣ d.natAbs :=
      Int.natCast_dvd.mp (ih fun j hj ↦ hd j (Finset.mem_insert_of_mem hj))
    have hcop : Nat.Coprime (p a) (∏ j ∈ S', p j) :=
      Nat.Coprime.prod_right fun j hj ↦ hp (ne_of_mem_of_not_mem hj ha).symm
    exact Int.natCast_dvd.mpr (hcop.mul_dvd_of_dvd_of_dvd ha_dvd hS'_dvd)
/-- Every integer vector $z$ reducing into `crtSubcodeZero p C S` has
$\prod_{j \in S} p_j \mid z_i$. -/
theorem prod_dvd_coord_of_mem_crtSubcodeZero {r n : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r))
    {z : Fin n → ℤ} (hz : (fun i ↦ (z i : ZMod (prodMod p))) ∈ crtSubcodeZero p C S) (i : Fin n) :
    ((∏ j ∈ S, p j : ℕ) : ℤ) ∣ z i := by
  rw [mem_crtSubcodeZero_iff] at hz; refine prod_intCast_dvd_of_forall_dvd hp fun j hj ↦ ?_
  have hj0 := congrFun (hz.1 j hj) i; rw [crtProj_intCast] at hj0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) (p j)).mp hj0
/-- For pairwise coprime $p_j > 1$, $l_0 \in \bigcap_j J_j$, and any $S \subseteq \mathrm{Fin}\ r$,
$d_S = d_{\min}(\Lambda_{S^c}) = \prod_{j \in S} p_j$. -/
theorem minNorm_crtSubcodeLattice_canonicalBasis {r n : ℕ} {p : Fin r → ℕ}
    (hp_cop : Pairwise (Nat.Coprime on p)) (hp_gt : ∀ j : Fin r, 1 < p j)
    (J : Fin r → Finset (Fin n)) {l₀ : Fin n} (hl₀ : ∀ j : Fin r, l₀ ∈ J j)
    (S : Finset (Fin r)) :
    ZLattice.minNorm (crtSubcodeLattice p (fun j ↦ canonicalBasisCode (p j) (J j)) S) =
      ∏ j ∈ S, (p j : ℝ) := by
  have : ∀ j : Fin r, NeZero (p j) := fun j ↦ ⟨by have := hp_gt j; omega⟩
  have := nontrivial_euclideanSpace_of_pos (Fin.pos l₀)
  set C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)) :=
    fun j ↦ canonicalBasisCode (p j) (J j); set PS : ℕ := ∏ j ∈ S, p j
  have hPS_pos : 0 < PS := Finset.prod_pos fun j _ ↦ by have := hp_gt j; omega
  rw [crtSubcodeLattice_def]; let z₀ : Fin n → ℤ := Pi.single l₀ (PS : ℤ)
  have hz₀_mem : intToEuclidean z₀ ∈ constructionALattice (crtSubcodeZero p C S) := by
    rw [intToEuclidean_mem_constructionALattice_iff, mem_crtSubcodeZero_iff]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [crtProj_intCast]; ext i; by_cases hi : i = l₀
      · subst hi; simp only [z₀, Pi.single_eq_same, Pi.zero_apply, Int.cast_natCast]
        exact (ZMod.natCast_eq_zero_iff PS (p j)).mpr (Finset.dvd_prod_of_mem p hj)
      · simp [z₀, Pi.single_eq_of_ne hi]
    · rw [crtProj_intCast, mem_canonicalBasisCode_iff]; intro i hi
      have hne : i ≠ l₀ := by rintro rfl; exact hi (hl₀ j)
      simp [z₀, Pi.single_eq_of_ne hne]
  have hz₀_ne : intToEuclidean z₀ ≠ 0 := by
    rw [Ne, intToEuclidean_eq_zero]; intro h0; have hl := congrFun h0 l₀
    simp only [z₀, Pi.single_eq_same, Pi.zero_apply, Int.natCast_eq_zero] at hl; omega
  have hz₀_norm : ‖intToEuclidean z₀‖ = ∏ j ∈ S, (p j : ℝ) := by
    have hsmul : intToEuclidean z₀ = (PS : ℤ) • intToEuclidean (Pi.single l₀ (1 : ℤ)) := by
      rw [← map_smul]; congr 1; ext i; by_cases hi : i = l₀ <;> [subst hi; skip] <;> simp [z₀, *]
    rw [hsmul, norm_zsmul ℝ, norm_intToEuclidean_single_one, mul_one, Int.cast_natCast,
      Real.norm_eq_abs, abs_of_pos (Nat.cast_pos.mpr hPS_pos), Nat.cast_prod]
  refine le_antisymm ((ZLattice.minNorm_le_norm hz₀_mem hz₀_ne).trans_eq hz₀_norm) ?_
  rw [ZLattice.le_minNorm_iff (constructionALattice (crtSubcodeZero p C S))]
  intro v hv hv0; rw [mem_constructionALattice_iff] at hv; obtain ⟨z, hz, rfl⟩ := hv
  choose y hy using prod_dvd_coord_of_mem_crtSubcodeZero hp_cop C S hz
  have hy_ne : y ≠ 0 := fun hy0 ↦ hv0 (intToEuclidean_eq_zero.mpr (by ext i; simp [hy i, hy0]))
  have hsmul : intToEuclidean z = (PS : ℤ) • intToEuclidean y := by
    rw [← map_smul]; congr 1; ext i; exact hy i
  rw [hsmul, norm_zsmul ℝ, Int.cast_natCast, Real.norm_eq_abs,
    abs_of_pos (Nat.cast_pos.mpr hPS_pos), Nat.cast_prod]
  exact le_mul_of_one_le_right (Finset.prod_nonneg fun j _ ↦ Nat.cast_nonneg (p j))
    (one_le_norm_intToEuclidean_of_ne_zero hy_ne)
/-- For canonical basis codes of common rank $k$, $R_S = \frac{k}{n} \log_2(d_S / d_0)$. -/
theorem sideInfoRate_canonicalBasis_eq_mul_logb_div {r n k : ℕ} {p : Fin r → ℕ}
    (hp_cop : Pairwise (Nat.Coprime on p)) (hp_gt : ∀ j : Fin r, 1 < p j)
    (J : Fin r → Finset (Fin n)) (hcard : ∀ j : Fin r, (J j).card = k)
    {l₀ : Fin n} (hl₀ : ∀ j : Fin r, l₀ ∈ J j) (hr : 0 < r) (S : Finset (Fin r)) :
    sideInfoRate n (fun j ↦ Nat.card (canonicalBasisCode (p j) (J j))) S =
      ((k : ℝ) / (n : ℝ)) * Real.logb 2
        (ZLattice.minNorm (crtSubcodeLattice p (fun j ↦ canonicalBasisCode (p j) (J j)) S) /
          ZLattice.minNorm
            (constructionPiALattice p (fun j ↦ canonicalBasisCode (p j) (J j)))) := by
  have : ∀ j : Fin r, NeZero (p j) := fun j ↦ ⟨by have := hp_gt j; omega⟩
  rw [minNorm_crtSubcodeLattice_canonicalBasis hp_cop hp_gt J hl₀ S,
    minNorm_constructionPiALattice_canonicalBasis hr hp_gt J hl₀, div_one, sideInfoRate_def,
    Real.logb_prod _ _ (fun j _ ↦ Nat.cast_ne_zero.mpr (by have := hp_gt j; omega)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [card_canonicalBasisCode, hcard j, messageRate_def, Nat.cast_pow, Real.logb_pow]; ring
/-- Base-change identity $\log_{10} x = \log_{10} 2 \cdot \log_2 x$. -/
theorem logb_ten_eq_logb_ten_two_mul_logb_two (x : ℝ) :
    Real.logb 10 x = Real.logb 10 2 * Real.logb 2 x := by
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one zero_lt_two (by norm_num)
  simp only [Real.logb]; field_simp
/-- For every nonempty $S$, the canonical-basis CRT code achieves
$\Gamma(\mathcal{C}, S) = \frac{n}{k} \cdot 20 \log_{10} 2$. -/
theorem sideInfoGain_canonicalBasis {r n k : ℕ} (hn : 0 < n) (hk : 0 < k) {p : Fin r → ℕ}
    (hp_cop : Pairwise (Nat.Coprime on p)) (hp_gt : ∀ j : Fin r, 1 < p j)
    (J : Fin r → Finset (Fin n)) (hcard : ∀ j : Fin r, (J j).card = k)
    {l₀ : Fin n} (hl₀ : ∀ j : Fin r, l₀ ∈ J j) {S : Finset (Fin r)} (hS : S.Nonempty) :
    sideInfoGain
      (ZLattice.minNorm (constructionPiALattice p (fun j ↦ canonicalBasisCode (p j) (J j))))
      (ZLattice.minNorm (crtSubcodeLattice p (fun j ↦ canonicalBasisCode (p j) (J j)) S))
      (sideInfoRate n (fun j ↦ Nat.card (canonicalBasisCode (p j) (J j))) S) =
        ((n : ℝ) / (k : ℝ)) * (20 * Real.logb 10 2) := by
  have hr : 0 < r := Fin.pos hS.choose
  rw [sideInfoRate_canonicalBasis_eq_mul_logb_div hp_cop hp_gt J hcard hl₀ hr S,
    minNorm_constructionPiALattice_canonicalBasis hr hp_gt J hl₀,
    minNorm_crtSubcodeLattice_canonicalBasis hp_cop hp_gt J hl₀ S]
  set P : ℝ := ∏ j ∈ S, (p j : ℝ)
  have hP_gt : 1 < P := by
    dsimp [P]; rw [← Nat.cast_prod]
    exact_mod_cast one_lt_prod_nat_of_nonempty S (fun j _ ↦ hp_gt j) hS
  have hlog_ne : Real.logb 2 P ≠ 0 := (Real.logb_pos one_lt_two hP_gt).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [sideInfoGain_eq, div_one, logb_ten_eq_logb_ten_two_mul_logb_two P]
  field_simp
/-- `HasUniformSideInfoGain` holds with $\gamma = \frac{n}{k} \cdot 20 \log_{10} 2$ for
canonical-basis CRT codes. -/
theorem hasUniformSideInfoGain_canonicalBasis {r n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {p : Fin r → ℕ} (hp_cop : Pairwise (Nat.Coprime on p)) (hp_gt : ∀ j : Fin r, 1 < p j)
    (J : Fin r → Finset (Fin n)) (hcard : ∀ j : Fin r, (J j).card = k)
    {l₀ : Fin n} (hl₀ : ∀ j : Fin r, l₀ ∈ J j) :
    HasUniformSideInfoGain (fun S ↦ sideInfoGain
      (ZLattice.minNorm (constructionPiALattice p (fun j ↦ canonicalBasisCode (p j) (J j))))
      (ZLattice.minNorm (crtSubcodeLattice p (fun j ↦ canonicalBasisCode (p j) (J j)) S))
      (sideInfoRate n (fun j ↦ Nat.card (canonicalBasisCode (p j) (J j))) S))
      {S : Finset (Fin r) | S.Nonempty ∧ Sᶜ.Nonempty}
      (((n : ℝ) / (k : ℝ)) * (20 * Real.logb 10 2)) := by
  rw [hasUniformSideInfoGain_iff]; intro S ⟨hS, _⟩
  exact sideInfoGain_canonicalBasis hn hk hp_cop hp_gt J hcard hl₀ hS
/-- For $r \ge 2$, the overall side-information gain of the canonical-basis CRT code equals
$\frac{n}{k} \cdot 20 \log_{10} 2$. -/
theorem overallSideInfoGain_canonicalBasis {r n k : ℕ} (hr : 2 ≤ r) (hn : 0 < n) (hk : 0 < k)
    {p : Fin r → ℕ} (hp_cop : Pairwise (Nat.Coprime on p)) (hp_gt : ∀ j : Fin r, 1 < p j)
    (J : Fin r → Finset (Fin n)) (hcard : ∀ j : Fin r, (J j).card = k)
    {l₀ : Fin n} (hl₀ : ∀ j : Fin r, l₀ ∈ J j) :
    overallSideInfoGain (fun S ↦ sideInfoGain
      (ZLattice.minNorm (constructionPiALattice p (fun j ↦ canonicalBasisCode (p j) (J j))))
      (ZLattice.minNorm (crtSubcodeLattice p (fun j ↦ canonicalBasisCode (p j) (J j)) S))
      (sideInfoRate n (fun j ↦ Nat.card (canonicalBasisCode (p j) (J j))) S))
      {S : Finset (Fin r) | S.Nonempty ∧ Sᶜ.Nonempty} =
        ((n : ℝ) / (k : ℝ)) * (20 * Real.logb 10 2) := by
  have hne : ({S : Finset (Fin r) | S.Nonempty ∧ Sᶜ.Nonempty}).Nonempty :=
    ⟨{⟨0, by omega⟩}, ⟨⟨⟨0, by omega⟩, Finset.mem_singleton_self _⟩,
      ⟨⟨1, by omega⟩, Finset.mem_compl.mpr (by simp [Fin.ext_iff])⟩⟩⟩
  exact overallSideInfoGain_eq_of_hasUniformSideInfoGain hne
    (hasUniformSideInfoGain_canonicalBasis hn hk hp_cop hp_gt J hcard hl₀)
/-- Direct `crtSideInfoGain` statement achieving the same-rank upper bound
$\Gamma(\mathcal{C}, S) = \frac{n}{k} \cdot 20 \log_{10} 2$ for canonical-basis CRT codes. -/
theorem crtSideInfoGain_canonicalBasis {r n k : ℕ} (hn : 0 < n) (hk : 0 < k) {p : Fin r → ℕ}
    (hp_cop : Pairwise (Nat.Coprime on p)) (hp_gt : ∀ j : Fin r, 1 < p j)
    (J : Fin r → Finset (Fin n)) (hcard : ∀ j : Fin r, (J j).card = k)
    {l₀ : Fin n} (hl₀ : ∀ j : Fin r, l₀ ∈ J j) {S : Finset (Fin r)} (hS : S.Nonempty) :
    crtSideInfoGain p (fun j ↦ canonicalBasisCode (p j) (J j)) S =
      ((n : ℝ) / (k : ℝ)) * (20 * Real.logb 10 2) := by
  rw [crtSideInfoGain_def, crtMinDist_def, crtSubcodeMinDist_def, crtSideInfoRate_def]
  exact sideInfoGain_canonicalBasis hn hk hp_cop hp_gt J hcard hl₀ hS
/-- Direct `crtOverallSideInfoGain` statement achieving the same-rank upper bound
$\Gamma(\mathcal{C}) = \frac{n}{k} \cdot 20 \log_{10} 2$ for canonical-basis CRT codes. -/
theorem crtOverallSideInfoGain_canonicalBasis {r n k : ℕ} (hr : 2 ≤ r) (hn : 0 < n) (hk : 0 < k)
    {p : Fin r → ℕ} (hp_cop : Pairwise (Nat.Coprime on p)) (hp_gt : ∀ j : Fin r, 1 < p j)
    (J : Fin r → Finset (Fin n)) (hcard : ∀ j : Fin r, (J j).card = k)
    {l₀ : Fin n} (hl₀ : ∀ j : Fin r, l₀ ∈ J j) :
    crtOverallSideInfoGain p (fun j ↦ canonicalBasisCode (p j) (J j))
      {S : Finset (Fin r) | S.Nonempty ∧ Sᶜ.Nonempty} =
        ((n : ℝ) / (k : ℝ)) * (20 * Real.logb 10 2) := by
  rw [crtOverallSideInfoGain_def]
  have heq : crtSideInfoGain p (fun j ↦ canonicalBasisCode (p j) (J j)) =
      fun S ↦ sideInfoGain
        (ZLattice.minNorm (constructionPiALattice p (fun j ↦ canonicalBasisCode (p j) (J j))))
        (ZLattice.minNorm (crtSubcodeLattice p (fun j ↦ canonicalBasisCode (p j) (J j)) S))
        (sideInfoRate n (fun j ↦ Nat.card (canonicalBasisCode (p j) (J j))) S) := by
    funext S
    rw [crtSideInfoGain_def, crtMinDist_def, crtSubcodeMinDist_def, crtSideInfoRate_def]
  rw [heq]
  exact overallSideInfoGain_canonicalBasis hr hn hk hp_cop hp_gt J hcard hl₀
/-- For $k = n - 1$, as $n \to \infty$,
$\frac{n}{n - 1} \cdot 20 \log_{10} 2 \to 20 \log_{10} 2$. -/
theorem tendsto_canonicalBasis_gain_sub_one :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - 1)) * (20 * Real.logb 10 2))
      Filter.atTop (nhds (20 * Real.logb 10 2)) := by
  have hratio : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) - 1)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop))
    rw [add_zero] at h1; refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 1] with n hn
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  simpa only [one_mul] using hratio.mul_const (20 * Real.logb 10 2)
/-- Concrete non-degenerate canonical-basis CRT code ($r = 2$, $n = 3$, $k = 2$, $p = (2, 3)$,
$J_0 = \{0, 1\}$, $J_1 = \{0, 2\}$, $l_0 = 0$) achieving
$\Gamma(\mathcal{C}) = \frac{3}{2} \cdot 20 \log_{10} 2$. -/
theorem nonvacuity_canonicalBasis_code :
    let p : Fin 2 → ℕ := ![2, 3]
    let J : Fin 2 → Finset (Fin 3) := ![{0, 1}, {0, 2}]
    Pairwise (Nat.Coprime on p) ∧ (∀ j : Fin 2, 1 < p j) ∧ (∀ j : Fin 2, (J j).card = 2) ∧
      (∀ j : Fin 2, (0 : Fin 3) ∈ J j) ∧
      crtOverallSideInfoGain p (fun j ↦ canonicalBasisCode (p j) (J j))
        {S : Finset (Fin 2) | S.Nonempty ∧ Sᶜ.Nonempty} =
          (3 / 2 : ℝ) * (20 * Real.logb 10 2) := by
  have hcop : Pairwise (Nat.Coprime on (![2, 3] : Fin 2 → ℕ)) :=
    pairwise_coprime_of_prime_injective (by decide) (by decide)
  have hgt : ∀ j : Fin 2, 1 < (![2, 3] : Fin 2 → ℕ) j := by decide
  have hcard : ∀ j : Fin 2, ((![{0, 1}, {0, 2}] : Fin 2 → Finset (Fin 3)) j).card = 2 := by decide
  have hl₀ : ∀ j : Fin 2, (0 : Fin 3) ∈ (![{0, 1}, {0, 2}] : Fin 2 → Finset (Fin 3)) j := by decide
  refine ⟨hcop, hgt, hcard, hl₀, ?_⟩
  simpa using crtOverallSideInfoGain_canonicalBasis (r := 2) (n := 3) (k := 2)
    (by decide) (by decide) (by decide) hcop hgt ![{0, 1}, {0, 2}] hcard hl₀
/-- For the $(n, n - 1)$ canonical-basis CRT code family ($r = 2$, $p = (2, 3)$,
$J_n(j) = \mathrm{Finset.univ} \setminus \{n - 1\}$ for $n \ge 2$), the overall
side-information gain `crtOverallSideInfoGain` converges to $20 \log_{10} 2$ as $n \to \infty$. -/
theorem canonicalBasis_sub_one_gain_tendsto :
    let p : Fin 2 → ℕ := ![2, 3]
    let J : ∀ n : ℕ, Fin 2 → Finset (Fin n) := fun n _ ↦
      if h : 2 ≤ n then Finset.univ.erase ⟨n - 1, by omega⟩ else ∅
    Filter.Tendsto
      (fun n : ℕ ↦ crtOverallSideInfoGain p (fun j ↦ canonicalBasisCode (p j) (J n j))
        {S : Finset (Fin 2) | S.Nonempty ∧ Sᶜ.Nonempty})
      Filter.atTop (nhds (20 * Real.logb 10 2)) := by
  dsimp only
  have hcop : Pairwise (Nat.Coprime on (![2, 3] : Fin 2 → ℕ)) :=
    pairwise_coprime_of_prime_injective (by decide) (by decide)
  have hgt : ∀ j : Fin 2, 1 < (![2, 3] : Fin 2 → ℕ) j := by decide
  refine tendsto_canonicalBasis_gain_sub_one.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hJ : ∀ j : Fin 2, (if h : 2 ≤ n then Finset.univ.erase ⟨n - 1, by omega⟩ else ∅) =
      Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n) := fun _ ↦ dite_eq_left hn
  have hcard : ∀ j : Fin 2,
      ((if h : 2 ≤ n then Finset.univ.erase ⟨n - 1, by omega⟩ else ∅ : Finset (Fin n))).card =
        n - 1 := fun j ↦ by
    rw [hJ j, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hl₀ : ∀ j : Fin 2, (⟨0, by omega⟩ : Fin n) ∈
      (if h : 2 ≤ n then Finset.univ.erase ⟨n - 1, by omega⟩ else ∅ : Finset (Fin n)) := fun j ↦ by
    rw [hJ j, Finset.mem_erase]; exact ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩
  have hgain := crtOverallSideInfoGain_canonicalBasis (r := 2) (n := n) (k := n - 1)
    le_rfl (by omega) (by omega) hcop hgt
    (fun _ ↦ if h : 2 ≤ n then Finset.univ.erase ⟨n - 1, by omega⟩ else ∅) hcard hl₀
  rw [hgain, Nat.cast_sub (by omega), Nat.cast_one]
end CanonicalBasisConstruction
/-! ### Section V.2: Sum-of-$N$-Squares Rank-1 Codes, Congruence System, and $q = 133$ Example -/
section SumOfSquaresRankOne
/-- Rank-$1$ cyclic linear code $\mathcal{C} = \langle (x_1, \dots, x_N) \bmod q \rangle$. -/
def cyclicGeneratorCode (q : ℕ) {N : ℕ} (x : Fin N → ℤ) :
    Submodule (ZMod q) (Fin N → ZMod q) := Submodule.span (ZMod q) {(fun i ↦ (x i : ZMod q))}
/-- Definitional unfolding of `cyclicGeneratorCode`. -/
theorem cyclicGeneratorCode_def (q : ℕ) {N : ℕ} (x : Fin N → ℤ) :
    cyclicGeneratorCode q x = Submodule.span (ZMod q) {(fun i ↦ (x i : ZMod q))} := by rfl
/-- The generator $(x_1, \dots, x_N) \bmod q$ belongs to `cyclicGeneratorCode q x`. -/
theorem generator_mem_cyclicGeneratorCode (q : ℕ) {N : ℕ} (x : Fin N → ℤ) :
    (fun i ↦ (x i : ZMod q)) ∈ cyclicGeneratorCode q x :=
  Submodule.mem_span_singleton_self (fun i ↦ (x i : ZMod q))
/-- Membership characterization for `cyclicGeneratorCode`. -/
@[simp, grind =]
theorem mem_cyclicGeneratorCode_iff {q N : ℕ} {x : Fin N → ℤ} {c : Fin N → ZMod q} :
    c ∈ cyclicGeneratorCode q x ↔ ∃ u : ZMod q, u • (fun i ↦ (x i : ZMod q)) = c := by
  rw [cyclicGeneratorCode_def, Submodule.mem_span_singleton]
/-- If $\sum_{i=1}^N x_i^2 = q$, every lift $z$ of `cyclicGeneratorCode q x` satisfies
$q \mid \sum_{i=1}^N z_i^2$. -/
theorem dvd_sum_sq_of_mem_cyclicGeneratorCode {q N : ℕ} {x : Fin N → ℤ}
    (hx : ∑ i : Fin N, (x i) ^ 2 = (q : ℤ)) {z : Fin N → ℤ}
    (hz : (fun i ↦ (z i : ZMod q)) ∈ cyclicGeneratorCode q x) :
    (q : ℤ) ∣ ∑ i : Fin N, (z i) ^ 2 := by
  rw [mem_cyclicGeneratorCode_iff] at hz; obtain ⟨u, hu⟩ := hz
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : ((∑ i : Fin N, (z i) ^ 2 : ℤ) : ZMod q) =
      u ^ 2 * ((∑ i : Fin N, (x i) ^ 2 : ℤ) : ZMod q) := by
    push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrFun hu i; simp only [Pi.smul_apply, smul_eq_mul] at hi; rw [← hi]; ring
  rw [hcast, hx, Int.cast_natCast, ZMod.natCast_self, mul_zero]
/-- If $\sum_{i=1}^N x_i^2 = q$, every nonzero $w \in \Lambda_A(\langle x \bmod q \rangle)$ has
$\sqrt{q} \le \lVert w \rVert$. -/
theorem sqrt_le_norm_of_mem_constructionALattice_cyclicGeneratorCode {q N : ℕ} {x : Fin N → ℤ}
    (hx : ∑ i : Fin N, (x i) ^ 2 = (q : ℤ)) {w : EuclideanSpace ℝ (Fin N)}
    (hw : w ∈ constructionALattice (cyclicGeneratorCode q x)) (hw0 : w ≠ 0) :
    Real.sqrt (q : ℝ) ≤ ‖w‖ := by
  rw [mem_constructionALattice_iff] at hw; obtain ⟨z, hz, rfl⟩ := hw
  have hdvd := dvd_sum_sq_of_mem_cyclicGeneratorCode hx hz
  have hpos : 0 < ∑ i : Fin N, (z i) ^ 2 := by
    have hne : ∃ i : Fin N, z i ≠ 0 := by
      by_contra! h; exact hw0 (intToEuclidean_eq_zero.mpr (funext h))
    obtain ⟨i₀, hi₀⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (z i)) (Finset.mem_univ i₀))
  have hle_real : (q : ℝ) ≤ ‖intToEuclidean z‖ ^ 2 := by
    rw [norm_intToEuclidean_sq]; exact_mod_cast Int.le_of_dvd hpos hdvd
  rw [← Real.sqrt_sq (norm_nonneg (intToEuclidean z))]; exact Real.sqrt_le_sqrt hle_real
/-- If $\sum_{i=1}^N x_i^2 = q$, every nonzero $c \in \langle x \bmod q \rangle$ has
$\sqrt{q} \le \mathrm{codewordNorm}\ c$. -/
theorem sqrt_le_codewordNorm_of_mem_cyclicGeneratorCode {q N : ℕ} {x : Fin N → ℤ}
    (hx : ∑ i : Fin N, (x i) ^ 2 = (q : ℤ)) {c : Fin N → ZMod q}
    (hc : c ∈ cyclicGeneratorCode q x) (hc0 : c ≠ 0) : Real.sqrt (q : ℝ) ≤ codewordNorm c := by
  rw [codewordNorm_def]
  have hred : (fun i ↦ (centeredInclusion c i : ZMod q)) = c := by
    ext i; rw [centeredInclusion_apply]; exact ZMod.coe_valMinAbs (c i)
  have hmem : intToEuclidean (centeredInclusion c) ∈
      constructionALattice (cyclicGeneratorCode q x) := by
    rw [intToEuclidean_mem_constructionALattice_iff, hred]; exact hc
  have hne : intToEuclidean (centeredInclusion c) ≠ 0 := by
    rwa [Ne, intToEuclidean_eq_zero, centeredInclusion_eq_zero]
  exact sqrt_le_norm_of_mem_constructionALattice_cyclicGeneratorCode hx hmem hne
/-- If $1 < q$ and $\sum_{i=1}^N x_i^2 = q$, then $(x_1, \dots, x_N) \bmod q \ne 0$. -/
theorem generator_ne_zero_of_sum_sq_eq {q N : ℕ} (hq : 1 < q) {x : Fin N → ℤ}
    (hx : ∑ i : Fin N, (x i) ^ 2 = (q : ℤ)) : (fun i : Fin N ↦ (x i : ZMod q)) ≠ 0 := by
  intro h0
  have hdvd_sq : ((q : ℤ) ^ 2) ∣ ∑ i : Fin N, (x i) ^ 2 :=
    Finset.dvd_sum fun i _ ↦ pow_dvd_pow_of_dvd
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i) q).mp (congrFun h0 i)) 2
  rw [hx] at hdvd_sq; have hle : (q : ℤ) ^ 2 ≤ (q : ℤ) := Int.le_of_dvd (by omega) hdvd_sq
  nlinarith
/-- If $\sum_{i=1}^N x_i^2 = q$, then $\lVert \mathrm{intToEuclidean}\ x \rVert = \sqrt{q}$. -/
theorem norm_intToEuclidean_eq_sqrt_of_sum_sq_eq {q N : ℕ} {x : Fin N → ℤ}
    (hx : ∑ i : Fin N, (x i) ^ 2 = (q : ℤ)) : ‖intToEuclidean x‖ = Real.sqrt (q : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg (intToEuclidean x)), norm_intToEuclidean_sq]
  congr 1; exact_mod_cast hx
/-- If $1 < q$ and $\sum_{i=1}^N x_i^2 = q$, the generator codeword has norm $\sqrt{q}$. -/
theorem codewordNorm_generator_eq_sqrt {q N : ℕ} (hq : 1 < q) {x : Fin N → ℤ}
    (hx : ∑ i : Fin N, (x i) ^ 2 = (q : ℤ)) :
    codewordNorm (fun i ↦ (x i : ZMod q)) = Real.sqrt (q : ℝ) := by
  refine le_antisymm ?_
    (sqrt_le_codewordNorm_of_mem_cyclicGeneratorCode hx (generator_mem_cyclicGeneratorCode q x)
      (generator_ne_zero_of_sum_sq_eq hq hx))
  rw [codewordNorm_def, ← norm_intToEuclidean_eq_sqrt_of_sum_sq_eq hx]
  exact norm_intToEuclidean_centeredInclusion_le (by ext i; exact modReduction_apply q N x i)
/-- If $1 < q$ and $q = x_1^2 + \dots + x_N^2$, then
$d_{\min}(\langle x \bmod q \rangle) = \sqrt{q}$. -/
@[simp] theorem codeMinDist_cyclicGeneratorCode {q N : ℕ} (hq : 1 < q) {x : Fin N → ℤ}
    (hx : ∑ i : Fin N, (x i) ^ 2 = (q : ℤ)) :
    codeMinDist (cyclicGeneratorCode q x) = Real.sqrt (q : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have hC : cyclicGeneratorCode q x ≠ ⊥ := fun hbot ↦
    generator_ne_zero_of_sum_sq_eq hq hx
      (Submodule.mem_bot (R := ZMod q).mp (hbot ▸ generator_mem_cyclicGeneratorCode q x))
  refine le_antisymm ((codeMinDist_le_codewordNorm (generator_mem_cyclicGeneratorCode q x)
    (generator_ne_zero_of_sum_sq_eq hq hx)).trans_eq (codewordNorm_generator_eq_sqrt hq hx)) ?_
  obtain ⟨c, hcC, hc0, hnorm⟩ := exists_mem_ne_zero_codewordNorm_eq_codeMinDist hC
  exact hnorm ▸ sqrt_le_codewordNorm_of_mem_cyclicGeneratorCode hx hcC hc0
/-- If $1 < q$ and $q = x_1^2 + \dots + x_N^2$, then
$d_{\min}(\Lambda_A(\langle x \bmod q \rangle)) = \sqrt{q}$. -/
@[simp] theorem minNorm_constructionALattice_cyclicGeneratorCode {q N : ℕ} (hq : 1 < q)
    {x : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (q : ℤ)) :
    ZLattice.minNorm (constructionALattice (cyclicGeneratorCode q x)) = Real.sqrt (q : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have hC : cyclicGeneratorCode q x ≠ ⊥ := fun hbot ↦
    generator_ne_zero_of_sum_sq_eq hq hx
      (Submodule.mem_bot (R := ZMod q).mp (hbot ▸ generator_mem_cyclicGeneratorCode q x))
  rw [minNorm_constructionALattice hC, codeMinDist_cyclicGeneratorCode hq hx, min_eq_left]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
  have hsq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
  nlinarith [Real.sqrt_nonneg (q : ℝ)]
/-- If $\lambda \in \mathbb{Z}_q^\times$ and $a_i \equiv \lambda x_i \pmod q$, then
$\langle x \bmod q \rangle = \langle a \bmod q \rangle$. -/
theorem cyclicGeneratorCode_eq_of_isUnit_smul {q N : ℕ} {x a : Fin N → ℤ} {μ : ZMod q}
    (hμ : IsUnit μ) (hax : ∀ i : Fin N, (a i : ZMod q) = μ * (x i : ZMod q)) :
    cyclicGeneratorCode q x = cyclicGeneratorCode q a := by
  obtain ⟨u, rfl⟩ := hμ; refine le_antisymm ?_ ?_
  · rw [cyclicGeneratorCode_def, Submodule.span_singleton_le_iff_mem, mem_cyclicGeneratorCode_iff]
    exact ⟨(↑u⁻¹ : ZMod q), by ext i; simp [hax i, ← mul_assoc]⟩
  · rw [cyclicGeneratorCode_def, Submodule.span_singleton_le_iff_mem, mem_cyclicGeneratorCode_iff]
    exact ⟨(u : ZMod q), by ext i; simp [hax i]⟩
/-- For prime $p$, $\sum a_i^2 = p$, and $a \equiv \lambda x \pmod p$,
$\langle x \bmod p \rangle = \langle a \bmod p \rangle$ has minimum distance $\sqrt{p}$. -/
theorem codeMinDist_cyclicGeneratorCode_of_prime_congruence {p N : ℕ} (hp : Nat.Prime p)
    {x a : Fin N → ℤ} (ha : ∑ i : Fin N, (a i) ^ 2 = (p : ℤ)) {μ : ZMod p}
    (hax : ∀ i : Fin N, (a i : ZMod p) = μ * (x i : ZMod p)) :
    cyclicGeneratorCode p x = cyclicGeneratorCode p a ∧
      codeMinDist (cyclicGeneratorCode p x) = Real.sqrt (p : ℝ) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hμ0 : μ ≠ 0 := fun h0 ↦
    generator_ne_zero_of_sum_sq_eq hp.one_lt ha (by ext i; simp [hax i, h0])
  have hEq := cyclicGeneratorCode_eq_of_isUnit_smul (IsUnit.mk0 μ hμ0) hax
  exact ⟨hEq, hEq ▸ codeMinDist_cyclicGeneratorCode hp.one_lt ha⟩
/-- The two four-square decompositions
$133 = 7 \cdot 19 = 1^2 + 2^2 + 8^2 + 8^2 = 5^2 + 6^2 + 6^2 + 6^2$. -/
theorem example1_four_square_decompositions :
    7 * 19 = 133 ∧ (∑ i : Fin 4, (![1, 2, 8, 8] i : ℤ) ^ 2) = 133 ∧
      (∑ i : Fin 4, (![5, 6, 6, 6] i : ℤ) ^ 2) = 133 := by decide
/-- For $x = (1, 2, 8, 8)$, no four-square decomposition $\sum a_i^2 = 19$ solves
$a \equiv \lambda_2 x \pmod{19}$. -/
theorem not_exists_example1_bad_decomposition :
    ¬ ∃ (a : Fin 4 → ℤ) (μ : ZMod 19), (∑ i : Fin 4, (a i) ^ 2 = 19) ∧
      ∀ i : Fin 4, (a i : ZMod 19) = μ * ((![1, 2, 8, 8] : Fin 4 → ℤ) i : ZMod 19) := by
  rintro ⟨a, μ, ha_sum, hcongr⟩
  have hμ0 : μ ≠ 0 := fun h0 ↦
    generator_ne_zero_of_sum_sq_eq (by decide : 1 < 19) ha_sum (by ext i; simp [hcongr i, h0])
  have hmin : ∀ i : Fin 4, ((a i : ZMod 19).valMinAbs) ^ 2 ≤ (a i) ^ 2 := fun i ↦ by
    have hnat : ((a i : ZMod 19).valMinAbs).natAbs ≤ (a i).natAbs :=
      ZMod.natAbs_min_of_le_div_two 19 (a i : ZMod 19).valMinAbs (a i)
        (ZMod.coe_valMinAbs (a i : ZMod 19)) (ZMod.natAbs_valMinAbs_le (a i : ZMod 19))
    rw [← Int.natAbs_sq ((a i : ZMod 19).valMinAbs), ← Int.natAbs_sq (a i)]
    exact_mod_cast Nat.pow_le_pow_left hnat 2
  have hsum_le : ∑ i : Fin 4, (μ * ((![1, 2, 8, 8] : Fin 4 → ℤ) i : ZMod 19)).valMinAbs ^ 2 ≤
      19 := by rw [← ha_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← hcongr i]; exact hmin i
  have hgt : ∀ ν : ZMod 19, ν ≠ 0 →
      19 < ∑ i : Fin 4, (ν * ((![1, 2, 8, 8] : Fin 4 → ℤ) i : ZMod 19)).valMinAbs ^ 2 := by decide
  exact absurd (hgt μ hμ0) (not_lt.mpr hsum_le)
/-- For $x = (5, 6, 6, 6)$, the systems modulo $7$ and $19$ yield codes with minimum distances
$\sqrt{133}$, $\sqrt{7}$, and $\sqrt{19}$. -/
theorem example1_good_decomposition_minDist :
    cyclicGeneratorCode 7 (![5, 6, 6, 6]) = cyclicGeneratorCode 7 (![2, 1, 1, 1]) ∧
      cyclicGeneratorCode 19 (![5, 6, 6, 6]) = cyclicGeneratorCode 19 (![4, 1, 1, 1]) ∧
      codeMinDist (cyclicGeneratorCode 133 (![5, 6, 6, 6])) = Real.sqrt 133 ∧
      codeMinDist (cyclicGeneratorCode 7 (![5, 6, 6, 6])) = Real.sqrt 7 ∧
      codeMinDist (cyclicGeneratorCode 19 (![5, 6, 6, 6])) = Real.sqrt 19 := by
  have h7 := codeMinDist_cyclicGeneratorCode_of_prime_congruence (p := 7) (by decide)
    (x := ![5, 6, 6, 6]) (a := ![2, 1, 1, 1]) (by decide) (μ := (-1 : ZMod 7)) (by decide)
  have h19 := codeMinDist_cyclicGeneratorCode_of_prime_congruence (p := 19) (by decide)
    (x := ![5, 6, 6, 6]) (a := ![4, 1, 1, 1]) (by decide) (μ := (-3 : ZMod 19)) (by decide)
  have h133 : codeMinDist (cyclicGeneratorCode 133 (![5, 6, 6, 6])) = Real.sqrt 133 := by
    simpa using codeMinDist_cyclicGeneratorCode (q := 133) (by decide)
      (x := ![5, 6, 6, 6]) (by decide)
  simpa using ⟨h7.1, h19.1, h133, h7.2, h19.2⟩
/-- Integer-lift membership characterization for `cyclicGeneratorCode q x`:
$(y \bmod q) \in \langle x \bmod q \rangle$ iff there exists $U \in \mathbb{Z}$ with
$q \mid (y_i - U x_i)$ for all $i$. -/
theorem mem_cyclicGeneratorCode_intCast_iff {q N : ℕ} (x y : Fin N → ℤ) :
    (fun i ↦ (y i : ZMod q)) ∈ cyclicGeneratorCode q x ↔
      ∃ U : ℤ, ∀ i : Fin N, (q : ℤ) ∣ (y i - U * x i) := by
  rw [mem_cyclicGeneratorCode_iff]; constructor
  · rintro ⟨u, hu⟩; obtain ⟨U, rfl⟩ := ZMod.intCast_surjective u
    refine ⟨U, fun i ↦ ?_⟩; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hi := congrFun hu i; simp only [Pi.smul_apply, smul_eq_mul] at hi
    push_cast; rw [← hi, sub_self]
  · rintro ⟨U, hU⟩; refine ⟨(U : ZMod q), ?_⟩; ext i; simp only [Pi.smul_apply, smul_eq_mul]
    have hi := (ZMod.intCast_zmod_eq_zero_iff_dvd (y i - U * x i) q).mpr (hU i)
    push_cast at hi; exact (sub_eq_zero.mp hi).symm
private theorem coprime_mul_mem_cyclicGeneratorCode {m₁ m₂ N : ℕ} (hcop : Nat.Coprime m₁ m₂)
    {x y : Fin N → ℤ} (h₁ : (fun i ↦ (y i : ZMod m₁)) ∈ cyclicGeneratorCode m₁ x)
    (h₂ : (fun i ↦ (y i : ZMod m₂)) ∈ cyclicGeneratorCode m₂ x) :
    (fun i ↦ (y i : ZMod (m₁ * m₂))) ∈ cyclicGeneratorCode (m₁ * m₂) x := by
  rw [mem_cyclicGeneratorCode_intCast_iff] at h₁ h₂ ⊢
  obtain ⟨U₁, hU₁⟩ := h₁; obtain ⟨U₂, hU₂⟩ := h₂
  have hgcd : Int.gcd (m₁ : ℤ) (m₂ : ℤ) = 1 := hcop.gcd_eq_one
  have hbez : (m₁ : ℤ) * Int.gcdA m₁ m₂ + (m₂ : ℤ) * Int.gcdB m₁ m₂ = 1 := by
    rw [← Int.gcd_eq_gcd_ab, hgcd, Nat.cast_one]
  let U : ℤ := U₂ * (m₁ : ℤ) * Int.gcdA m₁ m₂ + U₁ * (m₂ : ℤ) * Int.gcdB m₁ m₂
  refine ⟨U, fun i ↦ ?_⟩
  have hd₁ : (m₁ : ℤ) ∣ (y i - U * x i) := by
    have hsplit : y i - U * x i =
        (y i - U₁ * x i) - (m₁ : ℤ) * ((U₂ - U₁) * Int.gcdA m₁ m₂ * x i) := by
      dsimp only [U]; linear_combination -U₁ * x i * hbez
    rw [hsplit]; exact dvd_sub (hU₁ i) (dvd_mul_right _ _)
  have hd₂ : (m₂ : ℤ) ∣ (y i - U * x i) := by
    have hsplit : y i - U * x i =
        (y i - U₂ * x i) - (m₂ : ℤ) * ((U₁ - U₂) * Int.gcdB m₁ m₂ * x i) := by
      dsimp only [U]; linear_combination -U₂ * x i * hbez
    rw [hsplit]; exact dvd_sub (hU₂ i) (dvd_mul_right _ _)
  exact Int.natCast_dvd.mpr
    (hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd₁) (Int.natCast_dvd.mp hd₂))
/-- For pairwise coprime $p_j$ and $K \subseteq \mathrm{Fin}\ r$,
$y \bmod p_j \in \langle x \bmod p_j \rangle$ for all $j \in K$ iff
$y \bmod \prod_{j \in K} p_j \in \langle x \bmod \prod_{j \in K} p_j \rangle$. -/
theorem forall_mem_cyclicGeneratorCode_iff {r N : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (K : Finset (Fin r)) (x y : Fin N → ℤ) :
    (∀ j ∈ K, (fun i ↦ (y i : ZMod (p j))) ∈ cyclicGeneratorCode (p j) x) ↔
      (fun i ↦ (y i : ZMod (∏ j ∈ K, p j))) ∈ cyclicGeneratorCode (∏ j ∈ K, p j) x := by
  classical
  constructor
  · induction K using Finset.induction_on with
    | empty =>
      intro _; rw [Finset.prod_empty, mem_cyclicGeneratorCode_intCast_iff]
      exact ⟨0, fun _ ↦ one_dvd _⟩
    | @insert a K' ha ih =>
      intro h; rw [Finset.prod_insert ha]
      have hcop : Nat.Coprime (p a) (∏ j ∈ K', p j) :=
        Nat.Coprime.prod_right fun j hj ↦ hp (ne_of_mem_of_not_mem hj ha).symm
      exact coprime_mul_mem_cyclicGeneratorCode hcop (h a (Finset.mem_insert_self a K'))
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
  · intro h j hj; rw [mem_cyclicGeneratorCode_intCast_iff] at h ⊢; obtain ⟨U, hU⟩ := h
    exact ⟨U, fun i ↦ dvd_trans
      (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem p hj)) (hU i)⟩
/-- Complete verification for $q = 133 = 7 \cdot 19$ and $x = (5, 6, 6, 6)$:
both sign choices $\lambda_1 = \pm 1$ (giving $(-2, -1, -1, -1)$ and $(2, 1, 1, 1)$ mod $7$) and
$\lambda_2 = \pm 3$ (giving $(-4, -1, -1, -1)$ and $(4, 1, 1, 1)$ mod $19$), together with the CRT
combined code identity $\mathrm{crtCode}\ ![7, 19]\ \mathcal{C} = \langle (5, 6, 6, 6) \rangle$. -/
theorem example1_crtCode_and_both_signs :
    crtCode ![7, 19]
        (fun j : Fin 2 ↦ cyclicGeneratorCode (![7, 19] j) (![![2, 1, 1, 1], ![4, 1, 1, 1]] j)) =
        cyclicGeneratorCode (prodMod ![7, 19]) ![5, 6, 6, 6] ∧
      (∑ i : Fin 4, (![-2, -1, -1, -1] i : ℤ) ^ 2 = 7 ∧
        ∀ i : Fin 4, (![-2, -1, -1, -1] i : ZMod 7) = (1 : ZMod 7) * (![5, 6, 6, 6] i : ZMod 7)) ∧
      (∑ i : Fin 4, (![2, 1, 1, 1] i : ℤ) ^ 2 = 7 ∧
        ∀ i : Fin 4, (![2, 1, 1, 1] i : ZMod 7) = (-1 : ZMod 7) * (![5, 6, 6, 6] i : ZMod 7)) ∧
      (∑ i : Fin 4, (![-4, -1, -1, -1] i : ℤ) ^ 2 = 19 ∧
        ∀ i : Fin 4,
          (![-4, -1, -1, -1] i : ZMod 19) = (3 : ZMod 19) * (![5, 6, 6, 6] i : ZMod 19)) ∧
      (∑ i : Fin 4, (![4, 1, 1, 1] i : ℤ) ^ 2 = 19 ∧
        ∀ i : Fin 4,
          (![4, 1, 1, 1] i : ZMod 19) = (-3 : ZMod 19) * (![5, 6, 6, 6] i : ZMod 19)) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  have h1 := example1_good_decomposition_minDist
  have hcop : Pairwise (Nat.Coprime on (![7, 19] : Fin 2 → ℕ)) :=
    pairwise_coprime_of_prime_injective (by decide) (by decide)
  ext c; choose z hz using fun i : Fin 4 ↦ ZMod.intCast_surjective (c i)
  have hcz : c = fun i ↦ (z i : ZMod (prodMod ![7, 19])) := funext fun i ↦ (hz i).symm
  rw [hcz, mem_crtCode_iff]
  have hiff := forall_mem_cyclicGeneratorCode_iff hcop Finset.univ ![5, 6, 6, 6] z
  rw [← prodMod_def] at hiff; constructor
  · intro h; refine hiff.mp fun j _ ↦ ?_; fin_cases j <;>
      [simpa [h1.1, crtProj_intCast] using h 0; simpa [h1.2.1, crtProj_intCast] using h 1]
  · intro h j; have hj := hiff.mpr h j (Finset.mem_univ j); fin_cases j <;>
      [simpa [h1.1, crtProj_intCast] using hj; simpa [h1.2.1, crtProj_intCast] using hj]
end SumOfSquaresRankOne
/-! ### Section V.3: Cartesian Product Codes, Uniform Gain for Sum-of-Squares CRT Codes, and
$q = 561$ Example -/
section CartesianProductUniformGain
/-- Integer block generator placing $x \in \mathbb{Z}^N$ in the $b$-th block of
$\mathbb{Z}^{mN}$. -/
def intBlockGenerator {m N : ℕ} (x : Fin N → ℤ) (b : Fin m) : Fin (m * N) → ℤ :=
  fun idx ↦ if (finProdFinEquiv.symm idx).1 = b then x (finProdFinEquiv.symm idx).2 else 0
/-- Definitional unfolding of `intBlockGenerator`. -/
theorem intBlockGenerator_def {m N : ℕ} (x : Fin N → ℤ) (b : Fin m) :
    intBlockGenerator x b =
      fun idx ↦ if (finProdFinEquiv.symm idx).1 = b then x (finProdFinEquiv.symm idx).2 else 0 := by
  rfl
/-- Evaluation of `intBlockGenerator` at `finProdFinEquiv (b', i)`. -/
@[simp, grind =]
theorem intBlockGenerator_finProdFinEquiv {m N : ℕ} (x : Fin N → ℤ) (b b' : Fin m) (i : Fin N) :
    intBlockGenerator x b (finProdFinEquiv (b', i)) = if b' = b then x i else 0 := by
  simp [intBlockGenerator_def]
/-- Modulo-$q$ block generator $g_{j, b} = (0, \dots, 0, x_1, \dots, x_N, 0, \dots, 0) \bmod q$. -/
def blockGenerator (q : ℕ) {m N : ℕ} (x : Fin N → ℤ) (b : Fin m) : Fin (m * N) → ZMod q :=
  fun idx ↦ (intBlockGenerator x b idx : ZMod q)
/-- Definitional unfolding of `blockGenerator`. -/
theorem blockGenerator_def (q : ℕ) {m N : ℕ} (x : Fin N → ℤ) (b : Fin m) :
    blockGenerator q x b = fun idx ↦ (intBlockGenerator x b idx : ZMod q) := by rfl
/-- Evaluation of `blockGenerator` at `finProdFinEquiv (b', i)`. -/
@[simp, grind =]
theorem blockGenerator_finProdFinEquiv (q : ℕ) {m N : ℕ} (x : Fin N → ℤ)
    (b b' : Fin m) (i : Fin N) :
    blockGenerator q x b (finProdFinEquiv (b', i)) =
      if b' = b then (x i : ZMod q) else 0 := by
  rw [blockGenerator_def]; dsimp only; rw [intBlockGenerator_finProdFinEquiv]; split_ifs <;> simp
/-- The $m$-fold Cartesian-product cyclic code $\tilde{\mathcal{C}} \le \mathbb{Z}_q^{mN}$. -/
def cartesianCyclicCode (q : ℕ) (m : ℕ) {N : ℕ} (x : Fin N → ℤ) :
    Submodule (ZMod q) (Fin (m * N) → ZMod q) :=
  Submodule.span (ZMod q) (Set.range (blockGenerator q (m := m) x))
/-- Definitional unfolding of `cartesianCyclicCode`. -/
theorem cartesianCyclicCode_def (q : ℕ) (m : ℕ) {N : ℕ} (x : Fin N → ℤ) :
    cartesianCyclicCode q m x =
      Submodule.span (ZMod q) (Set.range (blockGenerator q (m := m) x)) := by rfl
/-- Each block generator `blockGenerator q x b` belongs to `cartesianCyclicCode q m x`. -/
theorem blockGenerator_mem_cartesianCyclicCode (q : ℕ) {m N : ℕ} (x : Fin N → ℤ) (b : Fin m) :
    blockGenerator q x b ∈ cartesianCyclicCode q m x := Submodule.subset_span ⟨b, rfl⟩
/-- Linear-combination characterization of `cartesianCyclicCode q m x`. -/
@[simp, grind =]
theorem mem_cartesianCyclicCode_iff {q m N : ℕ} {x : Fin N → ℤ} {c : Fin (m * N) → ZMod q} :
    c ∈ cartesianCyclicCode q m x ↔
      ∃ u : Fin m → ZMod q, ∑ b : Fin m, u b • blockGenerator q x b = c := by
  constructor
  · intro hc; refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨b₀, rfl⟩; refine ⟨Pi.single b₀ 1, ?_⟩; rw [Finset.sum_eq_single b₀]
      · simp
      · intro b _ hb; rw [Pi.single_eq_of_ne hb, zero_smul]
      · intro hb₀; exact (hb₀ (Finset.mem_univ b₀)).elim
    · exact ⟨0, by simp⟩
    · rintro _ _ _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
      exact ⟨u₁ + u₂, by simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro a _ _ ⟨u, rfl⟩; refine ⟨a • u, ?_⟩
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; simp [mul_smul]
  · rintro ⟨u, rfl⟩
    exact Submodule.sum_mem _ fun b _ ↦
      Submodule.smul_mem _ (u b) (blockGenerator_mem_cartesianCyclicCode q x b)
/-- Blockwise characterization of `cartesianCyclicCode q m x`. -/
theorem mem_cartesianCyclicCode_iff_forall_block {q m N : ℕ} {x : Fin N → ℤ}
    {c : Fin (m * N) → ZMod q} :
    c ∈ cartesianCyclicCode q m x ↔
      ∀ b : Fin m, (fun i : Fin N ↦ c (finProdFinEquiv (b, i))) ∈ cyclicGeneratorCode q x := by
  rw [mem_cartesianCyclicCode_iff]; constructor
  · rintro ⟨u, rfl⟩ b; rw [mem_cyclicGeneratorCode_iff]; refine ⟨u b, ?_⟩
    ext i; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, blockGenerator_finProdFinEquiv]
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; rw [ite_eq_right (Ne.symm hb'), mul_zero]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro h; choose u hu using fun b ↦ mem_cyclicGeneratorCode_iff.mp (h b)
    refine ⟨u, ?_⟩; ext idx; obtain ⟨⟨b, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, blockGenerator_finProdFinEquiv]
    rw [Finset.sum_eq_single b]
    · rw [ite_eq_left rfl]; exact congrFun (hu b) i
    · intro b' _ hb'; rw [ite_eq_right (Ne.symm hb'), mul_zero]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
/-- Explicit Cartesian-product isomorphism realizing `cartesianCyclicCode q m x` as the $m$-fold
Cartesian product $\mathrm{Fin}\ m \to \mathrm{cyclicGeneratorCode}\ q\ x$. -/
def cartesianCyclicCodeEquivPi (q m : ℕ) {N : ℕ} (x : Fin N → ℤ) :
    (Fin m → cyclicGeneratorCode q x) ≃ₗ[ZMod q] cartesianCyclicCode q m x where
  toFun f := ⟨fun idx ↦ (f (finProdFinEquiv.symm idx).1).1 (finProdFinEquiv.symm idx).2,
    mem_cartesianCyclicCode_iff_forall_block.mpr fun b ↦ by simp⟩
  map_add' _ _ := by ext idx; rfl
  map_smul' _ _ := by ext idx; rfl
  invFun c b := ⟨fun i ↦ c.1 (finProdFinEquiv (b, i)),
    mem_cartesianCyclicCode_iff_forall_block.mp c.2 b⟩
  left_inv f := by ext b i; simp
  right_inv c := by
    ext idx; exact congrArg c.1 (by simp only [Prod.mk.eta, Equiv.apply_symm_apply])
/-- Equal cyclic codes have equal $m$-fold Cartesian-product codes. -/
theorem cartesianCyclicCode_eq_of_cyclicGeneratorCode_eq {q m N : ℕ} {x a : Fin N → ℤ}
    (h : cyclicGeneratorCode q x = cyclicGeneratorCode q a) :
    cartesianCyclicCode q m x = cartesianCyclicCode q m a := by
  ext c; simp only [mem_cartesianCyclicCode_iff_forall_block, h]
/-- If $\sum_{i=1}^N x_i^2 = q$, every lift $z$ of `cartesianCyclicCode q m x` has
$q \mid \sum z_{idx}^2$. -/
theorem dvd_sum_sq_of_mem_cartesianCyclicCode {q m N : ℕ} {x : Fin N → ℤ}
    (hx : ∑ i : Fin N, (x i) ^ 2 = (q : ℤ)) {z : Fin (m * N) → ℤ}
    (hz : (fun idx ↦ (z idx : ZMod q)) ∈ cartesianCyclicCode q m x) :
    (q : ℤ) ∣ ∑ idx : Fin (m * N), (z idx) ^ 2 := by
  rw [mem_cartesianCyclicCode_iff_forall_block] at hz
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  exact Finset.dvd_sum fun b _ ↦ dvd_sum_sq_of_mem_cyclicGeneratorCode hx (hz b)
/-- If $\sum_{i=1}^N x_i^2 = q$, every nonzero
$w \in \Lambda_A(\mathrm{cartesianCyclicCode}\ q\ m\ x)$ has $\sqrt{q} \le \lVert w \rVert$. -/
theorem sqrt_le_norm_of_mem_constructionALattice_cartesianCyclicCode {q m N : ℕ} {x : Fin N → ℤ}
    (hx : ∑ i : Fin N, (x i) ^ 2 = (q : ℤ)) {w : EuclideanSpace ℝ (Fin (m * N))}
    (hw : w ∈ constructionALattice (cartesianCyclicCode q m x)) (hw0 : w ≠ 0) :
    Real.sqrt (q : ℝ) ≤ ‖w‖ := by
  rw [mem_constructionALattice_iff] at hw; obtain ⟨z, hz, rfl⟩ := hw
  have hdvd := dvd_sum_sq_of_mem_cartesianCyclicCode hx hz
  have hpos : 0 < ∑ idx : Fin (m * N), (z idx) ^ 2 := by
    have hne : ∃ idx : Fin (m * N), z idx ≠ 0 := by
      by_contra! h; exact hw0 (intToEuclidean_eq_zero.mpr (funext h))
    obtain ⟨idx₀, hidx₀⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hidx₀)
      (Finset.single_le_sum (fun idx _ ↦ sq_nonneg (z idx)) (Finset.mem_univ idx₀))
  have hle_real : (q : ℝ) ≤ ‖intToEuclidean z‖ ^ 2 := by
    rw [norm_intToEuclidean_sq]; exact_mod_cast Int.le_of_dvd hpos hdvd
  rw [← Real.sqrt_sq (norm_nonneg (intToEuclidean z))]; exact Real.sqrt_le_sqrt hle_real
/-- If $\sum_{i=1}^N x_i^2 = q$, every nonzero $c \in \mathrm{cartesianCyclicCode}\ q\ m\ x$
has $\sqrt{q} \le \mathrm{codewordNorm}\ c$. -/
theorem sqrt_le_codewordNorm_of_mem_cartesianCyclicCode {q m N : ℕ} {x : Fin N → ℤ}
    (hx : ∑ i : Fin N, (x i) ^ 2 = (q : ℤ)) {c : Fin (m * N) → ZMod q}
    (hc : c ∈ cartesianCyclicCode q m x) (hc0 : c ≠ 0) :
    Real.sqrt (q : ℝ) ≤ codewordNorm c := by
  rw [codewordNorm_def]
  have hred : (fun idx ↦ (centeredInclusion c idx : ZMod q)) = c := by
    ext idx; rw [centeredInclusion_apply]; exact ZMod.coe_valMinAbs (c idx)
  have hmem : intToEuclidean (centeredInclusion c) ∈
      constructionALattice (cartesianCyclicCode q m x) := by
    rw [intToEuclidean_mem_constructionALattice_iff, hred]; exact hc
  have hne : intToEuclidean (centeredInclusion c) ≠ 0 := by
    rwa [Ne, intToEuclidean_eq_zero, centeredInclusion_eq_zero]
  exact sqrt_le_norm_of_mem_constructionALattice_cartesianCyclicCode hx hmem hne
/-- The sum of squares of `intBlockGenerator x b` equals $\sum_{i=1}^N x_i^2$. -/
@[simp] theorem sum_sq_intBlockGenerator {m N : ℕ} (x : Fin N → ℤ) (b : Fin m) :
    ∑ idx : Fin (m * N), (intBlockGenerator x b idx) ^ 2 = ∑ i : Fin N, (x i) ^ 2 := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; exact Finset.sum_eq_zero fun i _ ↦ by simp [hb']
  · intro hb; exact (hb (Finset.mem_univ b)).elim
/-- If $1 < q$ and $\sum_{i=1}^N x_i^2 = q$, `blockGenerator q x b` is nonzero. -/
theorem blockGenerator_ne_zero_of_sum_sq_eq {q m N : ℕ} (hq : 1 < q) {x : Fin N → ℤ}
    (hx : ∑ i : Fin N, (x i) ^ 2 = (q : ℤ)) (b : Fin m) : blockGenerator q x b ≠ 0 := by
  intro h0; apply generator_ne_zero_of_sum_sq_eq hq hx; ext i
  simpa using congrFun h0 (finProdFinEquiv (b, i))
/-- If $1 < q$, $0 < m$, and $q = \sum x_i^2$,
$d_{\min}(\mathrm{cartesianCyclicCode}\ q\ m\ x) = \sqrt{q}$. -/
@[simp] theorem codeMinDist_cartesianCyclicCode {q m N : ℕ} (hq : 1 < q) (hm : 0 < m)
    {x : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (q : ℤ)) :
    codeMinDist (cartesianCyclicCode q m x) = Real.sqrt (q : ℝ) := by
  have : NeZero q := ⟨by omega⟩; let b₀ : Fin m := ⟨0, hm⟩
  have hb₀_mem := blockGenerator_mem_cartesianCyclicCode q x b₀
  have hb₀_ne := blockGenerator_ne_zero_of_sum_sq_eq hq hx b₀
  have hC : cartesianCyclicCode q m x ≠ ⊥ := fun hbot ↦
    hb₀_ne (Submodule.mem_bot (R := ZMod q).mp (hbot ▸ hb₀_mem))
  have hb₀_sum : ∑ idx : Fin (m * N), (intBlockGenerator x b₀ idx) ^ 2 = (q : ℤ) := by
    rw [sum_sq_intBlockGenerator, hx]
  refine le_antisymm ((codeMinDist_le_codewordNorm hb₀_mem hb₀_ne).trans_eq
    (codewordNorm_generator_eq_sqrt hq hb₀_sum)) ?_
  obtain ⟨c, hcC, hc0, hnorm⟩ := exists_mem_ne_zero_codewordNorm_eq_codeMinDist hC
  exact hnorm ▸ sqrt_le_codewordNorm_of_mem_cartesianCyclicCode hx hcC hc0
/-- If $1 < q$, $0 < m$, and $q = \sum x_i^2$,
$d_{\min}(\Lambda_A(\mathrm{cartesianCyclicCode}\ q\ m\ x)) = \sqrt{q}$. -/
@[simp] theorem minNorm_constructionALattice_cartesianCyclicCode {q m N : ℕ} (hq : 1 < q)
    (hm : 0 < m) {x : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (q : ℤ)) :
    ZLattice.minNorm (constructionALattice (cartesianCyclicCode q m x)) = Real.sqrt (q : ℝ) := by
  have : NeZero q := ⟨by omega⟩; let b₀ : Fin m := ⟨0, hm⟩
  have hC : cartesianCyclicCode q m x ≠ ⊥ := fun hbot ↦
    blockGenerator_ne_zero_of_sum_sq_eq hq hx b₀
      (Submodule.mem_bot (R := ZMod q).mp (hbot ▸ blockGenerator_mem_cartesianCyclicCode q x b₀))
  rw [minNorm_constructionALattice hC, codeMinDist_cartesianCyclicCode hq hm hx, min_eq_left]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
  have hsq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
  nlinarith [Real.sqrt_nonneg (q : ℝ)]
/-- Linear equivalence $(\mathrm{Fin}\ m \to \mathrm{ZMod}\ p) \simeq_{\mathrm{ZMod}\ p}
\mathrm{cartesianCyclicCode}\ p\ m\ x$ when $p$ is prime and $x \not\equiv 0 \pmod p$. -/
def cartesianCyclicCodeEquiv {p : ℕ} [Fact (Nat.Prime p)] (m : ℕ) {N : ℕ} {x : Fin N → ℤ}
    (hx : (fun i : Fin N ↦ (x i : ZMod p)) ≠ 0) :
    (Fin m → ZMod p) ≃ₗ[ZMod p] cartesianCyclicCode p m x :=
  LinearEquiv.ofBijective
    { toFun := fun u ↦ ⟨∑ b : Fin m, u b • blockGenerator p x b,
        mem_cartesianCyclicCode_iff.mpr ⟨u, rfl⟩⟩
      map_add' := fun _ _ ↦ by ext idx; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext idx; simp [mul_smul, Finset.smul_sum] }
    ⟨by
      intro u₁ u₂ h
      have hne : ∃ i₀ : Fin N, (x i₀ : ZMod p) ≠ 0 := by by_contra! h0; exact hx (funext h0)
      obtain ⟨i₀, hi₀⟩ := hne; ext b
      have hb : (∑ b' : Fin m, u₁ b' • blockGenerator p x b') (finProdFinEquiv (b, i₀)) =
          (∑ b' : Fin m, u₂ b' • blockGenerator p x b') (finProdFinEquiv (b, i₀)) :=
        congrFun (congrArg Subtype.val h) (finProdFinEquiv (b, i₀))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        blockGenerator_finProdFinEquiv] at hb
      rw [Finset.sum_eq_single b, Finset.sum_eq_single b] at hb
      · rw [ite_eq_left rfl] at hb; exact mul_right_cancel₀ hi₀ hb
      · intro b' _ hb'; rw [ite_eq_right (Ne.symm hb'), mul_zero]
      · intro hb'; exact (hb' (Finset.mem_univ b)).elim
      · intro b' _ hb'; rw [ite_eq_right (Ne.symm hb'), mul_zero]
      · intro hb'; exact (hb' (Finset.mem_univ b)).elim,
    by rintro ⟨c, hc⟩; obtain ⟨u, rfl⟩ := mem_cartesianCyclicCode_iff.mp hc; exact ⟨u, rfl⟩⟩
/-- When $p$ is prime and $x \not\equiv 0 \pmod p$,
$|\mathrm{cartesianCyclicCode}\ p\ m\ x| = p^m$. -/
theorem card_cartesianCyclicCode {p : ℕ} (hp : Nat.Prime p) (m : ℕ) {N : ℕ}
    {x : Fin N → ℤ} (hx : (fun i : Fin N ↦ (x i : ZMod p)) ≠ 0) :
    Nat.card (cartesianCyclicCode p m x) = p ^ m := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [← Nat.card_congr (cartesianCyclicCodeEquiv m hx).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_fin]
/-- When $p$ is prime and $x \not\equiv 0 \pmod p$,
$\mathrm{rank}(\mathrm{cartesianCyclicCode}\ p\ m\ x) = m$. -/
@[simp] theorem finrank_cartesianCyclicCode {p : ℕ} (hp : Nat.Prime p) (m : ℕ) {N : ℕ}
    {x : Fin N → ℤ} (hx : (fun i : Fin N ↦ (x i : ZMod p)) ≠ 0) :
    Module.finrank (ZMod p) (cartesianCyclicCode p m x) = m := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [← LinearEquiv.finrank_eq (cartesianCyclicCodeEquiv m hx), Module.finrank_pi, Fintype.card_fin]
/-- For pairwise coprime $p_j$ and $K \subseteq \mathrm{Fin}\ r$, $y \bmod p_j \in
\mathrm{cartesianCyclicCode}\ (p\ j)\ m\ x$ for all $j \in K$ iff
$y \bmod \prod_{j \in K} p_j \in \mathrm{cartesianCyclicCode}\ (\prod_{j \in K} p\ j)\ m\ x$. -/
theorem forall_mem_cartesianCyclicCode_iff {r m N : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (K : Finset (Fin r))
    (x : Fin N → ℤ) (y : Fin (m * N) → ℤ) :
    (∀ j ∈ K, (fun idx ↦ (y idx : ZMod (p j))) ∈ cartesianCyclicCode (p j) m x) ↔
      (fun idx ↦ (y idx : ZMod (∏ j ∈ K, p j))) ∈ cartesianCyclicCode (∏ j ∈ K, p j) m x := by
  simp only [mem_cartesianCyclicCode_iff_forall_block]
  exact ⟨fun h b ↦ (forall_mem_cyclicGeneratorCode_iff hp K x _).mp (fun j hj ↦ h j hj b),
    fun h j hj b ↦ (forall_mem_cyclicGeneratorCode_iff hp K x _).mpr (h b) j hj⟩
/-- The CRT combined code of `cartesianCyclicCode (p j) m x` equals
`cartesianCyclicCode (prodMod p) m x`. -/
theorem crtCode_cartesianCyclicCode {r m N : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (x : Fin N → ℤ) :
    crtCode p (fun j ↦ cartesianCyclicCode (p j) m x) = cartesianCyclicCode (prodMod p) m x := by
  ext c; choose z hz using fun idx : Fin (m * N) ↦ ZMod.intCast_surjective (c idx)
  have hcz : c = fun idx ↦ (z idx : ZMod (prodMod p)) := funext fun idx ↦ (hz idx).symm
  rw [hcz, mem_crtCode_iff]; simp only [crtProj_intCast]
  have hiff := forall_mem_cartesianCyclicCode_iff hp (m := m) Finset.univ x z
  rw [← prodMod_def] at hiff; simpa using hiff
/-- The Construction $\pi_A$ lattice of `cartesianCyclicCode (p j) m x` equals
`constructionALattice (cartesianCyclicCode (prodMod p) m x)`. -/
theorem constructionPiALattice_cartesianCyclicCode {r m N : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (x : Fin N → ℤ) :
    constructionPiALattice p (fun j ↦ cartesianCyclicCode (p j) m x) =
      constructionALattice (cartesianCyclicCode (prodMod p) m x) := by
  rw [constructionPiALattice_def, crtCode_cartesianCyclicCode hp]
/-- Decomposition $\Lambda_{S^c} = (\prod_{j \in S} p_j) \cdot
\Lambda_A(\mathrm{cartesianCyclicCode}\ (\prod_{j \in S^c} p_j)\ m\ x)$. -/
theorem crtSubcodeLattice_cartesianCyclicCode {r m N : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (x : Fin N → ℤ) (S : Finset (Fin r)) :
    crtSubcodeLattice p (fun j ↦ cartesianCyclicCode (p j) m x) S =
      (∏ j ∈ S, (p j : ℝ)) • constructionALattice (cartesianCyclicCode (∏ j ∈ Sᶜ, p j) m x) := by
  set PS : ℕ := ∏ j ∈ S, p j; set PSc : ℕ := ∏ j ∈ Sᶜ, p j
  have hunit : ∀ j ∈ Sᶜ, IsUnit (PS : ZMod (p j)) := fun j hj ↦ by
    have hcop : Nat.Coprime PS (p j) :=
      Nat.Coprime.prod_left fun k hk ↦ hp (ne_of_mem_of_not_mem hk (Finset.mem_compl.mp hj))
    have hgcd : Int.gcd (PS : ℤ) (p j : ℤ) = 1 := hcop.gcd_eq_one
    have hbez : (PS : ℤ) * Int.gcdA PS (p j) + (p j : ℤ) * Int.gcdB PS (p j) = 1 := by
      rw [← Int.gcd_eq_gcd_ab, hgcd, Nat.cast_one]
    refine isUnit_iff_exists_inv.mpr ⟨(Int.gcdA PS (p j) : ZMod (p j)), ?_⟩
    have hcast := congrArg (Int.cast : ℤ → ZMod (p j)) hbez
    push_cast at hcast; rw [ZMod.natCast_self, zero_mul, add_zero] at hcast; exact hcast
  ext v
  rw [crtSubcodeLattice_def, mem_constructionALattice_iff, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨z, hz, rfl⟩
    choose y hy using
      prod_dvd_coord_of_mem_crtSubcodeZero hp (fun j ↦ cartesianCyclicCode (p j) m x) S hz
    rw [mem_crtSubcodeZero_iff] at hz
    have hy_mem : (fun idx ↦ (y idx : ZMod PSc)) ∈ cartesianCyclicCode PSc m x := by
      rw [← forall_mem_cartesianCyclicCode_iff hp Sᶜ x y]
      intro j hj; obtain ⟨u, hu⟩ := hunit j hj
      have hjz := hz.2 j (Finset.mem_compl.mp hj); rw [crtProj_intCast] at hjz
      have hsmul : (fun idx ↦ (z idx : ZMod (p j))) =
          (u : ZMod (p j)) • fun idx ↦ (y idx : ZMod (p j)) := by ext idx; simp [hy idx, hu, PS]
      rw [hsmul] at hjz
      simpa using (cartesianCyclicCode (p j) m x).smul_mem (↑u⁻¹ : ZMod (p j)) hjz
    refine ⟨intToEuclidean y, (intToEuclidean_mem_constructionALattice_iff y).mpr hy_mem, ?_⟩
    ext idx; simp [hy idx]
  · rintro ⟨w, hw, rfl⟩; obtain ⟨y, hy, rfl⟩ := mem_constructionALattice_iff.mp hw
    let z : Fin (m * N) → ℤ := fun idx ↦ (PS : ℤ) * y idx
    refine ⟨z, ?_, by ext idx; simp [z, PS]⟩
    rw [mem_crtSubcodeZero_iff]; refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [crtProj_intCast]; ext idx
      have hd : (p j : ℤ) ∣ z idx :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem p hj)) (y idx)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z idx) (p j)).mpr hd
    · rw [crtProj_intCast]
      have hyj := (forall_mem_cartesianCyclicCode_iff hp Sᶜ x y).mpr hy j (Finset.mem_compl.mpr hj)
      have hsmul : (fun idx ↦ (z idx : ZMod (p j))) =
          (PS : ZMod (p j)) • fun idx ↦ (y idx : ZMod (p j)) := by ext idx; simp [z]
      rw [hsmul]; exact (cartesianCyclicCode (p j) m x).smul_mem _ hyj
/-- Subset sum-of-$N$-squares congruence system hypothesis across all nonempty
$K \subseteq \mathrm{Fin}\ r$. -/
def HasSubsetSumSquaresCongruence {r N : ℕ} (p : Fin r → ℕ) (x : Fin N → ℤ) : Prop :=
  ∀ K : Finset (Fin r), K.Nonempty → ∃ (b : Fin N → ℤ) (lam : ℤ),
    (∑ i : Fin N, (b i) ^ 2 = ((∏ j ∈ K, p j : ℕ) : ℤ)) ∧
      ∀ i : Fin N, ((lam : ZMod (∏ j ∈ K, p j)) * (b i : ZMod (∏ j ∈ K, p j))) =
        (x i : ZMod (∏ j ∈ K, p j))
/-- Definitional unfolding of `HasSubsetSumSquaresCongruence`. -/
theorem hasSubsetSumSquaresCongruence_def {r N : ℕ} (p : Fin r → ℕ) (x : Fin N → ℤ) :
    HasSubsetSumSquaresCongruence p x =
      (∀ K : Finset (Fin r), K.Nonempty → ∃ (b : Fin N → ℤ) (lam : ℤ),
        (∑ i : Fin N, (b i) ^ 2 = ((∏ j ∈ K, p j : ℕ) : ℤ)) ∧
          ∀ i : Fin N, ((lam : ZMod (∏ j ∈ K, p j)) * (b i : ZMod (∏ j ∈ K, p j))) =
            (x i : ZMod (∏ j ∈ K, p j))) := by rfl
/-- Equivalence characterization of `HasSubsetSumSquaresCongruence`. -/
@[simp, grind =]
theorem hasSubsetSumSquaresCongruence_iff {r N : ℕ} {p : Fin r → ℕ} {x : Fin N → ℤ} :
    HasSubsetSumSquaresCongruence p x ↔
      ∀ K : Finset (Fin r), K.Nonempty → ∃ (b : Fin N → ℤ) (lam : ℤ),
        (∑ i : Fin N, (b i) ^ 2 = ((∏ j ∈ K, p j : ℕ) : ℤ)) ∧
          ∀ i : Fin N, ((lam : ZMod (∏ j ∈ K, p j)) * (b i : ZMod (∏ j ∈ K, p j))) =
            (x i : ZMod (∏ j ∈ K, p j)) := Iff.rfl
/-- If $p_1, \dots, p_r$ are distinct primes and $\sum x_i^2 = \prod p_j$, then
$x \not\equiv 0 \pmod{p_j}$. -/
theorem generator_mod_prime_ne_zero {r N : ℕ} {p : Fin r → ℕ}
    (hp_prime : ∀ j : Fin r, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    {x : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (prodMod p : ℤ)) (j : Fin r) :
    (fun i : Fin N ↦ (x i : ZMod (p j))) ≠ 0 := by
  have hp_cop := pairwise_coprime_of_prime_injective hp_prime hp_inj; intro h0
  have hdvd_sq : (((p j) ^ 2 : ℕ) : ℤ) ∣ ∑ i : Fin N, (x i) ^ 2 := by
    push_cast; refine Finset.dvd_sum fun i _ ↦ pow_dvd_pow_of_dvd
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i) (p j)).mp (congrFun h0 i)) 2
  rw [hx] at hdvd_sq
  have hnat : p j * p j ∣ p j * crtMultiplier p j := by
    rw [← sq, mul_crtMultiplier p j]; exact Int.natCast_dvd_natCast.mp hdvd_sq
  have hdvd_mult : p j ∣ crtMultiplier p j :=
    (Nat.mul_dvd_mul_iff_left (hp_prime j).pos).mp hnat
  have h1 : p j ∣ 1 := by
    rw [← (coprime_crtMultiplier hp_cop j).gcd_eq_one]; exact Nat.dvd_gcd hdvd_mult dvd_rfl
  exact (hp_prime j).ne_one (Nat.dvd_one.mp h1)
/-- For $r > 0$, distinct primes $p_j$, and $\sum x_i^2 = \prod p_j$, the CRT combined code
$\mathcal{C} = \mathrm{cartesianCyclicCode}\ (\mathrm{prodMod}\ p)\ m\ x$ has minimum generator
rank equal to $m$. -/
theorem codeMinGenRank_cartesianCyclicCode {r m N : ℕ} (hr : 0 < r) {p : Fin r → ℕ}
    (hp_prime : ∀ j : Fin r, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    {x : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (prodMod p : ℤ)) :
    codeMinGenRank (crtCode p (fun j ↦ cartesianCyclicCode (p j) m x)) = m ∧
      codeMinGenRank (cartesianCyclicCode (prodMod p) m x) = m := by
  have hp_cop := pairwise_coprime_of_prime_injective hp_prime hp_inj
  have hcrt : codeMinGenRank (crtCode p (fun j ↦ cartesianCyclicCode (p j) m x)) = m := by
    rw [codeMinGenRank_crtCode hp_prime hp_inj]
    have hfin : ∀ j : Fin r,
        Module.finrank (ZMod (p j)) (cartesianCyclicCode (p j) m x) = m :=
      fun j ↦ finrank_cartesianCyclicCode (hp_prime j) m
        (generator_mod_prime_ne_zero hp_prime hp_inj hx j)
    simp only [hfin]
    exact le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
      (Finset.le_sup (f := fun _ : Fin r ↦ m) (Finset.mem_univ ⟨0, hr⟩))
  exact ⟨hcrt, by rwa [← crtCode_cartesianCyclicCode hp_cop x]⟩
/-- For distinct primes $p_j$, $\sum x_i^2 = \prod p_j$, and $\lambda b \equiv x \pmod{q_K}$,
`cartesianCyclicCode (∏ j ∈ K, p j) m x = cartesianCyclicCode (∏ j ∈ K, p j) m b`. -/
theorem cartesianCyclicCode_subset_eq_of_congruence {r m N : ℕ} {p : Fin r → ℕ}
    (hp_prime : ∀ j : Fin r, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    {x b : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (prodMod p : ℤ))
    (K : Finset (Fin r)) {lam : ℤ}
    (hcongr : ∀ i : Fin N, ((lam : ZMod (∏ j ∈ K, p j)) * (b i : ZMod (∏ j ∈ K, p j))) =
      (x i : ZMod (∏ j ∈ K, p j))) :
    cartesianCyclicCode (∏ j ∈ K, p j) m x = cartesianCyclicCode (∏ j ∈ K, p j) m b := by
  set PK : ℕ := ∏ j ∈ K, p j
  have hcop : Nat.Coprime lam.natAbs PK := by
    refine Nat.Coprime.prod_right fun j hj ↦ ((hp_prime j).coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    have hlam0 : (lam : ZMod (p j)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd lam (p j)).mpr (Int.natCast_dvd.mpr hdvd)
    apply generator_mod_prime_ne_zero hp_prime hp_inj hx j; ext i
    have hcast := congrArg (ZMod.castHom (Finset.dvd_prod_of_mem p hj) (ZMod (p j))) (hcongr i)
    simp only [map_mul, map_intCast, hlam0, zero_mul] at hcast; exact hcast.symm
  have hbez : lam * Int.gcdA lam PK + (PK : ℤ) * Int.gcdB lam PK = 1 := by
    rw [← Int.gcd_eq_gcd_ab]; have hgcd : Int.gcd lam (PK : ℤ) = 1 := hcop; rw [hgcd, Nat.cast_one]
  have hinv : (Int.gcdA lam PK : ZMod PK) * (lam : ZMod PK) = 1 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod PK) hbez
    push_cast at hcast; rw [ZMod.natCast_self, zero_mul, add_zero, mul_comm] at hcast; exact hcast
  have hunit : IsUnit (Int.gcdA lam PK : ZMod PK) :=
    isUnit_iff_exists_inv.mpr ⟨(lam : ZMod PK), hinv⟩
  refine cartesianCyclicCode_eq_of_cyclicGeneratorCode_eq
    (cyclicGeneratorCode_eq_of_isUnit_smul hunit fun i ↦ ?_)
  rw [← hcongr i, ← mul_assoc, hinv, one_mul]
/-- Minimum norm $d_0 = \sqrt{q}$ of $\Lambda_{\pi_A}(\mathcal{C})$ for `cartesianCyclicCode`. -/
theorem minNorm_constructionPiALattice_cartesianCyclicCode {r m N : ℕ} (hr : 0 < r) (hm : 0 < m)
    {p : Fin r → ℕ} (hp_prime : ∀ j : Fin r, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    {x : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (prodMod p : ℤ)) :
    ZLattice.minNorm (constructionPiALattice p (fun j ↦ cartesianCyclicCode (p j) m x)) =
      Real.sqrt (prodMod p : ℝ) := by
  have hp_cop := pairwise_coprime_of_prime_injective hp_prime hp_inj
  have hprod : 1 < prodMod p := by
    rw [prodMod_def]
    exact one_lt_prod_nat_of_nonempty Finset.univ (fun j _ ↦ (hp_prime j).one_lt)
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  rw [constructionPiALattice_cartesianCyclicCode hp_cop,
    minNorm_constructionALattice_cartesianCyclicCode hprod hm hx]
/-- Under `HasSubsetSumSquaresCongruence p x`,
$d_S = (\prod_{j \in S} p_j)\sqrt{\prod_{j \in S^c} p_j}$. -/
theorem minNorm_crtSubcodeLattice_cartesianCyclicCode {r m N : ℕ} (hm : 0 < m)
    {p : Fin r → ℕ} (hp_prime : ∀ j : Fin r, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    {x : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (prodMod p : ℤ))
    (hsys : HasSubsetSumSquaresCongruence p x) {S : Finset (Fin r)} (hSc : Sᶜ.Nonempty) :
    ZLattice.minNorm (crtSubcodeLattice p (fun j ↦ cartesianCyclicCode (p j) m x) S) =
      (∏ j ∈ S, (p j : ℝ)) * Real.sqrt (∏ j ∈ Sᶜ, (p j : ℝ)) := by
  have hp_cop := pairwise_coprime_of_prime_injective hp_prime hp_inj
  have hr : 0 < r := Fin.pos hSc.choose
  have hN : 0 < N := by
    by_contra! hN0; have : N = 0 := Nat.le_zero.mp hN0; subst this
    have hprod : 1 < prodMod p := by
      rw [prodMod_def]
      exact one_lt_prod_nat_of_nonempty Finset.univ (fun j _ ↦ (hp_prime j).one_lt)
        ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hx; omega
  have := nontrivial_euclideanSpace_of_pos (Nat.mul_pos hm hN)
  obtain ⟨b, lam, hb_sum, hcongr⟩ := hsys Sᶜ hSc
  have hcode_eq :=
    cartesianCyclicCode_subset_eq_of_congruence (m := m) hp_prime hp_inj hx Sᶜ hcongr
  set PS : ℝ := ∏ j ∈ S, (p j : ℝ); set PSc : ℕ := ∏ j ∈ Sᶜ, p j
  have hPS_pos : 0 < PS := Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hp_prime j).pos
  have : NeZero PS := ⟨hPS_pos.ne'⟩
  have hPSc_gt : 1 < PSc := one_lt_prod_nat_of_nonempty Sᶜ (fun j _ ↦ (hp_prime j).one_lt) hSc
  have : NeZero PSc := ⟨by omega⟩
  rw [crtSubcodeLattice_cartesianCyclicCode hp_cop x S, hcode_eq]
  let L := constructionALattice (cartesianCyclicCode PSc m b)
  have hsim : (((PS • L : Submodule ℤ (EuclideanSpace ℝ (Fin (m * N)))) :
      Set (EuclideanSpace ℝ (Fin (m * N)))) =
      PS • ((LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (m * N)))) ''
        (L : Set (EuclideanSpace ℝ (Fin (m * N)))))) := by simp
  rw [ZLattice.minNorm_eq_mul_of_similarity (L₁ := PS • L) (L₂ := L) hPS_pos hsim,
    minNorm_constructionALattice_cartesianCyclicCode hPSc_gt hm hb_sum, Nat.cast_prod]
/-- Under `HasSubsetSumSquaresCongruence p x`, $d_S / d_0 = \sqrt{\prod_{j \in S} p_j}$. -/
theorem minNorm_crtSubcodeLattice_div_minNorm_constructionPiALattice {r m N : ℕ} (hm : 0 < m)
    {p : Fin r → ℕ} (hp_prime : ∀ j : Fin r, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    {x : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (prodMod p : ℤ))
    (hsys : HasSubsetSumSquaresCongruence p x) {S : Finset (Fin r)} (hSc : Sᶜ.Nonempty) :
    ZLattice.minNorm (crtSubcodeLattice p (fun j ↦ cartesianCyclicCode (p j) m x) S) /
      ZLattice.minNorm (constructionPiALattice p (fun j ↦ cartesianCyclicCode (p j) m x)) =
        Real.sqrt (∏ j ∈ S, (p j : ℝ)) := by
  have hr : 0 < r := Fin.pos hSc.choose
  rw [minNorm_crtSubcodeLattice_cartesianCyclicCode hm hp_prime hp_inj hx hsys hSc,
    minNorm_constructionPiALattice_cartesianCyclicCode hr hm hp_prime hp_inj hx]
  set PS : ℝ := ∏ j ∈ S, (p j : ℝ); set PSc : ℝ := ∏ j ∈ Sᶜ, (p j : ℝ)
  have hPS_pos : 0 < PS := Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hp_prime j).pos
  have hPSc_pos : 0 < PSc := Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hp_prime j).pos
  have hprod_eq : (prodMod p : ℝ) = PS * PSc := by
    dsimp [PS, PSc]; rw [prodMod_def, Nat.cast_prod, ← Finset.prod_compl_mul_prod S, mul_comm]
  rw [hprod_eq, Real.sqrt_mul hPS_pos.le]
  have hsqrt_S_ne : Real.sqrt PS ≠ 0 := (Real.sqrt_pos.mpr hPS_pos).ne'
  have hsqrt_Sc_ne : Real.sqrt PSc ≠ 0 := (Real.sqrt_pos.mpr hPSc_pos).ne'
  rw [mul_div_mul_right _ _ hsqrt_Sc_ne]
  exact (div_eq_iff hsqrt_S_ne).mpr (Real.mul_self_sqrt hPS_pos.le).symm
/-- Under `HasSubsetSumSquaresCongruence p x`,
$R_S = \frac{1}{N} \log_2(\prod_{j \in S} p_j) = \frac{2}{N} \log_2(d_S / d_0)$. -/
theorem sideInfoRate_cartesianCyclicCode_eq_two_div_mul_logb {r m N : ℕ} (hm : 0 < m)
    {p : Fin r → ℕ} (hp_prime : ∀ j : Fin r, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    {x : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (prodMod p : ℤ))
    (hsys : HasSubsetSumSquaresCongruence p x) {S : Finset (Fin r)} (hSc : Sᶜ.Nonempty) :
    sideInfoRate (m * N) (fun j ↦ Nat.card (cartesianCyclicCode (p j) m x)) S =
      (1 / (N : ℝ)) * Real.logb 2 (∏ j ∈ S, (p j : ℝ)) ∧
    sideInfoRate (m * N) (fun j ↦ Nat.card (cartesianCyclicCode (p j) m x)) S =
      (2 / (N : ℝ)) * Real.logb 2
        (ZLattice.minNorm (crtSubcodeLattice p (fun j ↦ cartesianCyclicCode (p j) m x) S) /
          ZLattice.minNorm (constructionPiALattice p (fun j ↦ cartesianCyclicCode (p j) m x))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hfirst : sideInfoRate (m * N) (fun j ↦ Nat.card (cartesianCyclicCode (p j) m x)) S =
      (1 / (N : ℝ)) * Real.logb 2 (∏ j ∈ S, (p j : ℝ)) := by
    rw [sideInfoRate_def,
      Real.logb_prod _ _ (fun j _ ↦ Nat.cast_ne_zero.mpr (hp_prime j).ne_zero), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [card_cartesianCyclicCode (hp_prime j) m (generator_mod_prime_ne_zero hp_prime hp_inj hx j),
      messageRate_def, Nat.cast_mul, Nat.cast_pow, Real.logb_pow]; field_simp
  refine ⟨hfirst, ?_⟩
  rw [hfirst, minNorm_crtSubcodeLattice_div_minNorm_constructionPiALattice
    hm hp_prime hp_inj hx hsys hSc]
  set PS : ℝ := ∏ j ∈ S, (p j : ℝ)
  have hPS_pos : 0 < PS := Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hp_prime j).pos
  have hlog_sqrt : Real.logb 2 PS = 2 * Real.logb 2 (Real.sqrt PS) := by
    conv_lhs => rw [← Real.sq_sqrt hPS_pos.le, Real.logb_pow]
    ring
  rw [hlog_sqrt]; ring
/-- Every non-trivial side-information set $S$ achieves gain
$\Gamma(\mathcal{C}, S) = \frac{N}{2} \cdot 20 \log_{10} 2\text{ dB/bit/dim}$. -/
theorem sideInfoGain_cartesianCyclicCode {r m N : ℕ} (hm : 0 < m)
    {p : Fin r → ℕ} (hp_prime : ∀ j : Fin r, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    {x : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (prodMod p : ℤ))
    (hsys : HasSubsetSumSquaresCongruence p x)
    {S : Finset (Fin r)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    sideInfoGain
      (ZLattice.minNorm (constructionPiALattice p (fun j ↦ cartesianCyclicCode (p j) m x)))
      (ZLattice.minNorm (crtSubcodeLattice p (fun j ↦ cartesianCyclicCode (p j) m x) S))
      (sideInfoRate (m * N) (fun j ↦ Nat.card (cartesianCyclicCode (p j) m x)) S) =
        ((N : ℝ) / 2) * (20 * Real.logb 10 2) := by
  have hr : 0 < r := Fin.pos hS.choose
  have hN : 0 < N := by
    by_contra! hN0; have : N = 0 := Nat.le_zero.mp hN0; subst this
    have hprod : 1 < prodMod p := by
      rw [prodMod_def]
      exact one_lt_prod_nat_of_nonempty Finset.univ (fun j _ ↦ (hp_prime j).one_lt)
        ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hx; omega
  rw [(sideInfoRate_cartesianCyclicCode_eq_two_div_mul_logb
      hm hp_prime hp_inj hx hsys hSc).2, sideInfoGain_eq,
    minNorm_crtSubcodeLattice_div_minNorm_constructionPiALattice hm hp_prime hp_inj hx hsys hSc]
  set PS : ℝ := ∏ j ∈ S, (p j : ℝ)
  have hPS_gt : 1 < PS := by
    dsimp [PS]; rw [← Nat.cast_prod]
    exact_mod_cast one_lt_prod_nat_of_nonempty S (fun j _ ↦ (hp_prime j).one_lt) hS
  have hsqrt_gt : 1 < Real.sqrt PS := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hPS_gt
  have hlog_ne : Real.logb 2 (Real.sqrt PS) ≠ 0 := (Real.logb_pos one_lt_two hsqrt_gt).ne'
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [logb_ten_eq_logb_ten_two_mul_logb_two (Real.sqrt PS)]; field_simp
/-- `HasUniformSideInfoGain` holds with $\gamma = \frac{N}{2} \cdot 20 \log_{10} 2$ for
sum-of-$N$-squares CRT codes. -/
theorem hasUniformSideInfoGain_cartesianCyclicCode {r m N : ℕ} (hm : 0 < m)
    {p : Fin r → ℕ} (hp_prime : ∀ j : Fin r, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    {x : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (prodMod p : ℤ))
    (hsys : HasSubsetSumSquaresCongruence p x) :
    HasUniformSideInfoGain (fun S ↦ sideInfoGain
      (ZLattice.minNorm (constructionPiALattice p (fun j ↦ cartesianCyclicCode (p j) m x)))
      (ZLattice.minNorm (crtSubcodeLattice p (fun j ↦ cartesianCyclicCode (p j) m x) S))
      (sideInfoRate (m * N) (fun j ↦ Nat.card (cartesianCyclicCode (p j) m x)) S))
      {S : Finset (Fin r) | S.Nonempty ∧ Sᶜ.Nonempty} (((N : ℝ) / 2) * (20 * Real.logb 10 2)) := by
  rw [hasUniformSideInfoGain_iff]; intro S ⟨hS, hSc⟩
  exact sideInfoGain_cartesianCyclicCode hm hp_prime hp_inj hx hsys hS hSc
/-- For $r \ge 2$, the overall side-information gain of the sum-of-$N$-squares CRT code equals
$\frac{N}{2} \cdot 20 \log_{10} 2$. -/
theorem overallSideInfoGain_cartesianCyclicCode {r m N : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    {p : Fin r → ℕ} (hp_prime : ∀ j : Fin r, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    {x : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (prodMod p : ℤ))
    (hsys : HasSubsetSumSquaresCongruence p x) :
    overallSideInfoGain (fun S ↦ sideInfoGain
      (ZLattice.minNorm (constructionPiALattice p (fun j ↦ cartesianCyclicCode (p j) m x)))
      (ZLattice.minNorm (crtSubcodeLattice p (fun j ↦ cartesianCyclicCode (p j) m x) S))
      (sideInfoRate (m * N) (fun j ↦ Nat.card (cartesianCyclicCode (p j) m x)) S))
      {S : Finset (Fin r) | S.Nonempty ∧ Sᶜ.Nonempty} = ((N : ℝ) / 2) * (20 * Real.logb 10 2) := by
  have hne : ({S : Finset (Fin r) | S.Nonempty ∧ Sᶜ.Nonempty}).Nonempty :=
    ⟨{⟨0, by omega⟩}, ⟨⟨⟨0, by omega⟩, Finset.mem_singleton_self _⟩,
      ⟨⟨1, by omega⟩, Finset.mem_compl.mpr (by simp [Fin.ext_iff])⟩⟩⟩
  exact overallSideInfoGain_eq_of_hasUniformSideInfoGain hne
    (hasUniformSideInfoGain_cartesianCyclicCode hm hp_prime hp_inj hx hsys)
/-- Direct `crtSideInfoGain` statement for sum-of-$N$-squares CRT codes: every non-trivial
side-information set $S$ achieves $\Gamma(\mathcal{C}, S) = \frac{N}{2} \cdot 20 \log_{10} 2$. -/
theorem crtSideInfoGain_cartesianCyclicCode {r m N : ℕ} (hm : 0 < m)
    {p : Fin r → ℕ} (hp_prime : ∀ j : Fin r, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    {x : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (prodMod p : ℤ))
    (hsys : HasSubsetSumSquaresCongruence p x)
    {S : Finset (Fin r)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    crtSideInfoGain p (fun j ↦ cartesianCyclicCode (p j) m x) S =
      ((N : ℝ) / 2) * (20 * Real.logb 10 2) := by
  rw [crtSideInfoGain_def, crtMinDist_def, crtSubcodeMinDist_def, crtSideInfoRate_def]
  exact sideInfoGain_cartesianCyclicCode hm hp_prime hp_inj hx hsys hS hSc
/-- Direct `crtOverallSideInfoGain` statement for sum-of-$N$-squares CRT codes: for $r \ge 2$,
the overall side-information gain equals $\frac{N}{2} \cdot 20 \log_{10} 2$. -/
theorem crtOverallSideInfoGain_cartesianCyclicCode {r m N : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    {p : Fin r → ℕ} (hp_prime : ∀ j : Fin r, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    {x : Fin N → ℤ} (hx : ∑ i : Fin N, (x i) ^ 2 = (prodMod p : ℤ))
    (hsys : HasSubsetSumSquaresCongruence p x) :
    crtOverallSideInfoGain p (fun j ↦ cartesianCyclicCode (p j) m x)
      {S : Finset (Fin r) | S.Nonempty ∧ Sᶜ.Nonempty} =
        ((N : ℝ) / 2) * (20 * Real.logb 10 2) := by
  rw [crtOverallSideInfoGain_def]
  have heq : crtSideInfoGain p (fun j ↦ cartesianCyclicCode (p j) m x) =
      fun S ↦ sideInfoGain
        (ZLattice.minNorm (constructionPiALattice p (fun j ↦ cartesianCyclicCode (p j) m x)))
        (ZLattice.minNorm (crtSubcodeLattice p (fun j ↦ cartesianCyclicCode (p j) m x) S))
        (sideInfoRate (m * N) (fun j ↦ Nat.card (cartesianCyclicCode (p j) m x)) S) := by
    funext S
    rw [crtSideInfoGain_def, crtMinDist_def, crtSubcodeMinDist_def, crtSideInfoRate_def]
  rw [heq]
  exact overallSideInfoGain_cartesianCyclicCode hr hm hp_prime hp_inj hx hsys
/-- Concrete three-prime modulus $p = (3, 11, 17)$ and $x = (13, 14, 14)$ ($q = 561$) satisfy
`HasSubsetSumSquaresCongruence` across all $7$ nonempty subsets $K \subseteq \mathrm{Fin}\ 3$. -/
theorem example2_hasSubsetSumSquaresCongruence :
    (∀ j : Fin 3, Nat.Prime (![3, 11, 17] j)) ∧ Function.Injective (![3, 11, 17] : Fin 3 → ℕ) ∧
      (∑ i : Fin 3, (![13, 14, 14] i : ℤ) ^ 2 = (prodMod ![3, 11, 17] : ℤ)) ∧
      HasSubsetSumSquaresCongruence (![3, 11, 17] : Fin 3 → ℕ) (![13, 14, 14] : Fin 3 → ℤ) := by
  refine ⟨by decide, by decide, by rw [prodMod_def]; decide, ?_⟩
  rw [hasSubsetSumSquaresCongruence_iff]
  have hfin : ∀ K : Finset (Fin 3), K.Nonempty →
      ∃ b ∈ ({![1, -1, -1], ![-3, 1, 1], ![-3, 2, 2], ![-1, 4, 4], ![1, 5, 5],
          ![-5, 9, 9], ![13, 14, 14]} : Finset (Fin 3 → ℤ)),
      ∃ lam ∈ ({1, 3, 7, 20, 13, 147} : Finset ℤ),
        (∑ i : Fin 3, (b i) ^ 2 = ((∏ j ∈ K, (![3, 11, 17] : Fin 3 → ℕ) j : ℕ) : ℤ)) ∧
          ∀ i : Fin 3, ((lam : ZMod (∏ j ∈ K, (![3, 11, 17] : Fin 3 → ℕ) j)) *
            (b i : ZMod (∏ j ∈ K, (![3, 11, 17] : Fin 3 → ℕ) j))) =
              ((![13, 14, 14] : Fin 3 → ℤ) i :
                ZMod (∏ j ∈ K, (![3, 11, 17] : Fin 3 → ℕ) j)) := by decide
  intro K hK; obtain ⟨b, _, lam, _, hsum, hcongr⟩ := hfin K hK; exact ⟨b, lam, hsum, hcongr⟩
/-- Minimum distances $\sqrt{3}, \sqrt{11}, \sqrt{17}, \sqrt{561}$ for $p = (3, 11, 17)$ and
$x = (13, 14, 14)$. -/
theorem example2_component_and_combined_minDist :
    cyclicGeneratorCode 3 (![13, 14, 14]) = cyclicGeneratorCode 3 (![1, -1, -1]) ∧
      cyclicGeneratorCode 11 (![13, 14, 14]) = cyclicGeneratorCode 11 (![-3, 1, 1]) ∧
      cyclicGeneratorCode 17 (![13, 14, 14]) = cyclicGeneratorCode 17 (![-3, 2, 2]) ∧
      codeMinDist (cyclicGeneratorCode 3 (![13, 14, 14])) = Real.sqrt 3 ∧
      codeMinDist (cyclicGeneratorCode 11 (![13, 14, 14])) = Real.sqrt 11 ∧
      codeMinDist (cyclicGeneratorCode 17 (![13, 14, 14])) = Real.sqrt 17 ∧
      codeMinDist (cyclicGeneratorCode 561 (![13, 14, 14])) = Real.sqrt 561 := by
  have h3 := codeMinDist_cyclicGeneratorCode_of_prime_congruence (p := 3) (by decide)
    (x := ![13, 14, 14]) (a := ![1, -1, -1]) (by decide) (μ := (1 : ZMod 3)) (by decide)
  have h11 := codeMinDist_cyclicGeneratorCode_of_prime_congruence (p := 11) (by decide)
    (x := ![13, 14, 14]) (a := ![-3, 1, 1]) (by decide) (μ := (4 : ZMod 11)) (by decide)
  have h17 := codeMinDist_cyclicGeneratorCode_of_prime_congruence (p := 17) (by decide)
    (x := ![13, 14, 14]) (a := ![-3, 2, 2]) (by decide) (μ := (5 : ZMod 17)) (by decide)
  have h561 : codeMinDist (cyclicGeneratorCode 561 (![13, 14, 14])) = Real.sqrt 561 := by
    simp [codeMinDist_cyclicGeneratorCode (q := 561) (by decide) (x := ![13, 14, 14]) (by decide)]
  simpa using ⟨h3.1, h11.1, h17.1, h3.2, h11.2, h17.2, h561⟩
/-- Complete verification of all six non-trivial side-information rows ($S = \{0\}, \{1\}, \{2\},
\{0, 1\}, \{0, 2\}, \{1, 2\}$) for $p = (3, 11, 17)$, $q = 561 = 13^2 + 14^2 + 14^2$, $m = 1$,
$N = 3$. -/
theorem example2_table_values :
    let p : Fin 3 → ℕ := ![3, 11, 17]; let x : Fin 3 → ℤ := ![13, 14, 14]
    let C := fun j : Fin 3 ↦ cartesianCyclicCode (p j) 1 x
    let dS := fun S : Finset (Fin 3) ↦ ZLattice.minNorm (crtSubcodeLattice p C S)
    let RS := fun S : Finset (Fin 3) ↦ sideInfoRate (1 * 3) (fun j ↦ Nat.card (C j)) S
    let d0 := ZLattice.minNorm (constructionPiALattice p C)
    (dS {0} = 3 * Real.sqrt 187 ∧ RS {0} = (1 / 3 : ℝ) * Real.logb 2 3 ∧
      sideInfoGain d0 (dS {0}) (RS {0}) = 30 * Real.logb 10 2) ∧
    (dS {1} = 11 * Real.sqrt 51 ∧ RS {1} = (1 / 3 : ℝ) * Real.logb 2 11 ∧
      sideInfoGain d0 (dS {1}) (RS {1}) = 30 * Real.logb 10 2) ∧
    (dS {2} = 17 * Real.sqrt 33 ∧ RS {2} = (1 / 3 : ℝ) * Real.logb 2 17 ∧
      sideInfoGain d0 (dS {2}) (RS {2}) = 30 * Real.logb 10 2) ∧
    (dS {0, 1} = 33 * Real.sqrt 17 ∧ RS {0, 1} = (1 / 3 : ℝ) * Real.logb 2 33 ∧
      sideInfoGain d0 (dS {0, 1}) (RS {0, 1}) = 30 * Real.logb 10 2) ∧
    (dS {0, 2} = 51 * Real.sqrt 11 ∧ RS {0, 2} = (1 / 3 : ℝ) * Real.logb 2 51 ∧
      sideInfoGain d0 (dS {0, 2}) (RS {0, 2}) = 30 * Real.logb 10 2) ∧
    (dS {1, 2} = 187 * Real.sqrt 3 ∧ RS {1, 2} = (1 / 3 : ℝ) * Real.logb 2 187 ∧
      sideInfoGain d0 (dS {1, 2}) (RS {1, 2}) = 30 * Real.logb 10 2) := by
  dsimp only
  set p : Fin 3 → ℕ := ![3, 11, 17]; set x : Fin 3 → ℤ := ![13, 14, 14]
  set C := fun j : Fin 3 ↦ cartesianCyclicCode (p j) 1 x
  set dS := fun S : Finset (Fin 3) ↦ ZLattice.minNorm (crtSubcodeLattice p C S)
  set RS := fun S : Finset (Fin 3) ↦ sideInfoRate (1 * 3) (fun j ↦ Nat.card (C j)) S
  set d0 := ZLattice.minNorm (constructionPiALattice p C)
  obtain ⟨hp_prime, hp_inj, hx, hsys⟩ := example2_hasSubsetSumSquaresCongruence
  have row : ∀ S : Finset (Fin 3), S.Nonempty → Sᶜ.Nonempty →
      dS S = ((∏ j ∈ S, p j : ℕ) : ℝ) * Real.sqrt ((∏ j ∈ Sᶜ, p j : ℕ) : ℝ) ∧
      RS S = (1 / 3 : ℝ) * Real.logb 2 ((∏ j ∈ S, p j : ℕ) : ℝ) ∧
      sideInfoGain d0 (dS S) (RS S) = 30 * Real.logb 10 2 := fun S hS hSc ↦
    ⟨by simpa [dS, C, p, x, Nat.cast_prod] using
        minNorm_crtSubcodeLattice_cartesianCyclicCode Nat.one_pos hp_prime hp_inj hx hsys hSc,
     by simpa [RS, C, p, x, Nat.cast_prod] using
        (sideInfoRate_cartesianCyclicCode_eq_two_div_mul_logb
          Nat.one_pos hp_prime hp_inj hx hsys hSc).1,
     by have hg := sideInfoGain_cartesianCyclicCode Nat.one_pos hp_prime hp_inj hx hsys hS hSc
        dsimp [d0, dS, RS, C, p, x]; linarith⟩
  have r0 := row {0} (by decide) (by decide); have r1 := row {1} (by decide) (by decide)
  have r2 := row {2} (by decide) (by decide); have r01 := row {0, 1} (by decide) (by decide)
  have r02 := row {0, 2} (by decide) (by decide); have r12 := row {1, 2} (by decide) (by decide)
  have hp0 : (∏ j ∈ ({0} : Finset (Fin 3)), p j) = 3 ∧
      (∏ j ∈ ({0} : Finset (Fin 3))ᶜ, p j) = 187 := by decide
  have hp1 : (∏ j ∈ ({1} : Finset (Fin 3)), p j) = 11 ∧
      (∏ j ∈ ({1} : Finset (Fin 3))ᶜ, p j) = 51 := by decide
  have hp2 : (∏ j ∈ ({2} : Finset (Fin 3)), p j) = 17 ∧
      (∏ j ∈ ({2} : Finset (Fin 3))ᶜ, p j) = 33 := by decide
  have hp01 : (∏ j ∈ ({0, 1} : Finset (Fin 3)), p j) = 33 ∧
      (∏ j ∈ ({0, 1} : Finset (Fin 3))ᶜ, p j) = 17 := by decide
  have hp02 : (∏ j ∈ ({0, 2} : Finset (Fin 3)), p j) = 51 ∧
      (∏ j ∈ ({0, 2} : Finset (Fin 3))ᶜ, p j) = 11 := by decide
  have hp12 : (∏ j ∈ ({1, 2} : Finset (Fin 3)), p j) = 187 ∧
      (∏ j ∈ ({1, 2} : Finset (Fin 3))ᶜ, p j) = 3 := by decide
  rw [hp0.1, hp0.2] at r0; rw [hp1.1, hp1.2] at r1; rw [hp2.1, hp2.2] at r2
  rw [hp01.1, hp01.2] at r01; rw [hp02.1, hp02.2] at r02; rw [hp12.1, hp12.2] at r12
  exact ⟨by simpa using r0, by simpa using r1, by simpa using r2,
    by simpa using r01, by simpa using r02, by simpa using r12⟩
/-- Combined minimum distance $d_0 = \sqrt{561}$ and overall side-information gain
$\Gamma(\mathcal{C}) = 30 \log_{10} 2$ for $p = (3, 11, 17)$, $x = (13, 14, 14)$, $m = 1$. -/
theorem example2_overall_gain :
    let p : Fin 3 → ℕ := ![3, 11, 17]; let x : Fin 3 → ℤ := ![13, 14, 14]
    let C := fun j : Fin 3 ↦ cartesianCyclicCode (p j) 1 x
    crtMinDist p C = Real.sqrt 561 ∧
      crtOverallSideInfoGain p C {S : Finset (Fin 3) | S.Nonempty ∧ Sᶜ.Nonempty} =
        30 * Real.logb 10 2 := by
  dsimp only
  obtain ⟨hp_prime, hp_inj, hx, hsys⟩ := example2_hasSubsetSumSquaresCongruence
  have hprod : prodMod (![3, 11, 17] : Fin 3 → ℕ) = 561 := by rw [prodMod_def]; decide
  refine ⟨?_, ?_⟩
  · rw [crtMinDist_def,
      minNorm_constructionPiALattice_cartesianCyclicCode (by decide) Nat.one_pos hp_prime hp_inj hx,
      hprod]
    norm_num
  · rw [crtOverallSideInfoGain_cartesianCyclicCode (by decide) Nat.one_pos hp_prime hp_inj hx hsys]
    push_cast; ring
end CartesianProductUniformGain
end Papers.arxiv_2501_14921
