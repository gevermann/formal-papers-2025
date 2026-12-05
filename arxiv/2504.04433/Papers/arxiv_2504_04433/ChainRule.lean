module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motaz Mokatren, "On composition of
   muiltivariable formal power series", arXiv:2504.04433, https://arxiv.org/abs/2504.04433.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04433.CompositionBridge

/-!
# Chain Rule for Multivariate Formal Power Series Composition

This module formalizes sequences and multi-index families admitting addition, locally finite
summation and termwise partial differentiation, and the chain rule for multivariate formal power
series composition (both under `AdmitsAddition` and under `HasBinomialSeries` / derivative
convergence covering unit inner series), from Section 3 of Motaz Mokatren, *On composition of
muiltivariable formal power series* (`arXiv:2504.04433v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_04433.AdmitsSeqAddition`, `Papers.arxiv_2504_04433.AdmitsAddition`,
  `Papers.arxiv_2504_04433.admitsSeqAddition_iff_finite`,
  `Papers.arxiv_2504_04433.admitsAddition_iff_finite`,
  `Papers.arxiv_2504_04433.admitsAddition_fpsMonomial_iff_hasSubst`,
  `Papers.arxiv_2504_04433.admitsAddition_fpsMonomial_iff_constantCoeff_zero`:
  sequences and multi-index families admitting addition and bridges to `MvPowerSeries.HasSubst`.
- `Papers.arxiv_2504_04433.locallyFiniteSum`,
  `Papers.arxiv_2504_04433.pderiv_locallyFiniteSum`,
  `Papers.arxiv_2504_04433.locallyFiniteSum_index_shift`,
  `Papers.arxiv_2504_04433.pderiv_formalComp_of_admitsAddition`:
  locally finite summation, termwise partial differentiation, index shift, and chain rule under
  `AdmitsAddition (fpsMonomial G)`.
- `Papers.arxiv_2504_04433.binomialPartialSum_pderiv`,
  `Papers.arxiv_2504_04433.HasBinomialSeries.pderiv`,
  `Papers.arxiv_2504_04433.pderiv_formalComp_of_hasFormalComp`,
  `Papers.arxiv_2504_04433.pderiv_formalComp_of_hasBinomialSeries`:
  analytic chain rules valid for unit inner power series.

## Source correspondence

Source file: `main.tex` (`arXiv:2504.04433v1`):

- **Section 3, Definition 20** (`main.tex`, lines 352–357):
  `AdmitsSeqAddition`, `admitsSeqAddition_def`, `admitsSeqAddition_iff_finite`, `AdmitsAddition`,
  `admitsAddition_def`, `admitsAddition_iff_finite`, `admitsAddition_fpsMonomial_iff_hasSubst`,
  `admitsAddition_fpsMonomial_iff_constantCoeff_zero`.
- **Section 3, Theorem 21** (`main.tex`, lines 359–395):
  `locallyFiniteSum`, `locallyFiniteSum_def`, `coeff_locallyFiniteSum`, `AdmitsAddition.pderiv`,
  `pderiv_locallyFiniteSum`, `hasFormalComp_of_admitsAddition`,
  `formalComp_eq_locallyFiniteSum_of_admitsAddition`, `locallyFiniteSum_index_shift`,
  `pderiv_formalComp_of_admitsAddition`, `pderiv_formalCompPartialSum`,
  `binomialPartialSum_pderiv`, `HasBinomialSeries.pderiv`, `HasBinomialSeries.hasFormalComp`,
  `pderiv_formalComp_of_hasFormalComp`, `pderiv_formalComp_of_hasBinomialSeries`.

## Formalization Notes

None in Definition 20 and Theorem 21 (see `Papers.arxiv_2504_04433.FormalJacobian` and
`README.md#formalization-notes` for Remark 23).
-/

public section

namespace Papers.arxiv_2504_04433

open Filter MvPowerSeries

/-! ### 1. Sequences and multi-index families admitting addition -/

section AdmitsAddition

/-- A sequence $(F_i)_{i \in \mathbb{N}}$ of formal power series in $n$ variables admits addition
if for every $\beta$ there is $N > 0$ such that `coeff α (F i) = 0` for all $i \ge N$ and
$\alpha \le \beta$. -/
def AdmitsSeqAddition {n : ℕ} {R : Type*} [Semiring R]
    (F : ℕ → MvPowerSeries (Fin n) R) : Prop :=
  ∀ β : Fin n →₀ ℕ, ∃ N : ℕ, 0 < N ∧ ∀ i ≥ N, ∀ α ≤ β, coeff α (F i) = 0

/-- Definitional expansion of `AdmitsSeqAddition`. -/
theorem admitsSeqAddition_def {n : ℕ} {R : Type*} [Semiring R]
    (F : ℕ → MvPowerSeries (Fin n) R) :
    AdmitsSeqAddition F =
      (∀ β : Fin n →₀ ℕ, ∃ N : ℕ, 0 < N ∧ ∀ i ≥ N, ∀ α ≤ β, coeff α (F i) = 0) := by
  rfl

/-- Characterization of `AdmitsSeqAddition` via coefficientwise finite support in `i`. -/
@[simp, grind =]
theorem admitsSeqAddition_iff_finite {n : ℕ} {R : Type*} [Semiring R]
    {F : ℕ → MvPowerSeries (Fin n) R} :
    AdmitsSeqAddition F ↔ ∀ α : Fin n →₀ ℕ, {i : ℕ | coeff α (F i) ≠ 0}.Finite := by
  classical
  refine ⟨fun h α ↦ ?_, fun hfin β ↦ ?_⟩
  · rcases h α with ⟨N, _, hN⟩
    exact (Set.finite_Iio N).subset fun i hi ↦ not_le.mp fun hle ↦ hi (hN i hle α le_rfl)
  · have hS : (⋃ α ∈ (Finset.Iic β : Set (Fin n →₀ ℕ)), {i : ℕ | coeff α (F i) ≠ 0}).Finite :=
      (Finset.Iic β).finite_toSet.biUnion fun α _ ↦ hfin α
    refine ⟨hS.toFinset.sup id + 1, Nat.succ_pos _, fun i hi α hα ↦ ?_⟩
    by_contra hne
    have hle : i ≤ hS.toFinset.sup id := Finset.le_sup (f := id)
      (hS.mem_toFinset.mpr (Set.mem_biUnion (Finset.mem_Iic.mpr hα) hne))
    omega

/-- A multi-index family $(F_\alpha)_{\alpha \in \mathbb{N}_0^n}$ of formal power series admits
addition if for every $\beta$ there is $N > 0$ such that `coeff γ (F α) = 0` whenever
$|\alpha| \ge N$ and $\gamma \le \beta$. -/
def AdmitsAddition {n : ℕ} {σ R : Type*} [Semiring R]
    (F : (Fin n →₀ ℕ) → MvPowerSeries σ R) : Prop :=
  ∀ β : σ →₀ ℕ, ∃ N : ℕ, 0 < N ∧
    ∀ α : Fin n →₀ ℕ, N ≤ α.degree → ∀ γ ≤ β, coeff γ (F α) = 0

/-- Definitional expansion of `AdmitsAddition`. -/
theorem admitsAddition_def {n : ℕ} {σ R : Type*} [Semiring R]
    (F : (Fin n →₀ ℕ) → MvPowerSeries σ R) :
    AdmitsAddition F =
      (∀ β : σ →₀ ℕ, ∃ N : ℕ, 0 < N ∧
        ∀ α : Fin n →₀ ℕ, N ≤ α.degree → ∀ γ ≤ β, coeff γ (F α) = 0) := by
  rfl

/-- Characterization of `AdmitsAddition` via coefficientwise finite support in `α`. -/
@[simp, grind =]
theorem admitsAddition_iff_finite {n : ℕ} {σ R : Type*} [Semiring R]
    {F : (Fin n →₀ ℕ) → MvPowerSeries σ R} :
    AdmitsAddition F ↔ ∀ γ : σ →₀ ℕ, {α : Fin n →₀ ℕ | coeff γ (F α) ≠ 0}.Finite := by
  classical
  refine ⟨fun h γ ↦ ?_, fun hfin β ↦ ?_⟩
  · rcases h γ with ⟨N, hNpos, hN⟩
    refine (hatAlphaLe n (N - 1)).finite_toSet.subset fun α hα ↦ ?_
    have hlt : α.degree < N := not_le.mp fun hge ↦ hα (hN α hge γ le_rfl)
    exact Finset.mem_coe.mpr (mem_hatAlphaLe.mpr (by omega))
  · have hS :
        (⋃ γ ∈ (Finset.Iic β : Set (σ →₀ ℕ)), {α : Fin n →₀ ℕ | coeff γ (F α) ≠ 0}).Finite :=
      (Finset.Iic β).finite_toSet.biUnion fun γ _ ↦ hfin γ
    refine ⟨hS.toFinset.sup Finsupp.degree + 1, Nat.succ_pos _, fun α hdeg γ hγ ↦ ?_⟩
    by_contra hne
    have hle := Finset.le_sup (f := Finsupp.degree)
      (hS.mem_toFinset.mpr (Set.mem_biUnion (Finset.mem_Iic.mpr hγ) hne))
    omega

/-- Over a commutative ring, `fpsMonomial G` admits addition if and only if `HasSubst G` holds. -/
theorem admitsAddition_fpsMonomial_iff_hasSubst {n : ℕ} {σ R : Type*} [CommRing R]
    (G : Fin n → MvPowerSeries σ R) :
    AdmitsAddition (fpsMonomial G) ↔ HasSubst G := by
  refine ⟨fun h ↦ ?_, fun hG ↦ admitsAddition_iff_finite.mpr fun γ ↦ ?_⟩
  · rw [admitsAddition_def] at h
    rcases h 0 with ⟨N, _, hN⟩
    refine ⟨fun i ↦ ⟨N, ?_⟩, fun _ ↦ Set.toFinite _⟩
    have hz := hN (Finsupp.single i N) (by simp) 0 le_rfl
    simpa [fpsMonomial_single, coeff_zero_eq_constantCoeff] using hz
  · let u : MvPowerSeries (Fin n) R := fun _ ↦ 1
    refine (coeff_subst_finite hG u γ).subset fun α hα ↦ ?_
    have hu : coeff α u = 1 := rfl
    simpa [Function.mem_support, fpsMonomial_def, hu] using hα

/-- Over a reduced commutative ring, `fpsMonomial G` admits addition if and only if every
component of `G` has zero constant coefficient. -/
theorem admitsAddition_fpsMonomial_iff_constantCoeff_zero {n : ℕ} {σ R : Type*}
    [CommRing R] [IsReduced R] (G : Fin n → MvPowerSeries σ R) :
    AdmitsAddition (fpsMonomial G) ↔ ∀ i, constantCoeff (G i) = 0 := by
  rw [admitsAddition_fpsMonomial_iff_hasSubst]
  exact ⟨fun hG i ↦ isNilpotent_iff_eq_zero.mp (hG.const_coeff i), hasSubst_of_constantCoeff_zero⟩

end AdmitsAddition

/-! ### 2. Locally finite summation and chain rule under `AdmitsAddition` -/

section LocallyFiniteChainRule

/-- Coefficientwise locally finite sum $\sum_\alpha F_\alpha$ of a multi-index family of formal
power series. -/
noncomputable def locallyFiniteSum {n : ℕ} {σ R : Type*} [Semiring R]
    (F : (Fin n →₀ ℕ) → MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun γ ↦ ∑ᶠ α, coeff γ (F α)

/-- Definitional formula for `locallyFiniteSum`. -/
theorem locallyFiniteSum_def {n : ℕ} {σ R : Type*} [Semiring R]
    (F : (Fin n →₀ ℕ) → MvPowerSeries σ R) :
    locallyFiniteSum F = fun γ ↦ ∑ᶠ α, coeff γ (F α) := by
  rfl

/-- Coefficientwise evaluation of `locallyFiniteSum`. -/
@[simp, grind =]
theorem coeff_locallyFiniteSum {n : ℕ} {σ R : Type*} [Semiring R]
    (F : (Fin n →₀ ℕ) → MvPowerSeries σ R) (γ : σ →₀ ℕ) :
    coeff γ (locallyFiniteSum F) = ∑ᶠ α, coeff γ (F α) := by
  rfl

private lemma AdmitsAddition.C_mul {n : ℕ} {σ R : Type*} [CommSemiring R]
    {F : (Fin n →₀ ℕ) → MvPowerSeries σ R} (hF : AdmitsAddition F) (a : (Fin n →₀ ℕ) → R) :
    AdmitsAddition (fun α ↦ C (a α) * F α) :=
  admitsAddition_iff_finite.mpr fun γ ↦
    (admitsAddition_iff_finite.mp hF γ).subset fun _ hα hz ↦ hα (by simp [coeff_C_mul, hz])

private lemma AdmitsAddition.mul_right {n : ℕ} {σ R : Type*} [CommSemiring R]
    {F : (Fin n →₀ ℕ) → MvPowerSeries σ R} (hF : AdmitsAddition F) (P : MvPowerSeries σ R) :
    AdmitsAddition (fun α ↦ F α * P) := by
  classical
  refine admitsAddition_iff_finite.mpr fun γ ↦ ?_
  refine ((Finset.antidiagonal γ).finite_toSet.biUnion fun p _ ↦
    admitsAddition_iff_finite.mp hF p.1).subset fun α hα ↦ ?_
  change coeff γ (F α * P) ≠ 0 at hα
  rw [coeff_mul] at hα
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  exact Set.mem_biUnion hp (left_ne_zero_of_mul hne)

private lemma locallyFiniteSum_finset_sum {ι : Type*} {n : ℕ} {σ R : Type*} [Semiring R]
    (s : Finset ι) (H : ι → (Fin n →₀ ℕ) → MvPowerSeries σ R)
    (hH : ∀ i ∈ s, AdmitsAddition (H i)) :
    locallyFiniteSum (fun α ↦ ∑ i ∈ s, H i α) = ∑ i ∈ s, locallyFiniteSum (H i) := by
  classical
  ext γ
  have hfin : ∀ i : s, {α | coeff γ (H i.1 α) ≠ 0}.Finite :=
    fun i ↦ admitsAddition_iff_finite.mp (hH i.1 i.2) γ
  let U : Finset (Fin n →₀ ℕ) := s.attach.biUnion fun i ↦ (hfin i).toFinset
  rw [coeff_locallyFiniteSum, map_sum]
  simp_rw [coeff_locallyFiniteSum, map_sum]
  have hsub : Function.support (fun α ↦ ∑ i ∈ s, coeff γ (H i α)) ⊆ (U : Set (Fin n →₀ ℕ)) := by
    intro α hα
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨⟨i, hi⟩, Finset.mem_attach _ _, (hfin ⟨i, hi⟩).mem_toFinset.mpr hne⟩)
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ (finsum_eq_sum_of_support_subset _ fun α hα ↦ ?_).symm
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
    ⟨⟨i, hi⟩, Finset.mem_attach _ _, (hfin ⟨i, hi⟩).mem_toFinset.mpr hα⟩)

/-- `AdmitsAddition` is preserved under componentwise formal partial differentiation. -/
theorem AdmitsAddition.pderiv {n : ℕ} {σ R : Type*} [CommSemiring R]
    {F : (Fin n →₀ ℕ) → MvPowerSeries σ R} (hF : AdmitsAddition F) (j : σ) :
    AdmitsAddition (fun α ↦ MvPowerSeries.pderiv j (F α)) :=
  admitsAddition_iff_finite.mpr fun γ ↦
    (admitsAddition_iff_finite.mp hF (γ + Finsupp.single j 1)).subset fun _ hα hz ↦
      hα (by simp [coeff_pderiv, hz])

/-- Termwise partial differentiation of a locally finite sum of formal power series admitting
addition. -/
theorem pderiv_locallyFiniteSum {n : ℕ} {σ R : Type*} [CommSemiring R]
    {F : (Fin n →₀ ℕ) → MvPowerSeries σ R} (hF : AdmitsAddition F) (j : σ) :
    pderiv j (locallyFiniteSum F) = locallyFiniteSum (fun α ↦ pderiv j (F α)) := by
  ext γ
  have hfin := admitsAddition_iff_finite.mp hF (γ + Finsupp.single j 1)
  rw [coeff_pderiv, coeff_locallyFiniteSum, coeff_locallyFiniteSum, finsum_mul' _ _ hfin]
  simp_rw [coeff_pderiv]

private lemma tendsto_coeff_locallyFiniteSum {n : ℕ} {σ R : Type*} [CommSemiring R]
    [TopologicalSpace R] {G : Fin n → MvPowerSeries σ R}
    (hG : AdmitsAddition (fpsMonomial G)) (f : MvPowerSeries (Fin n) R) (γ : σ →₀ ℕ) :
    Tendsto (fun β : Fin n →₀ ℕ ↦ coeff γ (formalCompPartialSum f G β)) atTop
      (nhds (coeff γ (locallyFiniteSum (fun α ↦ C (coeff α f) * fpsMonomial G α)))) := by
  have hfin := admitsAddition_iff_finite.mp (hG.C_mul (fun α ↦ coeff α f)) γ
  refine tendsto_atTop_of_eventually_const (i₀ := hfin.toFinset.sup id) fun β hβ ↦ ?_
  rw [coeff_formalCompPartialSum, coeff_locallyFiniteSum, finsum_eq_sum _ hfin,
    ← Finset.sum_subset (fun α hα ↦ Finset.mem_Iic.mpr ((Finset.le_sup (f := id) hα).trans hβ))]
  · exact Finset.sum_congr rfl fun α _ ↦ by simp [coeff_C_mul]
  · intro α _ hα
    have hz : coeff γ (C (coeff α f) * fpsMonomial G α) = 0 := by
      simpa [Set.Finite.mem_toFinset, Function.mem_support] using hα
    simpa [coeff_C_mul] using hz

/-- Whenever `fpsMonomial G` admits addition, `HasFormalComp f G` holds for every outer series `f`
in every topology on `R`. -/
theorem hasFormalComp_of_admitsAddition {n : ℕ} {σ R : Type*} [CommSemiring R]
    [TopologicalSpace R] {G : Fin n → MvPowerSeries σ R}
    (hG : AdmitsAddition (fpsMonomial G)) (f : MvPowerSeries (Fin n) R) :
    HasFormalComp f G :=
  hasFormalComp_iff.mpr fun γ ↦ ⟨_, tendsto_coeff_locallyFiniteSum hG f γ⟩

/-- In a Hausdorff coefficient semiring, `formalComp f G` equals the locally finite sum
$\sum_\alpha a_\alpha G^\alpha$ whenever `fpsMonomial G` admits addition. -/
theorem formalComp_eq_locallyFiniteSum_of_admitsAddition {n : ℕ} {σ R : Type*} [CommSemiring R]
    [TopologicalSpace R] [T2Space R] {G : Fin n → MvPowerSeries σ R}
    (hG : AdmitsAddition (fpsMonomial G)) (f : MvPowerSeries (Fin n) R) :
    formalComp f G = locallyFiniteSum (fun α ↦ C (coeff α f) * fpsMonomial G α) :=
  formalComp_eq_of_tendsto (tendsto_coeff_locallyFiniteSum hG f)

private lemma admitsAddition_shifted_term {n : ℕ} {σ R : Type*} [CommSemiring R]
    {G : Fin n → MvPowerSeries σ R} (hG : AdmitsAddition (fpsMonomial G))
    (f : MvPowerSeries (Fin n) R) (i : Fin n) (j : σ) :
    AdmitsAddition (fun α ↦
      C (coeff α f) * ((α i : MvPowerSeries σ R) *
        fpsMonomial G (α - Finsupp.single i 1) * pderiv j (G i))) := by
  have hbase : AdmitsAddition
      (fun α ↦ (α i : MvPowerSeries σ R) * fpsMonomial G (α - Finsupp.single i 1)) := by
    refine admitsAddition_iff_finite.mpr fun γ ↦ ?_
    refine ((admitsAddition_iff_finite.mp hG γ).image
      (fun α' ↦ α' + Finsupp.single i (1 : ℕ))).subset fun α hα ↦ ?_
    change coeff γ ((α i : MvPowerSeries σ R) * fpsMonomial G (α - Finsupp.single i 1)) ≠ 0 at hα
    have hαi : α i ≠ 0 := fun hz ↦ hα (by simp [hz])
    rw [← map_natCast C, coeff_C_mul] at hα
    refine ⟨α - Finsupp.single i 1, right_ne_zero_of_mul hα, ?_⟩
    ext k
    by_cases hk : k = i
    · subst hk; simp; omega
    · simp [Finsupp.single_eq_of_ne hk]
  simpa only [mul_assoc] using (hbase.mul_right (pderiv j (G i))).C_mul (fun α ↦ coeff α f)

private lemma locallyFiniteSum_mul_right {n : ℕ} {σ R : Type*} [CommSemiring R]
    {H : (Fin n →₀ ℕ) → MvPowerSeries σ R} (hH : AdmitsAddition H) (P : MvPowerSeries σ R) :
    locallyFiniteSum (fun α ↦ H α * P) = locallyFiniteSum H * P := by
  classical
  ext γ
  rw [coeff_locallyFiniteSum, coeff_mul]
  simp_rw [coeff_locallyFiniteSum, coeff_mul]
  let U : Finset (Fin n →₀ ℕ) :=
    (Finset.antidiagonal γ).biUnion fun p ↦ (admitsAddition_iff_finite.mp hH p.1).toFinset
  have hsub :
      Function.support (fun α ↦ ∑ p ∈ Finset.antidiagonal γ, coeff p.1 (H α) * coeff p.2 P) ⊆
        (U : Set (Fin n →₀ ℕ)) := fun α hα ↦ by
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨p, hp, (admitsAddition_iff_finite.mp hH p.1).mem_toFinset.mpr (left_ne_zero_of_mul hne)⟩)
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsubp : Function.support (fun α ↦ coeff p.1 (H α)) ⊆ (U : Set (Fin n →₀ ℕ)) := fun α hα ↦
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨p, hp, (admitsAddition_iff_finite.mp hH p.1).mem_toFinset.mpr hα⟩)
  rw [finsum_eq_sum_of_support_subset _ hsubp, Finset.sum_mul]

private lemma shifted_monomial_term_eq {n : ℕ} {σ R : Type*} [CommSemiring R]
    (f : MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R)
    (i : Fin n) (j : σ) (α : Fin n →₀ ℕ) :
    C (coeff (α + Finsupp.single i 1) f) *
        (((α + Finsupp.single i (1 : ℕ)) i : MvPowerSeries σ R) *
          fpsMonomial G (α + Finsupp.single i 1 - Finsupp.single i 1) * pderiv j (G i)) =
      C (coeff α (pderiv i f)) * fpsMonomial G α * pderiv j (G i) := by
  have hsub : α + Finsupp.single i 1 - Finsupp.single i 1 = α := add_tsub_cancel_right _ _
  have hcoord : (α + Finsupp.single i (1 : ℕ)) i = α i + 1 := by simp
  rw [hsub, hcoord, coeff_pderiv_fps, ← map_natCast C, Nat.cast_add, Nat.cast_one, map_mul]
  ring

/-- Multi-index shift identity reindexing $\alpha \mapsto \alpha + e_i$ in the locally finite
series $\sum_\alpha a_\alpha \alpha_i G^{\alpha - e_i} D_j(G_i)$. -/
theorem locallyFiniteSum_index_shift {n : ℕ} {σ R : Type*} [CommSemiring R]
    {G : Fin n → MvPowerSeries σ R} (hG : AdmitsAddition (fpsMonomial G))
    (f : MvPowerSeries (Fin n) R) (i : Fin n) (j : σ) :
    locallyFiniteSum (fun α ↦
        C (coeff α f) * ((α i : MvPowerSeries σ R) *
          fpsMonomial G (α - Finsupp.single i 1) * pderiv j (G i))) =
      locallyFiniteSum (fun α ↦ C (coeff α (pderiv i f)) * fpsMonomial G α) * pderiv j (G i) := by
  classical
  have hH2 := (hG.C_mul (fun α ↦ coeff α (pderiv i f))).mul_right (pderiv j (G i))
  rw [← locallyFiniteSum_mul_right (hG.C_mul (fun α ↦ coeff α (pderiv i f))) (pderiv j (G i))]
  ext γ
  rw [coeff_locallyFiniteSum, coeff_locallyFiniteSum]
  have hfin1 := admitsAddition_iff_finite.mp (admitsAddition_shifted_term hG f i j) γ
  have hfin2 := admitsAddition_iff_finite.mp hH2 γ
  let B : Finset (Fin n →₀ ℕ) :=
    hfin2.toFinset ∪ hfin1.toFinset.image (fun α ↦ α - Finsupp.single i 1)
  let emb : (Fin n →₀ ℕ) ↪ (Fin n →₀ ℕ) :=
    ⟨fun α ↦ α + Finsupp.single i 1, add_left_injective (Finsupp.single i 1)⟩
  have hsupp1 :
      Function.support (fun α ↦ coeff γ (C (coeff α f) * ((α i : MvPowerSeries σ R) *
          fpsMonomial G (α - Finsupp.single i 1) * pderiv j (G i)))) ⊆
        (B.map emb : Set (Fin n →₀ ℕ)) := fun α hα ↦ by
    have hαi : α i ≠ 0 := fun hz ↦ hα (by simp [hz])
    refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨α - Finsupp.single i 1,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨α, hfin1.mem_toFinset.mpr hα, rfl⟩), ?_⟩)
    ext k
    by_cases hk : k = i
    · subst hk; simp [emb]; omega
    · simp [emb, Finsupp.single_eq_of_ne hk]
  have hsupp2 :
      Function.support (fun α ↦
        coeff γ (C (coeff α (pderiv i f)) * fpsMonomial G α * pderiv j (G i))) ⊆
        (B : Set (Fin n →₀ ℕ)) := fun α hα ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin2.mem_toFinset.mpr hα))
  rw [finsum_eq_sum_of_support_subset _ hsupp1, finsum_eq_sum_of_support_subset _ hsupp2,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [emb, Function.Embedding.coeFn_mk]
  rw [shifted_monomial_term_eq]

/-- Chain rule for multivariate formal power series composition when `fpsMonomial G` admits
addition: $D_j(f \circ G) = \sum_{i=1}^n ((D_i f) \circ G) D_j(G_i)$. -/
theorem pderiv_formalComp_of_admitsAddition {n : ℕ} {σ R : Type*} [CommSemiring R]
    [TopologicalSpace R] [T2Space R] {G : Fin n → MvPowerSeries σ R}
    (hG : AdmitsAddition (fpsMonomial G)) (f : MvPowerSeries (Fin n) R) (j : σ) :
    pderiv j (formalComp f G) = ∑ i : Fin n, formalComp (pderiv i f) G * pderiv j (G i) := by
  rw [formalComp_eq_locallyFiniteSum_of_admitsAddition hG f,
    pderiv_locallyFiniteSum (hG.C_mul fun α ↦ coeff α f) j]
  have hleib :
      (fun α : Fin n →₀ ℕ ↦ pderiv j (C (coeff α f) * fpsMonomial G α)) =
        fun α ↦ ∑ i : Fin n,
          C (coeff α f) * ((α i : MvPowerSeries σ R) *
            fpsMonomial G (α - Finsupp.single i 1) * pderiv j (G i)) := by
    ext α γ
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
      pderiv_fpsMonomial, Finset.mul_sum]
  rw [hleib, locallyFiniteSum_finset_sum Finset.univ _
    (fun i _ ↦ admitsAddition_shifted_term hG f i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [locallyFiniteSum_index_shift hG f i j,
    ← formalComp_eq_locallyFiniteSum_of_admitsAddition hG (pderiv i f)]

end LocallyFiniteChainRule

/-! ### 3. Analytic chain rule under derivative convergence and `HasBinomialSeries` -/

section AnalyticChainRule

private lemma tendsto_sum_finset {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {F : ι → α → M} {c : ι → M}
    (hF : ∀ i ∈ s, Tendsto (F i) l (nhds (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, F i a) l (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hF b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma sum_Iic_shift_single {n : ℕ} {M : Type*} [AddCommMonoid M]
    {δ : Fin n →₀ ℕ} {i : Fin n} (hδ : 1 ≤ δ i) (g : (Fin n →₀ ℕ) → M)
    (hz : ∀ α : Fin n →₀ ℕ, α i = 0 → g α = 0) :
    ∑ α ∈ Finset.Iic δ, g α =
      ∑ α' ∈ Finset.Iic (δ - Finsupp.single i 1), g (α' + Finsupp.single i 1) := by
  classical
  let emb : (Fin n →₀ ℕ) ↪ (Fin n →₀ ℕ) :=
    ⟨fun α' ↦ α' + Finsupp.single i 1, add_left_injective (Finsupp.single i 1)⟩
  have hsub : (Finset.Iic (δ - Finsupp.single i 1)).map emb ⊆ Finset.Iic δ := fun α hα ↦ by
    rcases Finset.mem_map.mp hα with ⟨α', hα', rfl⟩
    refine Finset.mem_Iic.mpr fun k ↦ ?_
    have hk := Finset.mem_Iic.mp hα' k
    by_cases hki : k = i
    · subst hki; simp [emb] at hk ⊢; omega
    · simpa [emb, Finsupp.single_eq_of_ne hki] using hk
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · rfl
  · intro α hα hnotmem
    refine hz α (by_contra fun hne ↦ hnotmem (Finset.mem_map.mpr
      ⟨α - Finsupp.single i 1,
        Finset.mem_Iic.mpr fun k ↦ tsub_le_tsub_right (Finset.mem_Iic.mp hα k) _, by
          ext k
          by_cases hki : k = i
          · subst hki; simp [emb]; omega
          · simp [emb, Finsupp.single_eq_of_ne hki]⟩))

/-- Exact partial-sum derivative identity relating `pderiv j (formalCompPartialSum f G β)` to
shifted partial sums of `pderiv i f` whenever `1 ≤ β i` for every coordinate `i`. -/
theorem pderiv_formalCompPartialSum {n : ℕ} {σ R : Type*} [CommSemiring R]
    (f : MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R) (j : σ)
    {β : Fin n →₀ ℕ} (hβ : ∀ i : Fin n, 1 ≤ β i) :
    pderiv j (formalCompPartialSum f G β) =
      ∑ i : Fin n,
        formalCompPartialSum (pderiv i f) G (β - Finsupp.single i 1) * pderiv j (G i) := by
  rw [formalCompPartialSum_def, map_sum]
  have hterm : ∀ α : Fin n →₀ ℕ,
      pderiv j (C (coeff α f) * fpsMonomial G α) =
        ∑ i : Fin n, C (coeff α f) *
          ((α i : MvPowerSeries σ R) * fpsMonomial G (α - Finsupp.single i 1) * pderiv j (G i)) :=
    fun α ↦ by
      rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
        pderiv_fpsMonomial, Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_Iic_shift_single (hβ i) _ (fun α hα0 ↦ by simp [hα0]),
    formalCompPartialSum_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α' _ ↦ shifted_monomial_term_eq f G i j α'

/-- Analytic chain rule for multivariate formal power series composition when `HasFormalComp f G`
and `HasFormalComp (pderiv i f) G` hold for every `i`. -/
theorem pderiv_formalComp_of_hasFormalComp {n : ℕ} {σ R : Type*} [CommSemiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] [T2Space R]
    {f : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R}
    (hf : HasFormalComp f G) (hpf : ∀ i : Fin n, HasFormalComp (pderiv i f) G) (j : σ) :
    pderiv j (formalComp f G) = ∑ i : Fin n, formalComp (pderiv i f) G * pderiv j (G i) := by
  classical
  ext γ
  have hlhs :
      Tendsto (fun β : Fin n →₀ ℕ ↦ coeff γ (pderiv j (formalCompPartialSum f G β)))
        atTop (nhds (coeff γ (pderiv j (formalComp f G)))) := by
    simp_rw [coeff_pderiv]
    exact (tendsto_coeff_formalComp hf (γ + Finsupp.single j 1)).mul_const _
  have hshift : ∀ i : Fin n,
      Tendsto (fun β : Fin n →₀ ℕ ↦ β - Finsupp.single i 1) atTop atTop := fun i ↦
    tendsto_atTop_atTop.mpr fun β₀ ↦ ⟨β₀ + Finsupp.single i 1, fun β hβ k ↦ by
      have hk := hβ k
      by_cases hki : k = i
      · subst hki; simp at hk ⊢; omega
      · simpa [Finsupp.single_eq_of_ne hki] using hk⟩
  have hrhs_lim :
      Tendsto (fun β : Fin n →₀ ℕ ↦ coeff γ
          (∑ i : Fin n,
            formalCompPartialSum (pderiv i f) G (β - Finsupp.single i 1) * pderiv j (G i)))
        atTop (nhds (coeff γ (∑ i : Fin n, formalComp (pderiv i f) G * pderiv j (G i)))) := by
    simp_rw [map_sum, coeff_mul]
    exact tendsto_sum_finset Finset.univ fun i _ ↦
      tendsto_sum_finset (Finset.antidiagonal γ) fun p _ ↦
        ((tendsto_coeff_formalComp (hpf i) p.1).comp (hshift i)).mul_const _
  let β₁ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ 1
  have hev :
      (fun β : Fin n →₀ ℕ ↦ coeff γ (pderiv j (formalCompPartialSum f G β))) =ᶠ[atTop]
        fun β ↦ coeff γ
          (∑ i : Fin n,
            formalCompPartialSum (pderiv i f) G (β - Finsupp.single i 1) * pderiv j (G i)) := by
    filter_upwards [Filter.eventually_ge_atTop β₁] with β hβ
    rw [pderiv_formalCompPartialSum f G j fun i ↦ by simpa [β₁] using hβ i]
  exact tendsto_nhds_unique (hlhs.congr' hev) hrhs_lim

private lemma succ_mul_choose_aux :
    ∀ a b : ℕ, (a + 1) * a.choose b = (a + 1).choose (b + 1) * (b + 1)
  | 0, 0 => rfl
  | 0, b + 1 => by simp [Nat.choose_eq_zero_of_lt (show 1 < b + 1 + 1 by omega)]
  | _ + 1, 0 => by simp
  | a + 1, b + 1 => by
    have h1 := succ_mul_choose_aux a b
    have h2 := succ_mul_choose_aux a (b + 1)
    have h3 : (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) :=
      Nat.choose_succ_succ a b
    have h4 : (a + 1 + 1).choose (b + 1 + 1) =
        (a + 1).choose (b + 1) + (a + 1).choose (b + 1 + 1) :=
      Nat.choose_succ_succ (a + 1) (b + 1)
    calc
      (a + 1 + 1) * (a + 1).choose (b + 1)
        = (a + 1) * a.choose b + (a + 1) * a.choose (b + 1) + (a + 1).choose (b + 1) := by
          rw [h3]; ring
      _ = (a + 1).choose (b + 1) * (b + 1) +
          (a + 1).choose (b + 1 + 1) * (b + 1 + 1) + (a + 1).choose (b + 1) := by rw [h1, h2]
      _ = (a + 1 + 1).choose (b + 1 + 1) * (b + 1 + 1) := by rw [h4]; ring

/-- Binomial partial-sum identity for `pderiv i f`, shifting both `s` and `β` by
`Finsupp.single i 1`. -/
theorem binomialPartialSum_pderiv {n : ℕ} {σ R : Type*} [CommSemiring R]
    (f : MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R)
    (i : Fin n) (s β : Fin n →₀ ℕ) :
    binomialPartialSum (pderiv i f) G s β =
      (s i + 1 : R) *
        binomialPartialSum f G (s + Finsupp.single i 1) (β + Finsupp.single i 1) := by
  classical
  let s' : Fin n →₀ ℕ := s + Finsupp.single i 1
  let β' : Fin n →₀ ℕ := β + Finsupp.single i 1
  have hz : ∀ α : Fin n →₀ ℕ, α i = 0 →
      (s i + 1 : R) *
        ((∏ k : Fin n, ((α k).choose (s' k) : R) * constantCoeff (G k) ^ (α k - s' k)) *
          coeff α f) = 0 := fun α hα0 ↦ by
    have hch : (α i).choose (s' i) = 0 := by simp [s', hα0]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hch]), zero_mul, mul_zero]
  change binomialPartialSum (pderiv i f) G s β = (s i + 1 : R) * binomialPartialSum f G s' β'
  rw [binomialPartialSum_def, binomialPartialSum_def, Finset.mul_sum,
    sum_Iic_shift_single (by simp [β']) _ hz, show β' - Finsupp.single i 1 = β from
      add_tsub_cancel_right _ _]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [coeff_pderiv_fps, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest :
      ∏ k ∈ Finset.univ.erase i,
          (((α + Finsupp.single i (1 : ℕ)) k).choose (s' k) : R) *
            constantCoeff (G k) ^ ((α + Finsupp.single i (1 : ℕ)) k - s' k) =
        ∏ k ∈ Finset.univ.erase i,
          ((α k).choose (s k) : R) * constantCoeff (G k) ^ (α k - s k) :=
    Finset.prod_congr rfl fun k hk ↦ by
      simp [s', Finsupp.single_eq_of_ne (Finset.mem_erase.mp hk).1]
  rw [hrest]
  have hαi : (α + Finsupp.single i (1 : ℕ)) i = α i + 1 := by simp
  have hs'i : s' i = s i + 1 := by simp [s']
  have hch_R : ((α i : R) + 1) * ((α i).choose (s i) : R) =
      ((α i + 1).choose (s i + 1) : R) * ((s i : R) + 1) := by
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      congrArg (Nat.cast (R := R)) (succ_mul_choose_aux (α i) (s i))
  rw [hαi, hs'i, Nat.succ_sub_succ]
  set P := ∏ k ∈ Finset.univ.erase i,
    ((α k).choose (s k) : R) * constantCoeff (G k) ^ (α k - s k)
  calc
    (((α i).choose (s i) : R) * constantCoeff (G i) ^ (α i - s i) * P) *
        (((α i : R) + 1) * coeff (α + Finsupp.single i 1) f)
      = (((α i : R) + 1) * ((α i).choose (s i) : R)) *
          (constantCoeff (G i) ^ (α i - s i) * P * coeff (α + Finsupp.single i 1) f) := by ring
    _ = ((s i : R) + 1) *
          ((((α i + 1).choose (s i + 1) : R) * constantCoeff (G i) ^ (α i - s i) * P) *
            coeff (α + Finsupp.single i 1) f) := by rw [hch_R]; ring

/-- `HasBinomialSeries` is closed under partial differentiation of the outer power series. -/
theorem HasBinomialSeries.pderiv {n : ℕ} {σ R : Type*} [CommSemiring R]
    [TopologicalSpace R] [ContinuousMul R]
    {f : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R}
    (h : HasBinomialSeries f G) (i : Fin n) :
    HasBinomialSeries (MvPowerSeries.pderiv i f) G := by
  rw [hasBinomialSeries_iff] at h ⊢
  intro s
  rcases h (s + Finsupp.single i 1) with ⟨c, hc⟩
  have hshift : Tendsto (fun β : Fin n →₀ ℕ ↦ β + Finsupp.single i 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun β₀ ↦ ⟨β₀, fun β hβ ↦ hβ.trans le_self_add⟩
  exact ⟨(s i + 1 : R) * c, by
    simpa only [Function.comp_def, ← binomialPartialSum_pderiv] using
      (hc.comp hshift).const_mul (s i + 1 : R)⟩

/-- `HasBinomialSeries f G` implies `HasFormalComp f G` over any topological ring `R`. -/
theorem HasBinomialSeries.hasFormalComp {n : ℕ} {σ R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R]
    {f : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R}
    (h : HasBinomialSeries f G) :
    HasFormalComp f G := by
  rw [hasBinomialSeries_iff] at h
  rw [hasFormalComp_iff]
  intro γ
  choose c hc using h
  refine ⟨∑ s ∈ hatAlphaLe n γ.degree,
    coeff γ (fpsMonomial (fun i ↦ G i - C (constantCoeff (G i))) s) * c s, ?_⟩
  simp_rw [coeff_formalCompPartialSum_eq_sum_binomialPartialSum]
  exact tendsto_sum_finset (hatAlphaLe n γ.degree) fun s _ ↦ (hc s).const_mul _

/-- Analytic chain rule under `HasBinomialSeries f G`, covering unit inner power series `G`:
$D_j(f \circ G) = \sum_{i=1}^n ((D_i f) \circ G) D_j(G_i)$. -/
theorem pderiv_formalComp_of_hasBinomialSeries {n : ℕ} {σ R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {f : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R}
    (h : HasBinomialSeries f G) (j : σ) :
    pderiv j (formalComp f G) = ∑ i : Fin n, formalComp (pderiv i f) G * pderiv j (G i) :=
  pderiv_formalComp_of_hasFormalComp h.hasFormalComp (fun i ↦ (h.pderiv i).hasFormalComp) j

end AnalyticChainRule

end Papers.arxiv_2504_04433
