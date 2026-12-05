module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Parvathi, A. Tamilselvi, D. Hepsi,
   "Study of $p$-Young tableaux, Robinson-Schensted correspondence and the lacunary Cauchy
   identity of group algebras $KG_{r}$ and $KSG_{r}$", arXiv:2507.00580,
   https://arxiv.org/abs/2507.00580. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_00580/README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Topology.Instances.Int
public import Papers.arxiv_2507_00580.Semistandard

/-!
# $p$-Schur Functions, Lacunary Series, and the Lacunary Cauchy Identity

This module formalizes Section 4 (`Paper2rsl.tex`, lines 758–825) of M. Parvathi, A. Tamilselvi,
and D. Hepsi (`arXiv:2507.00580v1`) under standard Lean axioms:
- **Definition 4.10 & Lemma 4.10**: `pSchurShape`, `pSchurV0`, `pSchurVs`,
  `pSchurWs`, unconditional `HasSum`/`tsum` expansions, leg invariance, and Frobenius scaling.
- **Remark 6**: `lacunarySeriesSq` ($g(X) = \sum_{n \ge 0} p^{2n} X^{p^n}$) and `lacunarySeriesLin`
  ($\tilde{g}(X) = \sum_{n \ge 0} p^n X^{p^n}$), with real `Summable` on $|x| < 1$.
- **Theorem 4.11 & Counterexamples**: `lacunary_cauchy_paired_strata`, `lacunary_cauchy_diagonal`,
  `lacunary_cauchy_diagonal_ne_printed_rhs`, `lacunary_cauchy_diagonal_doubleV0_ne_printed_rhs`,
  and `lacunary_cauchy_real_eval_ne_at_three_half`.

## Source correspondence
- `Paper2rsl.tex`, lines 758–783: `pSchurShape`, `pSchurV0`, `pSchurVs`, `pSchurWs`,
  `hasSum_pTableauMonomial_pSchurShape`, `hasSum_pKostka_pSchurShape`, `hasSum_X_pow_pSchurV0`,
  `pSchurV0_eq_of_leg`, `pSchurVs_eq_of_leg`, `pSchurWs_eq_of_leg`, `coeff_pSchurVs_scale`,
  `coeff_pSchurWs_scale`.
- `Paper2rsl.tex`, lines 784–824: `lacunarySeriesSq`, `lacunarySeriesLin`,
  `summable_norm_lacunarySeriesSq_real`, `summable_norm_lacunarySeriesLin_real`,
  `pairedCauchyLevel`, `pairedCauchyRHS`, `diagCauchyLevel`, `diagCauchyRHS`,
  `lacunary_cauchy_paired_strata`, `lacunary_cauchy_diagonal`,
  `lacunary_cauchy_diagonal_ne_printed_rhs`, `lacunary_cauchy_real_eval_ne_at_three_half`.
-/

public section
namespace Papers.arxiv_2507_00580
open scoped MvPowerSeries.WithPiTopology

/-! ### Part 1: $p$-Schur Functions in `MvPowerSeries ℕ R` and Lemma 4.10 -/

/-- Formal multivariate power series $\mathcal{S}_\mu(x)$ for a hook partition $\mu$. -/
noncomputable def pSchurShape (R : Type*) [CommSemiring R] (p q k : ℕ) (μ : YoungDiagram) :
    MvPowerSeries ℕ R := fun d ↦ (pKostka p q k μ d : R)
theorem pSchurShape_def (R : Type*) [CommSemiring R] (p q k : ℕ) (μ : YoungDiagram) :
    pSchurShape R p q k μ = fun d ↦ (pKostka p q k μ d : R) := by rfl
@[simp] theorem coeff_pSchurShape (R : Type*) [CommSemiring R] (p q k : ℕ) (μ : YoungDiagram)
    (d : ℕ →₀ ℕ) : MvPowerSeries.coeff d (pSchurShape R p q k μ) = (pKostka p q k μ d : R) := by
  change (pSchurShape R p q k μ) d = _; rw [pSchurShape_def]

/-- **Definition 4.10, item 1 (`Paper2rsl.tex`, lines 761–762)**: $p$-Schur for $V^r_0$. -/
noncomputable def pSchurV0 (R : Type*) [CommSemiring R] (p r k : ℕ) : MvPowerSeries ℕ R :=
  pSchurShape R p (p ^ (r - 1)) 1 (hookDiagram (sizeV0 p r) k)
theorem pSchurV0_def (R : Type*) [CommSemiring R] (p r k : ℕ) :
    pSchurV0 R p r k = pSchurShape R p (p ^ (r - 1)) 1 (hookDiagram (sizeV0 p r) k) := by rfl

/-- **Definition 4.10, item 2 (`Paper2rsl.tex`, lines 763–765)**: $p$-Schur for $V^r_s$. -/
noncomputable def pSchurVs (R : Type*) [CommSemiring R] (p r s k : ℕ) : MvPowerSeries ℕ R :=
  pSchurShape R p (p ^ (r - s)) (2 * s) (hookDiagram (sizeVs p r s) k)
theorem pSchurVs_def (R : Type*) [CommSemiring R] (p r s k : ℕ) : pSchurVs R p r s k =
    pSchurShape R p (p ^ (r - s)) (2 * s) (hookDiagram (sizeVs p r s) k) := by rfl

/-- **Definition 4.10, item 3 (`Paper2rsl.tex`, lines 766–768)**: $p$-Schur for $W^r_s$. -/
noncomputable def pSchurWs (R : Type*) [CommSemiring R] (p r s k : ℕ) : MvPowerSeries ℕ R :=
  pSchurShape R p (p ^ (r - s - 1)) (2 * s + 1) (hookDiagram (sizeWs p r s) k)
theorem pSchurWs_def (R : Type*) [CommSemiring R] (p r s k : ℕ) : pSchurWs R p r s k =
    pSchurShape R p (p ^ (r - s - 1)) (2 * s + 1) (hookDiagram (sizeWs p r s) k) := by rfl

/-- Unconditional convergence of $\sum_{T \in \mathrm{SSYT}_p(\mu)} x^{\alpha(T)}$ to
`pSchurShape R p q k μ`. -/
theorem hasSum_pTableauMonomial_pSchurShape (R : Type*) [CommSemiring R] [TopologicalSpace R]
    (p q k : ℕ) (μ : YoungDiagram) :
    HasSum (fun T : SSYTp p q k μ ↦ pTableauMonomial R T) (pSchurShape R p q k μ) := by
  classical
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  have hfin : {T : SSYTp p q k μ | T.pContent = d}.Finite :=
    Finite.of_equiv {T : SSYTp p q k μ // T.pContent = d} (Equiv.refl _)
  have hsupp : ∀ T ∉ hfin.toFinset, MvPowerSeries.coeff d (pTableauMonomial R T) = 0 :=
    fun T hT ↦ by rw [pTableauMonomial_def, MvPowerSeries.coeff_monomial,
      ite_eq_right_iff.mpr fun h ↦ (hT (hfin.mem_toFinset.mpr h.symm)).elim]
  have hsum : (∑ T ∈ hfin.toFinset, MvPowerSeries.coeff d (pTableauMonomial R T)) =
      MvPowerSeries.coeff d (pSchurShape R p q k μ) := by
    have hones : ∀ T ∈ hfin.toFinset, MvPowerSeries.coeff d (pTableauMonomial R T) = (1 : R) :=
      fun T hT ↦ by rw [pTableauMonomial_def, MvPowerSeries.coeff_monomial,
        ite_eq_left_iff.mpr fun h ↦ (h (hfin.mem_toFinset.mp hT).symm).elim]
    rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_one, coeff_pSchurShape, pKostka_def,
      show Nat.card {T : SSYTp p q k μ // T.pContent = d} = Nat.card hfin.toFinset from
        Nat.card_congr ⟨fun x ↦ ⟨x.1, hfin.mem_toFinset.mpr x.2⟩,
          fun y ↦ ⟨y.1, hfin.mem_toFinset.mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← hsum]; exact hasSum_sum_of_ne_finset_zero hsupp

theorem tsum_pTableauMonomial_eq_pSchurShape (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] (p q k : ℕ) (μ : YoungDiagram) :
    (∑' T : SSYTp p q k μ, pTableauMonomial R T) = pSchurShape R p q k μ :=
  (hasSum_pTableauMonomial_pSchurShape R p q k μ).tsum_eq

/-- Grouping by $p$-content gives $\sum_{\alpha \in \mathbb{Q}} K_{\mu, \alpha} x^\alpha =
\mathcal{S}_\mu(x)$. -/
theorem hasSum_pKostka_pSchurShape (R : Type*) [CommSemiring R] [TopologicalSpace R]
    (p q k : ℕ) (μ : YoungDiagram) : HasSum (fun α : pContentSet p q k μ ↦
      (pKostka p q k μ α.1 : R) • MvPowerSeries.monomial α.1 (1 : R)) (pSchurShape R p q k μ) := by
  classical
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  by_cases hd : d ∈ pContentSet p q k μ
  · convert hasSum_single (⟨d, hd⟩ : pContentSet p q k μ) ?_ using 1
    · simp [coeff_pSchurShape]
    · intro α hα
      simp [MvPowerSeries.coeff_monomial, show d ≠ α.1 from fun h ↦ hα (Subtype.ext h.symm)]
  · rw [coeff_pSchurShape, pKostka_eq_zero_of_notMem hd, Nat.cast_zero]
    convert hasSum_zero using 1; ext α
    simp [MvPowerSeries.coeff_monomial, show d ≠ α.1 from fun h ↦ hd (h ▸ α.2)]

/-- Explicit coefficient formula for `pSchurV0` when $p \ge 3$ and $k < \mathrm{sizeV0}(p, r)$. -/
theorem coeff_pSchurV0_single (R : Type*) [CommSemiring R] {p r k : ℕ} (hp : 3 ≤ p)
    (hk : k < sizeV0 p r) (i : ℕ) :
    MvPowerSeries.coeff (Finsupp.single i (unitOrder p r)) (pSchurV0 R p r k) = 1 := by
  have hμ : hookDiagram (sizeV0 p r) k ∈ stratumV0 p r := mem_stratumV0_iff.mpr ⟨k, hk, rfl⟩
  rw [pSchurV0_def, coeff_pSchurShape, ← sizeV0_def, pKostkaV0_eq_one hp hμ i, Nat.cast_one]

theorem coeff_pSchurV0_of_forall_ne (R : Type*) [CommSemiring R] {p r k : ℕ} (hp : 3 ≤ p)
    (hk : k < sizeV0 p r) {d : ℕ →₀ ℕ} (hd : ∀ i : ℕ, d ≠ Finsupp.single i (unitOrder p r)) :
    MvPowerSeries.coeff d (pSchurV0 R p r k) = 0 := by
  have hμ : hookDiagram (sizeV0 p r) k ∈ stratumV0 p r := mem_stratumV0_iff.mpr ⟨k, hk, rfl⟩
  rw [pSchurV0_def, coeff_pSchurShape,
    pKostkaV0_eq_zero hp hμ (fun i ↦ by simpa [sizeV0_def] using hd i), Nat.cast_zero]

theorem coeff_pSchurV0_eq (R : Type*) [CommSemiring R] {p r k : ℕ} (hp : 3 ≤ p)
    (hk : k < sizeV0 p r) (d : ℕ →₀ ℕ) : MvPowerSeries.coeff d (pSchurV0 R p r k) =
      @ite R (∃ i : ℕ, d = Finsupp.single i (unitOrder p r)) (Classical.propDecidable _) 1 0 := by
  split_ifs with hex
  · rcases hex with ⟨i, rfl⟩; exact coeff_pSchurV0_single R hp hk i
  · exact coeff_pSchurV0_of_forall_ne R hp hk (not_exists.mp hex)

/-- **Definition 4.10, item 1 (`Paper2rsl.tex`, line 762)**:
$\sum_{i \ge 0} X_i^{p^{r - 1}(p - 1)} = \mathcal{S}_{\lambda(p^{r - 1}(p - 1), k)}(x)$. -/
theorem hasSum_X_pow_pSchurV0 (R : Type*) [CommSemiring R] [TopologicalSpace R] {p r k : ℕ}
    (hp : 3 ≤ p) (hk : k < sizeV0 p r) : HasSum (fun i : ℕ ↦
      (MvPowerSeries.X i : MvPowerSeries ℕ R) ^ unitOrder p r) (pSchurV0 R p r k) := by
  have huo : 0 < unitOrder p r := by
    rw [unitOrder_def]; exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  by_cases hex : ∃ i : ℕ, d = Finsupp.single i (unitOrder p r)
  · rcases hex with ⟨i₀, rfl⟩; rw [coeff_pSchurV0_single R hp hk i₀]
    convert hasSum_single i₀ ?_
    · rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_same]
    · intro i hi; rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ (hi (single_injective_of_pos_aux huo h).symm).elim]
  · rw [coeff_pSchurV0_of_forall_ne R hp hk (not_exists.mp hex)]
    convert hasSum_zero using 1; ext i
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial,
      ite_eq_right_iff.mpr fun h ↦ (hex ⟨i, h⟩).elim]
where
  single_injective_of_pos_aux {m i₀ i : ℕ} (hm : 0 < m)
      (heq : Finsupp.single i₀ m = Finsupp.single i m) : i₀ = i := by
    by_contra hne; have h := congrArg (fun f : ℕ →₀ ℕ ↦ f i₀) heq
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h; omega

theorem pSchurShape_congr (R : Type*) [CommSemiring R] {p q k : ℕ} {μ₁ μ₂ : YoungDiagram}
    (hreal₁ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ₁)
    (hreal₂ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ₂) :
    pSchurShape R p q k μ₁ = pSchurShape R p q k μ₂ := by
  ext d; simp [coeff_pSchurShape, pKostka_congr hreal₁ hreal₂ d]

/-- Leg invariance of `pSchurV0` across $0 \le k, k' < p^{r - 1}(p - 1)$. -/
theorem pSchurV0_eq_of_leg (R : Type*) [CommSemiring R] {p r k k' : ℕ} (hp : 3 ≤ p)
    (hk : k < sizeV0 p r) (hk' : k' < sizeV0 p r) : pSchurV0 R p r k = pSchurV0 R p r k' := by
  ext d
  by_cases hex : ∃ i : ℕ, d = Finsupp.single i (unitOrder p r)
  · rcases hex with ⟨i, rfl⟩
    rw [coeff_pSchurV0_single R hp hk i, coeff_pSchurV0_single R hp hk' i]
  · rw [coeff_pSchurV0_of_forall_ne R hp hk (not_exists.mp hex),
      coeff_pSchurV0_of_forall_ne R hp hk' (not_exists.mp hex)]

theorem pSchurShape_eq_pSchurV0 (R : Type*) [CommSemiring R] {p r : ℕ} (hp : 3 ≤ p)
    {μ : YoungDiagram} (hμ : μ ∈ stratumV0 p r) :
    pSchurShape R p (p ^ (r - 1)) 1 μ = pSchurV0 R p r 0 := by
  rcases mem_stratumV0_iff.mp hμ with ⟨k, hk, rfl⟩
  exact pSchurV0_eq_of_leg R hp hk
    (by rw [sizeV0_def, unitOrder_def]; exact Nat.mul_pos (pow_pos (by omega) _) (by omega))

/-- **Lemma 4.10.1 (`\label{schur}`, `Paper2rsl.tex`, lines 772, 779)**: leg invariance of
`pSchurVs` across $V^r_s$. -/
theorem pSchurVs_eq_of_leg (R : Type*) [CommSemiring R] {p r s k k' : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    (hk : legMinVs p r s ≤ k ∧ k < legMaxVs p r s)
    (hk' : legMinVs p r s ≤ k' ∧ k' < legMaxVs p r s) :
    pSchurVs R p r s k = pSchurVs R p r s k' :=
  pSchurShape_congr R
    (realizesHookShape_of_mem_stratumVs hp hs (mem_stratumVs_iff.mpr ⟨k, hk, rfl⟩))
    (realizesHookShape_of_mem_stratumVs hp hs (mem_stratumVs_iff.mpr ⟨k', hk', rfl⟩))

theorem pSchurShape_eq_pSchurVs (R : Type*) [CommSemiring R] {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    {μ : YoungDiagram} (hμ : μ ∈ stratumVs p r s) :
    pSchurShape R p (p ^ (r - s)) (2 * s) μ = pSchurVs R p r s (legMinVs p r s) := by
  rcases mem_stratumVs_iff.mp hμ with ⟨k, hk, rfl⟩
  exact pSchurVs_eq_of_leg R hp hs hk ⟨le_rfl, by
    have := legMinVs_add_pow_eq_legMaxVs (r := r) hp hs
    have : 0 < p ^ (r - s) := pow_pos (by omega) _; omega⟩

/-- **Lemma 4.10.2 (`\label{schur}`, `Paper2rsl.tex`, lines 773, 781)**: leg invariance of
`pSchurWs` across $W^r_s$. -/
theorem pSchurWs_eq_of_leg (R : Type*) [CommSemiring R] {p r s k k' : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    (hk : legMinWs p r s ≤ k ∧ k < legMaxWs p r s)
    (hk' : legMinWs p r s ≤ k' ∧ k' < legMaxWs p r s) :
    pSchurWs R p r s k = pSchurWs R p r s k' :=
  pSchurShape_congr R
    (realizesHookShape_of_mem_stratumWs hp hs (mem_stratumWs_iff.mpr ⟨k, hk, rfl⟩))
    (realizesHookShape_of_mem_stratumWs hp hs (mem_stratumWs_iff.mpr ⟨k', hk', rfl⟩))

theorem pSchurShape_eq_pSchurWs (R : Type*) [CommSemiring R] {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    (hsr : s + 1 ≤ r) {μ : YoungDiagram} (hμ : μ ∈ stratumWs p r s) :
    pSchurShape R p (p ^ (r - s - 1)) (2 * s + 1) μ = pSchurWs R p r s (legMinWs p r s) := by
  rcases mem_stratumWs_iff.mp hμ with ⟨k, hk, rfl⟩
  exact pSchurWs_eq_of_leg R hp hs hk ⟨le_rfl, by
    have := legMinWs_add_pow_eq_legMaxWs hp hs hsr
    have : 0 < p ^ (r - s) := pow_pos (by omega) _; omega⟩

/-- Frobenius scaling of `pSchurVs` coefficients from the base level $V^s_s$. -/
theorem coeff_pSchurVs_scale (R : Type*) [CommSemiring R] {p r s k k₀ : ℕ} (hp : 3 ≤ p)
    (hs : 1 ≤ s) (hk : legMinVs p r s ≤ k ∧ k < legMaxVs p r s)
    (hk₀ : legMinVs p s s ≤ k₀ ∧ k₀ < legMaxVs p s s) (α : ℕ →₀ ℕ) :
    MvPowerSeries.coeff (p ^ (r - s) • α) (pSchurVs R p r s k) =
      MvPowerSeries.coeff α (pSchurVs R p s s k₀) := by
  rw [pSchurVs_def, pSchurVs_def, coeff_pSchurShape, coeff_pSchurShape,
    pKostka_eq_pKostkaVs hp hs (mem_stratumVs_iff.mpr ⟨k, hk, rfl⟩),
    pKostka_eq_pKostkaVs hp hs (mem_stratumVs_iff.mpr ⟨k₀, hk₀, rfl⟩), pKostkaVs_scale hp hs α]

/-- Frobenius scaling of `pSchurWs` coefficients from the base level $W^{s + 1}_s$. -/
theorem coeff_pSchurWs_scale (R : Type*) [CommSemiring R] {p r s k k₀ : ℕ} (hp : 3 ≤ p)
    (hs : 1 ≤ s) (hsr : s + 1 ≤ r) (hk : legMinWs p r s ≤ k ∧ k < legMaxWs p r s)
    (hk₀ : legMinWs p (s + 1) s ≤ k₀ ∧ k₀ < legMaxWs p (s + 1) s) (γ : ℕ →₀ ℕ) :
    MvPowerSeries.coeff (p ^ (r - s - 1) • γ) (pSchurWs R p r s k) =
      MvPowerSeries.coeff γ (pSchurWs R p (s + 1) s k₀) := by
  rw [pSchurWs_def, pSchurWs_def, coeff_pSchurShape, coeff_pSchurShape,
    pKostka_eq_pKostkaWs hp hs hsr (mem_stratumWs_iff.mpr ⟨k, hk, rfl⟩),
    pKostka_eq_pKostkaWs hp hs le_rfl (mem_stratumWs_iff.mpr ⟨k₀, hk₀, rfl⟩),
    pKostkaWs_scale hp hs hsr γ]

/-! ### Part 2: Lacunary Series $g, \tilde{g}$ and Remark 6 Analytic Convergence -/

/-- General formal lacunary univariate power series $\sum_{n \ge 0} p^{m n} X^{p^n}$. -/
noncomputable def lacunarySeriesGen (R : Type*) [CommSemiring R] (p m : ℕ) : PowerSeries R :=
  PowerSeries.mk fun d ↦
    ∑ n ∈ (Finset.range (d + 1)).filter (fun n ↦ p ^ n = d), ((p ^ (m * n) : ℕ) : R)
theorem lacunarySeriesGen_def (R : Type*) [CommSemiring R] (p m : ℕ) :
    lacunarySeriesGen R p m = PowerSeries.mk fun d ↦
      ∑ n ∈ (Finset.range (d + 1)).filter (fun n ↦ p ^ n = d), ((p ^ (m * n) : ℕ) : R) := by rfl

/-- **Lacunary series $g(X) = \sum_{n \ge 0} p^{2n} X^{p^n}$** (`Paper2rsl.tex`, lines 788, 823). -/
noncomputable def lacunarySeriesSq (R : Type*) [CommSemiring R] (p : ℕ) : PowerSeries R :=
  lacunarySeriesGen R p 2
theorem lacunarySeriesSq_def (R : Type*) [CommSemiring R] (p : ℕ) :
    lacunarySeriesSq R p = lacunarySeriesGen R p 2 := by rfl

/-- **Linear-weight lacunary series $\tilde{g}(X) = \sum_{n \ge 0} p^n X^{p^n}$**. -/
noncomputable def lacunarySeriesLin (R : Type*) [CommSemiring R] (p : ℕ) : PowerSeries R :=
  lacunarySeriesGen R p 1
theorem lacunarySeriesLin_def (R : Type*) [CommSemiring R] (p : ℕ) :
    lacunarySeriesLin R p = lacunarySeriesGen R p 1 := by rfl

theorem coeff_lacunarySeriesGen_pow (R : Type*) [CommSemiring R] {p : ℕ} (hp : 2 ≤ p) (m n : ℕ) :
    PowerSeries.coeff (p ^ n) (lacunarySeriesGen R p m) = ((p ^ (m * n) : ℕ) : R) := by
  rw [lacunarySeriesGen_def, PowerSeries.coeff_mk, show
    (Finset.range (p ^ n + 1)).filter (fun k ↦ p ^ k = p ^ n) = {n} from Finset.ext fun k ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨_, hk⟩ ↦ Nat.pow_right_injective hp hk,
        fun hk ↦ hk ▸ ⟨Nat.lt_succ_of_le (le_of_lt (Nat.lt_pow_self (by omega))), rfl⟩⟩,
    Finset.sum_singleton]

theorem coeff_lacunarySeriesGen_of_forall_ne (R : Type*) [CommSemiring R] {p m d : ℕ}
    (hd : ∀ n : ℕ, p ^ n ≠ d) : PowerSeries.coeff d (lacunarySeriesGen R p m) = 0 := by
  rw [lacunarySeriesGen_def, PowerSeries.coeff_mk, Finset.sum_eq_zero]
  exact fun n hn ↦ ((Finset.mem_filter.mp hn).2 |> hd n).elim

@[simp] theorem constantCoeff_lacunarySeriesGen (R : Type*) [CommSemiring R] {p : ℕ} (hp : 1 ≤ p)
    (m : ℕ) : PowerSeries.constantCoeff (lacunarySeriesGen R p m) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_lacunarySeriesGen_of_forall_ne R fun n ↦ ne_of_gt (pow_pos (by omega) n)

theorem hasSum_lacunarySeriesGen (R : Type*) [CommSemiring R] [TopologicalSpace R] {p : ℕ}
    (hp : 2 ≤ p) (m : ℕ) :
    HasSum (fun n : ℕ ↦ ((p ^ (m * n) : ℕ) : R) • (PowerSeries.X : PowerSeries R) ^ (p ^ n))
      (lacunarySeriesGen R p m) := by
  classical
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  let k := d (); rw [show d = Finsupp.single () k by ext; simp [k]]
  change HasSum (fun n : ℕ ↦ PowerSeries.coeff k (((p ^ (m * n) : ℕ) : R) •
      (PowerSeries.X : PowerSeries R) ^ (p ^ n))) (PowerSeries.coeff k (lacunarySeriesGen R p m))
  by_cases hex : ∃ n : ℕ, p ^ n = k
  · rcases hex with ⟨n₀, hk⟩; rw [← hk, coeff_lacunarySeriesGen_pow R hp m n₀]
    convert hasSum_single n₀ ?_
    · simp [PowerSeries.coeff_X_pow]
    · intro n hn; simp [PowerSeries.coeff_X_pow,
        show p ^ n₀ ≠ p ^ n from fun h ↦ hn (Nat.pow_right_injective hp h.symm)]
  · push Not at hex; rw [coeff_lacunarySeriesGen_of_forall_ne R hex]
    convert hasSum_zero using 1; ext n; simp [PowerSeries.coeff_X_pow, (hex n).symm]

/-- Ratio-test summability for general real lacunary series $\sum_{n \ge 0} p^{m n} |x|^{p^n}$ on
$|x| < 1$ when $p \ge 2$. -/
theorem summable_norm_lacunarySeriesGen_real {p : ℕ} (hp : 2 ≤ p) (m : ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖(p : ℝ) ^ (m * n) * x ^ (p ^ n)‖) := by
  let f : ℕ → ℝ := fun n ↦ ‖(p : ℝ) ^ (m * n) * x ^ (p ^ n)‖
  refine summable_of_ratio_norm_eventually_le (f := f) (r := 1 / 2) (by norm_num) ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (by omega : 0 < p)) m
  have hev := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x) hx).eventually
    (ge_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hp_pos))
  rw [Filter.eventually_atTop] at hev ⊢; rcases hev with ⟨K, hK⟩; refine ⟨K, fun n hn ↦ ?_⟩
  have hgap : K ≤ p ^ n * (p - 1) := le_trans hn (le_trans (le_of_lt (Nat.lt_pow_self hp))
    (by simpa using Nat.mul_le_mul_left (p ^ n) (by omega : 1 ≤ p - 1)))
  have hexp : p ^ (n + 1) = p ^ n + p ^ n * (p - 1) :=
    (by rw [pow_succ, show 1 + (p - 1) = p by omega] : p ^ (n + 1) = p ^ n * (1 + (p - 1))).trans
      (by ring)
  have hfn : ∀ k, ‖f k‖ = (p : ℝ) ^ (m * k) * |x| ^ (p ^ k) := fun k ↦ by
    simp only [f, Real.norm_eq_abs, abs_abs, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ p)]
  rw [hfn n, hfn (n + 1), show m * (n + 1) = m * n + m by ring, pow_add, hexp, pow_add,
    show ((p : ℝ) ^ (m * n) * (p : ℝ) ^ m) * (|x| ^ (p ^ n) * |x| ^ (p ^ n * (p - 1))) =
      ((p : ℝ) ^ m * |x| ^ (p ^ n * (p - 1))) * ((p : ℝ) ^ (m * n) * |x| ^ (p ^ n)) by ring]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hp_pos).mp (hK _ hgap)) (by positivity)

/-- **Remark 6 (`Paper2rsl.tex`, lines 822–824)**: absolute convergence of
$g(x) = \sum_{n \ge 0} p^{2n} x^{p^n}$ on $|x| < 1$ for $p \ge 2$. -/
theorem summable_norm_lacunarySeriesSq_real {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖(p : ℝ) ^ (2 * n) * x ^ (p ^ n)‖) :=
  summable_norm_lacunarySeriesGen_real hp 2 hx
theorem summable_lacunarySeriesSq_real {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (p : ℝ) ^ (2 * n) * x ^ (p ^ n)) :=
  (summable_norm_lacunarySeriesSq_real hp hx).of_norm

/-- Absolute convergence of $\tilde{g}(x) = \sum_{n \ge 0} p^n x^{p^n}$ on $|x| < 1$. -/
theorem summable_norm_lacunarySeriesLin_real {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖(p : ℝ) ^ n * x ^ (p ^ n)‖) := by
  simpa using summable_norm_lacunarySeriesGen_real hp 1 hx
theorem summable_lacunarySeriesLin_real {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (p : ℝ) ^ n * x ^ (p ^ n)) :=
  (summable_norm_lacunarySeriesLin_real hp hx).of_norm

/-! ### Part 3: Bivariate Power Series Infrastructure on `MvPowerSeries (ℕ ⊕ ℕ) R` -/

/-- Embedding of the $x$-variables (`Sum.inl i`) into `MvPowerSeries (ℕ ⊕ ℕ) R`. -/
noncomputable def embedX (R : Type*) [CommSemiring R] :
    MvPowerSeries ℕ R →ₐ[R] MvPowerSeries (ℕ ⊕ ℕ) R := MvPowerSeries.rename Function.Embedding.inl
/-- Embedding of the $y$-variables (`Sum.inr j`) into `MvPowerSeries (ℕ ⊕ ℕ) R`. -/
noncomputable def embedY (R : Type*) [CommSemiring R] :
    MvPowerSeries ℕ R →ₐ[R] MvPowerSeries (ℕ ⊕ ℕ) R := MvPowerSeries.rename Function.Embedding.inr
/-- First-alphabet multi-degree projection `(ℕ ⊕ ℕ →₀ ℕ) → (ℕ →₀ ℕ)`. -/
noncomputable def projX (d : ℕ ⊕ ℕ →₀ ℕ) : ℕ →₀ ℕ := (Finsupp.sumFinsuppAddEquivProdFinsupp d).1
/-- Second-alphabet multi-degree projection `(ℕ ⊕ ℕ →₀ ℕ) → (ℕ →₀ ℕ)`. -/
noncomputable def projY (d : ℕ ⊕ ℕ →₀ ℕ) : ℕ →₀ ℕ := (Finsupp.sumFinsuppAddEquivProdFinsupp d).2
/-- Combined bivariate multi-index `(α, β) ↦ bivarFinsupp α β : ℕ ⊕ ℕ →₀ ℕ`. -/
noncomputable def bivarFinsupp (α β : ℕ →₀ ℕ) : ℕ ⊕ ℕ →₀ ℕ :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.symm (α, β)
/-- Bivariate monomial $x^\alpha y^\beta \in R\llbracket x, y \rrbracket$. -/
noncomputable def bivarMonomial (R : Type*) [CommSemiring R] (α β : ℕ →₀ ℕ) :
    MvPowerSeries (ℕ ⊕ ℕ) R := MvPowerSeries.monomial (bivarFinsupp α β) (1 : R)

@[simp] theorem projX_bivarFinsupp (α β : ℕ →₀ ℕ) : projX (bivarFinsupp α β) = α := by
  simp [projX, bivarFinsupp]
@[simp] theorem projY_bivarFinsupp (α β : ℕ →₀ ℕ) : projY (bivarFinsupp α β) = β := by
  simp [projY, bivarFinsupp]
@[simp] theorem bivarFinsupp_projX_projY (d : ℕ ⊕ ℕ →₀ ℕ) : bivarFinsupp (projX d) (projY d) = d :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.symm_apply_apply d
private theorem projX_add (d₁ d₂ : ℕ ⊕ ℕ →₀ ℕ) : projX (d₁ + d₂) = projX d₁ + projX d₂ := by
  change (Finsupp.sumFinsuppAddEquivProdFinsupp (d₁ + d₂)).1 = _; rw [map_add]; rfl
private theorem projY_add (d₁ d₂ : ℕ ⊕ ℕ →₀ ℕ) : projY (d₁ + d₂) = projY d₁ + projY d₂ := by
  change (Finsupp.sumFinsuppAddEquivProdFinsupp (d₁ + d₂)).2 = _; rw [map_add]; rfl
theorem projX_nsmul (q : ℕ) (d : ℕ ⊕ ℕ →₀ ℕ) : projX (q • d) = q • projX d := by
  change (Finsupp.sumFinsuppAddEquivProdFinsupp (q • d)).1 = _; rw [map_nsmul]; rfl
theorem projY_nsmul (q : ℕ) (d : ℕ ⊕ ℕ →₀ ℕ) : projY (q • d) = q • projY d := by
  change (Finsupp.sumFinsuppAddEquivProdFinsupp (q • d)).2 = _; rw [map_nsmul]; rfl
theorem bivarFinsupp_nsmul (q : ℕ) (α β : ℕ →₀ ℕ) :
    q • bivarFinsupp α β = bivarFinsupp (q • α) (q • β) := by rw [bivarFinsupp, ← map_nsmul]; rfl
@[simp] theorem bivarFinsupp_eq_zero_iff {α β : ℕ →₀ ℕ} :
    bivarFinsupp α β = 0 ↔ α = 0 ∧ β = 0 := (AddEquiv.map_eq_zero_iff _).trans Prod.ext_iff

private theorem bivarFinsupp_zero_right (α : ℕ →₀ ℕ) :
    bivarFinsupp α 0 = Finsupp.embDomain Function.Embedding.inl α := by
  ext (i | j)
  · exact (Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl (α, 0) i).trans
      (Finsupp.embDomain_apply_self Function.Embedding.inl α i).symm
  · rw [bivarFinsupp, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr, Finsupp.zero_apply,
      Finsupp.embDomain_of_notMem_range]; rintro ⟨_, ⟨⟩⟩

private theorem bivarFinsupp_zero_left (β : ℕ →₀ ℕ) :
    bivarFinsupp 0 β = Finsupp.embDomain Function.Embedding.inr β := by
  ext (i | j)
  · rw [bivarFinsupp, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl, Finsupp.zero_apply,
      Finsupp.embDomain_of_notMem_range]; rintro ⟨_, ⟨⟩⟩
  · exact (Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr (0, β) j).trans
      (Finsupp.embDomain_apply_self Function.Embedding.inr β j).symm

private theorem coeff_embedX (R : Type*) [CommSemiring R] (f : MvPowerSeries ℕ R)
    (d : ℕ ⊕ ℕ →₀ ℕ) : MvPowerSeries.coeff d (embedX R f) =
      if projY d = 0 then MvPowerSeries.coeff (projX d) f else 0 := by
  classical
  split_ifs with hy
  · conv_lhs => rw [← bivarFinsupp_projX_projY d, hy, bivarFinsupp_zero_right]
    exact MvPowerSeries.coeff_embDomain_rename Function.Embedding.inl f (projX d)
  · refine MvPowerSeries.coeff_rename_eq_zero Function.Embedding.inl f fun ⟨α, hα⟩ ↦ hy ?_
    rw [← hα, ← Finsupp.embDomain_eq_mapDomain, ← bivarFinsupp_zero_right, projY_bivarFinsupp]

private theorem coeff_embedY (R : Type*) [CommSemiring R] (g : MvPowerSeries ℕ R)
    (d : ℕ ⊕ ℕ →₀ ℕ) : MvPowerSeries.coeff d (embedY R g) =
      if projX d = 0 then MvPowerSeries.coeff (projY d) g else 0 := by
  classical
  split_ifs with hx
  · conv_lhs => rw [← bivarFinsupp_projX_projY d, hx, bivarFinsupp_zero_left]
    exact MvPowerSeries.coeff_embDomain_rename Function.Embedding.inr g (projY d)
  · refine MvPowerSeries.coeff_rename_eq_zero Function.Embedding.inr g fun ⟨β, hβ⟩ ↦ hx ?_
    rw [← hβ, ← Finsupp.embDomain_eq_mapDomain, ← bivarFinsupp_zero_left, projX_bivarFinsupp]

/-- Product coefficient separation on `MvPowerSeries (ℕ ⊕ ℕ) R`. -/
theorem coeff_embedX_mul_embedY (R : Type*) [CommSemiring R] (f g : MvPowerSeries ℕ R)
    (d : ℕ ⊕ ℕ →₀ ℕ) : MvPowerSeries.coeff d (embedX R f * embedY R g) =
      MvPowerSeries.coeff (projX d) f * MvPowerSeries.coeff (projY d) g := by
  classical
  rw [MvPowerSeries.coeff_mul]
  let p₀ : (ℕ ⊕ ℕ →₀ ℕ) × (ℕ ⊕ ℕ →₀ ℕ) := (bivarFinsupp (projX d) 0, bivarFinsupp 0 (projY d))
  have hp₀ : p₀ ∈ Finset.antidiagonal d := Finset.mem_antidiagonal.mpr <| by
    have hadd : bivarFinsupp (projX d) 0 + bivarFinsupp 0 (projY d) =
        bivarFinsupp (projX d + 0) (0 + projY d) := by
      rw [bivarFinsupp, bivarFinsupp, ← map_add]; rfl
    simpa [p₀, add_zero, zero_add] using hadd.trans (by simp)
  rw [Finset.sum_eq_single p₀]
  · simp [p₀, coeff_embedX, coeff_embedY]
  · intro pq hpq hne; rw [Finset.mem_antidiagonal] at hpq; rw [coeff_embedX, coeff_embedY]
    split_ifs with hy hx
    · refine (hne (Prod.ext ?_ ?_)).elim
      · have hpx : projX pq.1 = projX d := by
          simpa [projX_add, hx] using congrArg projX hpq
        conv_lhs => rw [← bivarFinsupp_projX_projY pq.1, hy, hpx]
      · have hpy : projY pq.2 = projY d := by
          simpa [projY_add, hy] using congrArg projY hpq
        conv_lhs => rw [← bivarFinsupp_projX_projY pq.2, hx, hpy]
    all_goals simp
  · exact fun h ↦ (h hp₀).elim

theorem hasSubst_bivarMonomial (R : Type*) [CommRing R] {α β : ℕ →₀ ℕ} (hα : α ≠ 0) :
    PowerSeries.HasSubst (bivarMonomial R α β) :=
  PowerSeries.HasSubst.monomial (by simp [hα]) (1 : R)

private theorem nsmul_finsupp_right_injective {e₀ : ℕ ⊕ ℕ →₀ ℕ} (he₀ : e₀ ≠ 0) :
    Function.Injective (fun k : ℕ ↦ k • e₀) := fun k₁ k₂ h ↦ by
  obtain ⟨v, hv⟩ : ∃ v, e₀ v ≠ 0 := by by_contra! hall; exact he₀ (Finsupp.ext hall)
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hv)
    (by simpa using congrArg (fun f : ℕ ⊕ ℕ →₀ ℕ ↦ f v) h)

/-- Exact coefficient of `(lacunarySeriesGen R p m).subst (bivarMonomial R α β)` at `(p ^ n) •
bivarFinsupp α β` for $\alpha \ne 0$ and $p \ge 2$. -/
theorem coeff_subst_lacunarySeriesGen_nsmul (R : Type*) [CommRing R] {p : ℕ} (hp : 2 ≤ p)
    (m n : ℕ) {α β : ℕ →₀ ℕ} (hα : α ≠ 0) : MvPowerSeries.coeff ((p ^ n) • bivarFinsupp α β)
      ((lacunarySeriesGen R p m).subst (bivarMonomial R α β)) = ((p ^ (m * n) : ℕ) : R) := by
  classical
  rw [PowerSeries.coeff_subst (hasSubst_bivarMonomial R hα), finsum_eq_single _ (p ^ n)]
  · rw [coeff_lacunarySeriesGen_pow R hp m n, bivarMonomial, MvPowerSeries.monomial_pow,
      one_pow, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
  · intro k hk
    rw [bivarMonomial, MvPowerSeries.monomial_pow, one_pow, MvPowerSeries.coeff_monomial]
    simp [show (p ^ n) • bivarFinsupp α β ≠ k • bivarFinsupp α β from
      fun heq ↦ hk (nsmul_finsupp_right_injective (by simp [hα]) heq).symm]

/-- Vanishing of `(lacunarySeriesGen R p m).subst (bivarMonomial R α β)` outside $p$-power
multiples of `bivarFinsupp α β`. -/
theorem coeff_subst_lacunarySeriesGen_of_forall_ne (R : Type*) [CommRing R] {p m : ℕ}
    {α β : ℕ →₀ ℕ} (hα : α ≠ 0) {d : ℕ ⊕ ℕ →₀ ℕ}
    (hd : ∀ n : ℕ, d ≠ (p ^ n) • bivarFinsupp α β) :
    MvPowerSeries.coeff d ((lacunarySeriesGen R p m).subst (bivarMonomial R α β)) = 0 := by
  classical
  rw [PowerSeries.coeff_subst (hasSubst_bivarMonomial R hα), finsum_eq_zero_of_forall_eq_zero]
  intro k; by_cases hk : ∃ n : ℕ, p ^ n = k
  · rcases hk with ⟨n, rfl⟩
    rw [bivarMonomial, MvPowerSeries.monomial_pow, one_pow, MvPowerSeries.coeff_monomial]
    simp [hd n]
  · push Not at hk; rw [coeff_lacunarySeriesGen_of_forall_ne R hk, zero_smul]

/-! ### Part 4: Stratum-by-Stratum Lacunary Cauchy Identities (Theorem 4.11) -/

private theorem sizeVs_pos_of_three_le {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) :
    0 < sizeVs p r s := by
  rw [sizeVs_def]; have : 6 * s ≤ 2 * s * p := by nlinarith
  exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
private theorem s_le_sizeVs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) : s ≤ sizeVs p r s := by
  rw [sizeVs_def]; have : 6 * s ≤ 2 * s * p := by nlinarith
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))
private theorem sizeWs_pos_of_three_le {p r s : ℕ} (hp : 3 ≤ p) : 0 < sizeWs p r s := by
  rw [sizeWs_def]; have : 6 * s + 3 ≤ (2 * s + 1) * p := by nlinarith
  exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
private theorem s_le_sizeWs {p r s : ℕ} (hp : 3 ≤ p) : s ≤ sizeWs p r s := by
  rw [sizeWs_def]; have : 6 * s + 3 ≤ (2 * s + 1) * p := by nlinarith
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))

private theorem sum_finsupp_eq_sizeVs_of_mem {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    {α : ℕ →₀ ℕ} (hα : α ∈ pContentSetVs p r s) : (α.sum fun _ a ↦ a) = sizeVs p r s := by
  rw [← pContentSet_eq_pContentSetVs hp hs (mem_stratumVs_legMinVs hp hs),
    mem_pContentSet_iff] at hα
  rcases hα with ⟨T, rfl⟩; rw [T.sum_pContent, sum_scaledBaseBlockSizes_vs (by omega) hs]
private theorem sum_finsupp_eq_sizeWs_of_mem {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    (hsr : s + 1 ≤ r) {γ : ℕ →₀ ℕ} (hγ : γ ∈ pContentSetWs p r s) :
    (γ.sum fun _ a ↦ a) = sizeWs p r s := by
  rw [← pContentSet_eq_pContentSetWs hp hs hsr (mem_stratumWs_legMinWs hp hs hsr),
    mem_pContentSet_iff] at hγ
  rcases hγ with ⟨T, rfl⟩; rw [T.sum_pContent, sum_scaledBaseBlockSizes_ws (by omega) hs]

private theorem single_injective_of_pos {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun i : ℕ ↦ Finsupp.single i k) := fun i₁ i₂ h ↦ by
  by_contra hne; have hval := congrArg (fun f : ℕ →₀ ℕ ↦ f i₁) h
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hval; omega

private def TsumEq {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M] (f : α → M)
    (g : β → M) : Prop := Summable f ∧ Summable g ∧ (∑' a, f a) = (∑' b, g b)

private theorem tsum_mvPowerSeries_eq_of_unique_nonzero {σ α β R : Type*}
    [CommSemiring R] [TopologicalSpace R] [T2Space R]
    (f : α → MvPowerSeries σ R) (g : β → MvPowerSeries σ R)
    (h : ∀ d : σ →₀ ℕ,
      ((∀ a, MvPowerSeries.coeff d (f a) = 0) ∧ (∀ b, MvPowerSeries.coeff d (g b) = 0)) ∨
      ∃ (a₀ : α) (b₀ : β) (v : R),
        MvPowerSeries.coeff d (f a₀) = v ∧ (∀ a ≠ a₀, MvPowerSeries.coeff d (f a) = 0) ∧
        MvPowerSeries.coeff d (g b₀) = v ∧ (∀ b ≠ b₀, MvPowerSeries.coeff d (g b) = 0)) :
    TsumEq f g := by
  have hf : Summable f := MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.mpr fun d ↦
    (h d).elim (fun ⟨hfa, _⟩ ↦ (hasSum_zero.congr_fun hfa).summable)
      fun ⟨a₀, _, _, _, hfa, _, _⟩ ↦ (hasSum_single a₀ hfa).summable
  have hg : Summable g := MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.mpr fun d ↦
    (h d).elim (fun ⟨_, hgb⟩ ↦ (hasSum_zero.congr_fun hgb).summable)
      fun ⟨_, b₀, _, _, _, _, hgb⟩ ↦ (hasSum_single b₀ hgb).summable
  refine ⟨hf, hg, ?_⟩; ext d
  have hcf := MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp hf.hasSum d
  have hcg := MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp hg.hasSum d
  rcases h d with ⟨hfa, hgb⟩ | ⟨a₀, b₀, v, hfa₀, hfa, hgb₀, hgb⟩
  · exact (hcf.unique (hasSum_zero.congr_fun hfa)).trans
      (hcg.unique (hasSum_zero.congr_fun hgb)).symm
  · exact (hcf.unique (hfa₀ ▸ hasSum_single a₀ hfa)).trans
      (hcg.unique (hgb₀ ▸ hasSum_single b₀ hgb)).symm

private theorem hasSum_subtype_Icc {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (g : ℕ → M) (B : ℕ) (hzero : ∀ k : ℕ, 1 ≤ k → B < k → g k = 0) :
    HasSum (fun k : {k : ℕ // 1 ≤ k} ↦ g k.1) (∑ k ∈ Finset.Icc 1 B, g k) := by
  rw [← Finset.sum_subtype_of_mem g fun k hk ↦ (Finset.mem_Icc.mp hk).1]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_subtype, Finset.mem_Icc] at hk; exact hzero k.1 k.2 (by have := k.2; omega)

private theorem tsum_mvPowerSeries_triangular {σ R : Type*} [CommSemiring R] [TopologicalSpace R]
    [T2Space R] (F : ℕ → ℕ → MvPowerSeries σ R) (hvan : ∀ d : σ →₀ ℕ, ∃ N : ℕ, ∀ s n : ℕ,
      1 ≤ s → (N < s ∨ N < n) → MvPowerSeries.coeff d (F (s + n) s) = 0) :
    TsumEq (fun r : {r : ℕ // 1 ≤ r} ↦ ∑ s ∈ Finset.Icc 1 r.1, F r.1 s)
      (fun s : {s : ℕ // 1 ≤ s} ↦ ∑' n : ℕ, F (s.1 + n) s.1) := by
  have hinner : ∀ (s : {s : ℕ // 1 ≤ s}) (d : σ →₀ ℕ) (N : ℕ),
      (∀ s' n : ℕ, 1 ≤ s' → (N < s' ∨ N < n) → MvPowerSeries.coeff d (F (s' + n) s') = 0) →
      HasSum (fun n : ℕ ↦ MvPowerSeries.coeff d (F (s.1 + n) s.1))
        (∑ n ∈ Finset.range (N + 1), MvPowerSeries.coeff d (F (s.1 + n) s.1)) :=
    fun s d N hN ↦ hasSum_sum_of_ne_finset_zero fun n hn ↦
      hN s.1 n s.2 (Or.inr (by rw [Finset.mem_range] at hn; omega))
  have hinner_sum : ∀ s : {s : ℕ // 1 ≤ s}, Summable (fun n : ℕ ↦ F (s.1 + n) s.1) := fun s ↦
    MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.mpr fun d ↦ by
      rcases hvan d with ⟨N, hN⟩; exact (hinner s d N hN).summable
  have hlhs_has : ∀ (d : σ →₀ ℕ) (N : ℕ),
      (∀ s n : ℕ, 1 ≤ s → (N < s ∨ N < n) → MvPowerSeries.coeff d (F (s + n) s) = 0) →
      HasSum (fun r : {r : ℕ // 1 ≤ r} ↦ MvPowerSeries.coeff d (∑ s ∈ Finset.Icc 1 r.1, F r.1 s))
        (∑ r ∈ Finset.Icc 1 (2 * N), ∑ s ∈ Finset.Icc 1 r, MvPowerSeries.coeff d (F r s)) := by
    intro d N hN; convert hasSum_subtype_Icc (fun r ↦ MvPowerSeries.coeff d
      (∑ s ∈ Finset.Icc 1 r, F r s)) (2 * N) fun r _ hgt ↦ ?_ using 1
    · exact (Finset.sum_congr rfl fun r _ ↦ map_sum _ _ _).symm
    · rw [map_sum]; refine Finset.sum_eq_zero fun s hs ↦ ?_; rw [Finset.mem_Icc] at hs
      simpa [show s + (r - s) = r by omega] using hN s (r - s) hs.1 (by omega)
  have hrhs_has : ∀ (d : σ →₀ ℕ) (N : ℕ),
      (∀ s n : ℕ, 1 ≤ s → (N < s ∨ N < n) → MvPowerSeries.coeff d (F (s + n) s) = 0) →
      HasSum (fun s : {s : ℕ // 1 ≤ s} ↦ MvPowerSeries.coeff d (∑' n : ℕ, F (s.1 + n) s.1))
        (∑ s ∈ Finset.Icc 1 N,
          ∑ n ∈ Finset.range (N + 1), MvPowerSeries.coeff d (F (s + n) s)) := by
    intro d N hN
    have hval : ∀ s : {s : ℕ // 1 ≤ s}, MvPowerSeries.coeff d (∑' n : ℕ, F (s.1 + n) s.1) =
        ∑ n ∈ Finset.range (N + 1), MvPowerSeries.coeff d (F (s.1 + n) s.1) := fun s ↦
      (MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp (hinner_sum s).hasSum d).unique
        (hinner s d N hN)
    convert hasSum_subtype_Icc (fun s ↦ MvPowerSeries.coeff d (∑' n : ℕ, F (s + n) s)) N
      fun s hs1 hgt ↦ ?_ using 1
    · exact (Finset.sum_congr rfl fun s hs ↦ hval ⟨s, (Finset.mem_Icc.mp hs).1⟩).symm
    · rw [hval ⟨s, hs1⟩]; exact Finset.sum_eq_zero fun n _ ↦ hN s n hs1 (Or.inl hgt)
  have hlhs_sum : Summable (fun r : {r : ℕ // 1 ≤ r} ↦ ∑ s ∈ Finset.Icc 1 r.1, F r.1 s) :=
    MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.mpr fun d ↦ by
      rcases hvan d with ⟨N, hN⟩; exact (hlhs_has d N hN).summable
  have hrhs_sum : Summable (fun s : {s : ℕ // 1 ≤ s} ↦ ∑' n : ℕ, F (s.1 + n) s.1) :=
    MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.mpr fun d ↦ by
      rcases hvan d with ⟨N, hN⟩; exact (hrhs_has d N hN).summable
  refine ⟨hlhs_sum, hrhs_sum, ?_⟩; ext d; rcases hvan d with ⟨N, hN⟩
  rw [(MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp hlhs_sum.hasSum d).unique
      (hlhs_has d N hN), (MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp
      hrhs_sum.hasSum d).unique (hrhs_has d N hN),
    ← Finset.sum_sigma (Finset.Icc 1 (2 * N)) (fun r ↦ Finset.Icc 1 r)
      (fun rs ↦ MvPowerSeries.coeff d (F rs.1 rs.2)),
    ← Finset.sum_product (Finset.Icc 1 N) (Finset.range (N + 1))
      (fun sn ↦ MvPowerSeries.coeff d (F (sn.1 + sn.2) sn.1))]
  let T := (Finset.Icc 1 (2 * N)).sigma (fun r ↦ Finset.Icc 1 r)
  rw [← Finset.sum_subset (Finset.filter_subset (fun rs ↦ rs.2 ≤ N ∧ rs.1 - rs.2 ≤ N) T)]
  · symm
    refine Finset.sum_bij (fun sn _ ↦ (⟨sn.1 + sn.2, sn.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨s, n⟩ hsn; simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hsn
      simp only [T, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨by omega, by omega⟩⟩
    · rintro ⟨s₁, n₁⟩ _ ⟨s₂, n₂⟩ _ h
      have hs : s₁ = s₂ := eq_of_heq (Sigma.mk.inj h).2
      have hn : s₁ + n₁ = s₂ + n₂ := (Sigma.mk.inj h).1; exact Prod.ext hs (by omega)
    · rintro ⟨r, s⟩ hrs; simp only [T, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hrs
      refine ⟨(s, r - s), ?_, Sigma.ext (by dsimp; omega) HEq.rfl⟩
      simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      exact ⟨⟨hrs.1.2.1, hrs.2.1⟩, by omega⟩
  · rintro ⟨r, s⟩ hrs hnot; simp only [Finset.mem_filter, hrs, true_and] at hnot
    simp only [T, Finset.mem_sigma, Finset.mem_Icc] at hrs
    simpa [show s + (r - s) = r by omega] using hN s (r - s) hrs.2.1 (by omega)

private theorem sum_nsmul_finsupp (q : ℕ) (α : ℕ →₀ ℕ) :
    ((q • α).sum fun _ a ↦ a) = q * (α.sum fun _ a ↦ a) := by
  by_cases hq : q = 0
  · subst hq; simp
  · simp [Finsupp.sum, Finsupp.support_smul_eq hq, Finset.mul_sum]

private theorem scale_bivar_injective {p sz : ℕ} (hp : 2 ≤ p) (hsz : 0 < sz) {n₁ n₂ : ℕ}
    {α₁ β₁ α₂ β₂ : ℕ →₀ ℕ} (hα₁ : (α₁.sum fun _ a ↦ a) = sz) (hα₂ : (α₂.sum fun _ a ↦ a) = sz)
    (heq : (p ^ n₁) • bivarFinsupp α₁ β₁ = (p ^ n₂) • bivarFinsupp α₂ β₂) :
    n₁ = n₂ ∧ α₁ = α₂ ∧ β₁ = β₂ := by
  have hpx : (p ^ n₁) • α₁ = (p ^ n₂) • α₂ := by simpa [projX_nsmul] using congrArg projX heq
  have hpy : (p ^ n₁) • β₁ = (p ^ n₂) • β₂ := by simpa [projY_nsmul] using congrArg projY heq
  have hsum := congrArg (fun e : ℕ →₀ ℕ ↦ e.sum fun _ a ↦ a) hpx
  rw [sum_nsmul_finsupp, sum_nsmul_finsupp, hα₁, hα₂] at hsum
  have hn : n₁ = n₂ := Nat.pow_right_injective hp (Nat.eq_of_mul_eq_mul_right hsz hsum)
  subst hn; have hq : 1 ≤ p ^ n₁ := Nat.one_le_pow n₁ p (by omega)
  exact ⟨rfl, smul_finsupp_injective hq hpx, smul_finsupp_injective hq hpy⟩

/-- Level-$r$ $V^r_0$ bivariate summand in the lacunary Cauchy expansion. -/
noncomputable def v0LevelTerm (R : Type*) [CommRing R] (p c m r : ℕ) : MvPowerSeries (ℕ ⊕ ℕ) R :=
  ((c * p ^ (m * (r - 1)) : ℕ) : R) • (embedX R (pSchurV0 R p r 0) * embedY R (pSchurV0 R p r 0))
/-- Right-hand side $(i, j)$ summand for the $V^r_0$ stratum. -/
noncomputable def v0RHSTerm (R : Type*) [CommRing R] (p c m : ℕ) (ij : ℕ × ℕ) :
    MvPowerSeries (ℕ ⊕ ℕ) R := (c : R) • (lacunarySeriesGen R p m).subst
      (bivarMonomial R (Finsupp.single ij.1 (p - 1)) (Finsupp.single ij.2 (p - 1)))
/-- Level-$r$ $V^r_s$ bivariate sum over $1 \le s \le r$. -/
noncomputable def vsLevelSum (R : Type*) [CommRing R] (p m r : ℕ) : MvPowerSeries (ℕ ⊕ ℕ) R :=
  ∑ s ∈ Finset.Icc 1 r, ((p ^ (m * (r - s)) : ℕ) : R) •
    (embedX R (pSchurVs R p r s (legMinVs p r s)) * embedY R (pSchurVs R p r s (legMinVs p r s)))
/-- Right-hand side base-$s$ series for the $V^r_s$ stratum. -/
noncomputable def vsRHSSum (R : Type*) [CommRing R] [TopologicalSpace R] (p m s : ℕ) :
    MvPowerSeries (ℕ ⊕ ℕ) R := ∑' αβ : pContentSetVs p s s × pContentSetVs p s s,
      ((pKostkaVs p s s αβ.1.1 * pKostkaVs p s s αβ.2.1 : ℕ) : R) •
        (lacunarySeriesGen R p m).subst (bivarMonomial R αβ.1.1 αβ.2.1)
/-- Level-$r$ $W^r_s$ bivariate sum over $1 \le s \le r - 1$. -/
noncomputable def wsLevelSum (R : Type*) [CommRing R] (p c m r : ℕ) : MvPowerSeries (ℕ ⊕ ℕ) R :=
  ∑ s ∈ Finset.Icc 1 (r - 1), ((c * p ^ (m * (r - s - 1)) : ℕ) : R) •
    (embedX R (pSchurWs R p r s (legMinWs p r s)) * embedY R (pSchurWs R p r s (legMinWs p r s)))
/-- Right-hand side base-$s$ series for the $W^r_s$ stratum. -/
noncomputable def wsRHSSum (R : Type*) [CommRing R] [TopologicalSpace R] (p c m s : ℕ) :
    MvPowerSeries (ℕ ⊕ ℕ) R := ∑' γδ : pContentSetWs p (s + 1) s × pContentSetWs p (s + 1) s,
      ((c * (pKostkaWs p (s + 1) s γδ.1.1 * pKostkaWs p (s + 1) s γδ.2.1) : ℕ) : R) •
        (lacunarySeriesGen R p m).subst (bivarMonomial R γδ.1.1 γδ.2.1)

/-- General $V^r_0$ lacunary identity (`Paper2rsl.tex`, lines 792–798). -/
theorem lacunary_stratumV0_gen (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {p : ℕ} (hp : 3 ≤ p) (c m : ℕ) :
    Summable (fun r : {r : ℕ // 1 ≤ r} ↦ v0LevelTerm R p c m r.1) ∧ Summable (v0RHSTerm R p c m) ∧
    (∑' r : {r : ℕ // 1 ≤ r}, v0LevelTerm R p c m r.1) = ∑' ij : ℕ × ℕ, v0RHSTerm R p c m ij := by
  classical
  have hp2 : 2 ≤ p := by omega
  have hp1 : 0 < p - 1 := by omega
  have hsz0 : ∀ r : ℕ, 0 < sizeV0 p r := fun r ↦ by
    rw [sizeV0_def, unitOrder_def]; exact Nat.mul_pos (pow_pos (by omega) _) hp1
  have hv0_eq : ∀ (r : ℕ) (d : ℕ ⊕ ℕ →₀ ℕ),
      MvPowerSeries.coeff d (embedX R (pSchurV0 R p r 0) * embedY R (pSchurV0 R p r 0)) =
        if ∃ i j : ℕ, d = (p ^ (r - 1)) •
          bivarFinsupp (Finsupp.single i (p - 1)) (Finsupp.single j (p - 1)) then 1 else 0 := by
    intro r d; rw [coeff_embedX_mul_embedY]
    split_ifs with hxy
    · rcases hxy with ⟨i, j, hd⟩
      have hpx : projX d = Finsupp.single i (unitOrder p r) := by
        rw [hd, projX_nsmul, projX_bivarFinsupp, Finsupp.smul_single, smul_eq_mul, unitOrder_def]
      have hpy : projY d = Finsupp.single j (unitOrder p r) := by
        rw [hd, projY_nsmul, projY_bivarFinsupp, Finsupp.smul_single, smul_eq_mul, unitOrder_def]
      rw [hpx, hpy, coeff_pSchurV0_single R hp (hsz0 r) i, coeff_pSchurV0_single R hp (hsz0 r) j,
        mul_one]
    · by_cases hx : ∃ i : ℕ, projX d = Finsupp.single i (unitOrder p r)
      · rcases hx with ⟨i, hi⟩
        have hy : ∀ j : ℕ, projY d ≠ Finsupp.single j (unitOrder p r) := fun j hj ↦ hxy ⟨i, j, by
          rw [← bivarFinsupp_projX_projY d, hi, hj, unitOrder_def, bivarFinsupp_nsmul,
            Finsupp.smul_single, Finsupp.smul_single]; rfl⟩
        rw [coeff_pSchurV0_of_forall_ne R hp (hsz0 r) hy, mul_zero]
      · rw [coeff_pSchurV0_of_forall_ne R hp (hsz0 r) (not_exists.mp hx), zero_mul]
  refine tsum_mvPowerSeries_eq_of_unique_nonzero _ _ fun d ↦ ?_
  by_cases hex : ∃ (n i j : ℕ), d = (p ^ n) •
      bivarFinsupp (Finsupp.single i (p - 1)) (Finsupp.single j (p - 1))
  · right; rcases hex with ⟨n₀, i₀, j₀, hd_eq⟩
    refine ⟨⟨n₀ + 1, by omega⟩, (i₀, j₀), ((c * p ^ (m * n₀) : ℕ) : R), ?_, ?_, ?_, ?_⟩
    · rw [v0LevelTerm, MvPowerSeries.coeff_smul, hv0_eq, Nat.add_sub_cancel,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨i₀, j₀, hd_eq⟩).elim, mul_one]
    · intro r hr
      rw [v0LevelTerm, MvPowerSeries.coeff_smul, hv0_eq, ite_eq_right_iff.mpr, mul_zero]
      rintro ⟨i, j, hd⟩
      have hinj := scale_bivar_injective hp2 hp1 (Finsupp.sum_single_index rfl)
        (Finsupp.sum_single_index rfl) (hd_eq.symm.trans hd)
      exact (hr (Subtype.ext (by have := r.2; dsimp; omega))).elim
    · rw [v0RHSTerm, MvPowerSeries.coeff_smul, hd_eq,
        coeff_subst_lacunarySeriesGen_nsmul R hp2 m n₀ (Finsupp.single_ne_zero.mpr (by omega))]
      simp [Nat.cast_mul]
    · intro ij hij; rw [v0RHSTerm, MvPowerSeries.coeff_smul,
        coeff_subst_lacunarySeriesGen_of_forall_ne R (Finsupp.single_ne_zero.mpr (by omega))]
      · simp
      · intro n hd; obtain ⟨_, h1, h2⟩ := scale_bivar_injective hp2 hp1
          (Finsupp.sum_single_index rfl) (Finsupp.sum_single_index rfl) (hd_eq.symm.trans hd)
        exact hij (Prod.ext (single_injective_of_pos hp1 h1).symm
          (single_injective_of_pos hp1 h2).symm)
  · left; refine ⟨fun r ↦ ?_, fun ij ↦ ?_⟩
    · rw [v0LevelTerm, MvPowerSeries.coeff_smul, hv0_eq,
        ite_eq_right_iff.mpr fun ⟨i, j, hd⟩ ↦ (hex ⟨r.1 - 1, i, j, hd⟩).elim, mul_zero]
    · rw [v0RHSTerm, MvPowerSeries.coeff_smul, coeff_subst_lacunarySeriesGen_of_forall_ne R
        (Finsupp.single_ne_zero.mpr (by omega)) (fun n hn ↦ hex ⟨n, ij.1, ij.2, hn⟩), mul_zero]

private theorem lacunary_scaled_stratum_gen (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {p : ℕ} (hp : 3 ≤ p) (c m : ℕ) (Q₀ : ℕ → Set (ℕ →₀ ℕ)) (K₀ : ℕ → (ℕ →₀ ℕ) → ℕ)
    (S : ℕ → ℕ → MvPowerSeries ℕ R) (sz₀ : ℕ → ℕ)
    (hsz_pos : ∀ s, 1 ≤ s → 0 < sz₀ s) (hsz_s : ∀ s, 1 ≤ s → s ≤ sz₀ s)
    (hsum₀ : ∀ s, 1 ≤ s → ∀ α ∈ Q₀ s, (α.sum fun _ a ↦ a) = sz₀ s)
    (hcoeff_scale : ∀ s n, 1 ≤ s → ∀ α : ℕ →₀ ℕ,
      MvPowerSeries.coeff ((p ^ n) • α) (S (s + n) s) = (K₀ s α : R))
    (hcoeff_zero : ∀ s n, 1 ≤ s → ∀ e : ℕ →₀ ℕ,
      (∀ α ∈ Q₀ s, e ≠ (p ^ n) • α) → MvPowerSeries.coeff e (S (s + n) s) = 0) :
    TsumEq (fun r : {r : ℕ // 1 ≤ r} ↦ ∑ s ∈ Finset.Icc 1 r.1,
        ((c * p ^ (m * (r.1 - s)) : ℕ) : R) • (embedX R (S r.1 s) * embedY R (S r.1 s)))
      (fun s : {s : ℕ // 1 ≤ s} ↦ ∑' αβ : Q₀ s.1 × Q₀ s.1,
        ((c * (K₀ s.1 αβ.1.1 * K₀ s.1 αβ.2.1) : ℕ) : R) •
          (lacunarySeriesGen R p m).subst (bivarMonomial R αβ.1.1 αβ.2.1)) := by
  classical
  have hp2 : 2 ≤ p := by omega
  let F : ℕ → ℕ → MvPowerSeries (ℕ ⊕ ℕ) R := fun r s ↦
    ((c * p ^ (m * (r - s)) : ℕ) : R) • (embedX R (S r s) * embedY R (S r s))
  have htri := tsum_mvPowerSeries_triangular F fun d ↦ by
    refine ⟨(projX d).sum fun _ a ↦ a, fun s n hs hout ↦ ?_⟩
    simp only [F, Nat.add_sub_cancel_left]
    rw [MvPowerSeries.coeff_smul, coeff_embedX_mul_embedY, hcoeff_zero s n hs (projX d)]
    · simp
    · intro α hα hpx
      have hsum : (projX d).sum (fun _ a ↦ a) = p ^ n * sz₀ s := by
        rw [hpx, sum_nsmul_finsupp, hsum₀ s hs α hα]
      have h1 := le_trans (hsz_s s hs) (Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < p) n))
      have h2 : n ≤ p ^ n * sz₀ s :=
        le_trans (le_of_lt (Nat.lt_pow_self hp2)) (Nat.le_mul_of_pos_right _ (hsz_pos s hs))
      omega
  have hfixed : ∀ s : {s : ℕ // 1 ≤ s}, (∑' n : ℕ, F (s.1 + n) s.1) =
      (∑' αβ : Q₀ s.1 × Q₀ s.1, ((c * (K₀ s.1 αβ.1.1 * K₀ s.1 αβ.2.1) : ℕ) : R) •
        (lacunarySeriesGen R p m).subst (bivarMonomial R αβ.1.1 αβ.2.1)) := fun s ↦ by
    have hs : 1 ≤ s.1 := s.2
    have hne0 : ∀ α ∈ Q₀ s.1, α ≠ 0 := fun α hα h0 ↦ by
      have := hsum₀ s.1 hs α hα; rw [h0, Finsupp.sum_zero_index] at this
      exact (ne_of_gt (hsz_pos s.1 hs)) this.symm
    refine (tsum_mvPowerSeries_eq_of_unique_nonzero _ _ fun d ↦ ?_).2.2
    by_cases hex : ∃ (n : ℕ) (α β : Q₀ s.1), d = (p ^ n) • bivarFinsupp α.1 β.1
    · right; rcases hex with ⟨n₀, α₀, β₀, hd_eq⟩
      let v : R := ((c * p ^ (m * n₀) * (K₀ s.1 α₀.1 * K₀ s.1 β₀.1) : ℕ) : R)
      refine ⟨n₀, (α₀, β₀), v, ?_, ?_, ?_, ?_⟩
      · simp only [F, Nat.add_sub_cancel_left]
        rw [MvPowerSeries.coeff_smul, coeff_embedX_mul_embedY, hd_eq, projX_nsmul, projY_nsmul,
          projX_bivarFinsupp, projY_bivarFinsupp, hcoeff_scale s.1 n₀ hs α₀.1,
          hcoeff_scale s.1 n₀ hs β₀.1]; simp only [v, Nat.cast_mul]
      · intro n hn; simp only [F, Nat.add_sub_cancel_left]
        rw [MvPowerSeries.coeff_smul, coeff_embedX_mul_embedY, hcoeff_zero s.1 n hs (projX d)]
        · simp
        · intro α hα hpx
          have hsum := congrArg (fun e : ℕ →₀ ℕ ↦ e.sum fun _ a ↦ a)
            (show (p ^ n₀) • α₀.1 = (p ^ n) • α by simpa [hd_eq, projX_nsmul] using hpx)
          rw [sum_nsmul_finsupp, sum_nsmul_finsupp, hsum₀ s.1 hs α₀.1 α₀.2,
            hsum₀ s.1 hs α hα] at hsum
          exact hn (Nat.pow_right_injective hp2
            (Nat.eq_of_mul_eq_mul_right (hsz_pos s.1 hs) hsum)).symm
      · rw [MvPowerSeries.coeff_smul, hd_eq,
          coeff_subst_lacunarySeriesGen_nsmul R hp2 m n₀ (hne0 α₀.1 α₀.2)]
        simp only [v, Nat.cast_mul]; ring
      · intro αβ hαβ; rw [MvPowerSeries.coeff_smul,
          coeff_subst_lacunarySeriesGen_of_forall_ne R (hne0 αβ.1.1 αβ.1.2)]
        · simp
        · intro n hd; obtain ⟨_, h1, h2⟩ := scale_bivar_injective hp2 (hsz_pos s.1 hs)
            (hsum₀ s.1 hs α₀.1 α₀.2) (hsum₀ s.1 hs αβ.1.1 αβ.1.2) (hd_eq.symm.trans hd)
          exact hαβ (Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm))
    · left; refine ⟨fun n ↦ ?_, fun αβ ↦ ?_⟩
      · simp only [F, Nat.add_sub_cancel_left]
        rw [MvPowerSeries.coeff_smul, coeff_embedX_mul_embedY]
        by_cases hx : ∃ α ∈ Q₀ s.1, projX d = (p ^ n) • α
        · by_cases hy : ∃ β ∈ Q₀ s.1, projY d = (p ^ n) • β
          · rcases hx with ⟨α, hα, hpx⟩; rcases hy with ⟨β, hβ, hpy⟩
            exact (hex ⟨n, ⟨α, hα⟩, ⟨β, hβ⟩, by
              rw [← bivarFinsupp_projX_projY d, hpx, hpy, bivarFinsupp_nsmul]⟩).elim
          · push Not at hy; rw [hcoeff_zero s.1 n hs (projY d) hy]; simp
        · push Not at hx; rw [hcoeff_zero s.1 n hs (projX d) hx]; simp
      · rw [MvPowerSeries.coeff_smul, coeff_subst_lacunarySeriesGen_of_forall_ne R
          (hne0 αβ.1.1 αβ.1.2) (fun n hn ↦ hex ⟨n, αβ.1, αβ.2, hn⟩), mul_zero]
  exact ⟨htri.1, htri.2.1.congr hfixed, htri.2.2.trans (tsum_congr hfixed)⟩

/-- General $V^r_s$ lacunary identity (`Paper2rsl.tex`, lines 799–808). -/
theorem lacunary_stratumVs_gen (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    Summable (fun r : {r : ℕ // 1 ≤ r} ↦ vsLevelSum R p m r.1) ∧
    Summable (fun s : {s : ℕ // 1 ≤ s} ↦ vsRHSSum R p m s.1) ∧
    (∑' r : {r : ℕ // 1 ≤ r}, vsLevelSum R p m r.1) =
      ∑' s : {s : ℕ // 1 ≤ s}, vsRHSSum R p m s.1 := by
  simpa only [TsumEq, vsLevelSum, vsRHSSum, one_mul] using
    lacunary_scaled_stratum_gen R hp 1 m (fun s ↦ pContentSetVs p s s) (fun s ↦ pKostkaVs p s s)
      (fun r s ↦ pSchurVs R p r s (legMinVs p r s)) (fun s ↦ sizeVs p s s)
      (fun _ hs ↦ sizeVs_pos_of_three_le hp hs) (fun _ hs ↦ s_le_sizeVs hp hs)
      (fun _ hs _ hα ↦ sum_finsupp_eq_sizeVs_of_mem hp hs hα)
      (fun s n hs α ↦ by
        rw [pSchurVs_def, coeff_pSchurShape, pKostka_eq_pKostkaVs hp hs
          (mem_stratumVs_legMinVs hp hs)]
        simpa using congrArg (Nat.cast (R := R)) (pKostkaVs_scale (r := s + n) hp hs α))
      (fun s n hs e he ↦ by
        rw [pSchurVs_def, coeff_pSchurShape, pKostka_eq_zero_of_notMem, Nat.cast_zero]
        rw [pContentSet_eq_pContentSetVs hp hs (mem_stratumVs_legMinVs hp hs),
          pContentSetVs_eq_image_scale hp hs, Nat.add_sub_cancel_left]
        rintro ⟨α, hα, rfl⟩; exact he α hα rfl)

/-- General $W^r_s$ lacunary identity (`Paper2rsl.tex`, lines 809–818). -/
theorem lacunary_stratumWs_gen (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {p : ℕ} (hp : 3 ≤ p) (c m : ℕ) :
    Summable (fun r : {r : ℕ // 1 ≤ r} ↦ wsLevelSum R p c m r.1) ∧
    Summable (fun s : {s : ℕ // 1 ≤ s} ↦ wsRHSSum R p c m s.1) ∧
    (∑' r : {r : ℕ // 1 ≤ r}, wsLevelSum R p c m r.1) =
      ∑' s : {s : ℕ // 1 ≤ s}, wsRHSSum R p c m s.1 := by
  have h := lacunary_scaled_stratum_gen R hp c m (fun s ↦ pContentSetWs p (s + 1) s)
    (fun s ↦ pKostkaWs p (s + 1) s)
    (fun r' s ↦ pSchurWs R p (r' + 1) s (legMinWs p (r' + 1) s)) (fun s ↦ sizeWs p (s + 1) s)
    (fun _ _ ↦ sizeWs_pos_of_three_le hp) (fun _ _ ↦ s_le_sizeWs hp)
    (fun _ hs _ hγ ↦ sum_finsupp_eq_sizeWs_of_mem hp hs le_rfl hγ)
    (fun s n hs γ ↦ by
      have hsr : s + 1 ≤ s + n + 1 := by omega
      rw [pSchurWs_def, coeff_pSchurShape, pKostka_eq_pKostkaWs hp hs hsr
        (mem_stratumWs_legMinWs hp hs hsr)]
      have hsc := pKostkaWs_scale (r := s + n + 1) hp hs hsr γ
      rw [show s + n + 1 - s - 1 = n by omega] at hsc; exact congrArg (Nat.cast (R := R)) hsc)
    (fun s n hs e he ↦ by
      have hsr : s + 1 ≤ s + n + 1 := by omega
      rw [pSchurWs_def, coeff_pSchurShape, pKostka_eq_zero_of_notMem, Nat.cast_zero]
      rw [pContentSet_eq_pContentSetWs hp hs hsr (mem_stratumWs_legMinWs hp hs hsr),
        pContentSetWs_eq_image_scale hp hs hsr, show s + n + 1 - s - 1 = n by omega]
      rintro ⟨γ, hγ, rfl⟩; exact he γ hγ rfl)
  let emb : {r' : ℕ // 1 ≤ r'} → {r : ℕ // 1 ≤ r} := fun r' ↦ ⟨r'.1 + 1, by omega⟩
  have hemb : Function.Injective emb :=
    fun a b hab ↦ Subtype.ext (by have := Subtype.mk.inj hab; omega)
  have hfg : (fun r : {r : ℕ // 1 ≤ r} ↦ wsLevelSum R p c m r.1) ∘ emb = fun r' ↦
      ∑ s ∈ Finset.Icc 1 r'.1, ((c * p ^ (m * (r'.1 - s)) : ℕ) : R) •
        (embedX R (pSchurWs R p (r'.1 + 1) s (legMinWs p (r'.1 + 1) s)) *
          embedY R (pSchurWs R p (r'.1 + 1) s (legMinWs p (r'.1 + 1) s))) := funext fun r' ↦ by
    simp only [Function.comp_apply, wsLevelSum, emb, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [show r'.1 + 1 - s - 1 = r'.1 - s by omega]
  have hzero : ∀ r : {r : ℕ // 1 ≤ r}, r ∉ Set.range emb → wsLevelSum R p c m r.1 = 0 :=
    fun r hr ↦ by
      have hr1 : r.1 = 1 := by
        by_contra hne; exact hr ⟨⟨r.1 - 1, by have := r.2; omega⟩,
          Subtype.ext (by simp [emb]; have := r.2; omega)⟩
      simp [wsLevelSum, hr1]
  have hhas : HasSum (fun r : {r : ℕ // 1 ≤ r} ↦ wsLevelSum R p c m r.1)
      (∑' s : {s : ℕ // 1 ≤ s}, wsRHSSum R p c m s.1) := by
    rw [← Function.Injective.hasSum_iff hemb hzero, hfg]; exact h.2.2 ▸ h.1.hasSum
  exact ⟨hhas.summable, h.2.1, hhas.tsum_eq⟩

/-! ### Part 5: Theorem 4.11 — Paired-Stratum and Diagonal Lacunary Cauchy Identities -/

/-- Level-$r$ paired-stratum Cauchy sum over $V^r_0 \times V^r_0$, $V^r_s \times V^r_s$, and
$W^r_s \times W^r_s$. -/
noncomputable def pairedCauchyLevel (R : Type*) [CommRing R] (p r : ℕ) :
    MvPowerSeries (ℕ ⊕ ℕ) R :=
  (∑ μ₁ ∈ stratumV0 p r, ∑ μ₂ ∈ stratumV0 p r, embedX R (pSchurShape R p (p ^ (r - 1)) 1 μ₁) *
    embedY R (pSchurShape R p (p ^ (r - 1)) 1 μ₂)) +
  (∑ s ∈ Finset.Icc 1 r, ∑ μ₁ ∈ stratumVs p r s, ∑ μ₂ ∈ stratumVs p r s,
    embedX R (pSchurShape R p (p ^ (r - s)) (2 * s) μ₁) *
      embedY R (pSchurShape R p (p ^ (r - s)) (2 * s) μ₂)) +
  (∑ s ∈ Finset.Icc 1 (r - 1), ∑ μ₁ ∈ stratumWs p r s, ∑ μ₂ ∈ stratumWs p r s,
    embedX R (pSchurShape R p (p ^ (r - s - 1)) (2 * s + 1) μ₁) *
      embedY R (pSchurShape R p (p ^ (r - s - 1)) (2 * s + 1) μ₂))

/-- Printed right-hand side of Theorem 4.11 (`Paper2rsl.tex`, lines 786–788). -/
noncomputable def pairedCauchyRHS (R : Type*) [CommRing R] [TopologicalSpace R] (p : ℕ) :
    MvPowerSeries (ℕ ⊕ ℕ) R :=
  (∑' ij : ℕ × ℕ, (((p - 1) ^ 2 : ℕ) : R) • (lacunarySeriesSq R p).subst
    (bivarMonomial R (Finsupp.single ij.1 (p - 1)) (Finsupp.single ij.2 (p - 1)))) +
  (∑' s : {s : ℕ // 1 ≤ s}, ∑' αβ : pContentSetVs p s.1 s.1 × pContentSetVs p s.1 s.1,
    ((pKostkaVs p s.1 s.1 αβ.1.1 * pKostkaVs p s.1 s.1 αβ.2.1 : ℕ) : R) •
      (lacunarySeriesSq R p).subst (bivarMonomial R αβ.1.1 αβ.2.1)) +
  (∑' s : {s : ℕ // 1 ≤ s}, ∑' γδ : pContentSetWs p (s.1 + 1) s.1 × pContentSetWs p (s.1 + 1) s.1,
    ((p ^ 2 * (pKostkaWs p (s.1 + 1) s.1 γδ.1.1 * pKostkaWs p (s.1 + 1) s.1 γδ.2.1) : ℕ) : R) •
      (lacunarySeriesSq R p).subst (bivarMonomial R γδ.1.1 γδ.2.1))

/-- Level-$r$ single-partition diagonal Cauchy sum over $V^r_0$, $V^r_s$, and $W^r_s$. -/
noncomputable def diagCauchyLevel (R : Type*) [CommRing R] (p r : ℕ) : MvPowerSeries (ℕ ⊕ ℕ) R :=
  (∑ μ ∈ stratumV0 p r,
    embedX R (pSchurShape R p (p ^ (r - 1)) 1 μ) * embedY R (pSchurShape R p (p ^ (r - 1)) 1 μ)) +
  (∑ s ∈ Finset.Icc 1 r, ∑ μ ∈ stratumVs p r s,
    embedX R (pSchurShape R p (p ^ (r - s)) (2 * s) μ) *
      embedY R (pSchurShape R p (p ^ (r - s)) (2 * s) μ)) +
  (∑ s ∈ Finset.Icc 1 (r - 1), ∑ μ ∈ stratumWs p r s,
    embedX R (pSchurShape R p (p ^ (r - s - 1)) (2 * s + 1) μ) *
      embedY R (pSchurShape R p (p ^ (r - s - 1)) (2 * s + 1) μ))

/-- Right-hand side of the single-partition diagonal Lacunary Cauchy identity. -/
noncomputable def diagCauchyRHS (R : Type*) [CommRing R] [TopologicalSpace R] (p : ℕ) :
    MvPowerSeries (ℕ ⊕ ℕ) R :=
  (∑' ij : ℕ × ℕ, ((p - 1 : ℕ) : R) • (lacunarySeriesLin R p).subst
    (bivarMonomial R (Finsupp.single ij.1 (p - 1)) (Finsupp.single ij.2 (p - 1)))) +
  (∑' s : {s : ℕ // 1 ≤ s}, ∑' αβ : pContentSetVs p s.1 s.1 × pContentSetVs p s.1 s.1,
    ((pKostkaVs p s.1 s.1 αβ.1.1 * pKostkaVs p s.1 s.1 αβ.2.1 : ℕ) : R) •
      (lacunarySeriesLin R p).subst (bivarMonomial R αβ.1.1 αβ.2.1)) +
  (∑' s : {s : ℕ // 1 ≤ s}, ∑' γδ : pContentSetWs p (s.1 + 1) s.1 × pContentSetWs p (s.1 + 1) s.1,
    ((p * (pKostkaWs p (s.1 + 1) s.1 γδ.1.1 * pKostkaWs p (s.1 + 1) s.1 γδ.2.1) : ℕ) : R) •
      (lacunarySeriesLin R p).subst (bivarMonomial R γδ.1.1 γδ.2.1))

private noncomputable def cauchyLevelCanon (R : Type*) [CommRing R] (p r c₀ : ℕ) (cV cW : ℕ → ℕ) :
    MvPowerSeries (ℕ ⊕ ℕ) R :=
  ((c₀ : ℕ) : R) • (embedX R (pSchurV0 R p r 0) * embedY R (pSchurV0 R p r 0)) +
  (∑ s ∈ Finset.Icc 1 r, ((cV s : ℕ) : R) • (embedX R (pSchurVs R p r s (legMinVs p r s)) *
    embedY R (pSchurVs R p r s (legMinVs p r s)))) +
  (∑ s ∈ Finset.Icc 1 (r - 1), ((cW s : ℕ) : R) •
    (embedX R (pSchurWs R p r s (legMinWs p r s)) * embedY R (pSchurWs R p r s (legMinWs p r s))))

private theorem sum_pair_stratum_eq (R : Type*) [CommRing R] {S : Finset YoungDiagram}
    {f : YoungDiagram → MvPowerSeries ℕ R} {f₀ : MvPowerSeries ℕ R} (hf : ∀ μ ∈ S, f μ = f₀)
    {c : ℕ} (hc : S.card * S.card = c) :
    (∑ μ₁ ∈ S, ∑ μ₂ ∈ S, embedX R (f μ₁) * embedY R (f μ₂)) =
      (c : R) • (embedX R f₀ * embedY R f₀) := by
  rw [Finset.sum_congr rfl fun μ₁ h₁ ↦ Finset.sum_congr rfl fun μ₂ h₂ ↦
      by rw [hf μ₁ h₁, hf μ₂ h₂], Finset.sum_const, Finset.sum_const, smul_smul, hc,
    ← Nat.cast_smul_eq_nsmul R]

private theorem sum_diag_stratum_eq (R : Type*) [CommRing R] {S : Finset YoungDiagram}
    {f : YoungDiagram → MvPowerSeries ℕ R} {f₀ : MvPowerSeries ℕ R} (hf : ∀ μ ∈ S, f μ = f₀)
    {c : ℕ} (hc : S.card = c) :
    (∑ μ ∈ S, embedX R (f μ) * embedY R (f μ)) = (c : R) • (embedX R f₀ * embedY R f₀) := by
  rw [Finset.sum_congr rfl fun μ hμ ↦ by rw [hf μ hμ], Finset.sum_const, hc,
    ← Nat.cast_smul_eq_nsmul R]

private theorem pairedCauchyLevel_eq (R : Type*) [CommRing R] {p r : ℕ} (hp : 3 ≤ p) :
    pairedCauchyLevel R p r = cauchyLevelCanon R p r ((p - 1) ^ 2 * p ^ (2 * (r - 1)))
      (fun s ↦ p ^ (2 * (r - s))) (fun s ↦ p ^ 2 * p ^ (2 * (r - s - 1))) := by
  rw [pairedCauchyLevel, cauchyLevelCanon]; congr 1
  · congr 1
    · exact sum_pair_stratum_eq R (fun _ h ↦ pSchurShape_eq_pSchurV0 R hp h)
        (by rw [card_stratumV0, unitOrder_def]; ring)
    · refine Finset.sum_congr rfl fun s hs ↦ sum_pair_stratum_eq R
        (fun _ h ↦ pSchurShape_eq_pSchurVs R hp (Finset.mem_Icc.mp hs).1 h)
        (by rw [card_stratumVs hp (Finset.mem_Icc.mp hs).1]; ring)
  · refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_Icc] at hs
    have hsr : s + 1 ≤ r := by omega
    exact sum_pair_stratum_eq R (fun _ h ↦ pSchurShape_eq_pSchurWs R hp hs.1 hsr h) (by
      rw [card_stratumWs hp hs.1 hsr]; let d := r - s - 1; have hexp : r - s = d + 1 := by omega
      change p ^ (r - s) * p ^ (r - s) = p ^ 2 * p ^ (2 * d); rw [hexp, pow_succ]; ring)

private theorem diagCauchyLevel_eq (R : Type*) [CommRing R] {p r : ℕ} (hp : 3 ≤ p) :
    diagCauchyLevel R p r = cauchyLevelCanon R p r ((p - 1) * p ^ (1 * (r - 1)))
      (fun s ↦ p ^ (1 * (r - s))) (fun s ↦ p * p ^ (1 * (r - s - 1))) := by
  rw [diagCauchyLevel, cauchyLevelCanon]; congr 1
  · congr 1
    · exact sum_diag_stratum_eq R (fun _ h ↦ pSchurShape_eq_pSchurV0 R hp h)
        (by rw [card_stratumV0, unitOrder_def]; ring)
    · refine Finset.sum_congr rfl fun s hs ↦ sum_diag_stratum_eq R
        (fun _ h ↦ pSchurShape_eq_pSchurVs R hp (Finset.mem_Icc.mp hs).1 h)
        (by rw [card_stratumVs hp (Finset.mem_Icc.mp hs).1, one_mul])
  · refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_Icc] at hs
    have hsr : s + 1 ≤ r := by omega
    exact sum_diag_stratum_eq R (fun _ h ↦ pSchurShape_eq_pSchurWs R hp hs.1 hsr h) (by
      rw [card_stratumWs hp hs.1 hsr]; let d := r - s - 1; have hexp : r - s = d + 1 := by omega
      change p ^ (r - s) = p * p ^ (1 * d); rw [hexp, pow_succ, one_mul]; ring)

/-- **Theorem 4.11a — Paired-Stratum Lacunary Cauchy Identity** (`Paper2rsl.tex`, lines
785–820). -/
theorem lacunary_cauchy_paired_strata (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {p : ℕ} (hp : 3 ≤ p) :
    Summable (fun r : {r : ℕ // 1 ≤ r} ↦ pairedCauchyLevel R p r.1) ∧
    (∑' r : {r : ℕ // 1 ≤ r}, pairedCauchyLevel R p r.1) = pairedCauchyRHS R p := by
  have h0 := lacunary_stratumV0_gen R hp ((p - 1) ^ 2) 2
  have hv := lacunary_stratumVs_gen R hp 2
  have hw := lacunary_stratumWs_gen R hp (p ^ 2) 2
  rw [show (fun r : {r : ℕ // 1 ≤ r} ↦ pairedCauchyLevel R p r.1) = fun r ↦
    v0LevelTerm R p ((p - 1) ^ 2) 2 r.1 + vsLevelSum R p 2 r.1 + wsLevelSum R p (p ^ 2) 2 r.1 from
    funext fun _ ↦ pairedCauchyLevel_eq R hp]
  refine ⟨(h0.1.add hv.1).add hw.1, ?_⟩
  rw [(h0.1.add hv.1).tsum_add hw.1, h0.1.tsum_add hv.1, h0.2.2, hv.2.2, hw.2.2]
  simp only [pairedCauchyRHS, lacunarySeriesSq_def, v0RHSTerm, vsRHSSum, wsRHSSum]

/-- **Theorem 4.11b — Single-Partition Diagonal Lacunary Cauchy Identity**. -/
theorem lacunary_cauchy_diagonal (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {p : ℕ} (hp : 3 ≤ p) :
    Summable (fun r : {r : ℕ // 1 ≤ r} ↦ diagCauchyLevel R p r.1) ∧
    (∑' r : {r : ℕ // 1 ≤ r}, diagCauchyLevel R p r.1) = diagCauchyRHS R p := by
  have h0 := lacunary_stratumV0_gen R hp (p - 1) 1
  have hv := lacunary_stratumVs_gen R hp 1
  have hw := lacunary_stratumWs_gen R hp p 1
  rw [show (fun r : {r : ℕ // 1 ≤ r} ↦ diagCauchyLevel R p r.1) =
    fun r ↦ v0LevelTerm R p (p - 1) 1 r.1 + vsLevelSum R p 1 r.1 + wsLevelSum R p p 1 r.1 from
    funext fun _ ↦ diagCauchyLevel_eq R hp]
  refine ⟨(h0.1.add hv.1).add hw.1, ?_⟩
  rw [(h0.1.add hv.1).tsum_add hw.1, h0.1.tsum_add hv.1, h0.2.2, hv.2.2, hw.2.2]
  simp only [diagCauchyRHS, lacunarySeriesLin_def, v0RHSTerm, vsRHSSum, wsRHSSum]

/-! ### Part 6: Genuine-Carrier Counterexamples in `MvPowerSeries` and on `ℝ` -/

private theorem coeff_pSchurShape_eq_zero_of_sum_ne (R : Type*) [CommSemiring R] {p q k : ℕ}
    {μ : YoungDiagram} {e : ℕ →₀ ℕ}
    (hne : (e.sum fun _ a ↦ a) ≠ (scaledBaseBlockSizes p q k).sum) :
    MvPowerSeries.coeff e (pSchurShape R p q k μ) = 0 := by
  rw [coeff_pSchurShape, pKostka_eq_zero_of_notMem, Nat.cast_zero]; rw [mem_pContentSet_iff]
  rintro ⟨T, rfl⟩; exact hne T.sum_pContent

private theorem coeff_level_bivar_single {p r M : ℕ} (hp : 3 ≤ p)
    (hVs : ∀ s ∈ Finset.Icc 1 r, M ≠ sizeVs p r s)
    (hWs : ∀ s ∈ Finset.Icc 1 (r - 1), M ≠ sizeWs p r s) (c₀ : ℕ) (cV cW : ℕ → ℕ) :
    MvPowerSeries.coeff (bivarFinsupp (Finsupp.single 0 M) (Finsupp.single 0 M))
      (cauchyLevelCanon ℤ p r c₀ cV cW) = if M = unitOrder p r then (c₀ : ℤ) else 0 := by
  classical
  have hz : ∀ (c q k : ℕ) (μ : YoungDiagram), M ≠ (scaledBaseBlockSizes p q k).sum →
      MvPowerSeries.coeff (bivarFinsupp (Finsupp.single 0 M) (Finsupp.single 0 M))
        (((c : ℕ) : ℤ) • (embedX ℤ (pSchurShape ℤ p q k μ) *
          embedY ℤ (pSchurShape ℤ p q k μ))) = 0 := fun c q k μ hne ↦ by
    rw [map_zsmul, coeff_embedX_mul_embedY, projX_bivarFinsupp,
      coeff_pSchurShape_eq_zero_of_sum_ne ℤ (by rw [Finsupp.sum_single_index rfl]; exact hne),
      zero_mul, smul_zero]
  rw [cauchyLevelCanon, map_add, map_add, map_sum, map_sum,
    Finset.sum_eq_zero fun s hs ↦ by
      rw [pSchurVs_def]; exact hz _ _ _ _
        (by rw [sum_scaledBaseBlockSizes_vs (by omega) (Finset.mem_Icc.mp hs).1]; exact hVs s hs),
    Finset.sum_eq_zero fun s hs ↦ by
      rw [pSchurWs_def]; exact hz _ _ _ _
        (by rw [sum_scaledBaseBlockSizes_ws (by omega) (Finset.mem_Icc.mp hs).1]; exact hWs s hs),
    add_zero, add_zero]
  split_ifs with hM
  · subst hM; rw [MvPowerSeries.coeff_smul, coeff_embedX_mul_embedY, projX_bivarFinsupp,
      projY_bivarFinsupp, coeff_pSchurV0_single ℤ hp (by
        rw [sizeV0_def, unitOrder_def]; exact Nat.mul_pos (pow_pos (by omega) _) (by omega)) 0,
      mul_one, mul_one]
  · rw [pSchurV0_def]; exact hz _ _ _ _
      (by rw [sum_scaledBaseBlockSizes_v0, sizeV0_def]; exact hM)

private theorem coeff_tsum_level_bivar_single {p r₀ : ℕ} (hp : 3 ≤ p) (hr₀ : 1 ≤ r₀)
    (hVs : ∀ r : ℕ, ∀ s ∈ Finset.Icc 1 r, unitOrder p r₀ ≠ sizeVs p r s)
    (hWs : ∀ r : ℕ, ∀ s ∈ Finset.Icc 1 (r - 1), unitOrder p r₀ ≠ sizeWs p r s)
    {f : {r : ℕ // 1 ≤ r} → MvPowerSeries (ℕ ⊕ ℕ) ℤ} (hf : Summable f) (c₀ : ℕ → ℕ)
    (cV cW : ℕ → ℕ → ℕ)
    (hfeq : ∀ r : {r : ℕ // 1 ≤ r}, f r = cauchyLevelCanon ℤ p r.1 (c₀ r.1) (cV r.1) (cW r.1)) :
    MvPowerSeries.coeff
      (bivarFinsupp (Finsupp.single 0 (unitOrder p r₀)) (Finsupp.single 0 (unitOrder p r₀)))
      (∑' r : {r : ℕ // 1 ≤ r}, f r) = (c₀ r₀ : ℤ) := by
  have huo_ne : ∀ r : {r : ℕ // 1 ≤ r}, r ≠ ⟨r₀, hr₀⟩ → unitOrder p r₀ ≠ unitOrder p r.1 := by
    intro r hr h; rw [unitOrder_def, unitOrder_def] at h
    have hpow := Nat.pow_right_injective (by omega : 2 ≤ p)
      (Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) h)
    exact hr (Subtype.ext (by have := r.2; dsimp at hpow ⊢; omega))
  refine (MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp hf.hasSum _).unique ?_
  convert hasSum_single (⟨r₀, hr₀⟩ : {r : ℕ // 1 ≤ r}) ?_ using 1
  · rw [hfeq, coeff_level_bivar_single hp (hVs r₀) (hWs r₀)]; simp
  · intro r hr; rw [hfeq, coeff_level_bivar_single hp (hVs r.1) (hWs r.1),
      ite_eq_right_iff.mpr fun h ↦ (huo_ne r hr h).elim]

private theorem coeff_pairedCauchyRHS_bivar_single {p r₀ : ℕ} (hp : 3 ≤ p) (hr₀ : 1 ≤ r₀)
    (hVs : ∀ r : ℕ, ∀ s ∈ Finset.Icc 1 r, unitOrder p r₀ ≠ sizeVs p r s)
    (hWs : ∀ r : ℕ, ∀ s ∈ Finset.Icc 1 (r - 1), unitOrder p r₀ ≠ sizeWs p r s) :
    MvPowerSeries.coeff
      (bivarFinsupp (Finsupp.single 0 (unitOrder p r₀)) (Finsupp.single 0 (unitOrder p r₀)))
      (pairedCauchyRHS ℤ p) = (((p - 1) ^ 2 * p ^ (2 * (r₀ - 1)) : ℕ) : ℤ) := by
  rw [← (lacunary_cauchy_paired_strata ℤ hp).2]
  exact coeff_tsum_level_bivar_single hp hr₀ hVs hWs (lacunary_cauchy_paired_strata ℤ hp).1
    (fun r ↦ (p - 1) ^ 2 * p ^ (2 * (r - 1))) (fun r s ↦ p ^ (2 * (r - s)))
    (fun r s ↦ p ^ 2 * p ^ (2 * (r - s - 1))) (fun _ ↦ pairedCauchyLevel_eq ℤ hp)

/-- **Counterexample 1a (`MvPowerSeries (ℕ ⊕ ℕ) ℤ`)**: for every $p \ge 3$, the single-partition
diagonal Lacunary Cauchy LHS does not equal `pairedCauchyRHS ℤ p`. -/
theorem lacunary_cauchy_diagonal_ne_printed_rhs {p : ℕ} (hp : 3 ≤ p) :
    (∑' r : {r : ℕ // 1 ≤ r}, diagCauchyLevel ℤ p r.1) ≠ pairedCauchyRHS ℤ p := by
  intro heq; have huo1 : unitOrder p 1 = p - 1 := by simp [unitOrder_def]
  have hVs : ∀ r : ℕ, ∀ s ∈ Finset.Icc 1 r, unitOrder p 1 ≠ sizeVs p r s := fun r s hs ↦ by
    rw [Finset.mem_Icc] at hs; rw [huo1, sizeVs_def]
    have : 2 * p + 2 * s < 2 * s * p + 3 := by nlinarith
    have := Nat.le_mul_of_pos_left (2 * s * p - (2 * s + 1)) (pow_pos (by omega : 0 < p) (r - s))
    omega
  have hWs : ∀ r : ℕ, ∀ s ∈ Finset.Icc 1 (r - 1), unitOrder p 1 ≠ sizeWs p r s := fun r s hs ↦ by
    rw [Finset.mem_Icc] at hs; rw [huo1, sizeWs_def]
    have : 3 * p + 2 * s < (2 * s + 1) * p + 3 := by nlinarith
    have := Nat.le_mul_of_pos_left ((2 * s + 1) * p - 2 * (s + 1))
      (pow_pos (by omega : 0 < p) (r - s - 1))
    omega
  have hlhs := coeff_tsum_level_bivar_single hp le_rfl hVs hWs (lacunary_cauchy_diagonal ℤ hp).1
    (fun r ↦ (p - 1) * p ^ (1 * (r - 1))) (fun r s ↦ p ^ (1 * (r - s)))
    (fun r s ↦ p * p ^ (1 * (r - s - 1))) (fun _ ↦ diagCauchyLevel_eq ℤ hp)
  have hval := ((coeff_pairedCauchyRHS_bivar_single hp le_rfl hVs hWs).symm.trans
    (congrArg (MvPowerSeries.coeff _) heq.symm)).trans hlhs
  simp only [Nat.sub_self, mul_zero, pow_zero, mul_one] at hval
  have : (2 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
  push_cast at hval; nlinarith

/-- Level-$r$ single-partition diagonal sum counting `stratumW0` separately alongside
`stratumV0`. -/
noncomputable def diagCauchyLevelDoubleV0 (R : Type*) [CommRing R] (p r : ℕ) :
    MvPowerSeries (ℕ ⊕ ℕ) R := diagCauchyLevel R p r + ∑ μ ∈ stratumW0 p r,
      embedX R (pSchurShape R p (p ^ (r - 1)) 1 μ) * embedY R (pSchurShape R p (p ^ (r - 1)) 1 μ)

private theorem stratumW0_sum_eq (R : Type*) [CommRing R] {p r : ℕ} (hp : 3 ≤ p) :
    (∑ μ ∈ stratumW0 p r, embedX R (pSchurShape R p (p ^ (r - 1)) 1 μ) *
      embedY R (pSchurShape R p (p ^ (r - 1)) 1 μ)) = v0LevelTerm R p (p - 1) 1 r := by
  rw [stratumW0_eq_stratumV0, v0LevelTerm]
  exact sum_diag_stratum_eq R (fun _ h ↦ pSchurShape_eq_pSchurV0 R hp h)
    (by rw [card_stratumV0, unitOrder_def]; ring)

private theorem diagCauchyLevelDoubleV0_eq (R : Type*) [CommRing R] {p r : ℕ} (hp : 3 ≤ p) :
    diagCauchyLevelDoubleV0 R p r = cauchyLevelCanon R p r (2 * ((p - 1) * p ^ (1 * (r - 1))))
      (fun s ↦ p ^ (1 * (r - s))) (fun s ↦ p * p ^ (1 * (r - s - 1))) := by
  rw [diagCauchyLevelDoubleV0, stratumW0_sum_eq R hp, diagCauchyLevel_eq R hp, cauchyLevelCanon,
    cauchyLevelCanon, v0LevelTerm, show ∀ x y z : MvPowerSeries (ℕ ⊕ ℕ) R,
      x + y + z + x = (x + x) + y + z from fun _ _ _ ↦ by abel,
    ← add_smul, ← Nat.cast_add, ← two_mul]

/-- **Counterexample 1b (`MvPowerSeries (ℕ ⊕ ℕ) ℤ`)**: for every odd $p \ge 3$, even counting
$W^r_0$ separately alongside $V^r_0$ does not equal `pairedCauchyRHS ℤ p`. -/
theorem lacunary_cauchy_diagonal_doubleV0_ne_printed_rhs {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) :
    Summable (fun r : {r : ℕ // 1 ≤ r} ↦ diagCauchyLevelDoubleV0 ℤ p r.1) ∧
    (∑' r : {r : ℕ // 1 ≤ r}, diagCauchyLevelDoubleV0 ℤ p r.1) ≠ pairedCauchyRHS ℤ p := by
  have hsum_dbl : Summable (fun r : {r : ℕ // 1 ≤ r} ↦ diagCauchyLevelDoubleV0 ℤ p r.1) :=
    (lacunary_cauchy_diagonal ℤ hp).1.add
      (((lacunary_stratumV0_gen ℤ hp (p - 1) 1).1).congr fun _ ↦ (stratumW0_sum_eq ℤ hp).symm)
  refine ⟨hsum_dbl, fun heq ↦ ?_⟩
  have hev : Even (unitOrder p 2) := by simpa [sizeV0_def] using even_sizeV0 (r := 2) hodd
  have hVs : ∀ r : ℕ, ∀ s ∈ Finset.Icc 1 r, unitOrder p 2 ≠ sizeVs p r s := fun r s hs h ↦ by
    rcases hev with ⟨a, ha⟩; rcases odd_sizeVs hodd hp (Finset.mem_Icc.mp hs).1 with ⟨b, hb⟩
    have := (h ▸ ha).symm.trans hb; omega
  have hWs : ∀ r : ℕ, ∀ s ∈ Finset.Icc 1 (r - 1), unitOrder p 2 ≠ sizeWs p r s :=
    fun r s hs h ↦ by
      rcases hev with ⟨a, ha⟩; rcases odd_sizeWs hodd hp (Finset.mem_Icc.mp hs).1 with ⟨b, hb⟩
      have := (h ▸ ha).symm.trans hb; omega
  have hlhs := coeff_tsum_level_bivar_single hp (by omega) hVs hWs hsum_dbl
    (fun r ↦ 2 * ((p - 1) * p ^ (1 * (r - 1)))) (fun r s ↦ p ^ (1 * (r - s)))
    (fun r s ↦ p * p ^ (1 * (r - s - 1))) (fun _ ↦ diagCauchyLevelDoubleV0_eq ℤ hp)
  have hval := ((coeff_pairedCauchyRHS_bivar_single hp (by omega) hVs hWs).symm.trans
    (congrArg (MvPowerSeries.coeff _) heq.symm)).trans hlhs
  have hp1 : (2 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
  have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  simp only [show 2 - 1 = 1 from rfl, mul_one, pow_one] at hval; push_cast at hval
  have : (6 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) * (p : ℤ) := by nlinarith
  have : (((p - 1 : ℕ) : ℤ) * (p : ℤ)) ^ 2 = ((p - 1 : ℕ) : ℤ) ^ 2 * (p : ℤ) ^ 2 := by ring
  nlinarith

/-- Analytic evaluation of $x^\alpha$ at $x = (t, 0, 0, \dots) \in \mathbb{R}^\mathbb{N}$. -/
noncomputable def evalFirstVarMonomial (t : ℝ) (α : ℕ →₀ ℕ) : ℝ :=
  α.prod fun i e ↦ (if i = 0 then t else 0) ^ e
/-- Analytic evaluation of $\mathcal{S}_\mu(x)$ at $x = (t, 0, 0, \dots)$. -/
noncomputable def evalFirstVarPSchurShape (t : ℝ) (p q k : ℕ) (μ : YoungDiagram) : ℝ :=
  ∑' T : SSYTp p q k μ, evalFirstVarMonomial t T.pContent
/-- Analytic evaluation of $g(z) = \sum_{n \ge 0} p^{2n} z^{p^n}$ on `ℝ`. -/
noncomputable def evalLacunarySqReal (p : ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, (p : ℝ) ^ (2 * n) * z ^ (p ^ n)

/-- Analytic evaluation of the level-$r$ diagonal Cauchy sum at
$(t_x, 0, \dots), (t_y, 0, \dots)$. -/
noncomputable def evalDiagCauchyLevelReal (p r : ℕ) (tx ty : ℝ) : ℝ :=
  (∑ μ ∈ stratumV0 p r, evalFirstVarPSchurShape tx p (p ^ (r - 1)) 1 μ *
    evalFirstVarPSchurShape ty p (p ^ (r - 1)) 1 μ) +
  (∑ s ∈ Finset.Icc 1 r, ∑ μ ∈ stratumVs p r s,
    evalFirstVarPSchurShape tx p (p ^ (r - s)) (2 * s) μ *
      evalFirstVarPSchurShape ty p (p ^ (r - s)) (2 * s) μ) +
  (∑ s ∈ Finset.Icc 1 (r - 1), ∑ μ ∈ stratumWs p r s,
    evalFirstVarPSchurShape tx p (p ^ (r - s - 1)) (2 * s + 1) μ *
      evalFirstVarPSchurShape ty p (p ^ (r - s - 1)) (2 * s + 1) μ)

/-- Analytic evaluation of the printed Theorem 4.11 RHS at
$(t_x, 0, \dots), (t_y, 0, \dots)$. -/
noncomputable def evalPrintedCauchyRHSReal (p : ℕ) (tx ty : ℝ) : ℝ :=
  ((p - 1 : ℕ) : ℝ) ^ 2 * (∑' ij : ℕ × ℕ, evalLacunarySqReal p
    ((if ij.1 = 0 then tx else 0) ^ (p - 1) * (if ij.2 = 0 then ty else 0) ^ (p - 1))) +
  (∑' s : {s : ℕ // 1 ≤ s}, ∑' αβ : pContentSetVs p s.1 s.1 × pContentSetVs p s.1 s.1,
    (pKostkaVs p s.1 s.1 αβ.1.1 * pKostkaVs p s.1 s.1 αβ.2.1 : ℝ) *
      evalLacunarySqReal p (evalFirstVarMonomial tx αβ.1.1 * evalFirstVarMonomial ty αβ.2.1)) +
  (p : ℝ) ^ 2 * (∑' s : {s : ℕ // 1 ≤ s},
    ∑' γδ : pContentSetWs p (s.1 + 1) s.1 × pContentSetWs p (s.1 + 1) s.1,
      (pKostkaWs p (s.1 + 1) s.1 γδ.1.1 * pKostkaWs p (s.1 + 1) s.1 γδ.2.1 : ℝ) *
        evalLacunarySqReal p (evalFirstVarMonomial tx γδ.1.1 * evalFirstVarMonomial ty γδ.2.1))

private theorem evalFirstVarMonomial_single_zero (t : ℝ) (M : ℕ) :
    evalFirstVarMonomial t (Finsupp.single 0 M) = t ^ M := by
  rw [evalFirstVarMonomial, Finsupp.prod_single_index] <;> simp

private theorem evalFirstVarMonomial_eq_zero_of_ne {t : ℝ} {α : ℕ →₀ ℕ} {i : ℕ}
    (hi : i ∈ α.support) (hne : i ≠ 0) : evalFirstVarMonomial t α = 0 :=
  Finset.prod_eq_zero hi (by simp [hne, zero_pow (Finsupp.mem_support_iff.mp hi)])

private theorem unique_zero_ssytp {p q k : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q) (hk : 1 ≤ k)
    {μ : YoungDiagram}
    (hreal : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ) :
    ∃ T₀ : SSYTp p q k μ, T₀.pContent = Finsupp.single 0 (scaledBaseBlockSizes p q k).sum ∧
      ∀ T : SSYTp p q k μ, T ≠ T₀ → ∃ v ∈ T.pContent.support, v ≠ 0 := by
  classical
  have h0eq : ∀ T : SSYTp p q k μ, (∀ v ∈ T.pContent.support, v = 0) →
      T.pContent = Finsupp.single 0 (scaledBaseBlockSizes p q k).sum := fun T hall ↦ by
    have hsing : T.pContent = Finsupp.single 0 (T.pContent 0) := Finsupp.ext fun v ↦ by
      by_cases hv : v = 0
      · subst hv; simp
      · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ (hv h.symm).elim]
        exact Finsupp.notMem_support_iff.mp fun h ↦ hv (hall v h)
    have hsum := T.sum_pContent
    rw [hsing, Finsupp.sum_single_index rfl] at hsum; rwa [hsum] at hsing
  let c₀ : Composition k := Composition.single k (by omega)
  have hc₀ : c₀.length = 1 := Composition.single_length (by omega)
  have hsub : Subsingleton (Fin c₀.length) :=
    ⟨fun a b ↦ Fin.ext (by have := a.2; have := b.2; omega)⟩
  let T₀ : SSYTp p q k μ := ⟨c₀, ⟨⟨fun _ ↦ 0, fun a b _ ↦ @Subsingleton.elim _ hsub a b⟩,
    fun {a b} ↦ by have hab := @Subsingleton.elim _ hsub a b; subst hab; simp⟩, hreal c₀⟩
  have hT₀ : T₀.pContent = Finsupp.single 0 (scaledBaseBlockSizes p q k).sum :=
    h0eq T₀ fun v hv ↦ by
      rw [SSYTp.support_pContent, Finset.mem_map] at hv; rcases hv with ⟨_, _, rfl⟩; rfl
  refine ⟨T₀, hT₀, fun T hne ↦ ?_⟩; by_contra! hall
  exact hne (ssytp_pContent_injective hp hq ((h0eq T hall).trans hT₀.symm))

private theorem evalFirstVarPSchurShape_eq {p q k : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q) (hk : 1 ≤ k)
    {μ : YoungDiagram} (hreal : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ)
    (t : ℝ) : evalFirstVarPSchurShape t p q k μ = t ^ (scaledBaseBlockSizes p q k).sum := by
  obtain ⟨T₀, hpc, hother⟩ := unique_zero_ssytp hp hq hk hreal
  refine HasSum.tsum_eq ?_; convert hasSum_single T₀ fun T hne ↦ ?_ using 1
  · rw [hpc, evalFirstVarMonomial_single_zero]
  · obtain ⟨v, hv, hv0⟩ := hother T hne; exact evalFirstVarMonomial_eq_zero_of_ne hv hv0

private theorem evalLacunarySqReal_three_zero : evalLacunarySqReal 3 0 = 0 := by
  simp [evalLacunarySqReal, zero_pow (pow_ne_zero _ (by norm_num : 3 ≠ 0))]

private theorem evalLacunarySqReal_three_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 4) :
    0 ≤ evalLacunarySqReal 3 z ∧ evalLacunarySqReal 3 z ≤ (16 / 7) * z := by
  refine ⟨tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (pow_nonneg hz0 _), ?_⟩
  have hterm : ∀ n : ℕ, (3 : ℝ) ^ (2 * n) * z ^ (3 ^ n) ≤ z * (9 / 16 : ℝ) ^ n := fun n ↦ by
    have hpow_ge : 2 * n + 1 ≤ 3 ^ n := Nat.recOn n (by simp) fun m ih ↦
      (by omega : 2 * (m + 1) + 1 ≤ 3 * (2 * m + 1)).trans
        ((Nat.mul_le_mul_left 3 ih).trans_eq (pow_succ' 3 m).symm)
    have hz_pow : z ^ (3 ^ n) ≤ z * (1 / 16 : ℝ) ^ n :=
      (pow_le_pow_of_le_one hz0 (by linarith) hpow_ge).trans <| by
        rw [pow_succ', pow_mul]
        exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hz0 hz 2) n) hz0).trans_eq
          (by norm_num)
    rw [show (3 : ℝ) ^ (2 * n) = (9 : ℝ) ^ n by rw [pow_mul]; norm_num]
    exact (mul_le_mul_of_nonneg_left hz_pow (by positivity)).trans_eq
      (by rw [← mul_assoc, mul_comm ((9 : ℝ) ^ n), mul_assoc, ← mul_pow]; norm_num)
  exact ((summable_lacunarySeriesSq_real (p := 3) (by norm_num)
    (by rw [abs_of_nonneg hz0]; linarith)).tsum_le_tsum hterm
    ((summable_geometric_of_lt_one (r := (9 / 16 : ℝ)) (by norm_num)
      (by norm_num)).mul_left z)).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring)

private theorem hasSum_evalContentPair_three {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) {μ : YoungDiagram}
    (hreal : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes 3 q c) μ)
    {Q₀ : Set (ℕ →₀ ℕ)} (hQ : ∀ e, e ∈ Q₀ ↔ e ∈ pContentSet 3 q k μ)
    {K₀ : (ℕ →₀ ℕ) → ℕ} (hK : ∀ e, pKostka 3 q k μ e = K₀ e) :
    HasSum (fun αβ : Q₀ × Q₀ ↦ (K₀ αβ.1.1 * K₀ αβ.2.1 : ℝ) * evalLacunarySqReal 3
      (evalFirstVarMonomial (1 / 2) αβ.1.1 * evalFirstVarMonomial (1 / 2) αβ.2.1))
      (evalLacunarySqReal 3 ((1 / 4 : ℝ) ^ (scaledBaseBlockSizes 3 q k).sum)) := by
  classical
  obtain ⟨T₀, hpc, hother⟩ := unique_zero_ssytp (by norm_num) hq hk hreal
  have hmemP : T₀.pContent ∈ pContentSet 3 q k μ := mem_pContentSet_iff.mpr ⟨T₀, rfl⟩
  have hmem₀ : T₀.pContent ∈ Q₀ := (hQ _).mpr hmemP
  have hvan : ∀ u : Q₀, u ≠ ⟨T₀.pContent, hmem₀⟩ → evalFirstVarMonomial (1 / 2) u.1 = 0 :=
    fun u hu ↦ by
      rcases mem_pContentSet_iff.mp ((hQ u.1).mp u.2) with ⟨T, hT⟩
      obtain ⟨v, hv, hv0⟩ := hother T fun heq ↦ hu (Subtype.ext (hT.symm.trans (heq ▸ rfl)))
      exact hT ▸ evalFirstVarMonomial_eq_zero_of_ne hv hv0
  convert hasSum_single ((⟨T₀.pContent, hmem₀⟩, ⟨T₀.pContent, hmem₀⟩) : Q₀ × Q₀) ?_ using 1
  · dsimp only; rw [show K₀ T₀.pContent = 1 from (hK _).symm.trans
      (pKostka_eq_one_of_mem (by norm_num) hq hmemP), hpc, evalFirstVarMonomial_single_zero,
      ← mul_pow]; norm_num
  · intro αβ hne
    have hz0 : evalFirstVarMonomial (1 / 2) αβ.1.1 * evalFirstVarMonomial (1 / 2) αβ.2.1 = 0 := by
      by_cases h1 : αβ.1 = ⟨T₀.pContent, hmem₀⟩
      · rw [hvan αβ.2 fun h2 ↦ hne (Prod.ext h1 h2), mul_zero]
      · rw [hvan αβ.1 h1, zero_mul]
    rw [hz0, evalLacunarySqReal_three_zero, mul_zero]

private theorem summable_tsum_evalContentPair_three (Q₀ : ℕ → Set (ℕ →₀ ℕ))
    (K₀ : ℕ → (ℕ →₀ ℕ) → ℕ) (sz : ℕ → ℕ) (hsz : ∀ s, 1 ≤ s → s ≤ sz s)
    (hhas : ∀ s : {s : ℕ // 1 ≤ s}, HasSum (fun αβ : Q₀ s.1 × Q₀ s.1 ↦
      (K₀ s.1 αβ.1.1 * K₀ s.1 αβ.2.1 : ℝ) * evalLacunarySqReal 3
        (evalFirstVarMonomial (1 / 2) αβ.1.1 * evalFirstVarMonomial (1 / 2) αβ.2.1))
      (evalLacunarySqReal 3 ((1 / 4 : ℝ) ^ (sz s.1)))) :
    Summable (fun s : {s : ℕ // 1 ≤ s} ↦ ∑' αβ : Q₀ s.1 × Q₀ s.1,
      (K₀ s.1 αβ.1.1 * K₀ s.1 αβ.2.1 : ℝ) * evalLacunarySqReal 3
        (evalFirstVarMonomial (1 / 2) αβ.1.1 * evalFirstVarMonomial (1 / 2) αβ.2.1)) ∧
    0 ≤ ∑' s : {s : ℕ // 1 ≤ s}, ∑' αβ : Q₀ s.1 × Q₀ s.1,
      (K₀ s.1 αβ.1.1 * K₀ s.1 αβ.2.1 : ℝ) * evalLacunarySqReal 3
        (evalFirstVarMonomial (1 / 2) αβ.1.1 * evalFirstVarMonomial (1 / 2) αβ.2.1) := by
  have hgeom : Summable (fun s : {s : ℕ // 1 ≤ s} ↦ (16 / 7 : ℝ) * (1 / 4 : ℝ) ^ s.1) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      Subtype.val_injective).mul_left _
  have hbd : ∀ s : {s : ℕ // 1 ≤ s}, 0 ≤ evalLacunarySqReal 3 ((1 / 4 : ℝ) ^ (sz s.1)) ∧
      evalLacunarySqReal 3 ((1 / 4 : ℝ) ^ (sz s.1)) ≤ (16 / 7 : ℝ) * (1 / 4 : ℝ) ^ s.1 :=
    fun s ↦ by
      have hz_le : (1 / 4 : ℝ) ^ (sz s.1) ≤ (1 / 4 : ℝ) ^ s.1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (hsz s.1 s.2)
      have hb := evalLacunarySqReal_three_bounds (by positivity) (hz_le.trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) s.2).trans_eq (pow_one _)))
      exact ⟨hb.1, hb.2.trans (mul_le_mul_of_nonneg_left hz_le (by norm_num))⟩
  exact ⟨Summable.of_nonneg_of_le (fun s ↦ by rw [(hhas s).tsum_eq]; exact (hbd s).1)
    (fun s ↦ by rw [(hhas s).tsum_eq]; exact (hbd s).2) hgeom,
    tsum_nonneg fun s ↦ by rw [(hhas s).tsum_eq]; exact (hbd s).1⟩

/-- Explicit `Summable` guard for all three infinite series in
`evalPrintedCauchyRHSReal 3 (1 / 2) (1 / 2)`, plus lower bound `1 / 4 ≤ RHS`. -/
theorem summable_evalPrintedCauchyRHSReal_three :
    Summable (fun ij : ℕ × ℕ ↦ evalLacunarySqReal 3
      ((if ij.1 = 0 then (1 / 2 : ℝ) else 0) ^ 2 * (if ij.2 = 0 then (1 / 2 : ℝ) else 0) ^ 2)) ∧
    Summable (fun s : {s : ℕ // 1 ≤ s} ↦
      ∑' αβ : pContentSetVs 3 s.1 s.1 × pContentSetVs 3 s.1 s.1,
        (pKostkaVs 3 s.1 s.1 αβ.1.1 * pKostkaVs 3 s.1 s.1 αβ.2.1 : ℝ) * evalLacunarySqReal 3
          (evalFirstVarMonomial (1 / 2) αβ.1.1 * evalFirstVarMonomial (1 / 2) αβ.2.1)) ∧
    Summable (fun s : {s : ℕ // 1 ≤ s} ↦
      ∑' γδ : pContentSetWs 3 (s.1 + 1) s.1 × pContentSetWs 3 (s.1 + 1) s.1,
        (pKostkaWs 3 (s.1 + 1) s.1 γδ.1.1 * pKostkaWs 3 (s.1 + 1) s.1 γδ.2.1 : ℝ) *
          evalLacunarySqReal 3
            (evalFirstVarMonomial (1 / 2) γδ.1.1 * evalFirstVarMonomial (1 / 2) γδ.2.1)) ∧
    (1 / 4 : ℝ) ≤ evalPrintedCauchyRHSReal 3 (1 / 2) (1 / 2) := by
  have h1_has : HasSum (fun ij : ℕ × ℕ ↦ evalLacunarySqReal 3
      ((if ij.1 = 0 then (1 / 2 : ℝ) else 0) ^ 2 * (if ij.2 = 0 then (1 / 2 : ℝ) else 0) ^ 2))
      (evalLacunarySqReal 3 (1 / 16)) := by
    convert hasSum_single ((0, 0) : ℕ × ℕ) ?_ using 1
    · norm_num
    · rintro ⟨i, j⟩ hij
      have h0 : (if i = 0 then (1 / 2 : ℝ) else 0) ^ 2 *
          (if j = 0 then (1 / 2 : ℝ) else 0) ^ 2 = 0 := by
        by_cases hi : i = 0
        · simp [show j ≠ 0 from fun hj ↦ hij (Prod.ext hi hj)]
        · simp [hi]
      rw [h0, evalLacunarySqReal_three_zero]
  have h2 := summable_tsum_evalContentPair_three (fun s ↦ pContentSetVs 3 s s)
    (fun s ↦ pKostkaVs 3 s s) (fun s ↦ sizeVs 3 s s) (fun _ hs ↦ s_le_sizeVs (by norm_num) hs)
    fun s ↦ by
      have hμ := mem_stratumVs_legMinVs (p := 3) (r := s.1) (by norm_num) s.2
      rw [← sum_scaledBaseBlockSizes_vs (by norm_num) s.2]
      exact hasSum_evalContentPair_three (Nat.one_le_pow _ _ (by norm_num))
        (by have := s.2; omega) (realizesHookShape_of_mem_stratumVs (by norm_num) s.2 hμ)
        (fun e ↦ by rw [pContentSet_eq_pContentSetVs (by norm_num) s.2 hμ])
        (fun e ↦ pKostka_eq_pKostkaVs (by norm_num) s.2 hμ e)
  have h3 := summable_tsum_evalContentPair_three (fun s ↦ pContentSetWs 3 (s + 1) s)
    (fun s ↦ pKostkaWs 3 (s + 1) s) (fun s ↦ sizeWs 3 (s + 1) s)
    (fun _ _ ↦ s_le_sizeWs (by norm_num)) fun s ↦ by
      have hμ := mem_stratumWs_legMinWs (p := 3) (r := s.1 + 1) (by norm_num) s.2 le_rfl
      rw [← sum_scaledBaseBlockSizes_ws (by norm_num) s.2]
      exact hasSum_evalContentPair_three (Nat.one_le_pow _ _ (by norm_num))
        (by have := s.2; omega) (realizesHookShape_of_mem_stratumWs (by norm_num) s.2 hμ)
        (fun e ↦ by rw [pContentSet_eq_pContentSetWs (by norm_num) s.2 le_rfl hμ])
        (fun e ↦ pKostka_eq_pKostkaWs (by norm_num) s.2 le_rfl hμ e)
  refine ⟨h1_has.summable, h2.1, h3.1, ?_⟩; rw [evalPrintedCauchyRHSReal, h1_has.tsum_eq]
  have hg_ge : (1 / 16 : ℝ) ≤ evalLacunarySqReal 3 (1 / 16) := by
    have hs := summable_lacunarySeriesSq_real (p := 3) (x := 1 / 16) (by norm_num) (by norm_num)
    simpa [evalLacunarySqReal] using hs.le_tsum 0 fun _ _ ↦ by positivity
  have h2_nn := h2.2; have h3_nn := h3.2; norm_num at *; linarith

/-- Explicit `Summable` guard and strict upper bound `< 1 / 4` for the converged real diagonal
Cauchy sum at $p = 3$ and $x = y = (1 / 2, 0, \dots)$. -/
theorem summable_evalDiagCauchyLevelReal_three :
    Summable (fun r : {r : ℕ // 1 ≤ r} ↦ evalDiagCauchyLevelReal 3 r.1 (1 / 2) (1 / 2)) ∧
    (∑' r : {r : ℕ // 1 ≤ r}, evalDiagCauchyLevelReal 3 r.1 (1 / 2) (1 / 2)) < 1 / 4 := by
  have hse : ∀ (S : Finset YoungDiagram) (q k sz : ℕ), 1 ≤ q → 1 ≤ k →
      (scaledBaseBlockSizes 3 q k).sum = sz →
      (∀ μ ∈ S, ∀ c : Composition k, RealizesHookShape (mergedBlockSizes 3 q c) μ) →
      (∑ μ ∈ S, evalFirstVarPSchurShape (1 / 2) 3 q k μ *
        evalFirstVarPSchurShape (1 / 2) 3 q k μ) = (S.card : ℝ) * (1 / 4 : ℝ) ^ sz := by
    intro S q k sz hq hk hsz hreal
    rw [Finset.sum_congr rfl fun μ hμ ↦ by
        rw [evalFirstVarPSchurShape_eq (by norm_num) hq hk (hreal μ hμ), hsz, ← mul_pow],
      Finset.sum_const, nsmul_eq_mul]; norm_num
  have hlevel : ∀ r : ℕ, 1 ≤ r → evalDiagCauchyLevelReal 3 r (1 / 2) (1 / 2) =
      (2 * 3 ^ (r - 1) : ℝ) * (1 / 4 : ℝ) ^ (sizeV0 3 r) +
      (∑ s ∈ Finset.Icc 1 r, (3 ^ (r - s) : ℝ) * (1 / 4 : ℝ) ^ (sizeVs 3 r s)) +
      (∑ s ∈ Finset.Icc 1 (r - 1), (3 ^ (r - s) : ℝ) * (1 / 4 : ℝ) ^ (sizeWs 3 r s)) := by
    intro r _; rw [evalDiagCauchyLevelReal]; congr 1
    · congr 1
      · rw [hse _ _ _ (sizeV0 3 r) (Nat.one_le_pow _ _ (by norm_num)) le_rfl
          (sum_scaledBaseBlockSizes_v0 3 r) fun μ hμ c ↦ by
            rcases mem_stratumV0_iff.mp hμ with ⟨i, hi, rfl⟩
            have hsum := sum_scaledBaseBlockSizes_v0 3 r; rw [← hsum] at hi ⊢
            exact realizesHookShape_mergedBlockSizes (by norm_num)
              (Nat.one_le_pow _ _ (by norm_num)) le_rfl c hi,
          card_stratumV0, unitOrder_def]; push_cast; norm_num; ring
      · refine Finset.sum_congr rfl fun s hs ↦ ?_; have hs1 := (Finset.mem_Icc.mp hs).1
        rw [hse _ _ _ (sizeVs 3 r s) (Nat.one_le_pow _ _ (by norm_num)) (by omega)
          (sum_scaledBaseBlockSizes_vs (by norm_num) hs1)
          (fun _ hμ ↦ realizesHookShape_of_mem_stratumVs (by norm_num) hs1 hμ),
          card_stratumVs (by norm_num) hs1]; push_cast; norm_num
    · refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_Icc] at hs
      have hsr : s + 1 ≤ r := by omega
      rw [hse _ _ _ (sizeWs 3 r s) (Nat.one_le_pow _ _ (by norm_num)) (by omega)
        (sum_scaledBaseBlockSizes_ws (by norm_num) hs.1)
        (fun _ hμ ↦ realizesHookShape_of_mem_stratumWs (by norm_num) hs.1 hμ),
        card_stratumWs (by norm_num) hs.1 hsr]; push_cast; norm_num
  have hr1 : evalDiagCauchyLevelReal 3 1 (1 / 2) (1 / 2) = 9 / 64 := by
    rw [hlevel 1 le_rfl]; simp [sizeV0_def, unitOrder_def, sizeVs_def]; norm_num
  have h3m : ∀ m : ℕ, 4 * m + 5 ≤ 3 ^ (m + 1) * 2 := fun m ↦ Nat.recOn m (by norm_num) fun d ih ↦
    (by omega : 4 * (d + 1) + 5 ≤ 3 * (4 * d + 5)).trans
      ((Nat.mul_le_mul_left 3 ih).trans_eq (by rw [pow_succ' 3 (d + 1), mul_assoc]))
  have hge2 : ∀ r : ℕ, 2 ≤ r →
      evalDiagCauchyLevelReal 3 r (1 / 2) (1 / 2) ≤ 192 * (3 / 128 : ℝ) ^ r := fun r hr ↦ by
    rw [hlevel r (by omega)]
    have hpow_le : ∀ N : ℕ, 4 * r - 3 ≤ N → (1 / 4 : ℝ) ^ N ≤ 64 * (1 / 256 : ℝ) ^ r := by
      intro N hN; refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN).trans_eq ?_
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      rw [show 4 * (m + 2) - 3 = 4 * m + 5 by omega, pow_add, pow_mul, pow_add]; norm_num; ring
    have hv0_sz : 4 * r - 3 ≤ sizeV0 3 r := by
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      rw [sizeV0_def, unitOrder_def, show m + 2 - 1 = m + 1 by omega]; have := h3m m; omega
    have hvs_sz : ∀ s ∈ Finset.Icc 1 r, 4 * r - 3 ≤ sizeVs 3 r s := fun s hs ↦ by
      rw [Finset.mem_Icc] at hs
      have hge : sizeVs 3 r r ≤ sizeVs 3 r s := (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ le_rfl)
        fun hlt ↦ le_of_lt (sizeVs_strictAntiOn (by norm_num) hs.1 hlt le_rfl)
      have hrr : sizeVs 3 r r = 4 * r - 1 := by
        rw [sizeVs_def, Nat.sub_self, pow_zero, one_mul]; omega
      omega
    have hws_sz : ∀ s ∈ Finset.Icc 1 (r - 1), 4 * r - 3 ≤ sizeWs 3 r s := fun s hs ↦ by
      rw [Finset.mem_Icc] at hs
      have hge : sizeWs 3 r (r - 1) ≤ sizeWs 3 r s :=
        (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ le_rfl)
          fun hlt ↦ le_of_lt (sizeWs_strictAntiOn (by norm_num) hs.1 hlt (by omega))
      have hrr : sizeWs 3 r (r - 1) = 4 * r - 3 := by
        rw [sizeWs_def, show r - (r - 1) - 1 = 0 by omega, pow_zero, one_mul]; omega
      omega
    have hc6 : (r : ℝ) * (3 : ℝ) ^ r ≤ (6 : ℝ) ^ r := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2)) : (r : ℝ) ≤ (2 : ℝ) ^ r)
      (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
    have h23 : (2 * 3 ^ (r - 1) : ℝ) ≤ (6 : ℝ) ^ r := by
      have hnat : 2 * 3 ^ (r - 1) ≤ (2 * 3) ^ r :=
        (Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ r))
          (Nat.pow_le_pow_right (by omega) (Nat.sub_le r 1))).trans_eq (mul_pow 2 3 r).symm
      exact_mod_cast hnat.trans_eq (by norm_num)
    have hb1 : (2 * 3 ^ (r - 1) : ℝ) * (1 / 4 : ℝ) ^ (sizeV0 3 r) ≤
        (6 : ℝ) ^ r * (64 * (1 / 256 : ℝ) ^ r) :=
      mul_le_mul h23 (hpow_le _ hv0_sz) (by positivity) (by positivity)
    have hIcc : ∀ (B : ℕ) (sz : ℕ → ℕ), B ≤ r → (∀ s ∈ Finset.Icc 1 B, 4 * r - 3 ≤ sz s) →
        (∑ s ∈ Finset.Icc 1 B, (3 ^ (r - s) : ℝ) * (1 / 4 : ℝ) ^ (sz s)) ≤
          (6 : ℝ) ^ r * (64 * (1 / 256 : ℝ) ^ r) := fun B sz hBr hsz ↦ by
      have hsum_le : (∑ s ∈ Finset.Icc 1 B, (3 ^ (r - s) : ℝ) * (1 / 4 : ℝ) ^ (sz s)) ≤
          ∑ _s ∈ Finset.Icc 1 B, (3 : ℝ) ^ r * (64 * (1 / 256 : ℝ) ^ r) :=
        Finset.sum_le_sum fun s hs ↦ mul_le_mul
          (by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 3) (Nat.sub_le r s))
          (hpow_le _ (hsz s hs)) (by positivity) (by positivity)
      refine hsum_le.trans ?_
      rw [show (∑ _s ∈ Finset.Icc 1 B, (3 : ℝ) ^ r * (64 * (1 / 256 : ℝ) ^ r)) =
        ((B : ℝ) * (3 : ℝ) ^ r) * (64 * (1 / 256 : ℝ) ^ r) by simp [Nat.card_Icc, mul_assoc]]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
        (by exact_mod_cast hBr : (B : ℝ) ≤ r) (by positivity)).trans hc6) (by positivity)
    have hb2 := hIcc r (sizeVs 3 r) le_rfl hvs_sz
    have hb3 := hIcc (r - 1) (sizeWs 3 r) (Nat.sub_le r 1) hws_sz
    have hcomb : 3 * ((6 : ℝ) ^ r * (64 * (1 / 256 : ℝ) ^ r)) = 192 * (3 / 128 : ℝ) ^ r := by
      rw [show 3 * ((6 : ℝ) ^ r * (64 * (1 / 256 : ℝ) ^ r)) =
        192 * ((6 : ℝ) * (1 / 256)) ^ r by rw [mul_pow]; ring]; norm_num
    linarith
  let eqv : ℕ ≃ {r : ℕ // 1 ≤ r} := ⟨fun n ↦ ⟨n + 1, by omega⟩, fun r ↦ r.1 - 1, fun _ ↦ by simp,
    fun r ↦ Subtype.ext (by have := r.2; dsimp; omega)⟩
  let g : ℕ → ℝ := fun n ↦ evalDiagCauchyLevelReal 3 (n + 1) (1 / 2) (1 / 2)
  have hmaj : Summable (fun m : ℕ ↦ (192 * (3 / 128 : ℝ) ^ 2) * (3 / 128 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hg1 : Summable (fun m : ℕ ↦ g (m + 1)) := Summable.of_nonneg_of_le
    (fun m ↦ by rw [show g (m + 1) = _ from hlevel (m + 2) (by omega)]; positivity)
    (fun m ↦ by
      simpa [g, pow_add, mul_assoc, mul_comm, mul_left_comm] using hge2 (m + 2) (by omega))
    hmaj
  have hg : Summable g := (summable_nat_add_iff 1).mp hg1
  refine ⟨eqv.summable_iff.mp hg, ?_⟩
  rw [← eqv.tsum_eq]; change (∑' n : ℕ, g n) < 1 / 4; rw [hg.tsum_eq_zero_add]
  have hg0 : g 0 = 9 / 64 := hr1
  have htail : (∑' m : ℕ, g (m + 1)) ≤ 27 / 250 := (hg1.tsum_le_tsum (fun m ↦ by
    simpa [g] using (hge2 (m + 2) (by omega)).trans_eq (by rw [pow_add]; ring)) hmaj).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  linarith

/-- **Counterexample 2 (`ℝ` Analytic Evaluation)**: at $p = 3$ and $x = y = (1 / 2, 0, 0, \dots)$,
both the single-partition diagonal Cauchy sum and the printed right-hand side converge in `ℝ`, and
their converged sums are strictly unequal (`LHS < 1 / 4 ≤ RHS`). -/
theorem lacunary_cauchy_real_eval_ne_at_three_half :
    (∑' r : {r : ℕ // 1 ≤ r}, evalDiagCauchyLevelReal 3 r.1 (1 / 2) (1 / 2)) ≠
      evalPrintedCauchyRHSReal 3 (1 / 2) (1 / 2) :=
  ne_of_lt (lt_of_lt_of_le summable_evalDiagCauchyLevelReal_three.2
    summable_evalPrintedCauchyRHSReal_three.2.2.2)

end Papers.arxiv_2507_00580
