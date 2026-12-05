module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantSmoothness
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2505_06028.SaddlePointExistence

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Sequences

/-!
# Boundary Non-Attainment and Interior Cumulant Saddle Points (`arXiv:2505.06028`)

Formalizes the extended-hypercube boundary non-attainment condition on
$\Psi_B = \{\bm{t} \in \mathbb{R}^d \mid B \text{ converges near } e^{\bm{t}}\}$ used across
Appendices A.2, A.3, A.4, and B.1 of Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu,
and Vlady Ravelomanana, *Probability of a Condorcet Winner for Large Electorates: An Analytic
Combinatorics Approach* (`arXiv:2505.06028v1`), proves interior existence, uniqueness, and
stationarity $\nabla K(\bm{\tau}) = \bm{\lambda}$ of the minimizer of
$K(\bm{t}) - \bm{\lambda}^{\mathsf{T}} \bm{t}$, and connects coercivity on $\mathbb{R}^d$ (Appendix
B.1) to `DoesNotTendToInfOnBoundary`.

## Main declarations

- `toERealVec`, `DoesNotTendToInfOnBoundary`: coordinatewise embedding
  $\mathbb{R}^d \hookrightarrow [-\infty, +\infty]^d$ and boundary non-attainment of the infimum on
  $\overline{\Psi} \setminus \Psi \subseteq [-\infty, +\infty]^d$.
- `existsUnique_min_of_strictConvexOn_of_doesNotTendToInfOnBoundary`,
  `existsUnique_min_cumulantGF_sub_of_doesNotTendToInfOnBoundary`: existence, uniqueness, and
  gradient stationarity $\nabla K(\bm{\tau}) = \bm{\lambda}$ of the interior saddle point on
  `MvPowerSeries.logConvDomain`.
- `doesNotTendToInfOnBoundary_univ_of_tendsto_cocompact_atTop`,
  `doesNotTendToInfOnBoundary_of_subsetSupportedPos`,
  `Culture.doesNotTendToInfOnBoundary_charSeries`,
  `Culture.doesNotTendToInfOnBoundary_activeTransformedCharSeries`: coercivity implies boundary
  non-attainment for subset-supported polynomials, generic cultures, and transformed characteristic
  series.

## Source correspondence

- `arxiv.tex`:
  - Appendix A.2 (`\label{th:multivariate_large_powers}`, lines 2462–2495) and Appendix A.3
    (`\label{th_large-powers-singularity}`, lines 2879–2886).
  - Appendix B.1 (`\label{th_conditions-P-satisfied}`, lines 4417–4473).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06028

open Filter MvPowerSeries
open scoped Topology

/-- Coordinatewise coercion from $\mathbb{R}^d$ into the compact extended hypercube
$[-\infty, +\infty]^d$ (`Fin d → EReal`). -/
def toERealVec {d : ℕ} (t : Fin d → ℝ) : Fin d → EReal :=
  fun j ↦ (t j : EReal)

/-- Unfolding definition of `toERealVec`. -/
theorem toERealVec_def {d : ℕ} (t : Fin d → ℝ) :
    toERealVec t = fun j ↦ (t j : EReal) := by
  rfl

@[simp, grind =]
theorem toERealVec_apply {d : ℕ} (t : Fin d → ℝ) (j : Fin d) :
    toERealVec t j = (t j : EReal) := by
  rfl

private theorem isEmbedding_toERealVec (d : ℕ) :
    Topology.IsEmbedding (toERealVec (d := d)) where
  eq_induced := by
    rw [induced_iff_nhds_eq]
    intro t
    refine le_antisymm ?_ ?_
    · rw [← Filter.tendsto_iff_comap, tendsto_pi_nhds]
      intro j
      exact EReal.isEmbedding_coe.continuous.continuousAt.tendsto.comp
        ((continuous_apply j).continuousAt.tendsto)
    · change Tendsto id (Filter.comap toERealVec (𝓝 (toERealVec t))) (𝓝 t)
      rw [tendsto_pi_nhds]
      intro j
      have h1 : Tendsto (Real.toEReal ∘ fun x : Fin d → ℝ ↦ x j)
          (Filter.comap toERealVec (𝓝 (toERealVec t))) (𝓝 (t j : EReal)) := by
        simpa [Function.comp_def] using
          ((continuous_apply j).continuousAt (x := toERealVec t)).tendsto.comp
            (Filter.tendsto_comap (f := toERealVec))
      exact EReal.isEmbedding_coe.tendsto_nhds_iff.mpr h1
  injective x y hxy := by
    ext j
    exact EReal.coe_injective (congr_fun hxy j)

private theorem continuous_finSum {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f : Fin d → X → ℝ} (hf : ∀ j : Fin d, Continuous (f j)) :
    Continuous (fun x : X ↦ ∑ j : Fin d, f j x) := by
  classical
  have h : ∀ s : Finset (Fin d), Continuous (fun x : X ↦ ∑ j ∈ s, f j x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

/-- Boundary non-attainment condition on $\Psi \subseteq \mathbb{R}^d$: for no boundary point
$\bm{\ell} \in \overline{\Psi} \setminus \Psi$ in $[-\infty, +\infty]^d$ is there a sequence in
$\Psi$ converging to $\bm{\ell}$ along which $f$ converges to $\inf_{\bm{t} \in \Psi} f(\bm{t})$ in
$[-\infty, +\infty]$. -/
def DoesNotTendToInfOnBoundary {d : ℕ} (Ψ : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ¬ ∃ l ∈ closure (toERealVec '' Ψ) \ (toERealVec '' Ψ),
      ∃ u : ℕ → Fin d → ℝ, (∀ k, u k ∈ Ψ) ∧
        Tendsto (fun k ↦ toERealVec (u k)) atTop (𝓝 l) ∧
        Tendsto (fun k ↦ (f (u k) : EReal)) atTop (𝓝 (⨅ t ∈ Ψ, (f t : EReal)))

/-- Unfolding definition of `DoesNotTendToInfOnBoundary`. -/
theorem doesNotTendToInfOnBoundary_def {d : ℕ} (Ψ : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) :
    DoesNotTendToInfOnBoundary Ψ f ↔
      ¬ ∃ l ∈ closure (toERealVec '' Ψ) \ (toERealVec '' Ψ),
          ∃ u : ℕ → Fin d → ℝ, (∀ k, u k ∈ Ψ) ∧
            Tendsto (fun k ↦ toERealVec (u k)) atTop (𝓝 l) ∧
            Tendsto (fun k ↦ (f (u k) : EReal)) atTop (𝓝 (⨅ t ∈ Ψ, (f t : EReal))) := by
  rfl

/-- Any continuous strictly convex function $f$ on a non-empty subset $\Psi \subseteq \mathbb{R}^d$
that satisfies `DoesNotTendToInfOnBoundary Ψ f` attains its global minimum on $\Psi$ at a unique
point $\bm{\tau} \in \Psi$. -/
theorem existsUnique_min_of_strictConvexOn_of_doesNotTendToInfOnBoundary {d : ℕ}
    {Ψ : Set (Fin d → ℝ)} (hne : Ψ.Nonempty) {f : (Fin d → ℝ) → ℝ}
    (hcont : ContinuousOn f Ψ) (hconv : StrictConvexOn ℝ Ψ f)
    (hbnd : DoesNotTendToInfOnBoundary Ψ f) :
    ∃! τ : Fin d → ℝ, τ ∈ Ψ ∧ ∀ t ∈ Ψ, f τ ≤ f t := by
  let m : EReal := ⨅ t ∈ Ψ, (f t : EReal)
  have hm_mem : m ∈ closure ((fun t ↦ (f t : EReal)) '' Ψ) := by
    have hEq : m = sInf ((fun t ↦ (f t : EReal)) '' Ψ) := by
      simp [m, sInf_image]
    rw [hEq]
    exact csInf_mem_closure (hne.image _) ⟨⊥, fun _ _ ↦ bot_le⟩
  obtain ⟨y, hy_mem, hy_tend⟩ := mem_closure_iff_seq_limit.mp hm_mem
  choose u hu_mem hu_eq using hy_mem
  have hu_tend : Tendsto (fun k ↦ (f (u k) : EReal)) atTop (𝓝 m) := by
    simpa [hu_eq] using hy_tend
  obtain ⟨l, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := fun k ↦ toERealVec (u k)) (fun _ ↦ Set.mem_univ _)
  have hl_clos : l ∈ closure (toERealVec '' Ψ) :=
    mem_closure_of_tendsto hφ_tend (Eventually.of_forall fun k ↦ ⟨u (φ k), hu_mem (φ k), rfl⟩)
  have hl_in : l ∈ toERealVec '' Ψ := by
    by_contra hl_not
    rw [doesNotTendToInfOnBoundary_def] at hbnd
    exact hbnd ⟨l, ⟨hl_clos, hl_not⟩, fun k ↦ u (φ k), fun k ↦ hu_mem (φ k),
      hφ_tend, hu_tend.comp hφ_mono.tendsto_atTop⟩
  rcases hl_in with ⟨τ, hτ_mem, rfl⟩
  have hτ_lim : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 τ) :=
    (isEmbedding_toERealVec d).tendsto_nhds_iff.mpr hφ_tend
  have hτ_within : Tendsto (fun k ↦ u (φ k)) atTop (𝓝[Ψ] τ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_lim
      (Eventually.of_forall fun k ↦ hu_mem (φ k))
  have hf_lim_real : Tendsto (fun k ↦ f (u (φ k))) atTop (𝓝 (f τ)) :=
    (hcont τ hτ_mem).tendsto.comp hτ_within
  have hf_lim_ereal : Tendsto (fun k ↦ (f (u (φ k)) : EReal)) atTop (𝓝 (f τ : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hf_lim_real
  have hfτ_eq : (f τ : EReal) = m :=
    tendsto_nhds_unique hf_lim_ereal (hu_tend.comp hφ_mono.tendsto_atTop)
  have hτ_min : ∀ t ∈ Ψ, f τ ≤ f t := fun t ht ↦ by
    have hle : m ≤ (f t : EReal) := biInf_le (fun x ↦ (f x : EReal)) ht
    exact EReal.coe_le_coe_iff.mp (hfτ_eq ▸ hle)
  refine ⟨τ, ⟨hτ_mem, hτ_min⟩, fun σ ⟨hσ_mem, hσ_min⟩ ↦ ?_⟩
  by_contra hne_στ
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  have hmid_mem : ((1 / 2 : ℝ) • σ + (1 / 2 : ℝ) • τ) ∈ Ψ :=
    hconv.1 hσ_mem hτ_mem hhalf_pos.le hhalf_pos.le hhalf_sum
  have hlt := hconv.2 hσ_mem hτ_mem hne_στ hhalf_pos hhalf_pos hhalf_sum
  have hle_mid := hτ_min _ hmid_mem
  have hσ_eq : f σ = f τ := le_antisymm (hσ_min τ hτ_mem) (hτ_min σ hσ_mem)
  simp only [smul_eq_mul] at hlt
  linarith

/-- Any power series $B$ in $d \ge 1$ variables with full support rank is automatically nonzero. -/
theorem ne_zero_of_hasFullRank {d : ℕ} (hd : 1 ≤ d) {B : MvPowerSeries (Fin d) ℝ}
    (hrank : B.HasFullRank) : B ≠ 0 := by
  rintro rfl
  rw [hasFullRank_iff, supportRank_zero] at hrank
  omega

/-- If $B$ converges near $0 \in \mathbb{R}^d$, its logarithmic convergence domain
`B.logConvDomain` is non-empty. -/
theorem logConvDomain_nonempty_of_convergesNear_zero {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    (hconv0 : B.ConvergesNear 0) : B.logConvDomain.Nonempty := by
  rw [convergesNear_def] at hconv0
  rcases hconv0 with ⟨R, hR_pos, hR_conv⟩
  have hpos : ∀ j : Fin d, 0 < R j := fun j ↦ by simpa using hR_pos j
  refine ⟨fun j ↦ Real.log (R j / 2), ?_⟩
  rw [mem_logConvDomain_iff, convergesNear_def]
  refine ⟨R, fun j ↦ ?_, hR_conv⟩
  rw [Real.expVec_apply, Real.exp_log (half_pos (hpos j)), abs_of_pos (half_pos (hpos j))]
  linarith [hpos j]

/-- Interior existence, uniqueness, and stationarity $\nabla K(\bm{\tau}) = \bm{\lambda}$ of the
minimizer of $K(\bm{t}) - \bm{\lambda}^{\mathsf{T}} \bm{t}$ on `B.logConvDomain` under full support
rank and `DoesNotTendToInfOnBoundary`. -/
theorem existsUnique_min_cumulantGF_sub_of_doesNotTendToInfOnBoundary {d : ℕ}
    {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs] (hB : B ≠ 0) (hrank : B.HasFullRank)
    (hconv0 : B.ConvergesNear 0) (lam : Fin d → ℝ)
    (hbnd : DoesNotTendToInfOnBoundary B.logConvDomain
      (fun t ↦ B.cumulantGF t - ∑ j : Fin d, lam j * t j)) :
    ∃! τ : Fin d → ℝ, τ ∈ B.logConvDomain ∧
      (∀ t ∈ B.logConvDomain,
        B.cumulantGF τ - ∑ j : Fin d, lam j * τ j ≤ B.cumulantGF t - ∑ j : Fin d, lam j * t j) ∧
      B.cumulantGrad τ = lam := by
  let φ : (Fin d → ℝ) → ℝ := fun t ↦ B.cumulantGF t - ∑ j : Fin d, lam j * t j
  have hlin_cont : Continuous (fun t : Fin d → ℝ ↦ ∑ j : Fin d, lam j * t j) :=
    continuous_finSum fun j ↦ continuous_const.mul (continuous_apply j)
  have hφ_cont : ContinuousOn φ B.logConvDomain :=
    (B.contDiffOn_cumulantGF hB).continuousOn.sub hlin_cont.continuousOn
  have hK_strict := B.strictConvexOn_cumulantGF_of_hasFullRank hrank
  have hφ_strict : StrictConvexOn ℝ B.logConvDomain φ := by
    refine ⟨B.convex_logConvDomain, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hK := hK_strict.2 hx hy hxy ha hb hab
    simp only [φ, smul_eq_mul, Pi.add_apply, Pi.smul_apply, mul_add, Finset.sum_add_distrib]
      at hK ⊢
    have ha_sum : ∑ j : Fin d, lam j * (a * x j) = a * ∑ j : Fin d, lam j * x j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hb_sum : ∑ j : Fin d, lam j * (b * y j) = b * ∑ j : Fin d, lam j * y j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  obtain ⟨τ, ⟨hτ_mem, hτ_min⟩, hτ_uniq⟩ :=
    existsUnique_min_of_strictConvexOn_of_doesNotTendToInfOnBoundary
      (logConvDomain_nonempty_of_convergesNear_zero hconv0) hφ_cont hφ_strict hbnd
  have hgrad : B.cumulantGrad τ = lam := by
    have hloc : IsLocalMin φ τ := by
      filter_upwards [B.isOpen_logConvDomain.mem_nhds hτ_mem] with t ht using hτ_min t ht
    have hfd_lin : HasFDerivAt (fun t : Fin d → ℝ ↦ ∑ j : Fin d, lam j * t j)
        (∑ j : Fin d, lam j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) τ := by
      have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).hasFDerivAt (x := τ)
          |>.const_smul (lam j))
      exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [smul_eq_mul])
    have hfd_φ : HasFDerivAt φ
        ((∑ j : Fin d, B.cumulantGrad τ j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) -
          ∑ j : Fin d, lam j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) τ :=
      (B.hasFDerivAt_cumulantGF hB hτ_mem).sub hfd_lin
    have hzero := hloc.fderiv_eq_zero
    rw [hfd_φ.fderiv] at hzero
    ext j
    have hj := ContinuousLinearMap.ext_iff.mp hzero (Pi.single j 1)
    simpa [Pi.single_apply, sub_eq_zero] using hj
  refine ⟨τ, ⟨hτ_mem, hτ_min, hgrad⟩, fun σ ⟨hσ_mem, hσ_min, _⟩ ↦ hτ_uniq σ ⟨hσ_mem, hσ_min⟩⟩

/-- Coercivity $f(\bm{t}) \to +\infty$ along the cocompact filter on $\mathbb{R}^d$ implies
`DoesNotTendToInfOnBoundary Set.univ f`. -/
theorem doesNotTendToInfOnBoundary_univ_of_tendsto_cocompact_atTop {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hcoerc : Tendsto f (Filter.cocompact (Fin d → ℝ)) atTop) :
    DoesNotTendToInfOnBoundary Set.univ f := by
  rw [doesNotTendToInfOnBoundary_def]
  rintro ⟨l, ⟨_, hl_not⟩, u, -, hu_lim, hfu_lim⟩
  have hu_cocompact : Tendsto u atTop (Filter.cocompact (Fin d → ℝ)) := by
    rw [Filter.hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    have hK_im : IsCompact (toERealVec '' K) := hK.image (isEmbedding_toERealVec d).continuous
    have hl_not_K : l ∉ toERealVec '' K := fun hlK ↦
      hl_not (Set.image_mono (Set.subset_univ K) hlK)
    have hcompl_mem : (toERealVec '' K)ᶜ ∈ 𝓝 l := hK_im.isClosed.isOpen_compl.mem_nhds hl_not_K
    filter_upwards [hu_lim hcompl_mem] with k hk hku
    exact hk ⟨u k, hku, rfl⟩
  have hfu_top : Tendsto (fun k ↦ (f (u k) : EReal)) atTop (𝓝 ⊤) :=
    EReal.tendsto_coe_atTop.comp (hcoerc.comp hu_cocompact)
  have hm_eq_top : (⨅ t ∈ (Set.univ : Set (Fin d → ℝ)), (f t : EReal)) = ⊤ :=
    tendsto_nhds_unique hfu_lim hfu_top
  have hm_le : (⨅ t ∈ (Set.univ : Set (Fin d → ℝ)), (f t : EReal)) ≤ (f 0 : EReal) :=
    biInf_le (fun x ↦ (f x : EReal)) (Set.mem_univ 0)
  rw [hm_eq_top, top_le_iff] at hm_le
  exact EReal.coe_ne_top _ hm_le

/-- Every subset-supported polynomial with positive subset coefficients satisfies
`DoesNotTendToInfOnBoundary` for every threshold $\bm{\lambda} \in (0, 1)^d$ (Appendix B.1). -/
theorem doesNotTendToInfOnBoundary_of_subsetSupportedPos {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hpos : ∀ X : Finset (Fin d), 0 < P.coeff (indicatorExponents X))
    (hzero : ∀ n : Fin d →₀ ℕ, n ∉ Set.range indicatorExponents → P.coeff n = 0)
    {lam : Fin d → ℝ} (hlam : ∀ j : Fin d, lam j ∈ Set.Ioo (0 : ℝ) 1) :
    DoesNotTendToInfOnBoundary (P : MvPowerSeries (Fin d) ℝ).logConvDomain
      (fun t ↦ (P : MvPowerSeries (Fin d) ℝ).cumulantGF t - ∑ j : Fin d, lam j * t j) := by
  rw [logConvDomain_coe_mvPolynomial]
  exact doesNotTendToInfOnBoundary_univ_of_tendsto_cocompact_atTop
    (tendsto_cumulantGF_sub_cocompact_atTop_of_subsetSupportedPos hpos hzero hlam)

/-- For any generic culture $C$ and $\bm{\lambda} \in (0, 1)^{m-1}$, `C.charSeries` satisfies
`DoesNotTendToInfOnBoundary` on `C.charSeries.logConvDomain`. -/
theorem Culture.doesNotTendToInfOnBoundary_charSeries {m : ℕ} [NeZero m] (C : Culture m)
    [C.IsGeneric] {lam : Fin (m - 1) → ℝ}
    (hlam : ∀ j : Fin (m - 1), lam j ∈ Set.Ioo (0 : ℝ) 1) :
    DoesNotTendToInfOnBoundary C.charSeries.logConvDomain
      (fun t ↦ C.charSeries.cumulantGF t - ∑ j : Fin (m - 1), lam j * t j) := by
  have hdom : C.charSeries.logConvDomain = Set.univ := by
    rw [C.charSeries_def, logConvDomain_coe_mvPolynomial]
  have hfun : (fun t ↦ C.charSeries.cumulantGF t - ∑ j : Fin (m - 1), lam j * t j) =
      fun t ↦ C.cumulantGF t - ∑ j : Fin (m - 1), lam j * t j := by
    ext t
    rw [C.cumulantGF_def]
  rw [hdom, hfun]
  exact doesNotTendToInfOnBoundary_univ_of_tendsto_cocompact_atTop
    (C.tendsto_cumulantGF_sub_cocompact_atTop hlam)

/-- For any generic culture $C$, disjoint adversary sets $X, Y$, and $\bm{\lambda} \in
(0, 1)^{|X \cup Y|}$, `C.activeTransformedCharSeries X Y` satisfies `DoesNotTendToInfOnBoundary` on
its logarithmic convergence domain. -/
theorem Culture.doesNotTendToInfOnBoundary_activeTransformedCharSeries {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y)
    {lam : Fin (X ∪ Y).card → ℝ}
    (hlam : ∀ i : Fin (X ∪ Y).card, lam i ∈ Set.Ioo (0 : ℝ) 1) :
    DoesNotTendToInfOnBoundary (C.activeTransformedCharSeries X Y).logConvDomain
      (fun t ↦ (C.activeTransformedCharSeries X Y).cumulantGF t -
        ∑ i : Fin (X ∪ Y).card, lam i * t i) := by
  rw [C.activeTransformedCharSeries_def]
  refine doesNotTendToInfOnBoundary_of_subsetSupportedPos
    (C.coeff_activeTransformedCharPoly_pos hXY) (fun n hn ↦ ?_) hlam
  rw [C.activeTransformedCharPoly_def, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs with hEq
  · exfalso
    apply hn
    refine ⟨(Finset.univ.filter fun i : Fin (X ∪ Y).card ↦
      activeTransformedExponents X Y S i = 1), ?_⟩
    ext i
    rw [← hEq]
    simp only [indicatorExponents_apply, Finset.mem_filter, Finset.mem_univ, true_and,
      activeTransformedExponents_apply, transformedExponents_apply]
    by_cases hiX : (activeCandOrderIso X Y i).1 ∈ X
    · by_cases hiS : (activeCandOrderIso X Y i).1 ∈ S <;> simp [hiX, hiS]
    · by_cases hiY : (activeCandOrderIso X Y i).1 ∈ Y
      · by_cases hiS : (activeCandOrderIso X Y i).1 ∈ S <;> simp [hiX, hiY, hiS]
      · simp [hiX, hiY]
  · rfl

end Papers.arxiv_2505_06028

end
