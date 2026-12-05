module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Johannes Jaerisch,
   "Equality of Hölder exponents for distribution functions of Gibbs measures",
   arXiv:2509.11527 (v1), https://arxiv.org/abs/2509.11527. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ConformalIFS.GibbsMultifractal
public import Papers.arxiv_2509_11527.CohomologyCharacterization
public import Papers.arxiv_2509_11527.MainTheorem
public import Papers.arxiv_2509_11527.PiecewiseExpandingIFS

/-!
# Conjugacy Maps Between Expanding Piecewise $C^{1+\epsilon}$ Interval Maps

Formalizes Section 5 of `arXiv:2509.11527v1` (building on
`Papers.«arxiv-2509.11527».PiecewiseExpandingIFS`):

1. **Conjugacy map `Θ : ℝ → ℝ` and distribution-function identification (Eq. (18))**:
   `IsBranchConjugacyMap`, `isBranchConjugacyMap_semiconj`, and
   `existsUnique_isBranchConjugacyMap_and_eq_cdf`, establishing existence, uniqueness,
   semiconjugacy `Θ ∘ f = g ∘ Θ` on `Λ_f`, and `Θ = cdf (μ_g.map π_f)` on all of `ℝ`.
2. **Pointwise Hölder spectrum of conjugacy maps (Corollary 5.1)**:
   `branchConjugacyMap_holder_spectrum_le` proves `α_- ≤ α_+`,
   `dim_H {t ∈ ℝ | α_Θ(t) = α} = dim_H {t ∈ ℝ | α̃_Θ(t) = α} = β*(α)` for `α ∈ [α_-, α_+]`, and
   emptiness outside `[α_-, α_+]` when `Λ_g = [0, 1]` and `¬ IsFullShiftCohomologous φ_f φ_g`;
   `branchConjugacyMap_holder_spectrum` recovers strict `α_- < α_+` under the repaired
   non-proportionality hypothesis `¬ ∃ c : ℝ, IsFullShiftCohomologous φ_g (c • φ_f)`.
3. **Concrete conjugacy examples (Example 5.3 and `(m, n)` maps in Example 5.4)**:
   `parityFlipSeq`, `codingMap_reversedSecondBranch_parityFlipSeq`,
   `cantor_doubling_conjugacy_counterexample`, and `nonuniformCantor_not_cohomologous_of_ne`.

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2509.11527».IsBranchConjugacyMap`: continuous, locally-constant-off-repeller
  conjugacy map `Θ : ℝ → ℝ` intertwining `h_f.codingMap` and `h_g.codingMap`.
- `Papers.«arxiv-2509.11527».isBranchConjugacyMap_semiconj_of_mem_Ioo`,
  `Papers.«arxiv-2509.11527».isBranchConjugacyMap_semiconj`: `Θ (f x) = g (Θ x)` on interior
  or endpoint-matching orbits.
- `Papers.«arxiv-2509.11527».existsUnique_isBranchConjugacyMap_and_eq_cdf`: existence, uniqueness,
  and identification `Θ = cdf (μ_g.map (fun ω ↦ h_f.codingMap ω.1))`.
- `Papers.«arxiv-2509.11527».branchConjugacyMap_holder_spectrum_le`,
  `Papers.«arxiv-2509.11527».branchConjugacyMap_holder_spectrum`: Corollary 5.1,
  unguarded spectrum and sharp non-proportionality repair.
- `Papers.«arxiv-2509.11527».parityFlipSeq`,
  `Papers.«arxiv-2509.11527».codingMap_reversedSecondBranch_parityFlipSeq`,
  `Papers.«arxiv-2509.11527».cantor_doubling_conjugacy_counterexample`,
  `Papers.«arxiv-2509.11527».nonuniformCantor_not_cohomologous_of_ne`: Examples 5.3 and 5.4.

## Source correspondence

Corresponds to `Equality-of-Holder-exponents-revised.tex`:
- Section 5 (Eq. (18), `Θ = cdf`): `IsBranchConjugacyMap`,
  `isBranchConjugacyMap_semiconj_of_mem_Ioo`, `existsUnique_isBranchConjugacyMap_and_eq_cdf`.
- Corollary 5.1: `branchConjugacyMap_holder_spectrum_le`,
  `cantor_doubling_conjugacy_counterexample`, `branchConjugacyMap_holder_spectrum`.
- Example 5.3 and Example 5.4 (`m, n ≥ 3`): `parityFlipSeq`,
  `codingMap_reversedSecondBranch_parityFlipSeq`, `nonuniformCantor_not_cohomologous_of_ne`.

## Formalization Notes

- In Corollary 5.1, strict inequality `α_- < α_+` requires non-proportionality of `φ_f`
  and `φ_g` (`¬ ∃ c : ℝ, IsFullShiftCohomologous φ_g (c • φ_f)`), as witnessed by
  `cantor_doubling_conjugacy_counterexample` (Example 5.3, where `α_- = α_+ = log 2 / log 3`).
- Eq. (18) holds up to the `m_g`-null preimage `π_g⁻¹({Θ(x)})` of the singleton `{Θ(x)}` (which
  has two elements at branch junctions such as `x = 1 / 3`, where `Θ(1 / 3) = 1 / 2`), and
  semiconjugacy `Θ (f x) = g (Θ x)` holds on branch interiors (`Ioo 0 1` shifted images) and
  globally when `f, g` agree with their branch extensions at endpoints.
-/

public section

open Dynamics Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2509_11527

/-! ### Section 3: Conjugacy Map `Θ : ℝ → ℝ` and Distribution-Function Identification -/

section ConjugacyMap

/-- A continuous map `Θ : ℝ → ℝ` is the *branch conjugacy map* between `h_f` and `h_g` if it is
locally constant outside `h_f.limitSet` and intertwines the coding maps `Θ (h_f.codingMap ω) =
h_g.codingMap ω` for every `ω : ℕ → Fin s`. -/
def IsBranchConjugacyMap {s : ℕ} {Φ_f Φ_g : Fin s → ℝ → ℝ} {V_f V_g : Set ℝ}
    (h_f : IsConformalIFS Φ_f (Icc 0 1) V_f) (h_g : IsConformalIFS Φ_g (Icc 0 1) V_g)
    (Θ : ℝ → ℝ) : Prop :=
  Continuous Θ ∧
  (∀ x ∉ h_f.limitSet, ∃ U ∈ 𝓝 x, ∀ y ∈ U, Θ y = Θ x) ∧
  (∀ ω : ℕ → Fin s, Θ (h_f.codingMap ω) = h_g.codingMap ω)

lemma isBranchConjugacyMap_of_components {s : ℕ} {Φ_f Φ_g : Fin s → ℝ → ℝ} {V_f V_g : Set ℝ}
    {h_f : IsConformalIFS Φ_f (Icc 0 1) V_f} {h_g : IsConformalIFS Φ_g (Icc 0 1) V_g}
    {Θ : ℝ → ℝ} (hcont : Continuous Θ)
    (hloc : ∀ x ∉ h_f.limitSet, ∃ U ∈ 𝓝 x, ∀ y ∈ U, Θ y = Θ x)
    (hinter : ∀ ω : ℕ → Fin s, Θ (h_f.codingMap ω) = h_g.codingMap ω) :
    IsBranchConjugacyMap h_f h_g Θ :=
  ⟨hcont, hloc, hinter⟩

lemma isBranchConjugacyMap_continuous {s : ℕ} {Φ_f Φ_g : Fin s → ℝ → ℝ} {V_f V_g : Set ℝ}
    {h_f : IsConformalIFS Φ_f (Icc 0 1) V_f} {h_g : IsConformalIFS Φ_g (Icc 0 1) V_g}
    {Θ : ℝ → ℝ} (hΘ : IsBranchConjugacyMap h_f h_g Θ) : Continuous Θ := hΘ.1

lemma isBranchConjugacyMap_locallyConstant {s : ℕ} {Φ_f Φ_g : Fin s → ℝ → ℝ} {V_f V_g : Set ℝ}
    {h_f : IsConformalIFS Φ_f (Icc 0 1) V_f} {h_g : IsConformalIFS Φ_g (Icc 0 1) V_g}
    {Θ : ℝ → ℝ} (hΘ : IsBranchConjugacyMap h_f h_g Θ) (x : ℝ) (hx : x ∉ h_f.limitSet) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, Θ y = Θ x := hΘ.2.1 x hx

lemma isBranchConjugacyMap_intertwine {s : ℕ} {Φ_f Φ_g : Fin s → ℝ → ℝ} {V_f V_g : Set ℝ}
    {h_f : IsConformalIFS Φ_f (Icc 0 1) V_f} {h_g : IsConformalIFS Φ_g (Icc 0 1) V_g}
    {Θ : ℝ → ℝ} (hΘ : IsBranchConjugacyMap h_f h_g Θ) (ω : ℕ → Fin s) :
    Θ (h_f.codingMap ω) = h_g.codingMap ω := hΘ.2.2 ω

/-- Interior semiconjugacy `Θ (f (h_f.codingMap ω)) = g (Θ (h_f.codingMap ω))` whenever the
shifted images lie in `(0, 1)`. -/
theorem isBranchConjugacyMap_semiconj_of_mem_Ioo {s : ℕ} {f g : ℝ → ℝ}
    {a_f b_f a_g b_g : Fin s → ℝ} {φ_f_inv φ_g_inv Φ_f Φ_g : Fin s → ℝ → ℝ}
    {V_f V_g : Set ℝ}
    (hf : IsExpandingPiecewiseC1AlphaFullBranches f a_f b_f φ_f_inv)
    (hg : IsExpandingPiecewiseC1AlphaFullBranches g a_g b_g φ_g_inv)
    (h_f : IsConformalIFS Φ_f (Icc 0 1) V_f) (h_g : IsConformalIFS Φ_g (Icc 0 1) V_g)
    (heq_f : ∀ i : Fin s, EqOn (Φ_f i) (φ_f_inv i) (Icc 0 1))
    (heq_g : ∀ i : Fin s, EqOn (Φ_g i) (φ_g_inv i) (Icc 0 1))
    {Θ : ℝ → ℝ} (hΘ : IsBranchConjugacyMap h_f h_g Θ)
    (ω : ℕ → Fin s)
    (h_f_int : h_f.codingMap (seqShift ω) ∈ Ioo (0 : ℝ) 1)
    (h_g_int : h_g.codingMap (seqShift ω) ∈ Ioo (0 : ℝ) 1) :
    Θ (f (h_f.codingMap ω)) = g (Θ (h_f.codingMap ω)) := by
  rw [hf.semiconj_codingMap_of_mem_Ioo h_f heq_f ω h_f_int, hΘ.2.2 (seqShift ω), hΘ.2.2 ω,
    hg.semiconj_codingMap_of_mem_Ioo h_g heq_g ω h_g_int]

/-- Global semiconjugacy `Θ (f x) = g (Θ x)` on `h_f.limitSet` when `f` and `g` also match
their inverse branches at branch endpoints. -/
theorem isBranchConjugacyMap_semiconj {s : ℕ} {f g : ℝ → ℝ}
    {a_f b_f a_g b_g : Fin s → ℝ} {φ_f_inv φ_g_inv Φ_f Φ_g : Fin s → ℝ → ℝ}
    {V_f V_g : Set ℝ}
    (hf : IsExpandingPiecewiseC1AlphaFullBranches f a_f b_f φ_f_inv)
    (hg : IsExpandingPiecewiseC1AlphaFullBranches g a_g b_g φ_g_inv)
    (h_f : IsConformalIFS Φ_f (Icc 0 1) V_f) (h_g : IsConformalIFS Φ_g (Icc 0 1) V_g)
    (heq_f : ∀ i : Fin s, EqOn (Φ_f i) (φ_f_inv i) (Icc 0 1))
    (heq_g : ∀ i : Fin s, EqOn (Φ_g i) (φ_g_inv i) (Icc 0 1))
    (hbdy_f : ∀ i : Fin s, f (φ_f_inv i 0) = 0 ∧ f (φ_f_inv i 1) = 1)
    (hbdy_g : ∀ i : Fin s, g (φ_g_inv i 0) = 0 ∧ g (φ_g_inv i 1) = 1)
    {Θ : ℝ → ℝ} (hΘ : IsBranchConjugacyMap h_f h_g Θ)
    {x : ℝ} (hx : x ∈ h_f.limitSet) :
    Θ (f x) = g (Θ x) := by
  obtain ⟨ω, rfl⟩ := hx
  rw [hf.semiconj_codingMap h_f heq_f hbdy_f ω, hΘ.2.2 (seqShift ω), hΘ.2.2 ω,
    hg.semiconj_codingMap h_g heq_g hbdy_g ω]

private lemma isClosed_limitSet_Icc01 {s : ℕ} {Φ : Fin s → ℝ → ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc 0 1) V) : IsClosed h.limitSet := by
  have heq : h.codingMap '' univ = h.limitSet := by
    ext z; simp [IsConformalIFS.limitSet_def]
  rw [← heq]
  exact (isCompact_univ.image h.continuous_codingMap).isClosed

private lemma eq_zero_of_continuous_locallyConst_compl_closed {K : Set ℝ} (hK_closed : IsClosed K)
    (hK_ne : K.Nonempty) {D : ℝ → ℝ} (hD_cont : Continuous D)
    (hD_loc : ∀ x ∉ K, ∃ U ∈ 𝓝 x, ∀ y ∈ U, D y = D x)
    (hD_zero : ∀ x ∈ K, D x = 0) :
    ∀ x : ℝ, D x = 0 := by
  intro x
  by_cases hx : x ∈ K
  · exact hD_zero x hx
  · let C := connectedComponentIn Kᶜ x
    have hC_open : IsOpen C := hK_closed.isOpen_compl.connectedComponentIn
    have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
    have hD_const_C : ∀ y ∈ C, D y = D x := by
      let A := {y | D y = D x} ∩ Kᶜ
      let B := {y | D y ≠ D x} ∩ Kᶜ
      have hA_open : IsOpen A := by
        rw [Metric.isOpen_iff]; rintro y ⟨hy_eq, hyK⟩
        obtain ⟨U, hU_nhds, hU_eq⟩ := hD_loc y hyK
        obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp
          (isOpen_interior.inter hK_closed.isOpen_compl)
          y ⟨mem_interior_iff_mem_nhds.mpr hU_nhds, hyK⟩
        exact ⟨r, hr, fun z hz ↦ ⟨(hU_eq z (interior_subset (hr_sub hz).1)).trans hy_eq,
          (hr_sub hz).2⟩⟩
      have hB_open : IsOpen B := by
        rw [Metric.isOpen_iff]; rintro y ⟨hy_ne, hyK⟩
        obtain ⟨U, hU_nhds, hU_eq⟩ := hD_loc y hyK
        obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp
          (isOpen_interior.inter hK_closed.isOpen_compl)
          y ⟨mem_interior_iff_mem_nhds.mpr hU_nhds, hyK⟩
        refine ⟨r, hr, fun z hz ↦ ⟨?_, (hr_sub hz).2⟩⟩
        change D z ≠ D x
        rw [hU_eq z (interior_subset (hr_sub hz).1)]
        exact hy_ne
      have hsub := hC_conn.isPreconnected.subset_or_subset hA_open hB_open
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1)
        (fun y hy ↦ by
          by_cases hdy : D y = D x
          · exact Or.inl ⟨hdy, connectedComponentIn_subset Kᶜ x hy⟩
          · exact Or.inr ⟨hdy, connectedComponentIn_subset Kᶜ x hy⟩)
      rcases hsub with hCA | hCB
      · exact fun y hy ↦ (hCA hy).1
      · exact absurd (hCB (mem_connectedComponentIn hx)).1 (not_not.mpr rfl)
    have hC_ne_univ : C ≠ univ := by
      obtain ⟨k₀, hk₀⟩ := hK_ne
      intro huniv
      have hk₀C : k₀ ∈ C := huniv ▸ mem_univ k₀
      exact connectedComponentIn_subset Kᶜ x hk₀C hk₀
    have hfr_ne : (frontier C).Nonempty := by
      rw [nonempty_iff_ne_empty, ne_eq, frontier_eq_empty_iff]
      rintro (hemp | huniv)
      · exact (Set.nonempty_iff_ne_empty.mp hC_conn.nonempty) hemp
      · exact hC_ne_univ huniv
    obtain ⟨z, hz_fr⟩ := hfr_ne
    have hz_cl : z ∈ closure C := hz_fr.1
    have hz_not_C : z ∉ C := by rw [hC_open.frontier_eq] at hz_fr; exact hz_fr.2
    have hz_K : z ∈ K := by
      by_contra hz_not_K
      have hconn_z : IsConnected (insert z C) :=
        hC_conn.subset_closure (subset_insert z C) (insert_subset hz_cl subset_closure)
      have hsub_Kc : insert z C ⊆ Kᶜ := insert_subset hz_not_K (connectedComponentIn_subset Kᶜ x)
      have hz_in : z ∈ C := hconn_z.isPreconnected.subset_connectedComponentIn
        (mem_insert_of_mem z (mem_connectedComponentIn hx)) hsub_Kc (mem_insert z C)
      exact hz_not_C hz_in
    have hDz_eq : D z = D x :=
      (isClosed_eq hD_cont continuous_const).closure_subset_iff.mpr hD_const_C hz_cl
    exact hDz_eq.symm.trans (hD_zero z hz_K)

private lemma isConformalEigenmeasure_cylinder_gibbs_data {ι : Type*} [Fintype ι]
    [Nontrivial ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ρ : ℝ} {φ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    {eigenf : OneSidedMarkovSpace (FullRel ι) → ℝ}
    {m μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    {νHat : Measure (TwoSidedMarkovSpace (FullRel ι))}
    (H : IsRuelleGibbsEquilibrium (FullRel ι) ρ φ 1 eigenf m μ νHat) :
    IsProbabilityMeasure m ∧
    IsOneSidedGibbsMeasure (FullRel ι) φ 0 μ ∧
    (∃ c₁ > 0, ∃ c₂ > 0, ∀ (n : ℕ) (x : OneSidedMarkovSpace (FullRel ι)),
      c₁ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n x) ≤
        m.real (oneSidedCylinder (FullRel ι) (fun j : Fin n ↦ x.1 j.1)) ∧
      m.real (oneSidedCylinder (FullRel ι) (fun j : Fin n ↦ x.1 j.1)) ≤
        c₂ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n x)) ∧
    (∃ emin > 0, ∃ emax > 0,
      ENNReal.ofReal emin • m ≤ μ ∧ μ ≤ ENNReal.ofReal emax • m) := by
  classical
  have hprim : (Matrix.transitionMatrix ℝ (FullRel ι)).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  have hμ_gibbs : IsOneSidedGibbsMeasure (FullRel ι) φ 0 μ := by
    have h0 := H.isOneSidedGibbsMeasure_nu hprim
    simpa using h0
  let _ : IsProbabilityMeasure m := H.isProbabilityMeasure_m
  let _ : IsProbabilityMeasure μ := H.isProbabilityMeasure_nu
  have heig_cont : Continuous eigenf := H.isOneSidedHolder_eigenfunc.continuous H.rho_lt_one
  obtain ⟨ymin, _, hymin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty heig_cont.continuousOn
  obtain ⟨ymax, _, hymax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty heig_cont.continuousOn
  let emin := eigenf ymin; let emax := eigenf ymax
  have hemin_pos : 0 < emin := H.eigenfunc_pos ymin
  have hemax_pos : 0 < emax := H.eigenfunc_pos ymax
  obtain ⟨c₁, hc₁, c₂, hc₂, hgb⟩ := hμ_gibbs.exists_pos_mul_bounds
  have hm_le : ENNReal.ofReal emin • m ≤ μ := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, H.nu_eq_withDensity, withDensity_apply _ hs,
      ← setLIntegral_const]
    exact setLIntegral_mono' hs fun z _ ↦ ENNReal.ofReal_le_ofReal (hymin (mem_univ z))
  have hμ_le : μ ≤ ENNReal.ofReal emax • m := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, H.nu_eq_withDensity, withDensity_apply _ hs,
      ← setLIntegral_const]
    exact setLIntegral_mono' hs fun z _ ↦ ENNReal.ofReal_le_ofReal (hymax (mem_univ z))
  refine ⟨H.isProbabilityMeasure_m, hμ_gibbs,
    ⟨c₁ * emax⁻¹, mul_pos hc₁ (inv_pos.mpr hemax_pos),
      c₂ * emin⁻¹, mul_pos hc₂ (inv_pos.mpr hemin_pos), fun n x ↦ ?_⟩,
    ⟨emin, hemin_pos, emax, hemax_pos, hm_le, hμ_le⟩⟩
  let E := oneSidedCylinder (FullRel ι) (fun j : Fin n ↦ x.1 j.1)
  have hE_meas : MeasurableSet E := measurableSet_oneSidedCylinder (FullRel ι) _
  have hμ_lo : ENNReal.ofReal emin * m E ≤ μ E := by simpa [E] using hm_le E
  have hμ_hi : μ E ≤ ENNReal.ofReal emax * m E := by simpa [E] using hμ_le E
  have hlo_r := ENNReal.toReal_mono (measure_ne_top μ E) hμ_lo
  have hhi_r := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top m E)) hμ_hi
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hemin_pos.le] at hlo_r
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hemax_pos.le] at hhi_r
  obtain ⟨hg1, hg2⟩ := hgb n x
  simp only [neg_zero, zero_mul, zero_add] at hg1 hg2
  refine ⟨?_, ?_⟩
  · have h1 : c₁ * emax⁻¹ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n x) ≤
        emax⁻¹ * μ.real E := by
      calc c₁ * emax⁻¹ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n x)
          = emax⁻¹ * (c₁ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n x)) := by
              ring
        _ ≤ emax⁻¹ * μ.real E := mul_le_mul_of_nonneg_left hg1 (inv_nonneg.mpr hemax_pos.le)
    have h2 : emax⁻¹ * μ.real E ≤ m.real E := (inv_mul_le_iff₀ hemax_pos).mpr hhi_r
    exact h1.trans h2
  · have h1 : m.real E ≤ emin⁻¹ * μ.real E := (le_inv_mul_iff₀ hemin_pos).mpr hlo_r
    have h2 : emin⁻¹ * μ.real E ≤
        c₂ * emin⁻¹ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n x) := by
      calc emin⁻¹ * μ.real E
          ≤ emin⁻¹ * (c₂ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n x)) :=
            mul_le_mul_of_nonneg_left hg2 (inv_nonneg.mpr hemin_pos.le)
        _ = c₂ * emin⁻¹ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n x) := by
            ring
    exact h1.trans h2

private lemma nullSingletonClass_map_of_le_smul {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {m μ : Measure α} {π : α → β}
    (hπ : Measurable π) {c : ℝ} (hc : 0 < c) (hle : ENNReal.ofReal c • m ≤ μ)
    (hno : NullSingletonClass (μ.map π)) : NullSingletonClass (m.map π) := by
  refine ⟨fun x ↦ ?_⟩
  have h0 : (μ.map π) {x} = 0 := hno.measure_singleton x
  have h_le : ENNReal.ofReal c * (m.map π) {x} ≤ (μ.map π) {x} := by
    rw [Measure.map_apply hπ (measurableSet_singleton x),
      Measure.map_apply hπ (measurableSet_singleton x)]
    simpa using hle (π ⁻¹' {x})
  rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at h_le
  rcases h_le with hc0 | hm0
  · exact absurd hc0 (ENNReal.ofReal_pos.mpr hc).ne'
  · exact hm0

private lemma isBranchConjugacyMap_cdf_of_ruelle {s : ℕ} (hs : 2 ≤ s)
    {Φ_f Φ_g : Fin s → ℝ → ℝ} {V_f V_g : Set ℝ}
    (h_f : IsConformalIFS Φ_f (Icc 0 1) V_f) (h_g : IsConformalIFS Φ_g (Icc 0 1) V_g)
    (h_g_lim : h_g.limitSet = Icc 0 1)
    (hord_f : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_f i '' Icc 0 1) ≤ sInf (Φ_f ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    (hord_g : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_g i '' Icc 0 1) ≤ sInf (Φ_g ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    (hsig : SameBranchSignature Φ_f Φ_g)
    {ρ_g : ℝ} {eigenf : OneSidedMarkovSpace (FullRel (Fin s)) → ℝ}
    {m_g μ_g : Measure (OneSidedMarkovSpace (FullRel (Fin s)))}
    {νHat : Measure (TwoSidedMarkovSpace (FullRel (Fin s)))}
    (H1 : IsRuelleGibbsEquilibrium (FullRel (Fin s)) ρ_g (oneDimGeometricPotential h_g) 1
      eigenf m_g μ_g νHat)
    (hm_map : m_g.map (fun ω : OneSidedMarkovSpace (FullRel (Fin s)) ↦ h_g.codingMap ω.1) =
      (volume : Measure ℝ).restrict (Icc 0 1)) :
    IsBranchConjugacyMap h_f h_g
      (cdf (m_g.map (fun ω : OneSidedMarkovSpace (FullRel (Fin s)) ↦ h_f.codingMap ω.1))) := by
  have hnt : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
  obtain ⟨hm_prob, hμ_gibbs, _, emin, hemin, _, _, hm_le, _⟩ :=
    isConformalEigenmeasure_cylinder_gibbs_data H1
  let _ : IsProbabilityMeasure m_g := hm_prob
  let π_f : OneSidedMarkovSpace (FullRel (Fin s)) → ℝ := fun ω ↦ h_f.codingMap ω.1
  let π_g : OneSidedMarkovSpace (FullRel (Fin s)) → ℝ := fun ω ↦ h_g.codingMap ω.1
  let ν_f : Measure ℝ := m_g.map π_f
  let ν_g : Measure ℝ := m_g.map π_g
  have _ : IsProbabilityMeasure ν_f := isProbabilityMeasure_map_codingMap h_f
  have _ : IsProbabilityMeasure ν_g := isProbabilityMeasure_map_codingMap h_g
  obtain ⟨ρ₀, hρ₀, hφg_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h_g
  have hno_νf : NullSingletonClass ν_f :=
    nullSingletonClass_map_of_le_smul (measurable_codingMap_oneSided h_f) hemin hm_le
      (noAtoms_map_codingMap h_f hμ_gibbs hφg_hol hρ₀)
  have hno_νg : NullSingletonClass ν_g :=
    nullSingletonClass_map_of_le_smul (measurable_codingMap_oneSided h_g) hemin hm_le
      (noAtoms_map_codingMap h_g hμ_gibbs hφg_hol hρ₀)
  let F : ℝ → ℝ := cdf ν_f
  have hF_cont : Continuous F := Measure.continuous_cdf_of_noAtoms ν_f
  have hF_loc : ∀ x ∉ h_f.limitSet, ∃ U ∈ 𝓝 x, ∀ y ∈ U, F y = F x := by
    intro x hx
    have hclosed := isClosed_limitSet_Icc01 h_f
    have hnull : ν_f h_f.limitSetᶜ = 0 := by
      rw [Measure.map_apply (measurable_codingMap_oneSided h_f) hclosed.isOpen_compl.measurableSet]
      have hemp : π_f ⁻¹' h_f.limitSetᶜ = ∅ := by
        ext ω; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
        exact ⟨ω.1, rfl⟩
      rw [hemp, measure_empty]
    have hev := ProbabilityTheory.cdf_eventuallyEq_const_of_notMem ν_f hclosed hnull hx
    exact ⟨{y | F y = F x}, hev, fun _ hy ↦ hy⟩
  have hF_intertwine : ∀ ω₀ : ℕ → Fin s, F (h_f.codingMap ω₀) = h_g.codingMap ω₀ := by
    intro ω₀
    have hπf_meas : Measurable π_f := measurable_codingMap_oneSided h_f
    have hπg_meas : Measurable π_g := measurable_codingMap_oneSided h_g
    have hsub_le : π_f ⁻¹' Iic (h_f.codingMap ω₀) ⊆ π_g ⁻¹' Iic (h_g.codingMap ω₀) :=
      fun ω hω ↦ codingMap_le_of_sameBranchSignature hs h_f h_g h_g_lim hord_f hord_g hsig hω
    have hdiff_sub : π_g ⁻¹' Iic (h_g.codingMap ω₀) \ π_f ⁻¹' Iic (h_f.codingMap ω₀) ⊆
        π_g ⁻¹' {h_g.codingMap ω₀} := by
      rintro ω ⟨hω_le, hω_not⟩
      have hω_gt : h_f.codingMap ω₀ < h_f.codingMap ω.1 := not_le.mp hω_not
      have hge_g := codingMap_le_of_sameBranchSignature hs h_f h_g h_g_lim hord_f hord_g hsig
        hω_gt.le
      exact mem_singleton_iff.mpr (le_antisymm hω_le hge_g)
    have hnull_sing : m_g (π_g ⁻¹' {h_g.codingMap ω₀}) = 0 := by
      rw [← Measure.map_apply hπg_meas (measurableSet_singleton _)]
      exact hno_νg.measure_singleton _
    have hm_eq : m_g (π_f ⁻¹' Iic (h_f.codingMap ω₀)) = m_g (π_g ⁻¹' Iic (h_g.codingMap ω₀)) := by
      refine le_antisymm (measure_mono hsub_le) ?_
      have hunion : π_g ⁻¹' Iic (h_g.codingMap ω₀) ⊆
          π_f ⁻¹' Iic (h_f.codingMap ω₀) ∪
            (π_g ⁻¹' Iic (h_g.codingMap ω₀) \ π_f ⁻¹' Iic (h_f.codingMap ω₀)) :=
        fun z hz ↦ by
          by_cases hz' : z ∈ π_f ⁻¹' Iic (h_f.codingMap ω₀)
          · exact Or.inl hz'
          · exact Or.inr ⟨hz, hz'⟩
      calc m_g (π_g ⁻¹' Iic (h_g.codingMap ω₀))
          ≤ m_g (π_f ⁻¹' Iic (h_f.codingMap ω₀)) +
              m_g (π_g ⁻¹' Iic (h_g.codingMap ω₀) \ π_f ⁻¹' Iic (h_f.codingMap ω₀)) :=
            (measure_mono hunion).trans (measure_union_le _ _)
        _ = m_g (π_f ⁻¹' Iic (h_f.codingMap ω₀)) := by
            rw [measure_mono_null hdiff_sub hnull_sing, add_zero]
    have hx_g : h_g.codingMap ω₀ ∈ Icc (0 : ℝ) 1 := h_g.codingMap_mem_X ω₀
    have hvol_eq : ((volume : Measure ℝ).restrict (Icc 0 1)) (Iic (h_g.codingMap ω₀)) =
        ENNReal.ofReal (h_g.codingMap ω₀) := by
      rw [Measure.restrict_apply measurableSet_Iic,
        show Iic (h_g.codingMap ω₀) ∩ Icc 0 1 = Icc 0 (h_g.codingMap ω₀) by
          ext z; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hx_g.2⟩,
        Real.volume_Icc, sub_zero]
    have hF_val : F (h_f.codingMap ω₀) = ν_f.real (Iic (h_f.codingMap ω₀)) :=
      ProbabilityTheory.cdf_eq_real ν_f (h_f.codingMap ω₀)
    rw [hF_val, Measure.real_def, Measure.map_apply hπf_meas measurableSet_Iic, hm_eq,
      ← Measure.map_apply hπg_meas measurableSet_Iic]
    change (ν_g (Iic (h_g.codingMap ω₀))).toReal = h_g.codingMap ω₀
    have hνg_eq : ν_g = (volume : Measure ℝ).restrict (Icc 0 1) := hm_map
    rw [hνg_eq, hvol_eq, ENNReal.toReal_ofReal hx_g.1]
  exact ⟨hF_cont, hF_loc, hF_intertwine⟩

/-- Existence, uniqueness, and CDF identification for the conjugacy map `Θ : ℝ → ℝ` when
`h_f` and `h_g` have ordered branches on `[0, 1]` with the same signature and
`h_g.limitSet = [0, 1]`: there exists a unique `Θ : ℝ → ℝ` satisfying
`IsBranchConjugacyMap h_f h_g Θ`, and the conformal eigenmeasure `m_g` for
`oneDimGeometricPotential h_g` is a zero-pressure Gibbs measure in the cylinder sense (Eq. (5))
pushing forward under `h_g` to `volume.restrict (Icc 0 1)` with
`Θ = cdf (m_g.map (fun ω ↦ h_f.codingMap ω.1))`. -/
theorem existsUnique_isBranchConjugacyMap_and_eq_cdf {s : ℕ} (hs : 2 ≤ s)
    {Φ_f Φ_g : Fin s → ℝ → ℝ} {V_f V_g : Set ℝ}
    (h_f : IsConformalIFS Φ_f (Icc 0 1) V_f) (h_g : IsConformalIFS Φ_g (Icc 0 1) V_g)
    (h_g_lim : h_g.limitSet = Icc 0 1)
    (hord_f : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_f i '' Icc 0 1) ≤ sInf (Φ_f ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    (hord_g : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_g i '' Icc 0 1) ≤ sInf (Φ_g ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    (hsig : SameBranchSignature Φ_f Φ_g) :
    (∃! Θ : ℝ → ℝ, IsBranchConjugacyMap h_f h_g Θ) ∧
    (∃ m_g : Measure (OneSidedMarkovSpace (FullRel (Fin s))),
      IsProbabilityMeasure m_g ∧
      (∃ c₁ > 0, ∃ c₂ > 0, ∀ (n : ℕ) (z : OneSidedMarkovSpace (FullRel (Fin s))),
        c₁ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel (Fin s)))
            (oneDimGeometricPotential h_g) n z) ≤
          m_g.real (oneSidedCylinder (FullRel (Fin s)) (fun j : Fin n ↦ z.1 j.1)) ∧
        m_g.real (oneSidedCylinder (FullRel (Fin s)) (fun j : Fin n ↦ z.1 j.1)) ≤
          c₂ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel (Fin s)))
            (oneDimGeometricPotential h_g) n z)) ∧
      m_g.map (fun ω : OneSidedMarkovSpace (FullRel (Fin s)) ↦ h_g.codingMap ω.1) =
        (volume : Measure ℝ).restrict (Icc 0 1) ∧
      ∀ Θ : ℝ → ℝ, IsBranchConjugacyMap h_f h_g Θ →
        Θ = cdf (m_g.map (fun ω : OneSidedMarkovSpace (FullRel (Fin s)) ↦ h_f.codingMap ω.1))) := by
  have hnt : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
  obtain ⟨ρ_g, eigenf, m_g, μ_g, νHat, _, H1, _, hm_map⟩ :=
    exists_conformalEigenmeasure_map_codingMap_eq_volume_restrict h_g h_g_lim (by norm_num)
  obtain ⟨hm_prob, _, hgb_m, _, _, _, _, _, _⟩ := isConformalEigenmeasure_cylinder_gibbs_data H1
  let F : ℝ → ℝ := cdf (m_g.map (fun ω : OneSidedMarkovSpace (FullRel (Fin s)) ↦ h_f.codingMap ω.1))
  have hF_conj : IsBranchConjugacyMap h_f h_g F :=
    isBranchConjugacyMap_cdf_of_ruelle hs h_f h_g h_g_lim hord_f hord_g hsig H1 hm_map
  have h_uniq : ∀ Θ : ℝ → ℝ, IsBranchConjugacyMap h_f h_g Θ → Θ = F := by
    intro Θ hΘ
    ext x
    have h0 := eq_zero_of_continuous_locallyConst_compl_closed (isClosed_limitSet_Icc01 h_f)
      ⟨h_f.codingMap (fun _ ↦ ⟨0, by omega⟩), mem_range_self _⟩
      (hΘ.1.sub hF_conj.1)
      (fun y hy ↦ by
        obtain ⟨U₁, hU₁, heq₁⟩ := hΘ.2.1 y hy
        obtain ⟨U₂, hU₂, heq₂⟩ := hF_conj.2.1 y hy
        refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun z hz ↦ ?_⟩
        simp only [Pi.sub_apply, heq₁ z hz.1, heq₂ z hz.2])
      (fun y hy ↦ by
        obtain ⟨ω, rfl⟩ := hy
        simp [hΘ.2.2 ω, hF_conj.2.2 ω]) x
    simpa [Pi.sub_apply, sub_eq_zero] using h0
  exact ⟨⟨F, hF_conj, h_uniq⟩, ⟨m_g, hm_prob, hgb_m, hm_map, h_uniq⟩⟩

end ConjugacyMap

/-! ### Section 4: Corollary 5.1 and Concrete Examples (Example 5.3 and `(m, n)` Maps) -/

section CorollaryAndExamples

/-- Multifractal spectrum part of **Corollary 5.1** under the original hypothesis
`¬ IsFullShiftCohomologous φ_f φ_g`: gives `α_- ≤ α_+`, the Hausdorff dimension formula
`dimH E_Θ(α) = dimH Ẽ_Θ(α) = β*(α)` on `[α_-, α_+]`, and emptiness outside `[α_-, α_+]`.
Note that strict inequality `α_- < α_+` requires the stronger non-proportionality condition of
`branchConjugacyMap_holder_spectrum` (see `cantor_doubling_conjugacy_counterexample`). -/
theorem branchConjugacyMap_holder_spectrum_le {s : ℕ} (hs : 2 ≤ s)
    {Φ_f Φ_g : Fin s → ℝ → ℝ} {V_f V_g : Set ℝ}
    (h_f : IsConformalIFS Φ_f (Icc 0 1) V_f) (h_g : IsConformalIFS Φ_g (Icc 0 1) V_g)
    (h_g_lim : h_g.limitSet = Icc 0 1)
    (hord_f : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_f i '' Icc 0 1) ≤ sInf (Φ_f ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    (hord_g : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_g i '' Icc 0 1) ≤ sInf (Φ_g ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    (hsig : SameBranchSignature Φ_f Φ_g)
    (hnotcoh : ¬ IsFullShiftCohomologous (oneDimGeometricPotential h_f)
      (oneDimGeometricPotential h_g))
    {Θ : ℝ → ℝ} (hΘ : IsBranchConjugacyMap h_f h_g Θ) :
    let φ_f := oneDimGeometricPotential h_f
    let φ_g := oneDimGeometricPotential h_g
    let α_min := birkhoffRatioLower φ_f φ_g
    let α_max := birkhoffRatioUpper φ_f φ_g
    α_min ≤ α_max ∧
    (∀ α : ℝ, Real.pointwiseHolderLevelSet Θ α = Real.simplePointwiseHolderLevelSet Θ α) ∧
    (∀ α ∈ Icc α_min α_max,
      dimH (Real.pointwiseHolderLevelSet Θ α) =
        ENNReal.ofReal (sftBetaStar (FullRel (Fin s)) φ_f φ_g α)) ∧
    (∀ α ∉ Icc α_min α_max, Real.pointwiseHolderLevelSet Θ α = ∅) := by
  have hnt : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
  obtain ⟨ρ_r, eigenf, m_g', μ_g, νHat, _, H1, _, hm_map⟩ :=
    exists_conformalEigenmeasure_map_codingMap_eq_volume_restrict h_g h_g_lim (by norm_num)
  obtain ⟨hm'_prob, hμ_gibbs, ⟨c₁, hc₁, c₂, hc₂, hgb_m'⟩, emin, hemin, emax, hemax, hm'_le,
      hμ_le⟩ := isConformalEigenmeasure_cylinder_gibbs_data H1
  let _ : IsProbabilityMeasure m_g' := hm'_prob
  let _ : IsProbabilityMeasure μ_g := hμ_gibbs.1
  let π_f : OneSidedMarkovSpace (FullRel (Fin s)) → ℝ := fun ω ↦ h_f.codingMap ω.1
  have hF_conj' : IsBranchConjugacyMap h_f h_g (cdf (m_g'.map π_f)) :=
    isBranchConjugacyMap_cdf_of_ruelle hs h_f h_g h_g_lim hord_f hord_g hsig H1 hm_map
  have hΘ_cdf : Θ = cdf (m_g'.map π_f) :=
    (existsUnique_isBranchConjugacyMap_and_eq_cdf hs h_f h_g h_g_lim hord_f hord_g
      hsig).1.unique hΘ hF_conj'
  obtain ⟨ρ_f, hρ_f, hφf_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h_f
  obtain ⟨ρ_g, hρ_g, hφg_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h_g
  obtain ⟨_, _, hφf_neg⟩ := oneDimGeometricPotential_neg h_f
  let ρ := max ρ_f ρ_g
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 := ⟨lt_max_of_lt_left hρ_f.1, max_lt hρ_f.2 hρ_g.2⟩
  have hφf' : IsOneSidedHolder ρ (oneDimGeometricPotential h_f) := hφf_hol.mono (le_max_left _ _)
  have hφg' : IsOneSidedHolder ρ (oneDimGeometricPotential h_g) := hφg_hol.mono (le_max_right _ _)
  have hP_g : sftTopologicalPressure (FullRel (Fin s)) (oneDimGeometricPotential h_g) = 0 := by
    have hP1 : cifsPressure Φ_g V_g 1 = 0 :=
      h_g.limitSet_eq_Icc_iff_cifsPressure_one_eq_zero.mp h_g_lim
    have hbr := (sftTopologicalPressure_smul_oneDimGeometricPotential h_g 1).2.2
    simpa [one_smul, hP1] using hbr
  have hnotcoh' : ¬ IsFullShiftCohomologous (oneDimGeometricPotential h_g)
      (oneDimGeometricPotential h_f) := fun hc ↦ hnotcoh hc.symm
  have hle_lu := birkhoffRatioLower_le_birkhoffRatioUpper hρ.2 hφf' hφg' (fun y ↦ (hφf_neg y).2)
  have hπf_meas : Measurable π_f := measurable_codingMap_oneSided h_f
  have hno_m' : NullSingletonClass (m_g'.map π_f) :=
    nullSingletonClass_map_of_le_smul hπf_meas hemin hm'_le
      (noAtoms_map_codingMap h_f hμ_gibbs hφg_hol hρ_g)
  have _ : IsProbabilityMeasure (m_g'.map π_f) := isProbabilityMeasure_map_codingMap h_f
  have hno_diff := no_nonzero_tendsto_div_pow_sub_cdf_ordered hs h_f hord_f hρ_g hφg_hol hP_g
    hnotcoh' hno_m' hc₁ hc₂ hgb_m'
  have hexp_eq : ∀ t : ℝ, MeasureTheory.pointwiseHolderExponent (cdf (m_g'.map π_f)) t =
      Real.simplePointwiseHolderExponent (cdf (m_g'.map π_f)) t := fun t ↦ by
    rw [ProbabilityTheory.pointwiseHolderExponent_cdf_eq_lowerPointwiseDim_of_odd_no_pos_limit
        (m_g'.map π_f) (fun k _ L hL ↦ hno_diff k t L hL.ne'),
      ProbabilityTheory.simplePointwiseHolderExponent_cdf_eq_lowerPointwiseDim (m_g'.map π_f) t]
  have hlevel_eq : ∀ α : ℝ, Real.pointwiseHolderLevelSet (cdf (m_g'.map π_f)) α =
      Real.simplePointwiseHolderLevelSet (cdf (m_g'.map π_f)) α := fun α ↦ by
    ext t
    simp only [Real.mem_pointwiseHolderLevelSet, Real.mem_simplePointwiseHolderLevelSet, hexp_eq t]
  have hdim_meas_eq : ∀ x : ℝ,
      lowerPointwiseDim (m_g'.map π_f) x = lowerPointwiseDim (μ_g.map π_f) x := by
    intro x
    have hle1 : ENNReal.ofReal emin • (m_g'.map π_f) ≤ μ_g.map π_f :=
      Measure.le_iff.mpr fun A hA ↦ by
      rw [smul_apply, smul_eq_mul, Measure.map_apply hπf_meas hA, Measure.map_apply hπf_meas hA]
      simpa using hm'_le (π_f ⁻¹' A)
    have hle2 : μ_g.map π_f ≤ ENNReal.ofReal emax • (m_g'.map π_f) :=
      Measure.le_iff.mpr fun A hA ↦ by
      rw [smul_apply, smul_eq_mul, Measure.map_apply hπf_meas hA, Measure.map_apply hπf_meas hA]
      simpa using hμ_le (π_f ⁻¹' A)
    have hd1 : lowerPointwiseDim (μ_g.map π_f) x ≤ lowerPointwiseDim (m_g'.map π_f) x := by
      have h := lowerPointwiseDim_anti_measure hle1 x
      rwa [lowerPointwiseDim_smul _ x (ENNReal.ofReal_pos.mpr hemin).ne' ENNReal.ofReal_ne_top] at h
    have hd2 : lowerPointwiseDim (m_g'.map π_f) x ≤ lowerPointwiseDim (μ_g.map π_f) x := by
      have h := lowerPointwiseDim_anti_measure hle2 x
      rwa [lowerPointwiseDim_smul _ x (ENNReal.ofReal_pos.mpr hemax).ne' ENNReal.ofReal_ne_top] at h
    exact le_antisymm hd2 hd1
  have hlevel_μ : ∀ α : ℝ, Real.pointwiseHolderLevelSet (cdf (m_g'.map π_f)) α =
      lowerPointwiseDimLevelSet (μ_g.map π_f) α := fun α ↦ by
    rw [hlevel_eq α, ProbabilityTheory.simplePointwiseHolderLevelSet_cdf_eq (m_g'.map π_f) α]
    ext x; simp only [mem_lowerPointwiseDimLevelSet, hdim_meas_eq x]
  refine ⟨hle_lu, fun α ↦ hΘ_cdf ▸ hlevel_eq α, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · rw [hΘ_cdf, hlevel_μ α]
    exact Dynamics.dimH_lowerPointwiseDimLevelSet_map_codingMap_eq_of_mem_Icc
      h_f hμ_gibbs hφg_hol hρ_g hα
  · rw [hΘ_cdf, hlevel_μ α]
    exact Dynamics.lowerPointwiseDimLevelSet_map_codingMap_eq_empty_of_notMem_Icc
      h_f hμ_gibbs hφg_hol hρ_g hα

/-- **Repaired Corollary 5.1**: when `h_g.limitSet = Icc 0 1` and
`oneDimGeometricPotential h_g` is not cohomologous to any scalar multiple
`c • oneDimGeometricPotential h_f` (equivalently not
cohomologous to `(dimH h_f.limitSet).toReal • oneDimGeometricPotential h_f`), the conjugacy map `Θ`
has a non-trivial spectrum `α_- < α_+`, satisfies
`dim_H {t : ℝ | α_Θ(t) = α} = dim_H {t : ℝ | α̃_Θ(t) = α} = β*(α)` for every `α ∈ [α_-, α_+]`,
and both level sets are empty outside `[α_-, α_+]`. -/
theorem branchConjugacyMap_holder_spectrum {s : ℕ} (hs : 2 ≤ s)
    {Φ_f Φ_g : Fin s → ℝ → ℝ} {V_f V_g : Set ℝ}
    (h_f : IsConformalIFS Φ_f (Icc 0 1) V_f) (h_g : IsConformalIFS Φ_g (Icc 0 1) V_g)
    (h_g_lim : h_g.limitSet = Icc 0 1)
    (hord_f : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_f i '' Icc 0 1) ≤ sInf (Φ_f ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    (hord_g : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_g i '' Icc 0 1) ≤ sInf (Φ_g ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    (hsig : SameBranchSignature Φ_f Φ_g)
    (hnotcoh_scale : ¬ ∃ c : ℝ, IsFullShiftCohomologous (oneDimGeometricPotential h_g)
      (c • oneDimGeometricPotential h_f))
    {Θ : ℝ → ℝ} (hΘ : IsBranchConjugacyMap h_f h_g Θ) :
    let φ_f := oneDimGeometricPotential h_f
    let φ_g := oneDimGeometricPotential h_g
    let α_min := birkhoffRatioLower φ_f φ_g
    let α_max := birkhoffRatioUpper φ_f φ_g
    α_min < α_max ∧
    (∀ α ∈ Icc α_min α_max,
      dimH (Real.pointwiseHolderLevelSet Θ α) =
        ENNReal.ofReal (sftBetaStar (FullRel (Fin s)) φ_f φ_g α) ∧
      dimH (Real.simplePointwiseHolderLevelSet Θ α) =
        ENNReal.ofReal (sftBetaStar (FullRel (Fin s)) φ_f φ_g α)) ∧
    (∀ α ∉ Icc α_min α_max,
      Real.pointwiseHolderLevelSet Θ α = ∅ ∧
      Real.simplePointwiseHolderLevelSet Θ α = ∅) := by
  have hnt : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
  have hnotcoh : ¬ IsFullShiftCohomologous (oneDimGeometricPotential h_f)
      (oneDimGeometricPotential h_g) := fun hc ↦
    hnotcoh_scale ⟨1, by simpa [one_smul] using hc.symm⟩
  obtain ⟨hle, heq_set, hmem, hnotmem⟩ :=
    branchConjugacyMap_holder_spectrum_le hs h_f h_g h_g_lim hord_f hord_g hsig hnotcoh hΘ
  obtain ⟨ρ_f, hρ_f, hφf_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h_f
  obtain ⟨ρ_g, hρ_g, hφg_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h_g
  obtain ⟨_, _, hφf_neg⟩ := oneDimGeometricPotential_neg h_f
  let ρ := max ρ_f ρ_g
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 := ⟨lt_max_of_lt_left hρ_f.1, max_lt hρ_f.2 hρ_g.2⟩
  have h_gap : birkhoffRatioLower (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) <
      birkhoffRatioUpper (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) :=
    lt_of_le_of_ne hle fun heq ↦ hnotcoh_scale <|
      (birkhoffRatioLower_eq_birkhoffRatioUpper_iff hρ.1 hρ.2 (hφf_hol.mono (le_max_left _ _))
        (hφg_hol.mono (le_max_right _ _)) (fun y ↦ (hφf_neg y).2)).mp heq
  exact ⟨h_gap, fun α hα ↦ ⟨hmem α hα, (heq_set α).symm ▸ hmem α hα⟩,
    fun α hα ↦ ⟨hnotmem α hα, (heq_set α).symm ▸ hnotmem α hα⟩⟩

/-- **Corollary 5.1 from expanding piecewise $C^{1+\epsilon}$ maps**: given expanding
piecewise $C^{1+\alpha}$ full-branch interval maps `f` and `g` with inverse-branch conformal IFS
realizations `h_f` and `h_g`, same signature on `[0, 1]`, full-interval repeller `h_g.limitSet =
[0, 1]`, and non-proportional geometric potentials (`¬ ∃ c : ℝ, IsFullShiftCohomologous φ_g
(c • φ_f)`), there exists a unique branch conjugacy map `Θ : ℝ → ℝ` with `α_- < α_+` and
`dim_H E_Θ(α) = dim_H Ẽ_Θ(α) = β*(α)` on `[α_-, α_+]` (empty outside). -/
theorem IsExpandingPiecewiseC1AlphaFullBranches.branchConjugacyMap_holder_spectrum {s : ℕ}
    {f g : ℝ → ℝ} {a_f b_f a_g b_g : Fin s → ℝ} {φ_f_inv φ_g_inv Φ_f Φ_g : Fin s → ℝ → ℝ}
    {V_f V_g : Set ℝ}
    (hf : IsExpandingPiecewiseC1AlphaFullBranches f a_f b_f φ_f_inv)
    (hg : IsExpandingPiecewiseC1AlphaFullBranches g a_g b_g φ_g_inv)
    (h_f : IsConformalIFS Φ_f (Icc 0 1) V_f) (h_g : IsConformalIFS Φ_g (Icc 0 1) V_g)
    (heq_f : ∀ i : Fin s, EqOn (Φ_f i) (φ_f_inv i) (Icc 0 1))
    (heq_g : ∀ i : Fin s, EqOn (Φ_g i) (φ_g_inv i) (Icc 0 1))
    (himg_f : ∀ i : Fin s, Φ_f i '' Icc 0 1 = Icc (a_f i) (b_f i))
    (himg_g : ∀ i : Fin s, Φ_g i '' Icc 0 1 = Icc (a_g i) (b_g i))
    (h_g_lim : h_g.limitSet = Icc 0 1)
    (hsig : SameBranchSignature φ_f_inv φ_g_inv)
    (hnotcoh_scale : ¬ ∃ c : ℝ, IsFullShiftCohomologous (oneDimGeometricPotential h_g)
      (c • oneDimGeometricPotential h_f)) :
    ∃! Θ : ℝ → ℝ, IsBranchConjugacyMap h_f h_g Θ ∧
      let φ_f := oneDimGeometricPotential h_f
      let φ_g := oneDimGeometricPotential h_g
      let α_min := birkhoffRatioLower φ_f φ_g
      let α_max := birkhoffRatioUpper φ_f φ_g
      α_min < α_max ∧
      (∀ α ∈ Icc α_min α_max,
        dimH (Real.pointwiseHolderLevelSet Θ α) =
          ENNReal.ofReal (sftBetaStar (FullRel (Fin s)) φ_f φ_g α) ∧
        dimH (Real.simplePointwiseHolderLevelSet Θ α) =
          ENNReal.ofReal (sftBetaStar (FullRel (Fin s)) φ_f φ_g α)) ∧
      (∀ α ∉ Icc α_min α_max,
        Real.pointwiseHolderLevelSet Θ α = ∅ ∧
        Real.simplePointwiseHolderLevelSet Θ α = ∅) := by
  have hord_f : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_f i '' Icc 0 1) ≤ sInf (Φ_f ⟨i.1 + 1, hi⟩ '' Icc 0 1) := fun i hi ↦ by
    rw [himg_f i, himg_f ⟨i.1 + 1, hi⟩, csSup_Icc (hf.branch_bounds i).2.1.le,
      csInf_Icc (hf.branch_bounds ⟨i.1 + 1, hi⟩).2.1.le]
    exact hf.branch_ordered i hi
  have hord_g : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_g i '' Icc 0 1) ≤ sInf (Φ_g ⟨i.1 + 1, hi⟩ '' Icc 0 1) := fun i hi ↦ by
    rw [himg_g i, himg_g ⟨i.1 + 1, hi⟩, csSup_Icc (hg.branch_bounds i).2.1.le,
      csInf_Icc (hg.branch_bounds ⟨i.1 + 1, hi⟩).2.1.le]
    exact hg.branch_ordered i hi
  have hsig_ext : SameBranchSignature Φ_f Φ_g := fun i ↦ by
    rw [heq_f i (left_mem_Icc.mpr zero_le_one), heq_f i (right_mem_Icc.mpr zero_le_one),
      heq_g i (left_mem_Icc.mpr zero_le_one), heq_g i (right_mem_Icc.mpr zero_le_one)]
    exact hsig i
  obtain ⟨⟨Θ, hΘ, huniq⟩, _⟩ :=
    existsUnique_isBranchConjugacyMap_and_eq_cdf hf.two_le h_f h_g h_g_lim hord_f hord_g hsig_ext
  refine ⟨Θ, ⟨hΘ, Papers.arxiv_2509_11527.branchConjugacyMap_holder_spectrum
    hf.two_le h_f h_g h_g_lim hord_f hord_g hsig_ext hnotcoh_scale hΘ⟩,
    fun Θ' ⟨hΘ', _⟩ ↦ huniq Θ' hΘ'⟩

private def parityFlipParity (ω : ℕ → Fin 2) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let p := parityFlipParity ω n
    let d := if p then ω n else 1 - ω n
    if d = 1 then !p else p

/-- Parity-flip coding involution `ω̃` on `ℕ → Fin 2` from Example 5.3:
`ω̃ n = ω n` if the number of indices `i < n` with `ω̃ i = 1` is even, and `1 - ω n` otherwise. -/
def parityFlipSeq (ω : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  if parityFlipParity ω n then ω n else 1 - ω n

private lemma parityFlipParity_iff_even (ω : ℕ → Fin 2) (n : ℕ) :
    parityFlipParity ω n = true ↔
      Even ((Finset.range n).filter (fun i ↦ parityFlipSeq ω i = 1)).card := by
  induction n with
  | zero => simp [parityFlipParity]
  | succ n ih =>
    let S := ((Finset.range n).filter (fun i ↦ parityFlipSeq ω i = 1)).card
    have hcard : ((Finset.range (n + 1)).filter (fun i ↦ parityFlipSeq ω i = 1)).card =
        S + if parityFlipSeq ω n = 1 then 1 else 0 := by
      dsimp [S]
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> simp [Finset.card_insert_of_notMem, Nat.add_comm]
    rw [hcard]
    change (if parityFlipSeq ω n = 1 then !parityFlipParity ω n else parityFlipParity ω n) = true ↔
      Even (S + if parityFlipSeq ω n = 1 then 1 else 0)
    cases hp : parityFlipParity ω n <;> by_cases hd : parityFlipSeq ω n = 1
    · have hodd : ¬ Even S := fun he ↦ by simpa [hp] using ih.mpr he
      simp [hd, Nat.even_add_one, hodd]
    · have hodd : ¬ Even S := fun he ↦ by simpa [hp] using ih.mpr he
      simp [hd, hodd]
    · have heven : Even S := ih.mp hp
      simp [hd, Nat.even_add_one, heven]
    · have heven : Even S := ih.mp hp
      simp [hd, heven]

/-- Explicit parity recurrence for `parityFlipSeq` matching Example 5.3. -/
theorem parityFlipSeq_eq (ω : ℕ → Fin 2) (n : ℕ) :
    parityFlipSeq ω n =
      if Even ((Finset.range n).filter (fun i ↦ parityFlipSeq ω i = 1)).card then ω n
      else 1 - ω n := by
  rw [parityFlipSeq]
  by_cases hp : parityFlipParity ω n = true
  · have he : Even ((Finset.range n).filter (fun i ↦ parityFlipSeq ω i = 1)).card :=
      (parityFlipParity_iff_even ω n).mp hp
    simp [hp, he]
  · have hpf : parityFlipParity ω n = false := Bool.eq_false_iff.mpr hp
    have hne : ¬ Even ((Finset.range n).filter (fun i ↦ parityFlipSeq ω i = 1)).card :=
      fun he ↦ hp ((parityFlipParity_iff_even ω n).mpr he)
    simp [hpf, hne]

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  obtain ⟨v, hv⟩ := x
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma parityFlipSeq_parity_step (ω : ℕ → Fin 2) (n : ℕ) :
    Even ((Finset.range (n + 1)).filter (fun i ↦ parityFlipSeq ω i = 1)).card ↔ ω n = 0 := by
  let S (k : ℕ) := ((Finset.range k).filter (fun i ↦ parityFlipSeq ω i = 1)).card
  have hcard : S (n + 1) = S n + if parityFlipSeq ω n = 1 then 1 else 0 := by
    dsimp [S]
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs <;> simp [Finset.card_insert_of_notMem, Nat.add_comm]
  have hval : parityFlipSeq ω n = if Even (S n) then ω n else 1 - ω n := parityFlipSeq_eq ω n
  change Even (S (n + 1)) ↔ ω n = 0
  rw [hcard, hval]
  rcases fin2_eq_zero_or_one (ω n) with hω | hω <;> by_cases he : Even (S n)
  · simp [hω, he]
  · simp [hω, he, Nat.even_add_one]
  · simp [hω, he, Nat.even_add_one]
  · simp [hω, he]

private lemma seqRestrict_succ_append {ι : Type*} (ω : ℕ → ι) (n : ℕ) :
    seqRestrict ω (n + 1) = seqRestrict ω n ++ [ω n] := by
  induction n generalizing ω with
  | zero => simp [seqRestrict_zero]
  | succ m ih =>
    conv_lhs => rw [seqRestrict_succ]
    rw [ih (seqShift ω), seqShift_apply, ← List.cons_append, ← seqRestrict_succ]

/-- **Example 5.3**: for any symmetric two-branch linear IFS
`Φ_pos = (a x, a x + (1 - a))` and its second-branch orientation-reversed counterpart
`Φ_rev = (a x, 1 - a x)` on `[0, 1]` (`0 < a < 1`), the parity-flip sequence
`parityFlipSeq ω` satisfies `h_rev.codingMap (parityFlipSeq ω) = h_pos.codingMap ω` for every
`ω : ℕ → Fin 2`. -/
theorem codingMap_reversedSecondBranch_parityFlipSeq {a : ℝ}
    (_ha : a ∈ Ioo (0 : ℝ) 1) {V₁ V₂ : Set ℝ}
    (h_pos : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ a * x else fun x ↦ a * x + (1 - a))
      (Icc 0 1) V₁)
    (h_rev : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ a * x else fun x ↦ 1 - a * x)
      (Icc 0 1) V₂)
    (ω : ℕ → Fin 2) :
    h_rev.codingMap (parityFlipSeq ω) = h_pos.codingMap ω := by
  let Φ₁ := fun i : Fin 2 ↦ if i = 0 then fun x ↦ a * x else fun x ↦ a * x + (1 - a)
  let Φ₂ := fun i : Fin 2 ↦ if i = 0 then fun x ↦ a * x else fun x ↦ 1 - a * x
  let S (k : ℕ) := ((Finset.range k).filter (fun i ↦ parityFlipSeq ω i = 1)).card
  have hprefix_all : ∀ k : ℕ, ∀ x : ℝ,
      wordMap Φ₂ (seqRestrict (parityFlipSeq ω) k) (if Even (S k) then x else 1 - x) =
        wordMap Φ₁ (seqRestrict ω k) x := by
    intro k
    induction k with
    | zero => intro x; simp [S, wordMap_nil]
    | succ n ih =>
      intro x
      rw [seqRestrict_succ_append, wordMap_append, Function.comp_apply, wordMap_singleton,
        seqRestrict_succ_append, wordMap_append, Function.comp_apply, wordMap_singleton]
      have hpar : Even (S (n + 1)) ↔ ω n = 0 := parityFlipSeq_parity_step ω n
      have hval : parityFlipSeq ω n = if Even (S n) then ω n else 1 - ω n :=
        parityFlipSeq_eq ω n
      have hinner : Φ₂ (parityFlipSeq ω n) (if Even (S (n + 1)) then x else 1 - x) =
          if Even (S n) then Φ₁ (ω n) x else 1 - Φ₁ (ω n) x := by
        dsimp only [Φ₁, Φ₂]
        rw [hval]
        rcases fin2_eq_zero_or_one (ω n) with hω | hω <;> by_cases he : Even (S n)
        · have he1 : Even (S (n + 1)) := hpar.mpr hω
          simp only [hω, he, he1, ↓reduceIte]
        · have he1 : Even (S (n + 1)) := hpar.mpr hω
          simp only [hω, he, he1, ↓reduceIte, sub_zero, one_ne_zero]
        · have he1 : ¬ Even (S (n + 1)) := by rw [hpar, hω]; exact one_ne_zero
          simp only [hω, he, he1, ↓reduceIte, one_ne_zero]; ring
        · have he1 : ¬ Even (S (n + 1)) := by rw [hpar, hω]; exact one_ne_zero
          simp only [hω, he, he1, ↓reduceIte, sub_self, one_ne_zero]; ring
      rw [hinner]
      exact ih (Φ₁ (ω n) x)
  have hprefix : ∀ k : ℕ,
      wordMap Φ₂ (seqRestrict (parityFlipSeq ω) k) (if Even (S k) then (0 : ℝ) else 1) =
        wordMap Φ₁ (seqRestrict ω k) 0 := fun k ↦ by
    simpa [sub_zero] using hprefix_all k 0
  obtain ⟨C₁, _, ξ₁, hξ₁, hdiam₁⟩ := h_pos.exists_diam_wordMap_le_pow
  obtain ⟨C₂, _, ξ₂, hξ₂, hdiam₂⟩ := h_rev.exists_diam_wordMap_le_pow
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have ht1 : Tendsto (fun k : ℕ ↦ C₁ * ξ₁ ^ k) atTop (𝓝 0) := by
    simpa [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hξ₁.1.le hξ₁.2)
  have ht2 : Tendsto (fun k : ℕ ↦ C₂ * ξ₂ ^ k) atTop (𝓝 0) := by
    simpa [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hξ₂.1.le hξ₂.2)
  obtain ⟨k, hk1, hk2⟩ :=
    ((ht1.eventually (gt_mem_nhds (half_pos hε))).and
      (ht2.eventually (gt_mem_nhds (half_pos hε)))).exists
  let mid : ℝ := wordMap Φ₁ (seqRestrict ω k) 0
  have hmid1 : mid ∈ wordMap Φ₁ (seqRestrict ω k) '' Icc 0 1 :=
    mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)
  have hmid2 : mid ∈ wordMap Φ₂ (seqRestrict (parityFlipSeq ω) k) '' Icc 0 1 := by
    dsimp [mid]
    rw [← hprefix k]
    refine mem_image_of_mem _ ?_
    split_ifs <;> norm_num
  have hdiam_le1 : diam (wordMap Φ₁ (seqRestrict ω k) '' Icc 0 1) ≤ ε / 2 := by
    refine le_trans ?_ hk1.le
    simpa [Φ₁, length_seqRestrict] using hdiam₁ (seqRestrict ω k)
  have hdiam_le2 : diam (wordMap Φ₂ (seqRestrict (parityFlipSeq ω) k) '' Icc 0 1) ≤ ε / 2 := by
    refine le_trans ?_ hk2.le
    simpa [Φ₂, length_seqRestrict] using hdiam₂ (seqRestrict (parityFlipSeq ω) k)
  have hd1 := (dist_le_diam_of_mem (h_pos.isCompact_wordMap_image_X _).isBounded
    hmid1 (h_pos.codingMap_mem_wordMap_image ω k)).trans hdiam_le1
  have hd2 := (dist_le_diam_of_mem (h_rev.isCompact_wordMap_image_X _).isBounded
    (h_rev.codingMap_mem_wordMap_image (parityFlipSeq ω) k) hmid2).trans hdiam_le2
  calc dist (h_rev.codingMap (parityFlipSeq ω)) (h_pos.codingMap ω)
      ≤ dist (h_rev.codingMap (parityFlipSeq ω)) mid + dist mid (h_pos.codingMap ω) :=
        dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hd2 hd1
    _ = ε := add_halves ε

private lemma nonuniformCantor_potential_vals {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {V_f V_g : Set ℝ}
    (h_f : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / (m : ℝ) else fun x ↦ (x + (n : ℝ) - 1) / (n : ℝ))
      (Icc 0 1) V_f)
    (h_g : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
      (Icc 0 1) V_g) :
    let ω₀ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 0, fun _ ↦ trivial⟩
    let ω₁ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 1, fun _ ↦ trivial⟩
    oneDimGeometricPotential h_f ω₀ = Real.log (m : ℝ)⁻¹ ∧
    oneDimGeometricPotential h_f ω₁ = Real.log (n : ℝ)⁻¹ ∧
    oneDimGeometricPotential h_g ω₀ = Real.log (2 : ℝ)⁻¹ ∧
    oneDimGeometricPotential h_g ω₁ = Real.log (2 : ℝ)⁻¹ := by
  let ω₀ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 0, fun _ ↦ trivial⟩
  let ω₁ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 1, fun _ ↦ trivial⟩
  have hshift0 : oneSidedMarkovShift (FullRel (Fin 2)) ω₀ = ω₀ := by ext k; rfl
  have hshift1 : oneSidedMarkovShift (FullRel (Fin 2)) ω₁ = ω₁ := by ext k; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [oneDimGeometricPotential_apply, hshift0]
    have hd : deriv (fun x : ℝ ↦ x / (m : ℝ)) (h_f.codingMap ω₀.1) = (m : ℝ)⁻¹ := by
      simp [div_eq_mul_inv]
    change Real.log |deriv (if (0 : Fin 2) = 0 then fun x ↦ x / (m : ℝ)
      else fun x ↦ (x + (n : ℝ) - 1) / (n : ℝ)) (h_f.codingMap ω₀.1)| = Real.log (m : ℝ)⁻¹
    simp only [↓reduceIte, hd, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < m))]
  · rw [oneDimGeometricPotential_apply, hshift1]
    have hd : ∀ y : ℝ, deriv (fun x : ℝ ↦ (x + (n : ℝ) - 1) / (n : ℝ)) y = (n : ℝ)⁻¹ := fun y ↦ by
      have heq_fn : (fun x : ℝ ↦ (x + (n : ℝ) - 1) / (n : ℝ)) =
          (fun x : ℝ ↦ (x + ((n : ℝ) - 1)) * (n : ℝ)⁻¹) := by ext x; ring
      rw [heq_fn]
      exact (((hasDerivAt_id y).add_const ((n : ℝ) - 1)).mul_const (n : ℝ)⁻¹).deriv.trans
        (one_mul _)
    change Real.log |deriv (if (1 : Fin 2) = 0 then fun x ↦ x / (m : ℝ)
      else fun x ↦ (x + (n : ℝ) - 1) / (n : ℝ)) (h_f.codingMap ω₁.1)| = Real.log (n : ℝ)⁻¹
    simp only [one_ne_zero, ↓reduceIte, hd _,
      abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < n))]
  · rw [oneDimGeometricPotential_apply, hshift0]
    have hd : deriv (fun x : ℝ ↦ x / 2) (h_g.codingMap ω₀.1) = (2 : ℝ)⁻¹ := by
      simp [div_eq_mul_inv]
    change Real.log |deriv (if (0 : Fin 2) = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
      (h_g.codingMap ω₀.1)| = Real.log (2 : ℝ)⁻¹
    simp only [↓reduceIte, hd, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
  · rw [oneDimGeometricPotential_apply, hshift1]
    have hd : ∀ y : ℝ, deriv (fun x : ℝ ↦ (x + 1) / 2) y = (2 : ℝ)⁻¹ := fun y ↦ by
      have heq_fn : (fun x : ℝ ↦ (x + 1) / 2) = (fun x : ℝ ↦ (x + 1) * (2 : ℝ)⁻¹) := by ext x; ring
      rw [heq_fn]
      exact (((hasDerivAt_id y).add_const 1).mul_const (2 : ℝ)⁻¹).deriv.trans (one_mul _)
    change Real.log |deriv (if (1 : Fin 2) = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
      (h_g.codingMap ω₁.1)| = Real.log (2 : ℝ)⁻¹
    simp only [one_ne_zero, ↓reduceIte, hd _, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]

private lemma periodicSeq_const_eq_of_isFullShiftCohomologous_smul
    {Φ_g Φ_f : Fin 2 → ℝ → ℝ} {V_g V_f : Set ℝ}
    (h_g : IsConformalIFS Φ_g (Icc 0 1) V_g) (h_f : IsConformalIFS Φ_f (Icc 0 1) V_f)
    {c : ℝ} (hcoh : IsFullShiftCohomologous (oneDimGeometricPotential h_g)
      (c • oneDimGeometricPotential h_f)) (d : Fin 2) :
    oneDimGeometricPotential h_g ⟨fun _ ↦ d, fun _ ↦ trivial⟩ =
      c * oneDimGeometricPotential h_f ⟨fun _ ↦ d, fun _ ↦ trivial⟩ := by
  obtain ⟨ρ_f, hρ_f, hφf_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h_f
  obtain ⟨ρ_g, hρ_g, hφg_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h_g
  let ρ := max ρ_f ρ_g
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 := ⟨lt_max_of_lt_left hρ_f.1, max_lt hρ_f.2 hρ_g.2⟩
  rw [isFullShiftCohomologous_iff_forall_periodicSeq hρ.1 hρ.2
    (hφg_hol.mono (le_max_right _ _)) ((hφf_hol.mono (le_max_left _ _)).smul c)] at hcoh
  let ωd : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ d, fun _ ↦ trivial⟩
  have hperd : periodicSeq Nat.zero_lt_one (fun _ : Fin 1 ↦ d) = ωd := by ext k; rfl
  have hd := hcoh Nat.zero_lt_one (fun _ ↦ d)
  simpa [hperd, birkhoffSum] using hd

/-- **Example 5.4 (`m, n ≥ 3`)**: for `m ≠ n`, the geometric potential of the doubling IFS `h_g`
is not cohomologous to `c • oneDimGeometricPotential h_f` for any `c : ℝ`. -/
theorem nonuniformCantor_not_cohomologous_smul_of_ne {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hmn : m ≠ n) {V_f V_g : Set ℝ}
    (h_f : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / (m : ℝ) else fun x ↦ (x + (n : ℝ) - 1) / (n : ℝ))
      (Icc 0 1) V_f)
    (h_g : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
      (Icc 0 1) V_g) :
    ¬ ∃ c : ℝ, IsFullShiftCohomologous (oneDimGeometricPotential h_g)
      (c • oneDimGeometricPotential h_f) := by
  rintro ⟨c, hcoh⟩
  let ω₀ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 0, fun _ ↦ trivial⟩
  let ω₁ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 1, fun _ ↦ trivial⟩
  have heq0 : oneDimGeometricPotential h_g ω₀ = c * oneDimGeometricPotential h_f ω₀ :=
    periodicSeq_const_eq_of_isFullShiftCohomologous_smul h_g h_f hcoh 0
  have heq1 : oneDimGeometricPotential h_g ω₁ = c * oneDimGeometricPotential h_f ω₁ :=
    periodicSeq_const_eq_of_isFullShiftCohomologous_smul h_g h_f hcoh 1
  obtain ⟨hf0, hf1, hg0, hg1⟩ := nonuniformCantor_potential_vals (by omega) (by omega) h_f h_g
  rw [hf0, hg0] at heq0
  rw [hf1, hg1] at heq1
  have hlog2_ne : Real.log (2 : ℝ)⁻¹ ≠ 0 := by
    rw [Real.log_inv, neg_ne_zero]; exact (Real.log_pos one_lt_two).ne'
  have hc_ne : c ≠ 0 := fun hc0 ↦ by rw [hc0, zero_mul] at heq0; exact hlog2_ne heq0
  have hlog_eq : Real.log (m : ℝ)⁻¹ = Real.log (n : ℝ)⁻¹ :=
    mul_left_cancel₀ hc_ne (heq0.symm.trans heq1)
  have hinv_eq : (m : ℝ)⁻¹ = (n : ℝ)⁻¹ :=
    Real.log_injOn_pos (inv_pos.mpr (by positivity)) (inv_pos.mpr (by positivity)) hlog_eq
  exact hmn (Nat.cast_injective (inv_injective hinv_eq))

/-- **Example 5.3 & Example 5.4 (`m, n ≥ 3`)**: for the `(m, n)` Cantor
inverse-branch IFS `Φ_{m,n} = (x / m, (x + n - 1) / n)` (`m, n ≥ 3`) paired with the doubling IFS
`Φ₂ = (x / 2, (x + 1) / 2)`, for `m ≠ n` the potentials `oneDimGeometricPotential h_f` and
`oneDimGeometricPotential h_g` are not cohomologous. -/
theorem nonuniformCantor_not_cohomologous_of_ne {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hmn : m ≠ n)
    {V_f V_g : Set ℝ}
    (h_f : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / (m : ℝ) else fun x ↦ (x + (n : ℝ) - 1) / (n : ℝ))
      (Icc 0 1) V_f)
    (h_g : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
      (Icc 0 1) V_g) :
    ¬ IsFullShiftCohomologous (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) :=
  fun hc ↦ nonuniformCantor_not_cohomologous_smul_of_ne hm hn hmn h_f h_g
    ⟨1, by simpa [one_smul] using hc.symm⟩

private lemma exists_affineTwoBranch_isConformalIFS {a₀ a₁ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hsum : a₀ + a₁ ≤ 1) :
    ∃ δ > 0, IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ a₀ * x else fun x ↦ a₁ * x + (1 - a₁))
      (Icc 0 1) (Ioo (-δ) (1 + δ)) := by
  let Φ : Fin 2 → ℝ → ℝ := fun i ↦ if i = 0 then fun x ↦ a₀ * x else fun x ↦ a₁ * x + (1 - a₁)
  have hmaps : ∀ i : Fin 2, MapsTo (Φ i) (Icc 0 1) (Icc 0 1) := by
    intro i x hx
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp only [Φ, ↓reduceIte]; refine ⟨mul_nonneg ha₀.le hx.1, ?_⟩; nlinarith [hx.2, hsum]
    · simp only [Φ, one_ne_zero, ↓reduceIte]; refine ⟨?_, ?_⟩ <;> nlinarith [hx.1, hx.2, hsum]
  have hdisj : Pairwise fun i j : Fin 2 ↦ Disjoint (Φ i '' Ioo 0 1) (Φ j '' Ioo 0 1) := by
    intro i j hij
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · exact absurd rfl hij
    · refine Set.disjoint_left.mpr ?_; rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hy⟩
      simp only [Φ, ↓reduceIte, one_ne_zero] at hy ⊢; nlinarith [hx.2, hz.1, hsum]
    · refine Set.disjoint_left.mpr ?_; rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hy⟩
      simp only [Φ, ↓reduceIte, one_ne_zero] at hy ⊢; nlinarith [hx.1, hz.2, hsum]
    · exact absurd rfl hij
  have hdiff : ∀ i : Fin 2, DifferentiableOn ℝ (Φ i) (Ioo (0 - 1) (1 + 1)) := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · exact (differentiable_const a₀ |>.mul differentiable_id).differentiableOn
    · exact ((differentiable_const a₁ |>.mul differentiable_id).add_const (1 - a₁)).differentiableOn
  have hderiv : ∀ i : Fin 2, ∀ x : ℝ, deriv (Φ i) x = if i = 0 then a₀ else a₁ := fun i x ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp [Φ]
    · simp [Φ]
  have hhold : ∀ i : Fin 2, ∃ C : ℝ≥0,
      HolderOnWith C (Real.toNNReal 1) (deriv (Φ i)) (Ioo (0 - 1) (1 + 1)) := fun i ↦
    ⟨0, fun x _ y _ ↦ by simp [hderiv i x, hderiv i y]⟩
  have hbd : ∀ i : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 < |deriv (Φ i) x| ∧ |deriv (Φ i) x| < 1 := by
    intro i x _; rw [hderiv i x]
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp only [↓reduceIte]
      exact ⟨abs_pos.mpr ha₀.ne', by rw [abs_of_pos ha₀]; linarith⟩
    · simp only [one_ne_zero, ↓reduceIte]
      exact ⟨abs_pos.mpr ha₁.ne', by rw [abs_of_pos ha₁]; linarith⟩
  have hC1 : IsOneDimC1AlphaIFS Φ 0 1 :=
    ⟨zero_lt_one, hmaps, hdisj, 1, one_pos, 1, one_pos, hdiff, hhold, hbd⟩
  obtain ⟨δ', hδ', hIFS⟩ := hC1.exists_isConformalIFS
  refine ⟨δ', hδ', by simpa [Φ, zero_sub, zero_add] using hIFS⟩

private lemma wordMap_doubling_derivSupNorm (V : Set ℝ)
    (h_g : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
      (Icc 0 1) V) (w : Word (Fin 2)) :
    derivSupNorm (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) V w =
      (1 / 2 : ℝ) ^ w.length := by
  let Φ₂ : Fin 2 → ℝ → ℝ :=
    fun i ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2
  have haff : ∀ u : Word (Fin 2), ∃ c : ℝ, ∀ x : ℝ,
      wordMap Φ₂ u x = (1 / 2 : ℝ) ^ u.length * x + c := by
    intro u; induction u with
    | nil => exact ⟨0, fun x ↦ by simp [wordMap_nil]⟩
    | cons i u ih =>
      obtain ⟨c, hc⟩ := ih
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · refine ⟨c / 2, fun x ↦ ?_⟩
        rw [wordMap_cons, Function.comp_apply, hc x, List.length_cons, pow_succ']
        change (if (0 : Fin 2) = 0 then fun y : ℝ ↦ y / 2 else fun y : ℝ ↦ (y + 1) / 2) _ = _
        simp only [↓reduceIte]; ring
      · refine ⟨(c + 1) / 2, fun x ↦ ?_⟩
        rw [wordMap_cons, Function.comp_apply, hc x, List.length_cons, pow_succ']
        change (if (1 : Fin 2) = 0 then fun y : ℝ ↦ y / 2 else fun y : ℝ ↦ (y + 1) / 2) _ = _
        simp only [one_ne_zero, ↓reduceIte]; ring
  obtain ⟨c, hc⟩ := haff w
  have hnorm : ∀ x : ℝ, ‖fderiv ℝ (wordMap Φ₂ w) x‖ = (1 / 2 : ℝ) ^ w.length := fun x ↦ by
    have heq : wordMap Φ₂ w = fun y : ℝ ↦ (1 / 2 : ℝ) ^ w.length * y + c := funext hc
    have hd : HasDerivAt (wordMap Φ₂ w) ((1 / 2 : ℝ) ^ w.length) x := by
      rw [heq]
      simpa using ((hasDerivAt_id x).const_mul ((1 / 2 : ℝ) ^ w.length)).add_const c
    rw [hd.hasFDerivAt.fderiv]
    simp
  let _ : Nonempty V := h_g.isConnected_V.nonempty.to_subtype
  rw [derivSupNorm_def]
  change (⨆ x : V, ‖fderiv ℝ (wordMap Φ₂ w) x‖) = _
  simp_rw [hnorm]
  exact ciSup_const

private lemma doubling_limitSet_eq_Icc01 {V : Set ℝ}
    (h_g : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
      (Icc 0 1) V) :
    h_g.limitSet = Icc 0 1 := by
  have hsum1 : ∀ n : ℕ, cifsPressureSum
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) V n 1 = 1 :=
    fun n ↦ by
    let he : (Fin n → Fin 2) ≃ {w : Word (Fin 2) // w.length = n} :=
      ⟨fun f ↦ ⟨List.ofFn f, by simp⟩, fun w j ↦ w.1[j.1]'(by rw [w.2]; exact j.2),
        fun f ↦ by ext j; simp,
        fun w ↦ Subtype.ext (List.ext_getElem (by simp [w.2]) fun j _ _ ↦ by simp)⟩
    rw [cifsPressureSum_def, ← he.tsum_eq, tsum_fintype]
    have hterm : ∀ f : Fin n → Fin 2,
        ENNReal.ofReal (derivSupNorm
          (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
          V (List.ofFn f) ^ (1 : ℝ)) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun f ↦ by
      rw [Real.rpow_one, wordMap_doubling_derivSupNorm V h_g, List.length_ofFn]
    simp only [he, Equiv.coe_fn_mk, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ n),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  have htend : Tendsto (fun _ : ℕ ↦ (0 : EReal)) atTop
      (𝓝 (cifsPressure (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
        V 1)) := by
    refine (h_g.tendsto_cifsPressure 1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have _ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum1 n]
    simp
  have hP1 : cifsPressure
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) V 1 = 0 :=
    tendsto_nhds_unique htend tendsto_const_nhds
  exact h_g.limitSet_eq_Icc_iff_cifsPressure_one_eq_zero.mpr hP1

/-- **Counterexample to unguarded strict inequality `α_- < α_+` in Corollary 5.1**:
for the middle-thirds Cantor IFS `Φ_f = (x / 3, (x + 2) / 3)` paired with the doubling IFS
`Φ_g = (x / 2, (x + 1) / 2)`, all hypotheses of Corollary 5.1 as stated in `arXiv:2509.11527v1`
(`Equality-of-Holder-exponents-revised.tex:798-815`) hold (`s = 2`, ordered full branches, same
signature, `h_g.limitSet = [0, 1]`, and `¬ IsFullShiftCohomologous φ_f φ_g`), yet
`α_- = α_+ = Real.log 2 / Real.log 3`, refuting `α_- < α_+` without the stronger
non-proportionality hypothesis of `branchConjugacyMap_holder_spectrum`. -/
theorem cantor_doubling_conjugacy_counterexample :
    ∃ (V_f V_g : Set ℝ)
      (h_f : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3)
        (Icc 0 1) V_f)
      (h_g : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
        (Icc 0 1) V_g),
      h_g.limitSet = Icc 0 1 ∧
      (∀ i : Fin 2, (hi : i.1 + 1 < 2) →
        sSup ((fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 3 else fun x : ℝ ↦ (x + 2) / 3) i ''
          Icc (0 : ℝ) 1) ≤
        sInf ((fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 3 else fun x : ℝ ↦ (x + 2) / 3)
          ⟨i.1 + 1, hi⟩ '' Icc (0 : ℝ) 1)) ∧
      (∀ i : Fin 2, (hi : i.1 + 1 < 2) →
        sSup ((fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 2 else fun x : ℝ ↦ (x + 1) / 2) i ''
          Icc (0 : ℝ) 1) ≤
        sInf ((fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 2 else fun x : ℝ ↦ (x + 1) / 2)
          ⟨i.1 + 1, hi⟩ '' Icc (0 : ℝ) 1)) ∧
      SameBranchSignature
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3)
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) ∧
      ¬ IsFullShiftCohomologous (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) ∧
      birkhoffRatioLower (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) =
        Real.log 2 / Real.log 3 ∧
      birkhoffRatioUpper (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) =
        Real.log 2 / Real.log 3 ∧
      ¬ (birkhoffRatioLower (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) <
        birkhoffRatioUpper (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g)) := by
  obtain ⟨δ_f, _, h_f'⟩ := exists_affineTwoBranch_isConformalIFS
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  obtain ⟨δ_g, _, h_g'⟩ := exists_affineTwoBranch_isConformalIFS
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq_f : (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (1 / 3 : ℝ) * x else
      fun x ↦ (1 / 3 : ℝ) * x + (1 - 1 / 3)) =
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3) := by
    ext i x; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp <;> ring
  have heq_g : (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (1 / 2 : ℝ) * x else
      fun x ↦ (1 / 2 : ℝ) * x + (1 - 1 / 2)) =
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) := by
    ext i x; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp <;> ring
  let h_f : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3)
      (Icc 0 1) (Ioo (-δ_f) (1 + δ_f)) := heq_f ▸ h_f'
  let h_g : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
      (Icc 0 1) (Ioo (-δ_g) (1 + δ_g)) := heq_g ▸ h_g'
  have hord_f : ∀ i : Fin 2, (hi : i.1 + 1 < 2) →
      sSup ((fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 3 else fun x : ℝ ↦ (x + 2) / 3) i ''
        Icc (0 : ℝ) 1) ≤
      sInf ((fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 3 else fun x : ℝ ↦ (x + 2) / 3)
        ⟨i.1 + 1, hi⟩ '' Icc (0 : ℝ) 1) := by
    intro i hi; have hi0 : i = 0 := Fin.ext (by omega); subst hi0
    dsimp only
    rw [show (⟨(0 : Fin 2).1 + 1, hi⟩ : Fin 2) = 1 from rfl]
    simp only [↓reduceIte, one_ne_zero]
    refine csSup_le ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_csInf ⟨2 / 3, 0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [hx.1, hx.2, hy.1, hy.2]
  have hord_g : ∀ i : Fin 2, (hi : i.1 + 1 < 2) →
      sSup ((fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 2 else fun x : ℝ ↦ (x + 1) / 2) i ''
        Icc (0 : ℝ) 1) ≤
      sInf ((fun i : Fin 2 ↦ if i = 0 then fun x : ℝ ↦ x / 2 else fun x : ℝ ↦ (x + 1) / 2)
        ⟨i.1 + 1, hi⟩ '' Icc (0 : ℝ) 1) := by
    intro i hi; have hi0 : i = 0 := Fin.ext (by omega); subst hi0
    dsimp only
    rw [show (⟨(0 : Fin 2).1 + 1, hi⟩ : Fin 2) = 1 from rfl]
    simp only [↓reduceIte, one_ne_zero]
    refine csSup_le ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_csInf ⟨1 / 2, 0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [hx.1, hx.2, hy.1, hy.2]
  have hsig : SameBranchSignature
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3)
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) := by
    rw [sameBranchSignature_iff]; intro i
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp; norm_num
  have hconst_f : ∀ ω : OneSidedMarkovSpace (FullRel (Fin 2)),
      oneDimGeometricPotential h_f ω = Real.log (3 : ℝ)⁻¹ := fun ω ↦ by
    rw [oneDimGeometricPotential_apply]
    rcases fin2_eq_zero_or_one (ω.1 0) with h0 | h0
    · have hd : ∀ y : ℝ, deriv (fun x : ℝ ↦ x / 3) y = (3 : ℝ)⁻¹ := fun _ ↦ by
        simp [div_eq_mul_inv]
      change Real.log |deriv (if ω.1 0 = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3) _| = _
      simp only [h0, ↓reduceIte, hd _, abs_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹)]
    · have hd : ∀ y : ℝ, deriv (fun x : ℝ ↦ (x + 2) / 3) y = (3 : ℝ)⁻¹ := fun y ↦ by
        have heq : (fun x : ℝ ↦ (x + 2) / 3) = (fun x : ℝ ↦ (x + 2) * (3 : ℝ)⁻¹) := by ext x; ring
        rw [heq]
        exact (((hasDerivAt_id y).add_const 2).mul_const (3 : ℝ)⁻¹).deriv.trans (one_mul _)
      change Real.log |deriv (if ω.1 0 = 0 then fun x ↦ x / 3 else fun x ↦ (x + 2) / 3) _| = _
      simp only [h0, one_ne_zero, ↓reduceIte, hd _, abs_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹)]
  have hconst_g : ∀ ω : OneSidedMarkovSpace (FullRel (Fin 2)),
      oneDimGeometricPotential h_g ω = Real.log (2 : ℝ)⁻¹ := fun ω ↦ by
    rw [oneDimGeometricPotential_apply]
    rcases fin2_eq_zero_or_one (ω.1 0) with h0 | h0
    · have hd : ∀ y : ℝ, deriv (fun x : ℝ ↦ x / 2) y = (2 : ℝ)⁻¹ := fun _ ↦ by
        simp [div_eq_mul_inv]
      change Real.log |deriv (if ω.1 0 = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) _| = _
      simp only [h0, ↓reduceIte, hd _, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
    · have hd : ∀ y : ℝ, deriv (fun x : ℝ ↦ (x + 1) / 2) y = (2 : ℝ)⁻¹ := fun y ↦ by
        have heq : (fun x : ℝ ↦ (x + 1) / 2) = (fun x : ℝ ↦ (x + 1) * (2 : ℝ)⁻¹) := by ext x; ring
        rw [heq]
        exact (((hasDerivAt_id y).add_const 1).mul_const (2 : ℝ)⁻¹).deriv.trans (one_mul _)
      change Real.log |deriv (if ω.1 0 = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) _| = _
      simp only [h0, one_ne_zero, ↓reduceIte, hd _, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
  have hnotcoh :
      ¬ IsFullShiftCohomologous (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) := by
    intro hcoh
    let ω₀ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 0, fun _ ↦ trivial⟩
    have heq0 : oneDimGeometricPotential h_g ω₀ = 1 * oneDimGeometricPotential h_f ω₀ :=
      periodicSeq_const_eq_of_isFullShiftCohomologous_smul h_g h_f
        (by simpa [one_smul] using hcoh.symm) 0
    rw [one_mul, hconst_f ω₀, hconst_g ω₀] at heq0
    have h23 : (2 : ℝ) = 3 := inv_injective
      (Real.log_injOn_pos (by norm_num) (by norm_num) heq0)
    norm_num at h23
  have hrat_const : ∀ (ω : OneSidedMarkovSpace (FullRel (Fin 2))) (n : ℕ), 1 ≤ n →
      birkhoffSum (oneSidedMarkovShift (FullRel (Fin 2))) (oneDimGeometricPotential h_g) n ω /
        birkhoffSum (oneSidedMarkovShift (FullRel (Fin 2))) (oneDimGeometricPotential h_f) n ω =
      Real.log 2 / Real.log 3 := fun ω n hn ↦ by
    rw [birkhoffSum, birkhoffSum]
    simp only [hconst_g, hconst_f, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega)), Real.log_inv, Real.log_inv,
      neg_div_neg_eq]
  have hliminf_eq : ∀ ω : OneSidedMarkovSpace (FullRel (Fin 2)),
      Filter.liminf (fun n : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel (Fin 2))) (oneDimGeometricPotential h_g) n ω /
          birkhoffSum (oneSidedMarkovShift (FullRel (Fin 2))) (oneDimGeometricPotential h_f) n ω)
        atTop = Real.log 2 / Real.log 3 := fun ω ↦
    (Filter.liminf_congr (eventually_atTop.mpr ⟨1, hrat_const ω⟩)).trans (Filter.liminf_const _)
  have hlimsup_eq : ∀ ω : OneSidedMarkovSpace (FullRel (Fin 2)),
      Filter.limsup (fun n : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel (Fin 2))) (oneDimGeometricPotential h_g) n ω /
          birkhoffSum (oneSidedMarkovShift (FullRel (Fin 2))) (oneDimGeometricPotential h_f) n ω)
        atTop = Real.log 2 / Real.log 3 := fun ω ↦
    (Filter.limsup_congr (eventually_atTop.mpr ⟨1, hrat_const ω⟩)).trans (Filter.limsup_const _)
  have hlow_eq : birkhoffRatioLower (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) =
      Real.log 2 / Real.log 3 := by
    rw [birkhoffRatioLower_def]
    simp_rw [hliminf_eq]
    rw [Set.range_const, csInf_singleton]
  have hup_eq : birkhoffRatioUpper (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) =
      Real.log 2 / Real.log 3 := by
    rw [birkhoffRatioUpper_def]
    simp_rw [hlimsup_eq]
    rw [Set.range_const, csSup_singleton]
  refine ⟨Ioo (-δ_f) (1 + δ_f), Ioo (-δ_g) (1 + δ_g), h_f, h_g,
    doubling_limitSet_eq_Icc01 h_g, hord_f, hord_g, hsig, hnotcoh, hlow_eq, hup_eq, ?_⟩
  rw [hlow_eq, hup_eq]
  exact lt_irrefl _

/-- **Non-degenerate joint-hypothesis witness** for `existsUnique_isBranchConjugacyMap_and_eq_cdf`
and `branchConjugacyMap_holder_spectrum` using the `(3, 4)` Cantor IFS and the doubling IFS
(Example 5.4). -/
theorem exists_nondegenerate_branchConjugacyMap_holder_spectrum_witness :
    ∃ (V_f V_g : Set ℝ)
      (h_f : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 3) / 4)
        (Icc 0 1) V_f)
      (h_g : IsConformalIFS
        (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
        (Icc 0 1) V_g)
      (Θ : ℝ → ℝ),
      h_g.limitSet = Icc 0 1 ∧
      IsBranchConjugacyMap h_f h_g Θ ∧
      birkhoffRatioLower (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) <
        birkhoffRatioUpper (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g) ∧
      (∀ α ∈ Icc
          (birkhoffRatioLower (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g))
          (birkhoffRatioUpper (oneDimGeometricPotential h_f) (oneDimGeometricPotential h_g)),
        dimH (Real.pointwiseHolderLevelSet Θ α) =
          ENNReal.ofReal (sftBetaStar (FullRel (Fin 2)) (oneDimGeometricPotential h_f)
            (oneDimGeometricPotential h_g) α) ∧
        dimH (Real.simplePointwiseHolderLevelSet Θ α) =
          ENNReal.ofReal (sftBetaStar (FullRel (Fin 2)) (oneDimGeometricPotential h_f)
            (oneDimGeometricPotential h_g) α)) := by
  obtain ⟨δ_f, _, h_f'⟩ := exists_affineTwoBranch_isConformalIFS
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  obtain ⟨δ_g, _, h_g'⟩ := exists_affineTwoBranch_isConformalIFS
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq_f : (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (1 / 3 : ℝ) * x else
      fun x ↦ (1 / 4 : ℝ) * x + (1 - 1 / 4)) =
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 3) / 4) := by
    ext i x; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp <;> ring
  have heq_g : (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (1 / 2 : ℝ) * x else
      fun x ↦ (1 / 2 : ℝ) * x + (1 - 1 / 2)) =
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) := by
    ext i x; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp <;> ring
  let h_f : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 3) / 4)
      (Icc 0 1) (Ioo (-δ_f) (1 + δ_f)) := heq_f ▸ h_f'
  let h_g : IsConformalIFS
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2)
      (Icc 0 1) (Ioo (-δ_g) (1 + δ_g)) := heq_g ▸ h_g'
  have h_g_lim : h_g.limitSet = Icc 0 1 := doubling_limitSet_eq_Icc01 h_g
  have hord_f : ∀ i : Fin 2, (hi : i.1 + 1 < 2) →
      sSup ((if i = 0 then fun x : ℝ ↦ x / 3 else fun x : ℝ ↦ (x + 3) / 4) '' Icc (0 : ℝ) 1) ≤
      sInf ((if (⟨i.1 + 1, hi⟩ : Fin 2) = 0 then fun x : ℝ ↦ x / 3 else fun x : ℝ ↦ (x + 3) / 4) ''
        Icc (0 : ℝ) 1) := by
    intro i hi; have hi0 : i = 0 := Fin.ext (by omega); subst hi0
    rw [show (⟨(0 : Fin 2).1 + 1, hi⟩ : Fin 2) = 1 from rfl]
    simp only [↓reduceIte, one_ne_zero]
    refine csSup_le ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_csInf ⟨3 / 4, 0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [hx.1, hx.2, hy.1, hy.2]
  have hord_g : ∀ i : Fin 2, (hi : i.1 + 1 < 2) →
      sSup ((if i = 0 then fun x : ℝ ↦ x / 2 else fun x : ℝ ↦ (x + 1) / 2) '' Icc (0 : ℝ) 1) ≤
      sInf ((if (⟨i.1 + 1, hi⟩ : Fin 2) = 0 then fun x : ℝ ↦ x / 2 else fun x : ℝ ↦ (x + 1) / 2) ''
        Icc (0 : ℝ) 1) := by
    intro i hi; have hi0 : i = 0 := Fin.ext (by omega); subst hi0
    rw [show (⟨(0 : Fin 2).1 + 1, hi⟩ : Fin 2) = 1 from rfl]
    simp only [↓reduceIte, one_ne_zero]
    refine csSup_le ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_csInf ⟨1 / 2, 0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [hx.1, hx.2, hy.1, hy.2]
  have hsig : SameBranchSignature
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 3 else fun x ↦ (x + 3) / 4)
      (fun i : Fin 2 ↦ if i = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) := by
    rw [sameBranchSignature_iff]; intro i
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp; norm_num
  have hnotcoh : ¬ ∃ c : ℝ, IsFullShiftCohomologous (oneDimGeometricPotential h_g)
      (c • oneDimGeometricPotential h_f) := by
    rintro ⟨c, hcoh⟩
    let ω₀ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 0, fun _ ↦ trivial⟩
    let ω₁ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 1, fun _ ↦ trivial⟩
    have hshift0 : oneSidedMarkovShift (FullRel (Fin 2)) ω₀ = ω₀ := by ext k; rfl
    have hshift1 : oneSidedMarkovShift (FullRel (Fin 2)) ω₁ = ω₁ := by ext k; rfl
    have heq0 : oneDimGeometricPotential h_g ω₀ = c * oneDimGeometricPotential h_f ω₀ :=
      periodicSeq_const_eq_of_isFullShiftCohomologous_smul h_g h_f hcoh 0
    have heq1 : oneDimGeometricPotential h_g ω₁ = c * oneDimGeometricPotential h_f ω₁ :=
      periodicSeq_const_eq_of_isFullShiftCohomologous_smul h_g h_f hcoh 1
    have hf0 : oneDimGeometricPotential h_f ω₀ = Real.log (3 : ℝ)⁻¹ := by
      rw [oneDimGeometricPotential_apply, hshift0]
      have hd : ∀ y : ℝ, deriv (fun x : ℝ ↦ x / 3) y = (3 : ℝ)⁻¹ := fun _ ↦ by
        simp [div_eq_mul_inv]
      change Real.log |deriv (if (0 : Fin 2) = 0 then fun x ↦ x / 3 else fun x ↦ (x + 3) / 4) _| = _
      simp only [↓reduceIte, hd _, abs_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹)]
    have hf1 : oneDimGeometricPotential h_f ω₁ = Real.log (4 : ℝ)⁻¹ := by
      rw [oneDimGeometricPotential_apply, hshift1]
      have hd : ∀ y : ℝ, deriv (fun x : ℝ ↦ (x + 3) / 4) y = (4 : ℝ)⁻¹ := fun y ↦ by
        have heq : (fun x : ℝ ↦ (x + 3) / 4) = (fun x : ℝ ↦ (x + 3) * (4 : ℝ)⁻¹) := by ext x; ring
        rw [heq]
        exact (((hasDerivAt_id y).add_const 3).mul_const (4 : ℝ)⁻¹).deriv.trans (one_mul _)
      change Real.log |deriv (if (1 : Fin 2) = 0 then fun x ↦ x / 3 else fun x ↦ (x + 3) / 4) _| = _
      simp only [one_ne_zero, ↓reduceIte, hd _, abs_of_pos (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)]
    have hg0 : oneDimGeometricPotential h_g ω₀ = Real.log (2 : ℝ)⁻¹ := by
      rw [oneDimGeometricPotential_apply, hshift0]
      have hd : ∀ y : ℝ, deriv (fun x : ℝ ↦ x / 2) y = (2 : ℝ)⁻¹ := fun _ ↦ by
        simp [div_eq_mul_inv]
      change Real.log |deriv (if (0 : Fin 2) = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) _| = _
      simp only [↓reduceIte, hd _, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
    have hg1 : oneDimGeometricPotential h_g ω₁ = Real.log (2 : ℝ)⁻¹ := by
      rw [oneDimGeometricPotential_apply, hshift1]
      have hd : ∀ y : ℝ, deriv (fun x : ℝ ↦ (x + 1) / 2) y = (2 : ℝ)⁻¹ := fun y ↦ by
        have heq : (fun x : ℝ ↦ (x + 1) / 2) = (fun x : ℝ ↦ (x + 1) * (2 : ℝ)⁻¹) := by ext x; ring
        rw [heq]
        exact (((hasDerivAt_id y).add_const 1).mul_const (2 : ℝ)⁻¹).deriv.trans (one_mul _)
      change Real.log |deriv (if (1 : Fin 2) = 0 then fun x ↦ x / 2 else fun x ↦ (x + 1) / 2) _| = _
      simp only [one_ne_zero, ↓reduceIte, hd _, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
    rw [hf0, hg0] at heq0
    rw [hf1, hg1] at heq1
    have hlog2_ne : Real.log (2 : ℝ)⁻¹ ≠ 0 := by
      rw [Real.log_inv, neg_ne_zero]; exact (Real.log_pos one_lt_two).ne'
    have hc_ne : c ≠ 0 := fun hc0 ↦ by rw [hc0, zero_mul] at heq0; exact hlog2_ne heq0
    have h34 : (3 : ℝ) = 4 := inv_injective
      (Real.log_injOn_pos (by norm_num) (by norm_num)
        (mul_left_cancel₀ hc_ne (heq0.symm.trans heq1)))
    norm_num at h34
  obtain ⟨⟨Θ, hΘ, _⟩, _⟩ :=
    existsUnique_isBranchConjugacyMap_and_eq_cdf (by norm_num) h_f h_g h_g_lim hord_f hord_g hsig
  obtain ⟨hgap, hspec, _⟩ := branchConjugacyMap_holder_spectrum (by norm_num) h_f h_g h_g_lim
    hord_f hord_g hsig hnotcoh hΘ
  exact ⟨Ioo (-δ_f) (1 + δ_f), Ioo (-δ_g) (1 + δ_g), h_f, h_g, Θ, h_g_lim, hΘ, hgap, hspec⟩

end CorollaryAndExamples

end Papers.arxiv_2509_11527
