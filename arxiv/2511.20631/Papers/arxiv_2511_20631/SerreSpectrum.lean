module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Ángel Morán
   Ledezma, "Hearing the Serre invariant of a compact $p$-adic analytic manifold",
   arXiv:2511.20631, https://arxiv.org/abs/2511.20631, DOI: https://doi.org/10.1002/mana.70232.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2511_20631.AnalyticTransition
public import Papers.arxiv_2511_20631.PadicCharacter
public import Papers.arxiv_2511_20631.SerreSpectrumCore
public import Papers.arxiv_2511_20631.SerreSpectrumPolydisc
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Topology

/-!
# Hearing the Serre Invariant from the Vladimirov--Zúñiga Spectrum

This module formalizes Section 4.1 (`Theorem \ref{SerreInvariant}`, lines 483–515) of Bradley and
Morán Ledezma, *Hearing the Serre invariant of a compact $p$-adic analytic manifold*
(`arXiv:2511.20631`), together with Tate's canonical $p$-adic additive character and complete
concrete instantiations of `EqualisingAtlas`, `HasNestedAnnulusDecomposition`, and
`IsKozyrevWavelet` on `DisjointPolydisc K r n` ($r \ge 1, n \ge 1$):

1. **Canonical $p$-adic additive character**: `padicCanonicalAddChar` ($\psi_p : \mathbb{Q}_p \to
   \mathbb{C}^\times$) and `padicCanonicalAddChar_conductor_zero` (recalled from
   `Papers.arxiv_2511_20631.PadicCharacter`).
2. **Annular shell integrals and vanishing modulo $q - 1$**: For a nested annulus decomposition
   $U(x) \setminus B = \bigsqcup_{k=r}^{t-1} S_k(x)$ around $x \in B \subseteq U(x)$ and any
   integer exponent $s \in \mathbb{Z}$, each spherical shell integral
   $\int_{S_k(x)} \mu_\omega(x \wedge y)^{-s}\,d\mu_\omega(y) = q^{n(ks - k - 1)}(q^n - 1)$
   is a $q$-adic rational divisible by $q - 1$, so the full annulus integral vanishes modulo
   $q - 1$.
3. **Pointwise and global spectral congruence (`Theorem \ref{SerreInvariant}`)**: For any Kozyrev
   wavelet $\psi$ supported on $B \ni x$ and any $s \in \mathbb{Z}$ (the sharp domain; see
   `Papers/arxiv_2511_20631/README.md` `## Formalization Notes` for non-integer
   $s \in \mathbb{R} \setminus \mathbb{Z}$), the eigenvalue $\lambda_\psi$ of $\Delta_0^s$ is a
   $q$-adic rational satisfying $\lambda_\psi \equiv i(X) \pmod{q - 1}$
   (`waveletEigenvalue_modEq_serreInvariant`, `waveletEigenvalue_forall_modEq_serreInvariant`,
   and `waveletEigenvalue_forall_modEq_of_pairwiseDisjoint`).
4. **Concrete realization on $r \cdot \mathcal{O}_K^n$ (`DisjointPolydisc K r n`)**: We construct
   explicit equalising atlases, nested annulus decompositions, and non-trivial Kozyrev wavelets on
   $r \cdot \mathcal{O}_K^n$ ($r \ge 1, n \ge 1$) for arbitrary character conductor $c \in
   \mathbb{Z}$,
   verifying joint satisfiability of all hypotheses of Proposition 3.2 and Theorem 4.2 and
   recovering $\lambda_\psi \equiv r \pmod{q - 1}$.

## Main declarations

* `Papers.arxiv_2511_20631.padicCanonicalAddChar`,
  `Papers.arxiv_2511_20631.padicCanonicalAddChar_conductor_zero`: canonical $p$-adic additive
  character of conductor $0$.
* `Papers.arxiv_2511_20631.waveletEigenvalue`: the real eigenvalue $\lambda_\psi$ of $\Delta_0^s$
  from Proposition 3.2.
* `Papers.arxiv_2511_20631.isQAdicRat_annulusIntegral`,
  `Papers.arxiv_2511_20631.qRatMod_annulusIntegral_eq_zero`: $q$-adic rationality and vanishing
  modulo $q - 1$ of the annular integral $\int_{U(x) \setminus B} \mu_\omega(x \wedge y)^{-s}\,
  d\mu_\omega(y)$.
* `Papers.arxiv_2511_20631.isQAdicRat_waveletEigenvalue`,
  `Papers.arxiv_2511_20631.waveletEigenvalue_modEq_serreInvariant`,
  `Papers.arxiv_2511_20631.waveletEigenvalue_forall_modEq_serreInvariant`,
  `Papers.arxiv_2511_20631.waveletEigenvalue_forall_modEq_of_pairwiseDisjoint`: pointwise and
  global Theorem 4.2 ($\lambda_\psi \equiv i(X) \pmod{q - 1}$ for $s \in \mathbb{Z}$).
* `Papers.arxiv_2511_20631.disjointPolydiscEqualisingAtlas`,
  `Papers.arxiv_2511_20631.disjointPolydiscWavelet`,
  `Papers.arxiv_2511_20631.disjointPolydiscIsKozyrevWavelet`,
  `Papers.arxiv_2511_20631.disjointPolydisc_waveletEigenvalue_modEq`: concrete realization on
  $r \cdot \mathcal{O}_K^n$.

## Source correspondence

* `SerreNumber.tex` (`arXiv:2511.20631`):
  - Section 4.1, lines 483–515:
    `waveletEigenvalue`, `isQAdicRat_annulusIntegral`, `qRatMod_annulusIntegral_eq_zero`,
    `isQAdicRat_waveletEigenvalue`, `waveletEigenvalue_modEq_serreInvariant`,
    `waveletEigenvalue_forall_modEq_serreInvariant`,
    `waveletEigenvalue_forall_modEq_of_pairwiseDisjoint`.

## Source notes

In `SerreNumber.tex` line 484 (`Theorem \ref{SerreInvariant}`), the exponent is stated as
$s \in \mathbb{R}$, which fails for non-integer $s$ because $\mu_\omega(B)^{1-s} = q^{-nd(1-s)}$ is
irrational (e.g., $q = 3, n = 1, d = 1, s = 1/2$ gives $\lambda_\psi = 2/3 + 1/\sqrt{3}$); see
`Papers/arxiv_2511_20631/ErrataCounterexamples.lean` and `Papers/arxiv_2511_20631/README.md`
(`## Formalization Notes`).
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped BigOperators ENNReal Manifold NNReal Pointwise WithZero

namespace Papers.arxiv_2511_20631

open PaperLib

end Papers.arxiv_2511_20631


public section

namespace Papers.arxiv_2511_20631

open PaperLib

/-! ### 3. Unconditional Joint Non-Vacuity Witness on `ℚ_[3]` -/

section UnconditionalWitness
/-- The Borel measurable space structure on `ℚ_[3]` used for the spectral witness. -/
noncomputable local instance instMeasurableSpacePadic3Spectrum : MeasurableSpace ℚ_[3] :=
  borel ℚ_[3]

local instance instBorelSpacePadic3Spectrum : BorelSpace ℚ_[3] := ⟨rfl⟩

/-- **Unconditional joint non-vacuity witness for Theorem 4.2:**
Over `K = ℚ_[3]` ($q = 3$, $q - 1 = 2$) with canonical additive character
`padicCanonicalAddChar 3` and exponent `s = 2 : ℤ`:
- On `DisjointPolydisc (ℚ_[3]) 2 1` (`r = 2, n = 1`), there exist a genuine nonzero Kozyrev
  wavelet `ψ₂` (`ψ₂ x₂ ≠ 0`) and atlas ball `largestBall ... x₂` such that
  `∀ z, Δ_0^2 ψ₂ z = λ₂ * ψ₂ z` and `λ₂ ≡ (2 : ZMod 2) = 0`,
- On `DisjointPolydisc (ℚ_[3]) 1 1` (`r = 1, n = 1`), there exist a genuine nonzero Kozyrev
  wavelet `ψ₁` (`ψ₁ x₁ ≠ 0`) and atlas ball `largestBall ... x₁` such that
  `∀ z, Δ_0^2 ψ₁ z = λ₁ * ψ₁ z` and `λ₁ ≡ (1 : ZMod 2) = 1` (distinguishing the two Serre
  invariants via the Vladimirov--Zúñiga spectrum). -/
theorem theorem_4_2_unconditional_witness :
    let _ := disjointPolydiscChartedSpace (ℚ_[3]) 2 1
    let _ := disjointPolydisc_hasGroupoid (ℚ_[3]) 2 1
    let _ := disjointPolydiscChartedSpace (ℚ_[3]) 1 1
    let _ := disjointPolydisc_hasGroupoid (ℚ_[3]) 1 1
    ∃ (ψ₂ : LocallyConstant (DisjointPolydisc (ℚ_[3]) 2 1) ℂ)
      (x₂ : DisjointPolydisc (ℚ_[3]) 2 1)
      (B₂ : Set (DisjointPolydisc (ℚ_[3]) 2 1))
      (hψ₂ : IsKozyrevWavelet (ℚ_[3])
        (disjointPolydiscEqualisingAtlas (ℚ_[3]) 2 1 (by omega)) ψ₂ x₂ B₂)
      (hU₂ : IsAtlasBall (ℚ_[3]) (disjointPolydiscEqualisingAtlas (ℚ_[3]) 2 1 (by omega))
        (largestBall (ℚ_[3]) (disjointPolydiscEqualisingAtlas (ℚ_[3]) 2 1 (by omega)) x₂) 0)
      (ψ₁ : LocallyConstant (DisjointPolydisc (ℚ_[3]) 1 1) ℂ)
      (x₁ : DisjointPolydisc (ℚ_[3]) 1 1)
      (B₁ : Set (DisjointPolydisc (ℚ_[3]) 1 1))
      (hψ₁ : IsKozyrevWavelet (ℚ_[3])
        (disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1 le_rfl) ψ₁ x₁ B₁)
      (hU₁ : IsAtlasBall (ℚ_[3]) (disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1 le_rfl)
        (largestBall (ℚ_[3]) (disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1 le_rfl) x₁) 0),
      ψ₂ x₂ ≠ 0 ∧
      (∀ z, vladimirovZunigaOp (ℚ_[3]) (disjointPolydiscEqualisingAtlas (ℚ_[3]) 2 1 (by omega))
        2 ψ₂ z =
        (waveletEigenvalue (ℚ_[3]) (disjointPolydiscEqualisingAtlas (ℚ_[3]) 2 1 (by omega)) 2
          x₂ B₂ : ℂ) * ψ₂ z) ∧
      qRatMod (ℚ_[3]) (isQAdicRat_waveletEigenvalue (ℚ_[3])
        (disjointPolydiscEqualisingAtlas (ℚ_[3]) 2 1 (by omega)) 2 hψ₂ hU₂) = 0 ∧
      ψ₁ x₁ ≠ 0 ∧
      (∀ z, vladimirovZunigaOp (ℚ_[3]) (disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1 le_rfl)
        2 ψ₁ z =
        (waveletEigenvalue (ℚ_[3]) (disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1 le_rfl) 2
          x₁ B₁ : ℂ) * ψ₁ z) ∧
      qRatMod (ℚ_[3]) (isQAdicRat_waveletEigenvalue (ℚ_[3])
        (disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1 le_rfl) 2 hψ₁ hU₁) = 1 := by
  let _ := disjointPolydiscChartedSpace (ℚ_[3]) 2 1
  let _ := disjointPolydisc_hasGroupoid (ℚ_[3]) 2 1
  let _ := disjointPolydiscChartedSpace (ℚ_[3]) 1 1
  let _ := disjointPolydisc_hasGroupoid (ℚ_[3]) 1 1
  have hc := (padicCanonicalAddChar_conductor_zero 3).1
  have hc_nontriv := (padicCanonicalAddChar_conductor_zero 3).2
  let ϖ : (ℚ_[3])ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  have hϖ : TauCeti.normalizedValuation (ℚ_[3]) ϖ = .ofAdd 1 :=
    (ofAdd_toAdd _).symm.trans (congrArg Multiplicative.ofAdd (by simp [ϖ]))
  let j : Fin 1 → 𝓀[ℚ_[3]] := fun _ ↦ 1
  have hj : j ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  let x₂ : DisjointPolydisc (ℚ_[3]) 2 1 := (0, 0)
  let B₂ := (disjointPolydiscChart (ℚ_[3]) 2 1 0).symm '' coordBall (ℚ_[3]) 1 0 1
  let ψ₂ := disjointPolydiscWavelet (ℚ_[3]) hc 1 hϖ (0 : Fin 2) 0 j
  let hψ₂ := disjointPolydiscIsKozyrevWavelet (ℚ_[3]) 2 1 (by omega) 0 hc hc_nontriv hϖ 0 1 hj
  let hU₂ := disjointPolydisc_largestBall_isAtlasBall (ℚ_[3]) 2 1 (by omega) 0
  let x₁ : DisjointPolydisc (ℚ_[3]) 1 1 := (0, 0)
  let B₁ := (disjointPolydiscChart (ℚ_[3]) 1 1 0).symm '' coordBall (ℚ_[3]) 1 0 1
  let ψ₁ := disjointPolydiscWavelet (ℚ_[3]) hc 1 hϖ (0 : Fin 1) 0 j
  let hψ₁ := disjointPolydiscIsKozyrevWavelet (ℚ_[3]) 1 1 le_rfl 0 hc hc_nontriv hϖ 0 1 hj
  let hU₁ := disjointPolydisc_largestBall_isAtlasBall (ℚ_[3]) 1 1 le_rfl 0
  have hglobal₂ := waveletEigenvalue_forall_modEq_of_pairwiseDisjoint (ℚ_[3])
    (disjointPolydiscEqualisingAtlas (ℚ_[3]) 2 1 (by omega)) 2
    (disjointPolydiscEqualisingAtlas_pairwiseDisjoint (ℚ_[3]) 2 1 (by omega)) hψ₂ hU₂
  have hglobal₁ := waveletEigenvalue_forall_modEq_of_pairwiseDisjoint (ℚ_[3])
    (disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1 le_rfl) 2
    (disjointPolydiscEqualisingAtlas_pairwiseDisjoint (ℚ_[3]) 1 1 le_rfl) hψ₁ hU₁
  exact ⟨ψ₂, x₂, B₂, hψ₂, hU₂, ψ₁, x₁, B₁, hψ₁, hU₁,
    hψ₂.apply_center_ne_zero (ℚ_[3]), hglobal₂.1,
    by rw [disjointPolydisc_waveletEigenvalue_modEq (ℚ_[3]) 2 1 (by omega) 0 hc hc_nontriv hϖ
        0 1 hj 2, Padic.natCard_residueField 3]; decide,
    hψ₁.apply_center_ne_zero (ℚ_[3]), hglobal₁.1,
    by rw [disjointPolydisc_waveletEigenvalue_modEq (ℚ_[3]) 1 1 le_rfl 0 hc hc_nontriv hϖ
        0 1 hj 2, Padic.natCard_residueField 3]; decide⟩

/-- **Unconditional `NerveConnected` witness for Theorem 4.2:**
Instantiates `waveletEigenvalue_forall_modEq_serreInvariant` with `NerveConnected (ℚ_[3]) 𝒜`,
`IsAtlasBall (ℚ_[3]) 𝒜 (largestBall (ℚ_[3]) 𝒜 x) 0`, and `hcont` simultaneously on an explicit
2-chart overlapping equalising atlas on `DisjointPolydisc (ℚ_[3]) 1 1` (`U₀ = Set.univ`,
`U₁ = c₀ ⁻¹' (1 + 3ℤ_3)`), yielding `ψ x ≠ 0`, `∀ z, Δ_0^2 ψ z = λ_ψ * ψ z`, and
`qRatMod = manifoldSerreInvariant = 1`. -/
theorem theorem_4_2_nerveConnected_unconditional_witness :
    ∃ (cs : ChartedSpace (Fin 1 → ℚ_[3]) (DisjointPolydisc (ℚ_[3]) 1 1)),
      let _ := cs
      ∃ (hg : HasGroupoid (DisjointPolydisc (ℚ_[3]) 1 1) (analyticGroupoid (ℚ_[3]) 1)),
      let _ := hg
      ∃ (ω : NowhereVanishingAnalyticForm (ℚ_[3]) 1 (DisjointPolydisc (ℚ_[3]) 1 1))
        (μω : AnalyticVolumeMeasure (ℚ_[3]) ω)
        (𝒜 : EqualisingAtlas.{0, 0, 0} (ℚ_[3]) 1 (DisjointPolydisc (ℚ_[3]) 1 1) μω)
        (ψ : LocallyConstant (DisjointPolydisc (ℚ_[3]) 1 1) ℂ)
        (x : DisjointPolydisc (ℚ_[3]) 1 1) (B : Set (DisjointPolydisc (ℚ_[3]) 1 1))
        (hψ : IsKozyrevWavelet (ℚ_[3]) 𝒜 ψ x B) (i₀ : 𝒜.Index) (a₀ : Fin 1 → ℚ_[3])
        (hr_eq : 𝒜.equalising_depth ≤ 0)
        (hsub₀ : coordBall (ℚ_[3]) 1 a₀ 0 ⊆ (𝒜.chart i₀).target)
        (hU_eq : largestBall (ℚ_[3]) 𝒜 x = (𝒜.chart i₀).symm '' coordBall (ℚ_[3]) 1 a₀ 0),
        NerveConnected (ℚ_[3]) 𝒜 ∧
        (∃ i j : 𝒜.Index, i ≠ j ∧ NerveAdjacent (ℚ_[3]) 𝒜 i j) ∧
        (∀ (B' : Set (DisjointPolydisc (ℚ_[3]) 1 1)) (m' : ℤ),
          IsAtlasBall (ℚ_[3]) 𝒜 B' m' → (B' ∩ B).Nonempty → B' ⊆ (𝒜.chart i₀).source) ∧
        ψ x ≠ 0 ∧ (∀ z, vladimirovZunigaOp (ℚ_[3]) 𝒜 (2 : ℝ) ψ z =
          (waveletEigenvalue (ℚ_[3]) 𝒜 (2 : ℝ) x B : ℂ) * ψ z) ∧
        qRatMod (ℚ_[3]) (isQAdicRat_waveletEigenvalue (ℚ_[3]) 𝒜 2 hψ
          ⟨hr_eq, i₀, a₀, hsub₀, hU_eq⟩) =
          manifoldSerreInvariant (ℚ_[3]) 1 (DisjointPolydisc (ℚ_[3]) 1 1) ∧
        manifoldSerreInvariant (ℚ_[3]) 1 (DisjointPolydisc (ℚ_[3]) 1 1) = 1 := by
  let c₀ := disjointPolydiscChart (ℚ_[3]) 1 1 0
  have hc₀_src : c₀.source = Set.univ := by
    ext p; rw [disjointPolydiscChart_source]; simp [Subsingleton.elim p.1 0]
  have hc₀_cont : Continuous c₀ := continuous_pi fun j ↦ (continuous_subtype_val.comp
    ((continuous_apply j).comp continuous_snd)).congr fun p ↦
    (disjointPolydiscChart_apply (ℚ_[3]) 1 1 0 p j).symm
  let U₁ : Set (DisjointPolydisc (ℚ_[3]) 1 1) := c₀ ⁻¹' coordBall (ℚ_[3]) 1 (fun _ ↦ 1) 1
  have hU₁_open : IsOpen U₁ := (isClopen_coordBall (ℚ_[3]) 1 (fun _ ↦ 1) 1).isOpen.preimage hc₀_cont
  let c₁ := c₀.restrOpen U₁ hU₁_open
  let cs : ChartedSpace (Fin 1 → ℚ_[3]) (DisjointPolydisc (ℚ_[3]) 1 1) :=
    { atlas := Set.range ![c₀, c₁], chartAt := fun _ ↦ c₀
      mem_chart_source := fun _ ↦ by rw [hc₀_src]; trivial, chart_mem_atlas := fun _ ↦ ⟨0, rfl⟩ }
  have hfun : ∀ e ∈ cs.atlas, (e : DisjointPolydisc (ℚ_[3]) 1 1 → Fin 1 → ℚ_[3]) = c₀ := by
    rintro e ⟨k, rfl⟩; fin_cases k <;> [rfl; exact c₀.coe_restrOpen hU₁_open]
  have hsrc : ∀ e ∈ cs.atlas, e.source ⊆ c₀.source := fun _ _ _ _ ↦ by rw [hc₀_src]; trivial
  let _ := cs
  have hg : HasGroupoid (DisjointPolydisc (ℚ_[3]) 1 1) (analyticGroupoid (ℚ_[3]) 1) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ ↦ ?_⟩
    have htr : ∀ z ∈ (e₁.symm ≫ₕ e₂).source, (e₁.symm ≫ₕ e₂) z = z := fun z hz ↦ by
      change e₂ (e₁.symm z) = z; rw [hfun e₂ he₂, ← hfun e₁ he₁, e₁.right_inv hz.1]
    have hinv : ∀ z ∈ (e₁.symm ≫ₕ e₂).target, (e₁.symm ≫ₕ e₂).symm z = z := fun z hz ↦
      (htr _ ((e₁.symm ≫ₕ e₂).map_target hz)).symm.trans ((e₁.symm ≫ₕ e₂).right_inv hz)
    exact (mem_analyticGroupoid_iff (ℚ_[3])).mpr
      ⟨isPadicAnalyticOn_of_eqOn_id (ℚ_[3]) (e₁.symm ≫ₕ e₂).open_source htr,
       isPadicAnalyticOn_of_eqOn_id (ℚ_[3]) (e₁.symm ≫ₕ e₂).open_target hinv⟩
  let _ := hg
  let ω : NowhereVanishingAnalyticForm (ℚ_[3]) 1 (DisjointPolydisc (ℚ_[3]) 1 1) :=
    { coeff := fun _ _ ↦ 1
      analyticOn_coeff := fun e _ ↦ analyticOnNhd_const_localField (ℚ_[3]) 1 e.target
      coeff_ne_zero := fun _ _ _ _ ↦ one_ne_zero
      cocycle := fun e₁ he₁ e₂ he₂ z hz ↦ by
        have hev : (↑(e₁.symm ≫ₕ e₂) : (Fin 1 → ℚ_[3]) → Fin 1 → ℚ_[3]) =ᶠ[𝓝 z] id :=
          Filter.eventuallyEq_of_mem ((e₁.symm ≫ₕ e₂).open_source.mem_nhds hz) fun w hw ↦ by
            change e₂ (e₁.symm w) = w; rw [hfun e₂ he₂, ← hfun e₁ he₁, e₁.right_inv hw.1]
        dsimp only; rw [fderiv_det_eq_one_of_eventuallyEq_id (ℚ_[3]) hev, mul_one] }
  let μ : Measure (DisjointPolydisc (ℚ_[3]) 1 1) :=
    Measure.map c₀.symm ((haarProd (ℚ_[3]) 1).restrict (coordBall (ℚ_[3]) 1 0 0))
  have hμ_univ : μ Set.univ = 1 := by
    rw [Measure.map_apply (measurable_disjointPolydiscChart_symm (ℚ_[3]) 1 1 0) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, haarProd_coordBall_zero_zero]
  let μω : AnalyticVolumeMeasure (ℚ_[3]) ω :=
    { measure := μ, isFiniteMeasure := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
      measure_eq_chart_integral := fun e he A hA hAsub ↦ by
        have himg_eq : c₀.symm ⁻¹' A ∩ coordBall (ℚ_[3]) 1 0 0 = e '' A := by
          ext z; simp only [mem_inter_iff, mem_preimage, mem_image]
          refine ⟨fun ⟨hzA, hz0⟩ ↦ ⟨c₀.symm z, hzA, ?_⟩, fun ⟨p, hpA, hp⟩ ↦ ?_⟩
          · rw [hfun e he, c₀.right_inv ((disjointPolydiscChart_target (ℚ_[3]) 1 1 0).symm ▸ hz0)]
          · subst hp; have hpc := hsrc e he (hAsub hpA); rw [hfun e he]
            exact ⟨by rwa [c₀.left_inv hpc],
              (disjointPolydiscChart_target (ℚ_[3]) 1 1 0) ▸ c₀.map_source hpc⟩
        rw [Measure.map_apply (measurable_disjointPolydiscChart_symm (ℚ_[3]) 1 1 0) hA,
          Measure.restrict_apply (measurable_disjointPolydiscChart_symm (ℚ_[3]) 1 1 0 hA), himg_eq]
        simp [ω] }
  have hnot0 : ((0 : Fin 1), (0 : Fin 1 → 𝒪[ℚ_[3]])) ∉ c₁.source := fun h0 ↦ by
    have hval := (h0.2 : _ ∈ _) 0
    change disjointPolydiscChart (ℚ_[3]) 1 1 0 ((0 : Fin 1), (0 : Fin 1 →
      𝒪[ℚ_[3]])) 0 - 1 ∈ _ at hval
    rw [disjointPolydiscChart_apply] at hval
    change ((0 : 𝒪[ℚ_[3]]) : ℚ_[3]) - 1 ∈ UnitaryDoubling.valBall (ℚ_[3]) 1 at hval
    rw [ZeroMemClass.coe_zero, zero_sub] at hval
    have h1 := LocalField.mem_valBall_iff_normalizedAbsoluteValue_le.mp
      (UnitaryDoubling.neg_mem_valBall hval)
    simp only [neg_neg, AbsoluteValue.map_one, zpow_neg, zpow_one, Padic.natCard_residueField 3,
      Nat.cast_ofNat] at h1
    exact absurd (NNRat.coe_le_coe.mpr h1) (by norm_num)
  let 𝒜 : EqualisingAtlas.{0, 0, 0} (ℚ_[3]) 1 (DisjointPolydisc (ℚ_[3]) 1 1) μω :=
    { Index := Fin 2, fintypeIndex := inferInstance, nonemptyIndex := ⟨0⟩
      chart := ![c₀, c₁], chart_mem_atlas := fun i ↦ ⟨i, rfl⟩
      iUnion_source := Subset.antisymm (subset_univ _) fun p _ ↦
        mem_iUnion.mpr ⟨0, by change p ∈ c₀.source; rw [hc₀_src]; trivial⟩
      distinct_sources := fun i j hij ↦ by
        have h0 : ((0 : Fin 1), (0 : Fin 1 → 𝒪[ℚ_[3]])) ∈ c₀.source := hc₀_src ▸ trivial
        fin_cases i <;> fin_cases j <;>
          [rfl; exact False.elim (hnot0 (hij ▸ h0)); exact False.elim (hnot0 (hij.symm ▸ h0)); rfl]
      equalising_depth := 0
      equalising := fun i j a m _ hsub _himg ↦ ⟨a, by
        ext z; simp only [mem_image]
        refine ⟨?_, fun hz ↦ ⟨(![c₀, c₁] i).symm z, ⟨z, hz, rfl⟩, ?_⟩⟩
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          rwa [hfun (![c₀, c₁] j) ⟨j, rfl⟩, ← hfun (![c₀, c₁] i) ⟨i, rfl⟩,
            (![c₀, c₁] i).right_inv (hsub hw)]
        · rw [hfun (![c₀, c₁] j) ⟨j, rfl⟩, ← hfun (![c₀, c₁] i) ⟨i, rfl⟩,
            (![c₀, c₁] i).right_inv (hsub hz)]⟩
      coeff_abs_const_on_ball := fun _ _ _ _ _ ↦ ⟨0, fun _ _ ↦ by simp [ω]⟩ }
  have hc := (padicCanonicalAddChar_conductor_zero 3).1
  have hc_nontriv := (padicCanonicalAddChar_conductor_zero 3).2
  let ϖ : (ℚ_[3])ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  have hϖ : TauCeti.normalizedValuation (ℚ_[3]) ϖ = .ofAdd 1 :=
    (ofAdd_toAdd _).symm.trans (congrArg Multiplicative.ofAdd (by simp [ϖ]))
  let x : DisjointPolydisc (ℚ_[3]) 1 1 := (0, 0)
  let B : Set (DisjointPolydisc (ℚ_[3]) 1 1) := c₀.symm '' coordBall (ℚ_[3]) 1 0 1
  have hsubB : coordBall (ℚ_[3]) 1 0 1 ⊆ (𝒜.chart 0).target :=
    (disjointPolydiscChart_target (ℚ_[3]) 1 1 0).symm ▸ coordBall_antitone (ℚ_[3]) 1 0 zero_le_one
  let ψ := manifoldKozyrevWavelet (ℚ_[3]) 𝒜 hc 1 hϖ 0 0 hsubB (fun _ ↦ 1)
  let hψ : IsKozyrevWavelet (ℚ_[3]) 𝒜 ψ x B :=
    { χ := padicCanonicalAddChar 3, cond := 0, hc := hc, hc_nontriv := hc_nontriv, ϖ := ϖ,
      hϖ := hϖ, chartIdx := 0, center := 0, depth := 1, depth_ge := zero_le_one,
      ball_subset_target := hsubB, freq := fun _ ↦ 1,
      freq_ne_zero := fun h0 ↦ one_ne_zero (congrFun h0 0),
      x_eq := (disjointPolydiscChart_symm_zero (ℚ_[3]) 1 1 0).symm, ball_eq := rfl,
      eq_wavelet := rfl }
  have hsub₀ : coordBall (ℚ_[3]) 1 0 0 ⊆ (𝒜.chart 0).target :=
    (disjointPolydiscChart_target (ℚ_[3]) 1 1 0).symm ▸ Subset.rfl
  have hU_eq : largestBall (ℚ_[3]) 𝒜 x = (𝒜.chart 0).symm '' coordBall (ℚ_[3]) 1 0 0 := by
    refine Subset.antisymm (fun p _ ↦ ⟨c₀ p, ?_, c₀.left_inv (hc₀_src ▸ trivial)⟩) ?_
    · simp only [coordBall_zero_zero, Set.mem_ofPred_eq]
      exact fun j ↦ by rw [disjointPolydiscChart_apply]; exact (p.2 j).2
    · exact isAtlasBall_subset_largestBall (ℚ_[3]) ⟨le_rfl, 0, 0, hsub₀, rfl⟩
        ⟨0, self_mem_coordBall (ℚ_[3]) 1 0 0, disjointPolydiscChart_symm_zero (ℚ_[3]) 1 1 0⟩
  have hadj01 : NerveAdjacent (ℚ_[3]) 𝒜 0 1 :=
    ⟨((0 : Fin 1), (fun _ : Fin 1 ↦ (1 : 𝒪[ℚ_[3]]))), hc₀_src ▸ trivial,
      ⟨hc₀_src ▸ trivial, fun j ↦ by
        change disjointPolydiscChart (ℚ_[3]) 1 1 0 (0, fun _ ↦ 1) j - 1 ∈ _
        rw [disjointPolydiscChart_apply, OneMemClass.coe_one, sub_self]
        exact UnitaryDoubling.zero_mem_valBall 1⟩⟩
  have hconn : NerveConnected (ℚ_[3]) 𝒜 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact .refl | exact .single hadj01 |
        exact .single ⟨_, hadj01.choose_spec.2, hadj01.choose_spec.1⟩
  have hcont : ∀ (B' : Set (DisjointPolydisc (ℚ_[3]) 1 1)) (m' : ℤ),
      IsAtlasBall (ℚ_[3]) 𝒜 B' m' → (B' ∩ B).Nonempty → B' ⊆ (𝒜.chart 0).source :=
    fun _ _ _ _ _ _ ↦ hc₀_src ▸ trivial
  obtain ⟨hglobal, hmod⟩ := waveletEigenvalue_forall_modEq_serreInvariant (ℚ_[3]) 𝒜 2 hψ le_rfl
    hsub₀ hU_eq hcont
  have hμω_univ : μω.measure.real Set.univ = 1 := by
    change μ.real Set.univ = 1; simp [Measure.real, hμ_univ]
  have huniv_rat : IsQAdicRat (ℚ_[3]) (μω.measure.real Set.univ) :=
    (isQAdicRat_def (ℚ_[3]) _).mpr ⟨1, 0, by simp [hμω_univ]⟩
  have hinv1 : manifoldSerreInvariant (ℚ_[3]) 1 (DisjointPolydisc (ℚ_[3]) 1 1) = 1 := by
    rw [← serreInvariant_eq_manifoldSerreInvariant (ℚ_[3]) μω huniv_rat, serreInvariant_def,
      qRatMod_eq_of_eq (ℚ_[3]) huniv_rat 1 0 (by simp [hμω_univ]), Int.cast_one]
  exact ⟨cs, hg, ω, μω, 𝒜, ψ, x, B, hψ, 0, 0, le_rfl, hsub₀, hU_eq, hconn,
    ⟨(0 : Fin 2), (1 : Fin 2), Fin.zero_ne_one, hadj01⟩, hcont,
    hψ.apply_center_ne_zero (ℚ_[3]), hglobal, hmod, hinv1⟩

end UnconditionalWitness

end Papers.arxiv_2511_20631
