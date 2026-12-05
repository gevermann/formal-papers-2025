module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Beslikas, "Composition Operators
   and Rational Inner Functions II: Boundedness between two different Bergman Spaces",
   arXiv:2509.04366, https://arxiv.org/abs/2509.04366. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_04366/README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.BidiscComposition
public import Papers.arxiv_2509_04366.LojasiewiczBound
public import Papers.arxiv_2509_04366.RationalInner

/-!
# Main Composition Operator Boundedness Theorems on Bidisc Weighted Bergman Spaces

Assembles the Carleson measure criterion (`Complex.bidiscCompOp_bounded_iff_carleson`), automatic
non-constancy for stable polynomials with finite/unique torus zero loci (`RationalInner`),
uniform-in-$\zeta$ Łojasiewicz lower bounds (`LojasiewiczBound`), and boundary-product volume
bounds with logarithmic absorption (`VolumeEstimate`) to prove the main theorem and Section 3
examples of `arXiv:2509.04366`:

* `Papers.arxiv_2509_04366.lemma_carleson_criterion`:
  faithful restatement of Lemma 2.1 (`Complex.bidiscCompOp_bounded_iff_carleson`) in
  `namespace Papers.arxiv_2509_04366`.
* `Papers.arxiv_2509_04366.theorem_bounded_of_finite_torusZeros`,
  `Papers.arxiv_2509_04366.theorem_bounded`:
  main boundedness theorem (Theorem 2.5): for polynomials $p_1, p_2$ stable on
  $\mathbb{D}^2$ having finitely many (in particular, a unique) zeros on $\mathbb{T}^2$, there
  exists $q > 0$ such that
  $C_\Phi : A^2_{\beta/(2q) - 2}(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$ is bounded for all
  $\beta > 2q$, where $\Phi = (\widetilde{p}_1/p_1, \widetilde{p}_2/p_2)$.
* `Papers.arxiv_2509_04366.kneseRif_sub_torus_lower`,
  `Papers.arxiv_2509_04366.theorem_knese_diagonal_bounded`,
  `Papers.arxiv_2509_04366.twistedKneseRif_sub_torus_lower`,
  `Papers.arxiv_2509_04366.theorem_twistedKnesePair_bounded`:
  explicit Łojasiewicz exponent $q = 2$ via Knese's sum-of-squares formula and rotational
  invariance, proving boundedness of $C_{(\varphi, \varphi)}$ and $C_{\Phi_{A, B}}$ from
  $A^2_{\beta/4 - 2}(\mathbb{D}^2)$ to $A^2_\beta(\mathbb{D}^2)$ for all $\beta > 4$ and
  $A, B \in \mathbb{T}$ (Section 3, lines 103–108), plus non-vacuous joint instantiations.

## Source correspondence

* `main.tex` (`arXiv:2509.04366`):
  - Section 2, Lemma 2.1 (lines 44–47): `lemma_carleson_criterion`.
  - Section 2, Theorem 2.5 (`\label{bounded}`, lines 72–100):
    `theorem_bounded_of_finite_torusZeros`, `theorem_bounded`.
  - Section 3 (`Comments`, lines 103–108): `kneseRif_sub_torus_lower`,
    `theorem_knese_diagonal_bounded`, `twistedKneseRif_sub_torus_lower`,
    `theorem_twistedKnesePair_bounded`, and `joint_nonvacuity_example`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_04366

open Filter MeasureTheory Metric MvPolynomial Set Topology
open scoped ENNReal Real

/-! ### Carleson Measure Criterion (Lemma 2.1) -/

private lemma weightedBidiscMeasure_inter_bidisc (β : ℝ) (A : Set (ℂ × ℂ)) :
    Complex.weightedBidiscMeasure β A =
      Complex.weightedBidiscMeasure β (A ∩ Complex.bidisc) := by
  have hzero : Complex.weightedBidiscMeasure β Complex.bidiscᶜ = 0 :=
    ae_iff.mp (Complex.ae_mem_bidisc_weightedBidiscMeasure β)
  apply le_antisymm
  · calc Complex.weightedBidiscMeasure β A
        ≤ Complex.weightedBidiscMeasure β ((A ∩ Complex.bidisc) ∪ Complex.bidiscᶜ) :=
          measure_mono fun x hx ↦ by
            by_cases hB : x ∈ Complex.bidisc
            · exact Or.inl ⟨hx, hB⟩
            · exact Or.inr hB
      _ ≤ Complex.weightedBidiscMeasure β (A ∩ Complex.bidisc) +
            Complex.weightedBidiscMeasure β Complex.bidiscᶜ := measure_union_le _ _
      _ = Complex.weightedBidiscMeasure β (A ∩ Complex.bidisc) := by rw [hzero, add_zero]
  · exact measure_mono Set.inter_subset_left

/-- **Lemma 2.1** (`main.tex`, lines 44–47): for any holomorphic self-map
$\Phi : \mathbb{D}^2 \to \mathbb{D}^2$ and weights $a > -1$, $\beta \in \mathbb{R}$, the
composition operator $C_\Phi : A^2_a(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$ is bounded if and
only if there exists $C > 0$ such that
$V_\beta(\Phi^{-1}(S(\zeta, \delta))) \le C V_a(S(\zeta, \delta))$ for all $\zeta \in \mathbb{T}^2$
and $\delta \in (0, 2)^2$. -/
theorem lemma_carleson_criterion (a β : ℝ) [Fact (-1 < a)]
    {Φ : ℂ × ℂ → ℂ × ℂ} (hΦ_diff : DifferentiableOn ℂ Φ Complex.bidisc)
    (hΦ_maps : MapsTo Φ Complex.bidisc Complex.bidisc) :
    Complex.IsBoundedBidiscCompOp a β Φ ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ ζ ∈ Complex.distinguishedBoundary, ∀ δ : ℝ × ℝ,
          δ.1 ∈ Ioo (0 : ℝ) 2 → δ.2 ∈ Ioo (0 : ℝ) 2 →
            Complex.weightedBidiscMeasure β (Φ ⁻¹' Complex.bidiscCarlesonBox ζ δ) ≤
              ENNReal.ofReal C * Complex.weightedBidiscMeasure a (Complex.bidiscCarlesonBox ζ δ) :=
  Complex.bidiscCompOp_bounded_iff_carleson a β hΦ_diff hΦ_maps

/-! ### Main Boundedness Theorem (Theorem 2.5) -/

/-- Generalization of Theorem 2.5 from unique to finite nonempty $\mathbb{T}^2$
zero sets: if `p₁, p₂` are stable on `Complex.bidisc` and each has a nonempty finite zero locus on
`Complex.distinguishedBoundary`, then there exists `q > 0` such that
`C_Φ : A^2_{β/(2q) - 2}(𝔻²) → A^2_β(𝔻²)` is bounded for all `β > 2 * q`, where
`Φ = rifPair p₁ p₂`. -/
theorem theorem_bounded_of_finite_torusZeros {p₁ p₂ : MvPolynomial (Fin 2) ℂ}
    (hp₁ : IsStableOnBidisc p₁) (hp₂ : IsStableOnBidisc p₂)
    (hτ₁ : ∃ τ ∈ Complex.distinguishedBoundary, evalPair p₁ τ = 0)
    (hτ₂ : ∃ τ ∈ Complex.distinguishedBoundary, evalPair p₂ τ = 0)
    (hfin₁ : {τ ∈ Complex.distinguishedBoundary | evalPair p₁ τ = 0}.Finite)
    (hfin₂ : {τ ∈ Complex.distinguishedBoundary | evalPair p₂ τ = 0}.Finite) :
    ∃ q : ℝ, 0 < q ∧
      ∀ β : ℝ, 2 * q < β → Complex.IsBoundedBidiscCompOp (β / (2 * q) - 2) β (rifPair p₁ p₂) := by
  have hmaps₁ : MapsTo (rifFun p₁) Complex.bidisc (Metric.ball (0 : ℂ) 1) :=
    mapsTo_rifFun_ball_of_finite_torusZeros hp₁ hτ₁ hfin₁
  have hmaps₂ : MapsTo (rifFun p₂) Complex.bidisc (Metric.ball (0 : ℂ) 1) :=
    mapsTo_rifFun_ball_of_finite_torusZeros hp₂ hτ₂ hfin₂
  have hΦ_diff : DifferentiableOn ℂ (rifPair p₁ p₂) Complex.bidisc := by
    have heq : rifPair p₁ p₂ = fun z ↦ (rifFun p₁ z, rifFun p₂ z) := funext (rifPair_def p₁ p₂)
    rw [heq]
    exact (differentiableOn_rifFun hp₁).prodMk (differentiableOn_rifFun hp₂)
  have hΦ_maps : MapsTo (rifPair p₁ p₂) Complex.bidisc Complex.bidisc := by
    intro z hz
    rw [Complex.bidisc_def, rifPair_def]
    exact ⟨hmaps₁ hz, hmaps₂ hz⟩
  obtain ⟨q₁, hq₁, c₁, hc₁, hlow₁⟩ := exists_uniform_rifFun_sub_torus_lower hp₁ hmaps₁
  obtain ⟨q₂, hq₂, c₂, hc₂, hlow₂⟩ := exists_uniform_rifFun_sub_torus_lower hp₂ hmaps₂
  refine ⟨max q₁ q₂, lt_of_lt_of_le hq₁ (le_max_left q₁ q₂), fun β hβ ↦ ?_⟩
  set q : ℝ := max q₁ q₂
  have hq_pos : 0 < q := lt_of_lt_of_le hq₁ (le_max_left q₁ q₂)
  have hβ_pos : 0 < β := by linarith
  have ha_gt : -1 < β / (2 * q) - 2 := by
    have h1 : 1 < β / (2 * q) := (one_lt_div (by positivity)).mpr hβ
    linarith
  have : Fact (-1 < β / (2 * q) - 2) := ⟨ha_gt⟩
  rw [Complex.bidiscCompOp_bounded_iff_carleson (β / (2 * q) - 2) β hΦ_diff hΦ_maps]
  obtain ⟨C₀, hC₀, hvol⟩ :=
    weightedBidiscMeasure_preimage_le_of_two_bounds β q₁ q₂ hβ_pos hq₁ hq₂ c₁⁻¹ c₂⁻¹
      (inv_pos.mpr hc₁) (inv_pos.mpr hc₂)
  obtain ⟨ca₁, _, hca₁, _, hbox⟩ :=
    Complex.weightedBidiscMeasure_bidiscCarlesonBox_bounds (β / (2 * q) - 2)
  refine ⟨C₀ / ca₁, div_pos hC₀ hca₁, fun ζ hζ δ hδ₁ hδ₂ ↦ ?_⟩
  have hζ_norm : ‖ζ.1‖ = 1 ∧ ‖ζ.2‖ = 1 := Complex.mem_distinguishedBoundary_iff.mp hζ
  let S : Set (ℂ × ℂ) := rifPair p₁ p₂ ⁻¹' Complex.bidiscCarlesonBox ζ δ
  have hS_meas : S ∩ Complex.bidisc ⊆
      boundaryProdSublevel ((c₁⁻¹ * δ.1) ^ (1 / q₁)) := by
    refine Subset.trans ?_
      (rifFun_torus_sublevel_subset_boundaryProdSublevel hq₁ hc₁ hlow₁ hζ_norm.1 δ.1)
    intro z ⟨hzS, hzB⟩
    have hbox_mem : rifPair p₁ p₂ z ∈ Complex.bidiscCarlesonBox ζ δ := hzS
    rw [Complex.mem_bidiscCarlesonBox_iff, rifPair_fst] at hbox_mem
    exact ⟨hzB, hbox_mem.1.2⟩
  have hS_meas₂ : S ∩ Complex.bidisc ⊆
      boundaryProdSublevel ((c₂⁻¹ * δ.2) ^ (1 / q₂)) := by
    refine Subset.trans ?_
      (rifFun_torus_sublevel_subset_boundaryProdSublevel hq₂ hc₂ hlow₂ hζ_norm.2 δ.2)
    intro z ⟨hzS, hzB⟩
    have hbox_mem : rifPair p₁ p₂ z ∈ Complex.bidiscCarlesonBox ζ δ := hzS
    rw [Complex.mem_bidiscCarlesonBox_iff, rifPair_snd] at hbox_mem
    exact ⟨hzB, hbox_mem.2.2⟩
  have hV_eq : Complex.weightedBidiscMeasure β S =
      Complex.weightedBidiscMeasure β (S ∩ Complex.bidisc) :=
    weightedBidiscMeasure_inter_bidisc β S
  have hV_le := hvol (S ∩ Complex.bidisc) δ.1 δ.2 hδ₁ hδ₂ hS_meas hS_meas₂
  have hbox_lo := (hbox ζ hζ δ hδ₁ hδ₂).1
  have hexp : β / (2 * q) - 2 + 2 = β / (2 * q) := by ring
  rw [hexp] at hbox_lo
  rw [hV_eq]
  refine hV_le.trans ?_
  calc ENNReal.ofReal (C₀ * (δ.1 ^ (β / (2 * q)) * δ.2 ^ (β / (2 * q))))
      = ENNReal.ofReal (C₀ / ca₁) *
          ENNReal.ofReal (ca₁ * (δ.1 ^ (β / (2 * q)) * δ.2 ^ (β / (2 * q)))) := by
        rw [← ENNReal.ofReal_mul (div_pos hC₀ hca₁).le]
        congr 1
        field_simp [hca₁.ne']
    _ ≤ ENNReal.ofReal (C₀ / ca₁) *
          Complex.weightedBidiscMeasure (β / (2 * q) - 2) (Complex.bidiscCarlesonBox ζ δ) :=
        mul_le_mul_of_nonneg_left hbox_lo zero_le

/-- **Theorem 2.5** (`\label{bounded}`, `main.tex` lines 72–100): let $\Phi = (\phi, \psi)$ with
$\phi = \widetilde{p}_1/p_1$ and $\psi = \widetilde{p}_2/p_2$, where
$p_1, p_2 \in \mathbb{C}[z_1, z_2]$ are stable on $\mathbb{D}^2$ and each has a unique zero on
$\mathbb{T}^2$. Then there exists $q > 0$ such that
$C_\Phi : A^2_{\beta/(2q) - 2}(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$ is bounded for all
$\beta > 2q$. -/
theorem theorem_bounded {p₁ p₂ : MvPolynomial (Fin 2) ℂ}
    (hp₁ : IsStableOnBidisc p₁) (hp₂ : IsStableOnBidisc p₂)
    (huniq₁ : ∃! τ : ℂ × ℂ, τ ∈ Complex.distinguishedBoundary ∧ evalPair p₁ τ = 0)
    (huniq₂ : ∃! τ : ℂ × ℂ, τ ∈ Complex.distinguishedBoundary ∧ evalPair p₂ τ = 0) :
    ∃ q : ℝ, 0 < q ∧
      ∀ β : ℝ, 2 * q < β → Complex.IsBoundedBidiscCompOp (β / (2 * q) - 2) β (rifPair p₁ p₂) := by
  obtain ⟨τ₁, ⟨hτ₁_bd, hτ₁_z⟩, hτ₁_eq⟩ := huniq₁
  obtain ⟨τ₂, ⟨hτ₂_bd, hτ₂_z⟩, hτ₂_eq⟩ := huniq₂
  have hfin₁ : {τ ∈ Complex.distinguishedBoundary | evalPair p₁ τ = 0}.Finite :=
    (Set.finite_singleton τ₁).subset fun τ hτ ↦ hτ₁_eq τ ⟨hτ.1, hτ.2⟩
  have hfin₂ : {τ ∈ Complex.distinguishedBoundary | evalPair p₂ τ = 0}.Finite :=
    (Set.finite_singleton τ₂).subset fun τ hτ ↦ hτ₂_eq τ ⟨hτ.1, hτ.2⟩
  exact theorem_bounded_of_finite_torusZeros hp₁ hp₂ ⟨τ₁, hτ₁_bd, hτ₁_z⟩ ⟨τ₂, hτ₂_bd, hτ₂_z⟩
    hfin₁ hfin₂

/-! ### Explicit Exponent $q = 2$ for Knese and Twisted-Knese Symbols (Section 3) -/

/-- Explicit sum-of-squares Łojasiewicz bound with $q = 2$ for the Knese function $\varphi$:
for every unimodular $\zeta \in \mathbb{T}$ and $z \in \mathbb{D}^2$,
`(1 / 64) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ 2 ≤ ‖kneseRif z - ζ‖`. -/
theorem kneseRif_sub_torus_lower {ζ : ℂ} (hζ : ‖ζ‖ = 1) {z : ℂ × ℂ} (hz : z ∈ Complex.bidisc) :
    (1 / 64 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ 2 ≤ ‖kneseRif z - ζ‖ := by
  have hz_pair := Complex.mem_bidisc_iff.mp hz
  have h1_nn : 0 ≤ 1 - ‖z.1‖ ^ 2 := by nlinarith [norm_nonneg z.1, hz_pair.1]
  have h2_nn : 0 ≤ 1 - ‖z.2‖ ^ 2 := by nlinarith [norm_nonneg z.2, hz_pair.2]
  have hp_ne : evalPair knesePoly z ≠ 0 :=
    (isStableOnBidisc_def knesePoly).mp isStableOnBidisc_knesePoly z hz
  have hp_pos : 0 < ‖evalPair knesePoly z‖ := norm_pos_iff.mpr hp_ne
  have hp_le : ‖evalPair knesePoly z‖ ≤ 4 := by
    rw [evalPair_knesePoly]
    have htri1 : ‖(2 : ℂ) - z.1‖ ≤ ‖(2 : ℂ)‖ + ‖z.1‖ := norm_sub_le _ _
    have htri2 : ‖(2 : ℂ) - z.1 - z.2‖ ≤ ‖(2 : ℂ) - z.1‖ + ‖z.2‖ := norm_sub_le _ _
    have h2 : ‖(2 : ℂ)‖ = 2 := Complex.norm_ofNat 2
    linarith [hz_pair.1, hz_pair.2]
  have hmaps : MapsTo (rifFun knesePoly) Complex.bidisc (Metric.ball (0 : ℂ) 1) :=
    mapsTo_rifFun_ball_of_unique_torusZero isStableOnBidisc_knesePoly unique_torusZero_knesePoly
  have hphi_lt : ‖kneseRif z‖ < 1 := by
    rw [kneseRif_def]
    exact mem_ball_zero_iff.mp (hmaps hz)
  have hrefl_eq : evalPair (reflectPoly knesePoly) z = 2 * z.1 * z.2 - z.1 - z.2 := by
    rw [reflectPoly_knesePoly]
    simp [sub_eq_add_neg]
  have hsum_pos : 0 < ‖evalPair knesePoly z‖ + ‖evalPair (reflectPoly knesePoly) z‖ :=
    add_pos_of_pos_of_nonneg hp_pos (norm_nonneg _)
  have hsum_le : ‖evalPair knesePoly z‖ *
      (‖evalPair knesePoly z‖ + ‖evalPair (reflectPoly knesePoly) z‖) ≤ 32 := by
    have hrefl_le : ‖evalPair (reflectPoly knesePoly) z‖ ≤ 4 := by
      have := norm_reflectPoly_le_of_isStableOnBidisc isStableOnBidisc_knesePoly hz
      linarith
    calc ‖evalPair knesePoly z‖ *
          (‖evalPair knesePoly z‖ + ‖evalPair (reflectPoly knesePoly) z‖)
        ≤ 4 * (4 + 4) := mul_le_mul hp_le (by linarith) hsum_pos.le (by norm_num)
      _ = 32 := by norm_num
  have hSos : (1 / 2 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ 2 ≤
      ‖evalPair knesePoly z‖ ^ 2 - ‖evalPair (reflectPoly knesePoly) z‖ ^ 2 := by
    rw [evalPair_knesePoly, hrefl_eq, knese_sum_of_squares]
    have h1_le_z1 : 1 - ‖z.1‖ ^ 2 ≤ 2 * ‖1 - z.1‖ := by
      have htri : 1 - ‖z.1‖ ≤ ‖1 - z.1‖ := by
        simpa [norm_one] using norm_sub_norm_le (1 : ℂ) z.1
      have hsq : 1 - ‖z.1‖ ^ 2 ≤ 2 * (1 - ‖z.1‖) := by nlinarith [norm_nonneg z.1, hz_pair.1]
      linarith
    have h1_le_z2 : 1 - ‖z.2‖ ^ 2 ≤ 2 * ‖1 - z.2‖ := by
      have htri : 1 - ‖z.2‖ ≤ ‖1 - z.2‖ := by
        simpa [norm_one] using norm_sub_norm_le (1 : ℂ) z.2
      have hsq : 1 - ‖z.2‖ ^ 2 ≤ 2 * (1 - ‖z.2‖) := by nlinarith [norm_nonneg z.2, hz_pair.2]
      linarith
    have hsq1 : (1 - ‖z.1‖ ^ 2) ^ 2 ≤ 4 * ‖1 - z.1‖ ^ 2 := by
      nlinarith [norm_nonneg (1 - z.1)]
    have hsq2 : (1 - ‖z.2‖ ^ 2) ^ 2 ≤ 4 * ‖1 - z.2‖ ^ 2 := by
      nlinarith [norm_nonneg (1 - z.2)]
    have h1_le1 : 1 - ‖z.1‖ ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
    have h2_le1 : 1 - ‖z.2‖ ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
    have hterm1 : (1 - ‖z.1‖ ^ 2) ^ 2 * (1 - ‖z.2‖ ^ 2) ^ 2 ≤
        (1 - ‖z.2‖ ^ 2) * (4 * ‖1 - z.1‖ ^ 2) := by
      calc (1 - ‖z.1‖ ^ 2) ^ 2 * (1 - ‖z.2‖ ^ 2) ^ 2
          ≤ (4 * ‖1 - z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
        _ ≤ (4 * ‖1 - z.1‖ ^ 2) * ((1 - ‖z.2‖ ^ 2) * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith
        _ = (1 - ‖z.2‖ ^ 2) * (4 * ‖1 - z.1‖ ^ 2) := by ring
    have hterm2 : (1 - ‖z.1‖ ^ 2) ^ 2 * (1 - ‖z.2‖ ^ 2) ^ 2 ≤
        (1 - ‖z.1‖ ^ 2) * (4 * ‖1 - z.2‖ ^ 2) := by
      calc (1 - ‖z.1‖ ^ 2) ^ 2 * (1 - ‖z.2‖ ^ 2) ^ 2
          ≤ (1 - ‖z.1‖ ^ 2) ^ 2 * (4 * ‖1 - z.2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
        _ ≤ ((1 - ‖z.1‖ ^ 2) * 1) * (4 * ‖1 - z.2‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith
        _ = (1 - ‖z.1‖ ^ 2) * (4 * ‖1 - z.2‖ ^ 2) := by ring
    nlinarith
  have hdiff_id :
      (‖evalPair knesePoly z‖ ^ 2 - ‖evalPair (reflectPoly knesePoly) z‖ ^ 2) /
          (‖evalPair knesePoly z‖ *
            (‖evalPair knesePoly z‖ + ‖evalPair (reflectPoly knesePoly) z‖)) =
        1 - ‖kneseRif z‖ := by
    rw [kneseRif_def, rifFun_def, norm_div]
    field_simp [hp_pos.ne', hsum_pos.ne']
    ring
  have htri : 1 - ‖kneseRif z‖ ≤ ‖kneseRif z - ζ‖ := by
    calc 1 - ‖kneseRif z‖ = ‖ζ‖ - ‖kneseRif z‖ := by rw [hζ]
      _ ≤ ‖ζ - kneseRif z‖ := norm_sub_norm_le ζ (kneseRif z)
      _ = ‖kneseRif z - ζ‖ := norm_sub_rev ζ (kneseRif z)
  have hdiff_nn : 0 ≤ ‖evalPair knesePoly z‖ ^ 2 - ‖evalPair (reflectPoly knesePoly) z‖ ^ 2 :=
    (by positivity : 0 ≤ (1 / 2 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ 2).trans hSos
  calc (1 / 64 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ 2
      = ((1 / 2 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ 2) / 32 := by ring
    _ ≤ (‖evalPair knesePoly z‖ ^ 2 - ‖evalPair (reflectPoly knesePoly) z‖ ^ 2) / 32 :=
        div_le_div_of_nonneg_right hSos (by norm_num)
    _ ≤ (‖evalPair knesePoly z‖ ^ 2 - ‖evalPair (reflectPoly knesePoly) z‖ ^ 2) /
          (‖evalPair knesePoly z‖ *
            (‖evalPair knesePoly z‖ + ‖evalPair (reflectPoly knesePoly) z‖)) :=
        div_le_div_of_nonneg_left hdiff_nn (mul_pos hp_pos hsum_pos) hsum_le
    _ = 1 - ‖kneseRif z‖ := hdiff_id
    _ ≤ ‖kneseRif z - ζ‖ := htri

/-- Explicit sum-of-squares Łojasiewicz bound with $q = 2$ for every twisted-Knese rational inner
function `rifFun (twistedKnesePoly A B)` ($‖A‖ = ‖B‖ = 1$), deduced from `kneseRif_sub_torus_lower`
by the torus rotation $z \mapsto (A z_1, B z_2)$. -/
theorem twistedKneseRif_sub_torus_lower {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {z : ℂ × ℂ} (hz : z ∈ Complex.bidisc) :
    (1 / 64 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ 2 ≤
      ‖rifFun (twistedKnesePoly A B) z - ζ‖ := by
  let w : ℂ × ℂ := (A * z.1, B * z.2)
  have hw_bidisc : w ∈ Complex.bidisc := by
    rw [Complex.mem_bidisc_iff] at hz ⊢
    simpa [w, hA, hB] using hz
  have hA_mul : (starRingEnd ℂ) A * A = 1 := by
    rw [mul_comm, Complex.mul_conj', hA]; norm_num
  have hB_mul : (starRingEnd ℂ) B * B = 1 := by
    rw [mul_comm, Complex.mul_conj', hB]; norm_num
  have hAB_norm : ‖(starRingEnd ℂ) A * (starRingEnd ℂ) B‖ = 1 := by
    simp [hA, hB]
  have hζ'_norm : ‖ζ * (A * B)‖ = 1 := by
    simp [hζ, hA, hB]
  have hp_eq : evalPair (twistedKnesePoly A B) z = evalPair knesePoly w := by
    simp [w]
  have hrefl_eq :
      evalPair (reflectPoly (twistedKnesePoly A B)) z =
        ((starRingEnd ℂ) A * (starRingEnd ℂ) B) * evalPair (reflectPoly knesePoly) w := by
    rw [reflectPoly_twistedKnesePoly hA hB, reflectPoly_knesePoly]
    simp only [evalPair_sub, evalPair_mul, evalPair_ofNat, evalPair_C, evalPair_X_zero,
      evalPair_X_one, w]
    calc 2 * z.1 * z.2 - (starRingEnd ℂ) B * z.1 - (starRingEnd ℂ) A * z.2
        = 2 * ((starRingEnd ℂ) A * A) * ((starRingEnd ℂ) B * B) * z.1 * z.2 -
            (starRingEnd ℂ) B * ((starRingEnd ℂ) A * A) * z.1 -
            (starRingEnd ℂ) A * ((starRingEnd ℂ) B * B) * z.2 := by
            rw [hA_mul, hB_mul]; ring
      _ = ((starRingEnd ℂ) A * (starRingEnd ℂ) B) *
            (2 * (A * z.1) * (B * z.2) - A * z.1 - B * z.2) := by
            ring
  have hrif_eq :
      ‖rifFun (twistedKnesePoly A B) z - ζ‖ = ‖kneseRif w - ζ * (A * B)‖ := by
    have hinv_AB : ((starRingEnd ℂ) A * (starRingEnd ℂ) B) * (A * B) = 1 := by
      calc ((starRingEnd ℂ) A * (starRingEnd ℂ) B) * (A * B)
          = ((starRingEnd ℂ) A * A) * ((starRingEnd ℂ) B * B) := by ring
        _ = 1 := by rw [hA_mul, hB_mul, one_mul]
    rw [rifFun_def, hrefl_eq, hp_eq, kneseRif_def, rifFun_def]
    calc ‖((starRingEnd ℂ) A * (starRingEnd ℂ) B) * evalPair (reflectPoly knesePoly) w /
            evalPair knesePoly w - ζ‖
        = ‖((starRingEnd ℂ) A * (starRingEnd ℂ) B) *
            (evalPair (reflectPoly knesePoly) w / evalPair knesePoly w - ζ * (A * B))‖ := by
            congr 1
            rw [mul_sub, mul_div_assoc', mul_comm ζ (A * B), ← mul_assoc, hinv_AB, one_mul]
      _ = ‖(starRingEnd ℂ) A * (starRingEnd ℂ) B‖ *
            ‖evalPair (reflectPoly knesePoly) w / evalPair knesePoly w - ζ * (A * B)‖ :=
            norm_mul _ _
      _ = ‖evalPair (reflectPoly knesePoly) w / evalPair knesePoly w - ζ * (A * B)‖ := by
            rw [hAB_norm, one_mul]
  have hlow := kneseRif_sub_torus_lower hζ'_norm hw_bidisc
  have hprod_eq : (1 - ‖w.1‖ ^ 2) * (1 - ‖w.2‖ ^ 2) = (1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2) := by
    simp [w, hA, hB]
  simpa only [hrif_eq, hprod_eq] using hlow

/-- **Section 3 Knese Diagonal Boundedness** (`main.tex` lines 103–104): for the Knese diagonal
symbol $\Phi = (\varphi, \varphi) = \mathrm{rifPair}(p_{\mathrm{Knese}}, p_{\mathrm{Knese}})$,
the composition operator $C_\Phi : A^2_{\beta/4 - 2}(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$
is bounded for all $\beta > 4$ (corresponding to $q = 2$ in Theorem 2.5). -/
theorem theorem_knese_diagonal_bounded {β : ℝ} (hβ : 4 < β) :
    Complex.IsBoundedBidiscCompOp (β / 4 - 2) β (rifPair knesePoly knesePoly) := by
  have ha_gt : -1 < β / 4 - 2 := by linarith
  have : Fact (-1 < β / 4 - 2) := ⟨ha_gt⟩
  have hmaps : MapsTo (rifFun knesePoly) Complex.bidisc (Metric.ball (0 : ℂ) 1) :=
    mapsTo_rifFun_ball_of_unique_torusZero isStableOnBidisc_knesePoly unique_torusZero_knesePoly
  have hΦ_diff : DifferentiableOn ℂ (rifPair knesePoly knesePoly) Complex.bidisc := by
    have heq : rifPair knesePoly knesePoly = fun z ↦ (rifFun knesePoly z, rifFun knesePoly z) :=
      funext (rifPair_def knesePoly knesePoly)
    rw [heq]
    exact (differentiableOn_rifFun isStableOnBidisc_knesePoly).prodMk
      (differentiableOn_rifFun isStableOnBidisc_knesePoly)
  have hΦ_maps : MapsTo (rifPair knesePoly knesePoly) Complex.bidisc Complex.bidisc := by
    intro z hz
    rw [Complex.bidisc_def, rifPair_def]
    exact ⟨hmaps hz, hmaps hz⟩
  rw [Complex.bidiscCompOp_bounded_iff_carleson (β / 4 - 2) β hΦ_diff hΦ_maps]
  obtain ⟨C₀, hC₀, hvol⟩ :=
    weightedBidiscMeasure_preimage_le_of_two_bounds β 2 2 (by linarith) two_pos two_pos 64 64
      (by norm_num) (by norm_num)
  obtain ⟨ca₁, _, hca₁, _, hbox⟩ :=
    Complex.weightedBidiscMeasure_bidiscCarlesonBox_bounds (β / 4 - 2)
  refine ⟨C₀ / ca₁, div_pos hC₀ hca₁, fun ζ hζ δ hδ₁ hδ₂ ↦ ?_⟩
  have hζ_norm := Complex.mem_distinguishedBoundary_iff.mp hζ
  let S : Set (ℂ × ℂ) := rifPair knesePoly knesePoly ⁻¹' Complex.bidiscCarlesonBox ζ δ
  have hlow : ∀ z ∈ Complex.bidisc,
      (1 / 64 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ (2 : ℝ) ≤ ‖rifFun knesePoly z - ζ.1‖ :=
    fun z hz ↦ by
      simpa only [kneseRif_def, Real.rpow_two] using kneseRif_sub_torus_lower hζ_norm.1 hz
  have hlow₂ : ∀ z ∈ Complex.bidisc,
      (1 / 64 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ (2 : ℝ) ≤ ‖rifFun knesePoly z - ζ.2‖ :=
    fun z hz ↦ by
      simpa only [kneseRif_def, Real.rpow_two] using kneseRif_sub_torus_lower hζ_norm.2 hz
  have hS₁ : S ∩ Complex.bidisc ⊆ boundaryProdSublevel ((64 * δ.1) ^ (1 / (2 : ℝ))) := by
    have hsub := rifFun_sublevel_subset_boundaryProdSublevel (p := knesePoly) (ζ := ζ.1)
      (q := 2) (c := 1 / 64) two_pos (by norm_num) δ.1 hlow
    have hinv64 : (1 / 64 : ℝ)⁻¹ * δ.1 = 64 * δ.1 := by norm_num
    rw [hinv64] at hsub
    intro z ⟨hzS, hzB⟩
    have hbox_mem : rifPair knesePoly knesePoly z ∈ Complex.bidiscCarlesonBox ζ δ := hzS
    rw [Complex.mem_bidiscCarlesonBox_iff, rifPair_fst] at hbox_mem
    exact hsub ⟨hzB, hbox_mem.1.2⟩
  have hS₂ : S ∩ Complex.bidisc ⊆ boundaryProdSublevel ((64 * δ.2) ^ (1 / (2 : ℝ))) := by
    have hsub := rifFun_sublevel_subset_boundaryProdSublevel (p := knesePoly) (ζ := ζ.2)
      (q := 2) (c := 1 / 64) two_pos (by norm_num) δ.2 hlow₂
    have hinv64 : (1 / 64 : ℝ)⁻¹ * δ.2 = 64 * δ.2 := by norm_num
    rw [hinv64] at hsub
    intro z ⟨hzS, hzB⟩
    have hbox_mem : rifPair knesePoly knesePoly z ∈ Complex.bidiscCarlesonBox ζ δ := hzS
    rw [Complex.mem_bidiscCarlesonBox_iff, rifPair_snd] at hbox_mem
    exact hsub ⟨hzB, hbox_mem.2.2⟩
  have hV_eq : Complex.weightedBidiscMeasure β S =
      Complex.weightedBidiscMeasure β (S ∩ Complex.bidisc) :=
    weightedBidiscMeasure_inter_bidisc β S
  have hV_le := hvol (S ∩ Complex.bidisc) δ.1 δ.2 hδ₁ hδ₂ hS₁ hS₂
  have hbox_lo := (hbox ζ hζ δ hδ₁ hδ₂).1
  have hmax : max (2 : ℝ) 2 = 2 := max_self 2
  have hexp1 : β / (2 * max (2 : ℝ) 2) = β / 4 := by rw [hmax]; ring
  have hexp2 : β / 4 - 2 + 2 = β / 4 := by ring
  rw [hexp1] at hV_le
  rw [hexp2] at hbox_lo
  rw [hV_eq]
  refine hV_le.trans ?_
  calc ENNReal.ofReal (C₀ * (δ.1 ^ (β / 4) * δ.2 ^ (β / 4)))
      = ENNReal.ofReal (C₀ / ca₁) * ENNReal.ofReal (ca₁ * (δ.1 ^ (β / 4) * δ.2 ^ (β / 4))) := by
        rw [← ENNReal.ofReal_mul (div_pos hC₀ hca₁).le]
        congr 1
        field_simp [hca₁.ne']
    _ ≤ ENNReal.ofReal (C₀ / ca₁) *
          Complex.weightedBidiscMeasure (β / 4 - 2) (Complex.bidiscCarlesonBox ζ δ) :=
        mul_le_mul_of_nonneg_left hbox_lo zero_le

/-- **Section 3 Twisted-Knese Family Boundedness** (`main.tex` lines 104–106): for all unimodular
parameters $A, B \in \mathbb{T}$ (including $A, B \in \mathbb{T} \setminus \{1\}$ with
$|A| + |B| = 2$), the rotated Knese symbol $\Phi_{A, B} = (\varphi, \widetilde{p}_{A,B}/p_{A,B})$
induces a bounded composition operator
$C_{\Phi_{A, B}} : A^2_{\beta/4 - 2}(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$ for all
$\beta > 4$. -/
theorem theorem_twistedKnesePair_bounded {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    {β : ℝ} (hβ : 4 < β) :
    Complex.IsBoundedBidiscCompOp (β / 4 - 2) β (twistedKnesePair A B) := by
  have ha_gt : -1 < β / 4 - 2 := by linarith
  have : Fact (-1 < β / 4 - 2) := ⟨ha_gt⟩
  have hp_knese := isStableOnBidisc_knesePoly
  have hp_tw := isStableOnBidisc_twistedKnesePoly hA hB
  have hmaps₁ : MapsTo (rifFun knesePoly) Complex.bidisc (Metric.ball (0 : ℂ) 1) :=
    mapsTo_rifFun_ball_of_unique_torusZero hp_knese unique_torusZero_knesePoly
  have hmaps₂ : MapsTo (rifFun (twistedKnesePoly A B)) Complex.bidisc (Metric.ball (0 : ℂ) 1) :=
    mapsTo_rifFun_ball_of_unique_torusZero hp_tw (unique_torusZero_twistedKnesePoly hA hB)
  have hΦ_diff : DifferentiableOn ℂ (twistedKnesePair A B) Complex.bidisc := by
    have heq : twistedKnesePair A B = fun z ↦
        (rifFun knesePoly z, rifFun (twistedKnesePoly A B) z) := by
      funext z
      rw [twistedKnesePair_def, rifPair_def]
    rw [heq]
    exact (differentiableOn_rifFun hp_knese).prodMk (differentiableOn_rifFun hp_tw)
  have hΦ_maps : MapsTo (twistedKnesePair A B) Complex.bidisc Complex.bidisc := by
    intro z hz
    rw [Complex.bidisc_def, twistedKnesePair_def, rifPair_def]
    exact ⟨hmaps₁ hz, hmaps₂ hz⟩
  rw [Complex.bidiscCompOp_bounded_iff_carleson (β / 4 - 2) β hΦ_diff hΦ_maps]
  obtain ⟨C₀, hC₀, hvol⟩ :=
    weightedBidiscMeasure_preimage_le_of_two_bounds β 2 2 (by linarith) two_pos two_pos 64 64
      (by norm_num) (by norm_num)
  obtain ⟨ca₁, _, hca₁, _, hbox⟩ :=
    Complex.weightedBidiscMeasure_bidiscCarlesonBox_bounds (β / 4 - 2)
  refine ⟨C₀ / ca₁, div_pos hC₀ hca₁, fun ζ hζ δ hδ₁ hδ₂ ↦ ?_⟩
  have hζ_norm := Complex.mem_distinguishedBoundary_iff.mp hζ
  let S : Set (ℂ × ℂ) := twistedKnesePair A B ⁻¹' Complex.bidiscCarlesonBox ζ δ
  have hlow₁ : ∀ z ∈ Complex.bidisc,
      (1 / 64 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ (2 : ℝ) ≤ ‖rifFun knesePoly z - ζ.1‖ :=
    fun z hz ↦ by
      simpa only [kneseRif_def, Real.rpow_two] using kneseRif_sub_torus_lower hζ_norm.1 hz
  have hlow₂ : ∀ z ∈ Complex.bidisc,
      (1 / 64 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ (2 : ℝ) ≤
        ‖rifFun (twistedKnesePoly A B) z - ζ.2‖ :=
    fun z hz ↦ by
      simpa only [Real.rpow_two] using twistedKneseRif_sub_torus_lower hA hB hζ_norm.2 hz
  have hS₁ : S ∩ Complex.bidisc ⊆ boundaryProdSublevel ((64 * δ.1) ^ (1 / (2 : ℝ))) := by
    have hsub := rifFun_sublevel_subset_boundaryProdSublevel (p := knesePoly) (ζ := ζ.1)
      (q := 2) (c := 1 / 64) two_pos (by norm_num) δ.1 hlow₁
    have hinv64 : (1 / 64 : ℝ)⁻¹ * δ.1 = 64 * δ.1 := by norm_num
    rw [hinv64] at hsub
    intro z ⟨hzS, hzB⟩
    have hbox_mem : twistedKnesePair A B z ∈ Complex.bidiscCarlesonBox ζ δ := hzS
    rw [Complex.mem_bidiscCarlesonBox_iff, twistedKnesePair_def, rifPair_fst] at hbox_mem
    exact hsub ⟨hzB, hbox_mem.1.2⟩
  have hS₂ : S ∩ Complex.bidisc ⊆ boundaryProdSublevel ((64 * δ.2) ^ (1 / (2 : ℝ))) := by
    have hsub := rifFun_sublevel_subset_boundaryProdSublevel (p := twistedKnesePoly A B) (ζ := ζ.2)
      (q := 2) (c := 1 / 64) two_pos (by norm_num) δ.2 hlow₂
    have hinv64 : (1 / 64 : ℝ)⁻¹ * δ.2 = 64 * δ.2 := by norm_num
    rw [hinv64] at hsub
    intro z ⟨hzS, hzB⟩
    have hbox_mem : twistedKnesePair A B z ∈ Complex.bidiscCarlesonBox ζ δ := hzS
    rw [Complex.mem_bidiscCarlesonBox_iff, twistedKnesePair_def, rifPair_snd] at hbox_mem
    exact hsub ⟨hzB, hbox_mem.2.2⟩
  have hV_eq : Complex.weightedBidiscMeasure β S =
      Complex.weightedBidiscMeasure β (S ∩ Complex.bidisc) :=
    weightedBidiscMeasure_inter_bidisc β S
  have hV_le := hvol (S ∩ Complex.bidisc) δ.1 δ.2 hδ₁ hδ₂ hS₁ hS₂
  have hbox_lo := (hbox ζ hζ δ hδ₁ hδ₂).1
  have hmax : max (2 : ℝ) 2 = 2 := max_self 2
  have hexp1 : β / (2 * max (2 : ℝ) 2) = β / 4 := by rw [hmax]; ring
  have hexp2 : β / 4 - 2 + 2 = β / 4 := by ring
  rw [hexp1] at hV_le
  rw [hexp2] at hbox_lo
  rw [hV_eq]
  refine hV_le.trans ?_
  calc ENNReal.ofReal (C₀ * (δ.1 ^ (β / 4) * δ.2 ^ (β / 4)))
      = ENNReal.ofReal (C₀ / ca₁) * ENNReal.ofReal (ca₁ * (δ.1 ^ (β / 4) * δ.2 ^ (β / 4))) := by
        rw [← ENNReal.ofReal_mul (div_pos hC₀ hca₁).le]
        congr 1
        field_simp [hca₁.ne']
    _ ≤ ENNReal.ofReal (C₀ / ca₁) *
          Complex.weightedBidiscMeasure (β / 4 - 2) (Complex.bidiscCarlesonBox ζ δ) :=
        mul_le_mul_of_nonneg_left hbox_lo zero_le

/-! ### Joint Non-Vacuity Instantiation -/

/-- Joint non-vacuity witness verifying that all hypotheses of `theorem_bounded` hold
simultaneously on a genuine non-constant, non-diagonal rational inner symbol pair
`(knesePoly, twistedKnesePoly (-1) (-1))` with distinct boundary singularities `(1, 1)` and
`(-1, -1)`, together with concrete boundedness at `β = 6` (`A²_{-1/2}(𝔻²) → A²_6(𝔻²)`). -/
theorem joint_nonvacuity_example :
    ∃ p₁ p₂ : MvPolynomial (Fin 2) ℂ,
      IsStableOnBidisc p₁ ∧
      IsStableOnBidisc p₂ ∧
      (∃! τ : ℂ × ℂ, τ ∈ Complex.distinguishedBoundary ∧ evalPair p₁ τ = 0) ∧
      (∃! τ : ℂ × ℂ, τ ∈ Complex.distinguishedBoundary ∧ evalPair p₂ τ = 0) ∧
      evalPair p₁ (1, 1) = 0 ∧
      evalPair p₂ (1, 1) ≠ 0 ∧
      Complex.IsBoundedBidiscCompOp ((6 : ℝ) / 4 - 2) 6 (rifPair p₁ p₂) := by
  refine ⟨knesePoly, twistedKnesePoly (-1) (-1), isStableOnBidisc_knesePoly,
    isStableOnBidisc_twistedKnesePoly (by simp) (by simp),
    unique_torusZero_knesePoly, unique_torusZero_twistedKnesePoly (by simp) (by simp),
    by simp; norm_num, by simp; norm_num, ?_⟩
  have htw := theorem_twistedKnesePair_bounded (A := -1) (B := -1) (β := 6) (by simp) (by simp)
    (by norm_num)
  have heq : twistedKnesePair (-1) (-1) = rifPair knesePoly (twistedKnesePoly (-1) (-1)) :=
    funext (twistedKnesePair_def (-1) (-1))
  rwa [← heq]

end Papers.arxiv_2509_04366
