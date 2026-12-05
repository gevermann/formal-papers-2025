module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Andre, Venky P. Krishnan, Clifford
   Nolan, "Artefact Analysis of Multistatic Three-Dimensional SAR Imaging with Two Linear
   Trajectories", arXiv:2503.11323, https://arxiv.org/abs/2503.11323v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11323.CanonicalRelation

/-!
# Stepped-Frequency Phase History, BEM Virtual Aperture, and Cranfield Simulation Geometry

Formalizes Section 5 (stepped-frequency multi-scatterer phase history, mirror ambiguity invariance,
Bistatic Equivalent Monostatic (BEM) virtual transceiver aperture, and the Cranfield Ground-Based
SAR laboratory simulation geometry) of Daniel Andre, Venkateswaran P. Krishnan, and Clifford Nolan,
*Artefact Analysis of Multistatic Three-Dimensional SAR Imaging with Two Linear Trajectories*
(`arXiv:2503.11323v1`, `JMIV.tex`):

1. **Stepped-frequency multi-scatterer phase history and mirror ambiguity invariance**:
   single-scatterer bistatic phase factor `phaseHistoryTerm` and multi-scatterer array
   `phaseHistory` (`JMIV.tex` §5, lines 1011–1018), exact correspondence with `bornPhase` at
   $\omega = 2\pi f$ and $t = 0$ (`phaseHistory_zero_height_eq_sum_bornPhase`), and exact
   invariance of `phaseHistory` under reflection of any subset of scatterers across the transceiver
   plane $\{z = h\}$ (`phaseHistory_reflectHorizontalPlane_subset`,
   `phaseHistory_reflectHorizontalPlane`, `JMIV.tex` eq. `\label{Eq4}` and line 1067).
2. **Bistatic Equivalent Monostatic (BEM) virtual transceiver aperture**:
   unit-ray bisector `bemBisectorVec` (`bemBisectorVec_inner_unit_eq`,
   `bemBisectorVec_two_pos_of_lt`, `bemBisectorVec_ne_zero_of_lt`), virtual transceiver position
   `bemPosition` (`JMIV.tex` §5, lines 1065–1067, Fig. 1), exact round-trip range identity
   (`two_mul_dist_bemPosition_eq_bistaticRangeAt`), positive bisector alignment
   (`bemPosition_sub_eq_pos_smul_bisector`), strict vertical elevation for scenes below the
   transceiver plane (`bemPosition_two_gt_of_lt`), transceiver-plane vertical aperture collapse
   (`bemPosition_two_eq_height_on_plane`), and monostatic-bistatic phase equivalence
   (`monostaticPhase_bemPosition_eq_phaseHistoryTerm`).
3. **Cranfield laboratory stepped-frequency simulation geometry**:
   concrete simulation constants and 7-scatterer / 4-angle configuration (`cranfieldSpeedOfLight`,
   `cranfieldTransceiverHeight`, `cranfieldAngles`, `cranfieldScatterers`,
   `cranfieldMirrorScatterers`) and combined verification theorem
   `cranfield_simulation_geometry_properties` (`JMIV.tex` §5, lines 1015–1064).

## Main declarations

* `Papers.arxiv_2503_11323.phaseHistoryTerm`, `Papers.arxiv_2503_11323.phaseHistory`,
  `Papers.arxiv_2503_11323.phaseHistory_zero_height_eq_sum_bornPhase`,
  `Papers.arxiv_2503_11323.phaseHistoryTerm_reflectHorizontalPlane`,
  `Papers.arxiv_2503_11323.phaseHistory_reflectHorizontalPlane_subset`,
  `Papers.arxiv_2503_11323.phaseHistory_reflectHorizontalPlane`.
* `Papers.arxiv_2503_11323.bemBisectorVec`, `Papers.arxiv_2503_11323.bemPosition`,
  `Papers.arxiv_2503_11323.bemBisectorVec_two_pos_of_lt`,
  `Papers.arxiv_2503_11323.bemBisectorVec_ne_zero_of_lt`,
  `Papers.arxiv_2503_11323.bemBisectorVec_inner_unit_eq`,
  `Papers.arxiv_2503_11323.two_mul_dist_bemPosition_eq_bistaticRangeAt`,
  `Papers.arxiv_2503_11323.bemPosition_sub_eq_pos_smul_bisector`,
  `Papers.arxiv_2503_11323.bemPosition_two_gt_of_lt`,
  `Papers.arxiv_2503_11323.bemPosition_two_eq_height_on_plane`.
* `Papers.arxiv_2503_11323.monostaticPhase`,
  `Papers.arxiv_2503_11323.monostaticPhase_bemPosition_eq_phaseHistoryTerm`.
* `Papers.arxiv_2503_11323.cranfieldSpeedOfLight`,
  `Papers.arxiv_2503_11323.cranfieldTransceiverHeight`,
  `Papers.arxiv_2503_11323.cranfieldAngles`,
  `Papers.arxiv_2503_11323.cranfieldScatterers`,
  `Papers.arxiv_2503_11323.cranfieldMirrorScatterers`,
  `Papers.arxiv_2503_11323.cranfield_simulation_geometry_properties`.

## Source correspondence

* `JMIV.tex` (`arXiv:2503.11323v1`):
  - §5 (lines 1011–1018, 1067): `phaseHistoryTerm`, `phaseHistory`,
    `phaseHistory_zero_height_eq_sum_bornPhase`, `phaseHistoryTerm_reflectHorizontalPlane`,
    `phaseHistory_reflectHorizontalPlane_subset`, `phaseHistory_reflectHorizontalPlane`.
  - §5 (lines 1065–1067, Fig. 1): `bemBisectorVec`, `bemPosition`,
    `two_mul_dist_bemPosition_eq_bistaticRangeAt`, `bemPosition_sub_eq_pos_smul_bisector`,
    `bemPosition_two_gt_of_lt`, `bemPosition_two_eq_height_on_plane`, `monostaticPhase`,
    `monostaticPhase_bemPosition_eq_phaseHistoryTerm`.
  - §5 (lines 1015–1064): `cranfieldSpeedOfLight`, `cranfieldTransceiverHeight`, `cranfieldAngles`,
    `cranfieldScatterers`, `cranfieldMirrorScatterers`, `cranfield_simulation_geometry_properties`.

## Formalization Notes

None in Section 5.
-/

public section

namespace Papers.arxiv_2503_11323

open EuclideanGeometry
open scoped InnerProductSpace

/-! ### 1. Stepped-frequency multi-scatterer phase history and mirror ambiguity invariance -/

/-- Single-scatterer stepped-frequency bistatic phase factor
$\exp(-2\pi \mathrm{i} f (|x - \gamma_1(s)| + |x - \gamma_2(r)|) / c_0)$ at transceiver altitude
$h$ (`JMIV.tex` §5, line 1013). -/
noncomputable def phaseHistoryTerm (δ h c₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (f s r : ℝ) : ℂ :=
  Complex.exp (-(2 * Real.pi * f * bistaticRangeAt δ h s r x / c₀ : ℝ) * Complex.I)

theorem phaseHistoryTerm_def (δ h c₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (f s r : ℝ) :
    phaseHistoryTerm δ h c₀ x f s r =
      Complex.exp (-(2 * Real.pi * f * bistaticRangeAt δ h s r x / c₀ : ℝ) * Complex.I) := by rfl

/-- Every single-scatterer phase factor lies on the complex unit circle. -/
@[simp, grind =]
theorem norm_phaseHistoryTerm (δ h c₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (f s r : ℝ) :
    ‖phaseHistoryTerm δ h c₀ x f s r‖ = 1 := by
  rw [phaseHistoryTerm_def, ← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp]
theorem phaseHistoryTerm_ne_zero (δ h c₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (f s r : ℝ) :
    phaseHistoryTerm δ h c₀ x f s r ≠ 0 := by
  rw [phaseHistoryTerm_def]; exact Complex.exp_ne_zero _

/-- Stepped-frequency multi-scatterer phase history array
$P(f, s, r) = \sum_{n=1}^{N} a_n \exp(-2\pi \mathrm{i} f (|\gamma_1(s) - x_n| +
|x_n - \gamma_2(r)|) / c_0)$ (`JMIV.tex` §5, line 1013). -/
noncomputable def phaseHistory (δ h c₀ : ℝ) {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (a : Fin N → ℂ) (f s r : ℝ) : ℂ :=
  ∑ n : Fin N, a n * phaseHistoryTerm δ h c₀ (x n) f s r

theorem phaseHistory_def (δ h c₀ : ℝ) {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (a : Fin N → ℂ) (f s r : ℝ) :
    phaseHistory δ h c₀ x a f s r =
      ∑ n : Fin N, a n * phaseHistoryTerm δ h c₀ (x n) f s r := by rfl

@[simp, grind =]
theorem phaseHistory_zero_scatterers (δ h c₀ : ℝ) (x : Fin 0 → EuclideanSpace ℝ (Fin 3))
    (a : Fin 0 → ℂ) (f s r : ℝ) :
    phaseHistory δ h c₀ x a f s r = 0 := by simp [phaseHistory_def]

@[simp, grind =]
theorem phaseHistory_single (δ h c₀ : ℝ) (x : Fin 1 → EuclideanSpace ℝ (Fin 3))
    (a : Fin 1 → ℂ) (f s r : ℝ) :
    phaseHistory δ h c₀ x a f s r = a 0 * phaseHistoryTerm δ h c₀ (x 0) f s r := by
  simp [phaseHistory_def]

/-- Magnitude of a single-scatterer phase history equals the scatterer amplitude norm `‖a₀‖`. -/
theorem norm_phaseHistory_single (δ h c₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (a₀ : ℂ)
    (f s r : ℝ) :
    ‖phaseHistory δ h c₀ (fun _ : Fin 1 ↦ x₀) (fun _ ↦ a₀) f s r‖ = ‖a₀‖ := by
  rw [phaseHistory_single, norm_mul, norm_phaseHistoryTerm, mul_one]

/-- Linearity of `phaseHistory` in the complex scatterer amplitudes. -/
theorem phaseHistory_add_amplitude (δ h c₀ : ℝ) {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (a b : Fin N → ℂ) (f s r : ℝ) :
    phaseHistory δ h c₀ x (fun n ↦ a n + b n) f s r =
      phaseHistory δ h c₀ x a f s r + phaseHistory δ h c₀ x b f s r := by
  simp only [phaseHistory_def, add_mul, Finset.sum_add_distrib]

/-- Coherent-interference upper bound `‖P(f, s, r)‖ ≤ ∑ n, ‖a n‖` for `phaseHistory`. -/
theorem phaseHistory_norm_le (δ h c₀ : ℝ) {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (a : Fin N → ℂ) (f s r : ℝ) :
    ‖phaseHistory δ h c₀ x a f s r‖ ≤ ∑ n : Fin N, ‖a n‖ := by
  rw [phaseHistory_def]
  refine (norm_sum_le Finset.univ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_))
  rw [norm_mul, norm_phaseHistoryTerm, mul_one]

/-- At altitude $h = 0$, `phaseHistoryTerm` agrees with $\exp(\mathrm{i} \Phi(s, r, 0, x, 2\pi f))$
for `bornPhase` (`JMIV.tex` eq. `\label{Born}` and §5, line 1012). -/
theorem phaseHistoryTerm_zero_height_eq_exp_bornPhase (δ c₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (f s r : ℝ) :
    phaseHistoryTerm δ 0 c₀ x f s r =
      Complex.exp ((bornPhase δ c₀ s r 0 x (2 * Real.pi * f) : ℝ) * Complex.I) := by
  rw [phaseHistoryTerm_def, bistaticRangeAt_zero_height, bornPhase_def]
  congr 1; push_cast; ring

/-- Exact correspondence between altitude-zero `phaseHistory` and the high-frequency `bornPhase`
model evaluated at angular frequency $\omega = 2\pi f$ and time $t = 0$ (`JMIV.tex` lines 336,
741, 1012). -/
theorem phaseHistory_zero_height_eq_sum_bornPhase (δ c₀ : ℝ) {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (a : Fin N → ℂ) (f s r : ℝ) :
    phaseHistory δ 0 c₀ x a f s r =
      ∑ n : Fin N,
        a n * Complex.exp ((bornPhase δ c₀ s r 0 (x n) (2 * Real.pi * f) : ℝ) * Complex.I) := by
  rw [phaseHistory_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [phaseHistoryTerm_zero_height_eq_exp_bornPhase]

/-- Single-scatterer phase invariance under reflection across the transceiver plane $\{z = h\}$
(`JMIV.tex` eq. `\label{Eq4}` and §5, line 1067). -/
@[simp, grind =]
theorem phaseHistoryTerm_reflectHorizontalPlane (δ h c₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (f s r : ℝ) :
    phaseHistoryTerm δ h c₀ (reflectHorizontalPlane h x) f s r =
      phaseHistoryTerm δ h c₀ x f s r := by
  rw [phaseHistoryTerm_def, phaseHistoryTerm_def, bistaticRangeAt_reflectHorizontalPlane]

/-- Multi-scatterer mirror ambiguity invariance (`JMIV.tex` eq. `\label{Eq4}` and §5, line 1067):
replacing any subset of scatterers by their mirror images across the transceiver plane $\{z = h\}$
leaves `phaseHistory` unchanged across all frequencies and antenna positions $(f, s, r)$. -/
theorem phaseHistory_reflectHorizontalPlane_subset (δ h c₀ : ℝ) {N : ℕ}
    {x x' : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hx' : ∀ n : Fin N, x' n = x n ∨ x' n = reflectHorizontalPlane h (x n))
    (a : Fin N → ℂ) (f s r : ℝ) :
    phaseHistory δ h c₀ x' a f s r = phaseHistory δ h c₀ x a f s r := by
  rw [phaseHistory_def, phaseHistory_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rcases hx' n with h_eq | h_refl
  · rw [h_eq]
  · rw [h_refl, phaseHistoryTerm_reflectHorizontalPlane]

/-- Reflecting the entire scatterer ensemble across $\{z = h\}$ preserves `phaseHistory` for all
$(f, s, r)$ (`JMIV.tex` §5, line 1067). -/
@[simp]
theorem phaseHistory_reflectHorizontalPlane (δ h c₀ : ℝ) {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (a : Fin N → ℂ) (f s r : ℝ) :
    phaseHistory δ h c₀ (fun n ↦ reflectHorizontalPlane h (x n)) a f s r =
      phaseHistory δ h c₀ x a f s r :=
  phaseHistory_reflectHorizontalPlane_subset δ h c₀ (fun _ ↦ Or.inr rfl) a f s r

/-! ### 2. Bistatic Equivalent Monostatic (BEM) virtual transceiver aperture -/

private lemma ne_txTrajectoryAt_of_two_lt {δ h s : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 2 < h) : x ≠ txTrajectoryAt δ h s := by
  intro heq
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) heq
  rw [txTrajectoryAt_apply_two] at h2; exact hx.ne h2

private lemma ne_rxTrajectoryAt_of_two_lt {h r : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 2 < h) : x ≠ rxTrajectoryAt h r := by
  intro heq
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) heq
  rw [rxTrajectoryAt_apply_two] at h2; exact hx.ne h2

private lemma bistaticRangeAt_nonneg (δ h s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ bistaticRangeAt δ h s r x := by
  rw [bistaticRangeAt_def]; exact add_nonneg dist_nonneg dist_nonneg

private lemma bistaticRangeAt_pos_of_two_lt (δ h s r : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 2 < h) : 0 < bistaticRangeAt δ h s r x := by
  rw [bistaticRangeAt_def]
  exact add_pos (dist_pos.mpr (ne_txTrajectoryAt_of_two_lt hx))
    (dist_pos.mpr (ne_rxTrajectoryAt_of_two_lt hx))

/-- Unnormalized angle-bisector vector from `sceneCenter` toward the transmitter $\gamma_1(s)$ and
receiver $\gamma_2(r)$ at altitude $h$, formed as the sum of the two unit line-of-sight rays
(`JMIV.tex` §5, line 1065). -/
noncomputable def bemBisectorVec (δ h s r : ℝ) (sceneCenter : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (dist sceneCenter (txTrajectoryAt δ h s))⁻¹ • (txTrajectoryAt δ h s - sceneCenter) +
    (dist sceneCenter (rxTrajectoryAt h r))⁻¹ • (rxTrajectoryAt h r - sceneCenter)

theorem bemBisectorVec_def (δ h s r : ℝ) (sceneCenter : EuclideanSpace ℝ (Fin 3)) :
    bemBisectorVec δ h s r sceneCenter =
      (dist sceneCenter (txTrajectoryAt δ h s))⁻¹ • (txTrajectoryAt δ h s - sceneCenter) +
        (dist sceneCenter (rxTrajectoryAt h r))⁻¹ • (rxTrajectoryAt h r - sceneCenter) := by rfl

/-- When `sceneCenter` lies strictly below `{z | z 2 = h}`, the vertical component of
`bemBisectorVec` is strictly positive. -/
theorem bemBisectorVec_two_pos_of_lt (δ h s r : ℝ) {sceneCenter : EuclideanSpace ℝ (Fin 3)}
    (hsc : sceneCenter 2 < h) :
    0 < bemBisectorVec δ h s r sceneCenter 2 := by
  rw [bemBisectorVec_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    txTrajectoryAt_apply_two, rxTrajectoryAt_apply_two]
  have hdiff : 0 < h - sceneCenter 2 := sub_pos.mpr hsc
  exact add_pos
    (mul_pos (inv_pos.mpr (dist_pos.mpr (ne_txTrajectoryAt_of_two_lt hsc))) hdiff)
    (mul_pos (inv_pos.mpr (dist_pos.mpr (ne_rxTrajectoryAt_of_two_lt hsc))) hdiff)

/-- When `sceneCenter` lies strictly below `{z | z 2 = h}`, `bemBisectorVec` is never zero, so the
bisecting ray is well-defined for all $(s, r)$. -/
theorem bemBisectorVec_ne_zero_of_lt (δ h s r : ℝ) {sceneCenter : EuclideanSpace ℝ (Fin 3)}
    (hsc : sceneCenter 2 < h) :
    bemBisectorVec δ h s r sceneCenter ≠ 0 := by
  intro hzero
  exact (bemBisectorVec_two_pos_of_lt δ h s r hsc).ne' (by simp [hzero])

/-- When `sceneCenter` lies on `{z | z 2 = h}`, the vertical component of `bemBisectorVec` vanishes
for all $(s, r)$. -/
theorem bemBisectorVec_two_eq_zero_on_plane (δ h s r : ℝ) {sceneCenter : EuclideanSpace ℝ (Fin 3)}
    (hsc : sceneCenter 2 = h) :
    bemBisectorVec δ h s r sceneCenter 2 = 0 := by
  rw [bemBisectorVec_def]
  simp [txTrajectoryAt_apply_two, rxTrajectoryAt_apply_two, hsc]

/-- Angle-bisection property of `bemBisectorVec`: away from the transmitter and receiver positions,
`bemBisectorVec` has equal Euclidean inner products with the unit transmitter ray and the unit
receiver ray from `sceneCenter` (`JMIV.tex` §5, line 1065). -/
theorem bemBisectorVec_inner_unit_eq {δ h s r : ℝ} {sceneCenter : EuclideanSpace ℝ (Fin 3)}
    (htx : sceneCenter ≠ txTrajectoryAt δ h s) (hrx : sceneCenter ≠ rxTrajectoryAt h r) :
    ⟪bemBisectorVec δ h s r sceneCenter,
        (dist sceneCenter (txTrajectoryAt δ h s))⁻¹ •
          (txTrajectoryAt δ h s - sceneCenter)⟫_ℝ =
      ⟪bemBisectorVec δ h s r sceneCenter,
        (dist sceneCenter (rxTrajectoryAt h r))⁻¹ •
          (rxTrajectoryAt h r - sceneCenter)⟫_ℝ := by
  set uTx := (dist sceneCenter (txTrajectoryAt δ h s))⁻¹ • (txTrajectoryAt δ h s - sceneCenter)
  set uRx := (dist sceneCenter (rxTrajectoryAt h r))⁻¹ • (rxTrajectoryAt h r - sceneCenter)
  have hnorm_tx : ‖uTx‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg dist_nonneg, ← dist_eq_norm,
      dist_comm (txTrajectoryAt δ h s) sceneCenter, inv_mul_cancel₀ (dist_ne_zero.mpr htx)]
  have hnorm_rx : ‖uRx‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg dist_nonneg, ← dist_eq_norm,
      dist_comm (rxTrajectoryAt h r) sceneCenter, inv_mul_cancel₀ (dist_ne_zero.mpr hrx)]
  have hself_tx : ⟪uTx, uTx⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm_tx, one_pow]
  have hself_rx : ⟪uRx, uRx⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm_rx, one_pow]
  rw [bemBisectorVec_def, inner_add_left, inner_add_left, hself_tx, hself_rx,
    real_inner_comm uRx uTx]
  ring

/-- Bistatic Equivalent Monostatic (BEM) virtual transceiver position aligned along the bisecting
ray `bemBisectorVec` from `sceneCenter` at half the two-way bistatic range (`JMIV.tex` §5,
lines 1065–1067, Fig. 1). -/
noncomputable def bemPosition (δ h s r : ℝ) (sceneCenter : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  sceneCenter +
    (bistaticRangeAt δ h s r sceneCenter / (2 * ‖bemBisectorVec δ h s r sceneCenter‖)) •
      bemBisectorVec δ h s r sceneCenter

theorem bemPosition_def (δ h s r : ℝ) (sceneCenter : EuclideanSpace ℝ (Fin 3)) :
    bemPosition δ h s r sceneCenter =
      sceneCenter +
        (bistaticRangeAt δ h s r sceneCenter / (2 * ‖bemBisectorVec δ h s r sceneCenter‖)) •
          bemBisectorVec δ h s r sceneCenter := by rfl

/-- Bistatic-to-monostatic round-trip range identity (`JMIV.tex` §5, line 1065): whenever
`bemBisectorVec δ h s r sceneCenter ≠ 0`, twice the monostatic distance from `bemPosition` to
`sceneCenter` equals the bistatic two-way path length `bistaticRangeAt`. -/
theorem two_mul_dist_bemPosition_eq_bistaticRangeAt {δ h s r : ℝ}
    {sceneCenter : EuclideanSpace ℝ (Fin 3)}
    (hb : bemBisectorVec δ h s r sceneCenter ≠ 0) :
    2 * dist (bemPosition δ h s r sceneCenter) sceneCenter =
      bistaticRangeAt δ h s r sceneCenter := by
  have hnorm_ne : ‖bemBisectorVec δ h s r sceneCenter‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hdiv_nonneg :
      0 ≤ bistaticRangeAt δ h s r sceneCenter / (2 * ‖bemBisectorVec δ h s r sceneCenter‖) :=
    div_nonneg (bistaticRangeAt_nonneg δ h s r sceneCenter) (by positivity)
  rw [bemPosition_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hdiv_nonneg]
  field_simp

/-- Specialization of `two_mul_dist_bemPosition_eq_bistaticRangeAt` to `sceneCenter 2 < h`. -/
theorem bemPosition_two_mul_dist_eq_of_lt (δ h s r : ℝ) {sceneCenter : EuclideanSpace ℝ (Fin 3)}
    (hsc : sceneCenter 2 < h) :
    2 * dist (bemPosition δ h s r sceneCenter) sceneCenter =
      bistaticRangeAt δ h s r sceneCenter :=
  two_mul_dist_bemPosition_eq_bistaticRangeAt (bemBisectorVec_ne_zero_of_lt δ h s r hsc)

/-- Positive bisector-ray alignment (`JMIV.tex` §5, line 1065): for any `sceneCenter` strictly
below `{z | z 2 = h}`, `bemPosition - sceneCenter` is a strictly positive real scalar multiple of
`bemBisectorVec`. -/
theorem bemPosition_sub_eq_pos_smul_bisector (δ h s r : ℝ)
    {sceneCenter : EuclideanSpace ℝ (Fin 3)} (hsc : sceneCenter 2 < h) :
    ∃ c : ℝ, 0 < c ∧
      bemPosition δ h s r sceneCenter - sceneCenter =
        c • bemBisectorVec δ h s r sceneCenter := by
  have hb_pos : 0 < ‖bemBisectorVec δ h s r sceneCenter‖ :=
    norm_pos_iff.mpr (bemBisectorVec_ne_zero_of_lt δ h s r hsc)
  refine ⟨bistaticRangeAt δ h s r sceneCenter / (2 * ‖bemBisectorVec δ h s r sceneCenter‖),
    div_pos (bistaticRangeAt_pos_of_two_lt δ h s r hsc) (by positivity), ?_⟩
  rw [bemPosition_def, add_sub_cancel_left]

/-- Strict 3D vertical elevation of the BEM virtual transceiver (`JMIV.tex` §5, line 1065): when
`sceneCenter 2 < h`, every virtual transceiver point `bemPosition` lies strictly above
`sceneCenter` in vertical coordinate. -/
theorem bemPosition_two_gt_of_lt (δ h s r : ℝ) {sceneCenter : EuclideanSpace ℝ (Fin 3)}
    (hsc : sceneCenter 2 < h) :
    sceneCenter 2 < bemPosition δ h s r sceneCenter 2 := by
  obtain ⟨c, hc_pos, hsub⟩ := bemPosition_sub_eq_pos_smul_bisector δ h s r hsc
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hsub
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h2
  linarith [mul_pos hc_pos (bemBisectorVec_two_pos_of_lt δ h s r hsc)]

/-- Transceiver-plane vertical aperture degeneracy (`JMIV.tex` §5, line 1067): when
`sceneCenter 2 = h`, every virtual transceiver point `bemPosition δ h s r sceneCenter` collapses
into `{z | z 2 = h}` across all $(s, r)$, yielding zero vertical angular extent. -/
theorem bemPosition_two_eq_height_on_plane (δ h s r : ℝ) {sceneCenter : EuclideanSpace ℝ (Fin 3)}
    (hsc : sceneCenter 2 = h) :
    bemPosition δ h s r sceneCenter 2 = h := by
  rw [bemPosition_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsc,
    bemBisectorVec_two_eq_zero_on_plane δ h s r hsc, mul_zero, add_zero]

/-- Monostatic stepped-frequency phase factor $\exp(-2\pi \mathrm{i} f (2 |p - x|) / c_0)$ for a
co-located transceiver at $p$ and scatterer at $x$. -/
noncomputable def monostaticPhase (c₀ : ℝ) (p x : EuclideanSpace ℝ (Fin 3)) (f : ℝ) : ℂ :=
  Complex.exp (-(2 * Real.pi * f * (2 * dist p x) / c₀ : ℝ) * Complex.I)

theorem monostaticPhase_def (c₀ : ℝ) (p x : EuclideanSpace ℝ (Fin 3)) (f : ℝ) :
    monostaticPhase c₀ p x f =
      Complex.exp (-(2 * Real.pi * f * (2 * dist p x) / c₀ : ℝ) * Complex.I) := by rfl

@[simp, grind =]
theorem monostaticPhase_norm (c₀ : ℝ) (p x : EuclideanSpace ℝ (Fin 3)) (f : ℝ) :
    ‖monostaticPhase c₀ p x f‖ = 1 := by
  rw [monostaticPhase_def, ← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Exact monostatic-bistatic phase equivalence at `sceneCenter`: whenever `bemBisectorVec ≠ 0`,
the monostatic phase from `bemPosition` to `sceneCenter` equals the bistatic `phaseHistoryTerm`
(`JMIV.tex` §5, line 1065). -/
theorem monostaticPhase_bemPosition_eq_phaseHistoryTerm {δ h c₀ s r : ℝ}
    {sceneCenter : EuclideanSpace ℝ (Fin 3)} (f : ℝ)
    (hb : bemBisectorVec δ h s r sceneCenter ≠ 0) :
    monostaticPhase c₀ (bemPosition δ h s r sceneCenter) sceneCenter f =
      phaseHistoryTerm δ h c₀ sceneCenter f s r := by
  rw [monostaticPhase_def, phaseHistoryTerm_def, two_mul_dist_bemPosition_eq_bistaticRangeAt hb]

/-- For `sceneCenter 2 < h`, `monostaticPhase` at `bemPosition` equals `phaseHistoryTerm` at
`sceneCenter` for all $(f, s, r)$. -/
theorem monostaticPhase_bemPosition_eq_phaseHistoryTerm_of_lt (δ h c₀ : ℝ)
    {sceneCenter : EuclideanSpace ℝ (Fin 3)} (hsc : sceneCenter 2 < h) (f s r : ℝ) :
    monostaticPhase c₀ (bemPosition δ h s r sceneCenter) sceneCenter f =
      phaseHistoryTerm δ h c₀ sceneCenter f s r :=
  monostaticPhase_bemPosition_eq_phaseHistoryTerm f (bemBisectorVec_ne_zero_of_lt δ h s r hsc)

/-! ### 3. Cranfield laboratory stepped-frequency simulation geometry -/

/-- Vacuum speed of light $c_0 = 299\,792\,458\;\mathrm{m/s}$ (`JMIV.tex` §5, line 1015). -/
def cranfieldSpeedOfLight : ℝ := 299792458

theorem cranfieldSpeedOfLight_def : cranfieldSpeedOfLight = 299792458 := by rfl

theorem cranfieldSpeedOfLight_pos : 0 < cranfieldSpeedOfLight := by
  rw [cranfieldSpeedOfLight_def]; norm_num

/-- Transceiver plane altitude $h = 4\;\mathrm{m}$ (`JMIV.tex` §5, line 1017). -/
def cranfieldTransceiverHeight : ℝ := 4

theorem cranfieldTransceiverHeight_def : cranfieldTransceiverHeight = 4 := by rfl

/-- Number of linear-aperture transmitter and receiver sample positions ($128$, `JMIV.tex` §5,
line 1063). -/
def cranfieldApertureSamples : ℕ := 128

theorem cranfieldApertureSamples_sq : cranfieldApertureSamples ^ 2 = 16384 := by decide

/-- The four transmitter-to-receiver axis angles $\beta \in \{30^\circ, 60^\circ, 90^\circ,
120^\circ\}$ ($\pi / 6$, $\pi / 3$, $\pi / 2$, $2\pi / 3$) simulated in Section 5 (`JMIV.tex` §5,
line 1017). -/
noncomputable def cranfieldAngles : Fin 4 → ℝ :=
  ![Real.pi / 6, Real.pi / 3, Real.pi / 2, 2 * Real.pi / 3]

theorem cranfieldAngles_def :
    cranfieldAngles = ![Real.pi / 6, Real.pi / 3, Real.pi / 2, 2 * Real.pi / 3] := by rfl

@[simp, grind =] theorem cranfieldAngles_zero : cranfieldAngles 0 = Real.pi / 6 := by rfl
@[simp, grind =] theorem cranfieldAngles_one : cranfieldAngles 1 = Real.pi / 3 := by rfl
@[simp, grind =] theorem cranfieldAngles_two : cranfieldAngles 2 = Real.pi / 2 := by rfl
@[simp, grind =] theorem cranfieldAngles_three : cranfieldAngles 3 = 2 * Real.pi / 3 := by rfl

/-- Exact cotangent slope $\cot(\pi / 6) = \sqrt{3}$ for the $30^\circ$ geometry. -/
theorem cranfield_cot_zero : Real.cot (cranfieldAngles 0) = √3 := by
  rw [cranfieldAngles_zero, Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring

/-- Exact cotangent slope $\cot(\pi / 3) = 1 / \sqrt{3}$ for the $60^\circ$ geometry. -/
theorem cranfield_cot_one : Real.cot (cranfieldAngles 1) = 1 / √3 := by
  have h3 : (√3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [cranfieldAngles_one, Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  field_simp

/-- Exact cotangent slope $\cot(\pi / 2) = 0$ for the $90^\circ$ perpendicular geometry. -/
theorem cranfield_cot_two : Real.cot (cranfieldAngles 2) = 0 := by
  rw [cranfieldAngles_two, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]

/-- Exact cotangent slope $\cot(2\pi / 3) = -1 / \sqrt{3}$ for the $120^\circ$ obtuse geometry. -/
theorem cranfield_cot_three : Real.cot (cranfieldAngles 3) = -1 / √3 := by
  have h_sub : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have h3 : (√3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [cranfieldAngles_three, h_sub, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  field_simp

/-- Vertical coordinates `(0, 0, 0, 0, 0, 0, 2)` of the seven point scatterers in Section 5: six at
$z = 0\;\mathrm{m}$ and one at $z = 2\;\mathrm{m}$ (`JMIV.tex` §5, line 1063). -/
def cranfieldScattererZ : Fin 7 → ℝ := ![0, 0, 0, 0, 0, 0, 2]

theorem cranfieldScattererZ_def : cranfieldScattererZ = ![0, 0, 0, 0, 0, 0, 2] := by rfl

/-- Seven-scatterer ensemble in `EuclideanSpace ℝ (Fin 3)` with horizontal coordinates
`xy : Fin 7 → ℝ × ℝ` and vertical heights `cranfieldScattererZ` (`JMIV.tex` §5, line 1063). -/
noncomputable def cranfieldScatterers (xy : Fin 7 → ℝ × ℝ) (n : Fin 7) :
    EuclideanSpace ℝ (Fin 3) :=
  euclid3 (xy n).1 (xy n).2 (cranfieldScattererZ n)

theorem cranfieldScatterers_def (xy : Fin 7 → ℝ × ℝ) (n : Fin 7) :
    cranfieldScatterers xy n = euclid3 (xy n).1 (xy n).2 (cranfieldScattererZ n) := by rfl

@[simp, grind =] theorem cranfieldScatterers_apply_zero (xy : Fin 7 → ℝ × ℝ) (n : Fin 7) :
    cranfieldScatterers xy n 0 = (xy n).1 := by rfl
@[simp, grind =] theorem cranfieldScatterers_apply_one (xy : Fin 7 → ℝ × ℝ) (n : Fin 7) :
    cranfieldScatterers xy n 1 = (xy n).2 := by rfl
@[simp, grind =] theorem cranfieldScatterers_apply_two (xy : Fin 7 → ℝ × ℝ) (n : Fin 7) :
    cranfieldScatterers xy n 2 = cranfieldScattererZ n := by rfl

/-- Transceiver-plane mirror ambiguity positions $R_4(x_n)$ of the seven Cranfield scatterers across
$\{z = 4\}$ (`JMIV.tex` §5, line 1067, Fig. 3). -/
noncomputable def cranfieldMirrorScatterers (xy : Fin 7 → ℝ × ℝ) (n : Fin 7) :
    EuclideanSpace ℝ (Fin 3) :=
  reflectHorizontalPlane cranfieldTransceiverHeight (cranfieldScatterers xy n)

theorem cranfieldMirrorScatterers_def (xy : Fin 7 → ℝ × ℝ) (n : Fin 7) :
    cranfieldMirrorScatterers xy n =
      reflectHorizontalPlane cranfieldTransceiverHeight (cranfieldScatterers xy n) := by rfl

/-- Combined verification of the Section 5 Cranfield simulation geometry (`JMIV.tex` §5,
lines 1015–1067): exact cotangent slopes for $30^\circ, 60^\circ, 90^\circ, 120^\circ$; strict
half-space separation between the 7 true scatterers ($z \in \{0, 2\} < 4$) and their mirror
ambiguities ($z \in \{8, 6\} > 4$) with identical `phaseHistory` across all $(f, s, r)$; and strict
vertical elevation and monostatic phase equivalence of `bemPosition` above any ground-level scene
centre ($z = 0 < 4$). -/
theorem cranfield_simulation_geometry_properties (xy : Fin 7 → ℝ × ℝ) (a : Fin 7 → ℂ)
    {sceneCenter : EuclideanSpace ℝ (Fin 3)} (hsc : sceneCenter 2 = 0) :
    (Real.cot (cranfieldAngles 0) = √3 ∧
      Real.cot (cranfieldAngles 1) = 1 / √3 ∧
      Real.cot (cranfieldAngles 2) = 0 ∧
      Real.cot (cranfieldAngles 3) = -1 / √3) ∧
    ((∀ n : Fin 7, n.1 < 6 →
        cranfieldScatterers xy n 2 = 0 ∧ cranfieldMirrorScatterers xy n 2 = 8) ∧
      cranfieldScatterers xy 6 2 = 2 ∧ cranfieldMirrorScatterers xy 6 2 = 6 ∧
      (∀ n : Fin 7, cranfieldScatterers xy n 2 < cranfieldTransceiverHeight ∧
        cranfieldTransceiverHeight < cranfieldMirrorScatterers xy n 2) ∧
      ∀ n m : Fin 7, cranfieldScatterers xy n ≠ cranfieldMirrorScatterers xy m) ∧
    (∀ (i : Fin 4) (f s r : ℝ),
      phaseHistory (Real.cot (cranfieldAngles i)) cranfieldTransceiverHeight cranfieldSpeedOfLight
          (cranfieldMirrorScatterers xy) a f s r =
        phaseHistory (Real.cot (cranfieldAngles i)) cranfieldTransceiverHeight
          cranfieldSpeedOfLight (cranfieldScatterers xy) a f s r) ∧
    ∀ (i : Fin 4) (f s r : ℝ),
      0 < bemPosition (Real.cot (cranfieldAngles i)) cranfieldTransceiverHeight s r
          sceneCenter 2 ∧
      monostaticPhase cranfieldSpeedOfLight
          (bemPosition (Real.cot (cranfieldAngles i)) cranfieldTransceiverHeight s r sceneCenter)
          sceneCenter f =
        phaseHistoryTerm (Real.cot (cranfieldAngles i)) cranfieldTransceiverHeight
          cranfieldSpeedOfLight sceneCenter f s r := by
  have hsc_lt : sceneCenter 2 < cranfieldTransceiverHeight := by
    rw [hsc, cranfieldTransceiverHeight_def]; norm_num
  have hz_lt : ∀ n : Fin 7, cranfieldScatterers xy n 2 < cranfieldTransceiverHeight := by
    intro n
    rw [cranfieldScatterers_apply_two, cranfieldTransceiverHeight_def, cranfieldScattererZ_def]
    fin_cases n <;> norm_num
  have hmir_gt : ∀ n : Fin 7, cranfieldTransceiverHeight < cranfieldMirrorScatterers xy n 2 := by
    intro n
    rw [cranfieldMirrorScatterers_def, reflectHorizontalPlane_apply_two,
      cranfieldScatterers_apply_two, cranfieldTransceiverHeight_def, cranfieldScattererZ_def]
    fin_cases n <;> norm_num
  refine ⟨⟨cranfield_cot_zero, cranfield_cot_one, cranfield_cot_two, cranfield_cot_three⟩,
    ⟨?_, rfl, ?_, fun n ↦ ⟨hz_lt n, hmir_gt n⟩, fun n m ↦ ?_⟩,
    fun i f s r ↦ phaseHistory_reflectHorizontalPlane _ _ _ (cranfieldScatterers xy) a f s r,
    fun i f s r ↦ ⟨?_, monostaticPhase_bemPosition_eq_phaseHistoryTerm_of_lt _ _ _ hsc_lt f s r⟩⟩
  · intro n hn
    rw [cranfieldMirrorScatterers_def, reflectHorizontalPlane_apply_two,
      cranfieldScatterers_apply_two, cranfieldTransceiverHeight_def, cranfieldScattererZ_def]
    fin_cases n <;> simp_all <;> norm_num
  · rw [cranfieldMirrorScatterers_def, reflectHorizontalPlane_apply_two,
      cranfieldScatterers_apply_two, cranfieldTransceiverHeight_def, cranfieldScattererZ_def]
    norm_num
  · rw [cranfieldMirrorScatterers_def]
    exact ne_reflectHorizontalPlane_of_lt (hz_lt n) (hz_lt m)
  · linarith [bemPosition_two_gt_of_lt (Real.cot (cranfieldAngles i))
      cranfieldTransceiverHeight s r hsc_lt, hsc]

end Papers.arxiv_2503_11323
