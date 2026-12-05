module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Castorrini and Théophile Dolmaire,
   "Four collapsing one-dimensional particles: a dynamical system approach of the spherical
   billiard reduction", arXiv:2512.24812 (v2), https://arxiv.org/abs/2512.24812. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2512_24812.PiecewiseLinear
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Invariant Ellipses, Positive-Measure Foliation, and Quasi-Periodic Orbits

Exact $\mathrm{SL}_2(\mathbb{R})$ strip action of $P_2$, linear conjugacy to Euclidean rotations on
$(3 - 2\sqrt{2}, 1]$, positive 2D Lebesgue measure foliation by invariant ellipses, resonant
thin-stripe periodic orbit families, and topological density of quasi-periodic forward orbits for
Roberto Castorrini and Théophile Dolmaire, `arXiv:2512.24812v2` (under standard Lean axioms).

- **Sections 6.2 & 8.1**: `stripMapP2`, `stripCoord_sphericalBToB_of_mem_branchCone_two`.
- **Sections 5.2 & 8.1**: `rotAngleBeta`, `ellipseChart`, `planarRot`, `ellipseChart_stripMapP2`,
  `ellipseEnergy`, `maxEllipseRadiusSq`, `fromStripCoord_mem_branchCone_two_of_ellipseEnergy_lt`.
- **Abstract, Intro & Section 8.1**: `invariantEllipse`, `ellipticRegion`,
  `sphericalInvariantCurve`, `ellipticRegion_eq_biUnion_invariantEllipse`,
  `volume_ellipticRegion_pos`.
- **Sections 6.1 & 8.1**: `thinStripeRestitution`, `uncountable_irrational_rotAngleBeta`,
  `sphericalBToB_iterate_eq_self_of_thinStripeRestitution`,
  `injective_sphericalBToB_iterate_of_irrational`, `denseRange_stripMapP2_iterate_of_irrational`,
  `closure_range_sphericalBToB_iterate_eq_of_irrational`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2512_24812
noncomputable section

/-! ### Exact $\mathrm{SL}_2(\mathbb{R})$ linear action of $P_2$ in strip coordinates -/

/-- Exact scaling of $x - z$ under $P_2$: $(P_2 u)_0 - (P_2 u)_2 = r (u_0 - u_2)$. -/
@[grind =] theorem matAct_bToBMatrix2_sub_zero_two (r : ℝ) (u : Vec3) :
    matAct (bToBMatrix2 r) u 0 - matAct (bToBMatrix2 r) u 2 = r * (u 0 - u 2) := by
  rw [matAct_bToBMatrix2, vec3Mk_apply_zero, vec3Mk_apply_two]; ring
/-- Planar $\mathrm{SL}_2(\mathbb{R})$ linear map induced by $P_2$ in strip coordinates. -/
def stripMapP2 (r : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - 2 * restitutionAlpha r ^ 2 / r) * w.1 + restitutionAlpha r / r * w.2,
    -2 * restitutionAlpha r * w.1 + w.2)
theorem stripMapP2_def (r : ℝ) (w : ℝ × ℝ) : stripMapP2 r w =
    ((1 - 2 * restitutionAlpha r ^ 2 / r) * w.1 + restitutionAlpha r / r * w.2,
      -2 * restitutionAlpha r * w.1 + w.2) := rfl
/-- Whenever $r \neq 0$ and $u_0 - u_2 \neq 0$, `stripCoord` conjugates $P_2$ to `stripMapP2 r`. -/
theorem stripCoord_matAct_bToBMatrix2 {r : ℝ} {u : Vec3} (hr : r ≠ 0) (hu : u 0 - u 2 ≠ 0) :
    stripCoord (matAct (bToBMatrix2 r) u) = stripMapP2 r (stripCoord u) := by
  have hrsub : r * (u 0 - u 2) ≠ 0 := mul_ne_zero hr hu; ext
  · rw [stripCoord_fst, matAct_bToBMatrix2_sub_zero_two, matAct_bToBMatrix2, vec3Mk_apply_one,
      stripMapP2_def, stripCoord_fst, stripCoord_snd]; field_simp [hr, hu, hrsub]; ring
  · rw [stripCoord_snd, matAct_bToBMatrix2_sub_zero_two, matAct_bToBMatrix2, vec3Mk_apply_zero,
      vec3Mk_apply_two, stripMapP2_def, stripCoord_fst, stripCoord_snd]
    field_simp [hr, hu, hrsub]; ring
/-- On `branchCone r .two` ($0 < r$), `stripCoord` conjugates `piecewiseBToB` to `stripMapP2`. -/
theorem stripCoord_piecewiseBToB_of_mem_branchCone_two {r : ℝ} {u : Vec3}
    (hr : 0 < r) (hu : u ∈ branchCone r .two) :
    stripCoord (piecewiseBToB r u) = stripMapP2 r (stripCoord u) := by
  rcases (mem_branchCone_two_iff r u).mp hu with ⟨hx, hz, _, _⟩
  rw [piecewiseBToB_eq_matAct_of_mem_branchCone hu, bToBMatrix_two]
  exact stripCoord_matAct_bToBMatrix2 hr.ne' (by linarith)
/-- On `branchCone r .two` ($0 < r$), `stripCoord` conjugates `sphericalBToB` to `stripMapP2`. -/
theorem stripCoord_sphericalBToB_of_mem_branchCone_two {r : ℝ} {u : Vec3}
    (hr : 0 < r) (hu : u ∈ branchCone r .two) :
    stripCoord (sphericalBToB r u) = stripMapP2 r (stripCoord u) := by
  have hu0 : 0 < u 0 := ((mem_branchCone_two_iff r u).mp hu).1
  have hp_ne : ‖piecewiseBToB r u‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr
    (piecewiseBToB_ne_zero hr.ne' fun h0 ↦ by simp [h0] at hu0))
  rw [sphericalBToB_def, stripCoord_smul_of_ne_zero hp_ne,
    stripCoord_piecewiseBToB_of_mem_branchCone_two hr hu]
/-- Lifting `stripMapP2 r w` to $\{x - z = 1\}$ equals $r^{-1} P_2(\mathrm{fromStripCoord}\,w)$. -/
theorem fromStripCoord_stripMapP2 {r : ℝ} (hr : r ≠ 0) (w : ℝ × ℝ) :
    fromStripCoord (stripMapP2 r w) = r⁻¹ • matAct (bToBMatrix2 r) (fromStripCoord w) := by
  have hsub : matAct (bToBMatrix2 r) (fromStripCoord w) 0 -
      matAct (bToBMatrix2 r) (fromStripCoord w) 2 = r := by
    rw [matAct_bToBMatrix2_sub_zero_two, fromStripCoord_sub_zero_two, mul_one]
  have hsc : stripCoord (matAct (bToBMatrix2 r) (fromStripCoord w)) = stripMapP2 r w := by
    rw [stripCoord_matAct_bToBMatrix2 hr (by rw [fromStripCoord_sub_zero_two]; exact one_ne_zero),
      stripCoord_fromStripCoord]
  rw [← hsc, fromStripCoord_stripCoord (by rw [hsub]; exact hr), hsub]
private lemma matAct_bToBMatrix2_fromStripCoord {r : ℝ} (hr : r ≠ 0) (w : ℝ × ℝ) :
    matAct (bToBMatrix2 r) (fromStripCoord w) = r • fromStripCoord (stripMapP2 r w) := by
  rw [fromStripCoord_stripMapP2 hr, smul_smul, mul_inv_cancel₀ hr, one_smul]

/-! ### Conjugacy to planar Euclidean rotation and invariant ellipses -/

private lemma three_sub_two_sqrt_two_pos : 0 < 3 - 2 * Real.sqrt 2 := by
  have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [Real.sqrt_nonneg 2]
private lemma three_sub_two_sqrt_two_lt_one : 3 - 2 * Real.sqrt 2 < 1 := by
  have : 1 < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two; linarith
private lemma two_mul_sub_alpha_sq_eq (r : ℝ) :
    2 * r - restitutionAlpha r ^ 2 = (8 - (3 - r) ^ 2) / 4 := by rw [restitutionAlpha_def]; ring
/-- For $r \in (3 - 2\sqrt{2}, 1]$, the elliptic discriminant $2 r - \alpha^2$ is positive. -/
theorem two_mul_sub_restitutionAlpha_sq_pos {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) :
    0 < 2 * r - restitutionAlpha r ^ 2 := by
  rw [two_mul_sub_alpha_sq_eq]
  have h1 : 0 < 2 * Real.sqrt 2 - (3 - r) := by linarith [hr.1]
  have h2 : 0 < 2 * Real.sqrt 2 + (3 - r) := by linarith [hr.2, Real.sqrt_nonneg 2]
  nlinarith [mul_pos h1 h2, Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
/-- Rotation angle $\beta(r) = \arccos(-(1 - r)^2 / (4 r))$ of $P_2$ in the elliptic regime. -/
def rotAngleBeta (r : ℝ) : ℝ := Real.arccos (-(1 - r) ^ 2 / (4 * r))
theorem rotAngleBeta_def (r : ℝ) : rotAngleBeta r = Real.arccos (-(1 - r) ^ 2 / (4 * r)) := rfl
private lemma neg_one_sub_sq_div_four_r_eq {r : ℝ} (hr : r ≠ 0) :
    -(1 - r) ^ 2 / (4 * r) = (r - restitutionAlpha r ^ 2) / r := by
  rw [restitutionAlpha_def]; field_simp [hr]; ring
private lemma neg_one_lt_cos_arg {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) :
    -1 < -(1 - r) ^ 2 / (4 * r) := by
  have hr_pos : 0 < r := three_sub_two_sqrt_two_pos.trans hr.1
  have h1 : 1 + -(1 - r) ^ 2 / (4 * r) = (2 * r - restitutionAlpha r ^ 2) / r := by
    rw [restitutionAlpha_def]; field_simp [hr_pos.ne']; ring
  linarith [div_pos (two_mul_sub_restitutionAlpha_sq_pos hr) hr_pos]
/-- For $r \in (3 - 2\sqrt{2}, 1]$, $\cos(\beta(r)) = (r - \alpha^2) / r = -(1 - r)^2 / (4 r)$. -/
theorem cos_rotAngleBeta {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) :
    Real.cos (rotAngleBeta r) = (r - restitutionAlpha r ^ 2) / r := by
  have hr_pos : 0 < r := three_sub_two_sqrt_two_pos.trans hr.1
  have hle : -(1 - r) ^ 2 / (4 * r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith)
  rw [rotAngleBeta_def, Real.cos_arccos (neg_one_lt_cos_arg hr).le (hle.trans zero_le_one),
    neg_one_sub_sq_div_four_r_eq hr_pos.ne']
/-- For $r \in (3 - 2\sqrt{2}, 1]$, $\sin(\beta(r)) = \alpha \sqrt{2 r - \alpha^2} / r$. -/
theorem sin_rotAngleBeta {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) :
    Real.sin (rotAngleBeta r) =
      restitutionAlpha r * Real.sqrt (2 * r - restitutionAlpha r ^ 2) / r := by
  have hr_pos : 0 < r := three_sub_two_sqrt_two_pos.trans hr.1
  have hα_pos : 0 < restitutionAlpha r := restitutionAlpha_pos (by linarith)
  have hpos := two_mul_sub_restitutionAlpha_sq_pos hr
  rw [rotAngleBeta_def, Real.sin_arccos, neg_one_sub_sq_div_four_r_eq hr_pos.ne']
  have hid : 1 - ((r - restitutionAlpha r ^ 2) / r) ^ 2 =
      (restitutionAlpha r * Real.sqrt (2 * r - restitutionAlpha r ^ 2) / r) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hpos.le]; field_simp [hr_pos.ne']; ring
  rw [hid, Real.sqrt_sq (by positivity)]
/-- For $r \in (3 - 2\sqrt{2}, 1]$, the rotation angle $\beta(r)$ lies in $[\pi / 2, \pi]$. -/
theorem rotAngleBeta_mem_Icc {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) :
    rotAngleBeta r ∈ Set.Icc (Real.pi / 2) Real.pi := by
  have hr_pos : 0 < r := three_sub_two_sqrt_two_pos.trans hr.1
  rw [rotAngleBeta_def, Set.mem_Icc, Real.pi_div_two_le_arccos]
  exact ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith),
    Real.arccos_le_pi _⟩
/-- For $r \in (3 - 2\sqrt{2}, 1)$, $\beta(r)$ lies strictly in $(\pi / 2, \pi)$. -/
theorem rotAngleBeta_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (3 - 2 * Real.sqrt 2) 1) :
    rotAngleBeta r ∈ Set.Ioo (Real.pi / 2) Real.pi := by
  have hr_pos : 0 < r := three_sub_two_sqrt_two_pos.trans hr.1
  rw [rotAngleBeta_def, Set.mem_Ioo, Real.pi_div_two_lt_arccos, Real.arccos_lt_pi]
  exact ⟨div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (by linarith [hr.2]))) (by linarith),
    neg_one_lt_cos_arg ⟨hr.1, hr.2.le⟩⟩
/-- Linear coordinate chart conjugating `stripMapP2 r` to a planar Euclidean rotation. -/
def ellipseChart (r : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (2 * r - restitutionAlpha r ^ 2) * w.1, w.2 - restitutionAlpha r * w.1)
theorem ellipseChart_def (r : ℝ) (w : ℝ × ℝ) : ellipseChart r w =
    (Real.sqrt (2 * r - restitutionAlpha r ^ 2) * w.1, w.2 - restitutionAlpha r * w.1) := rfl
/-- Explicit inverse of `ellipseChart r` for $r \in (3 - 2\sqrt{2}, 1]$. -/
def ellipseChartInv (r : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((Real.sqrt (2 * r - restitutionAlpha r ^ 2))⁻¹ * z.1,
    z.2 + restitutionAlpha r * ((Real.sqrt (2 * r - restitutionAlpha r ^ 2))⁻¹ * z.1))
theorem ellipseChartInv_def (r : ℝ) (z : ℝ × ℝ) : ellipseChartInv r z =
    ((Real.sqrt (2 * r - restitutionAlpha r ^ 2))⁻¹ * z.1,
      z.2 + restitutionAlpha r * ((Real.sqrt (2 * r - restitutionAlpha r ^ 2))⁻¹ * z.1)) := rfl
/-- Left-inverse identity `ellipseChartInv r (ellipseChart r w) = w` on $(3 - 2\sqrt{2}, 1]$. -/
@[simp, grind =] theorem ellipseChartInv_ellipseChart {r : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) (w : ℝ × ℝ) :
    ellipseChartInv r (ellipseChart r w) = w := by
  have hs := (Real.sqrt_pos.mpr (two_mul_sub_restitutionAlpha_sq_pos hr)).ne'
  refine Prod.ext (by simp [ellipseChartInv_def, ellipseChart_def, hs]) ?_
  simp only [ellipseChartInv_def, ellipseChart_def]; field_simp [hs]; ring
/-- Right-inverse identity `ellipseChart r (ellipseChartInv r z) = z` on $(3 - 2\sqrt{2}, 1]$. -/
@[simp, grind =] theorem ellipseChart_ellipseChartInv {r : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) (z : ℝ × ℝ) :
    ellipseChart r (ellipseChartInv r z) = z := by
  have hs := (Real.sqrt_pos.mpr (two_mul_sub_restitutionAlpha_sq_pos hr)).ne'
  ext <;> simp [ellipseChart_def, ellipseChartInv_def, hs]
/-- Planar Euclidean rotation by angle $\theta \in \mathbb{R}$. -/
def planarRot (θ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * z.1 - Real.sin θ * z.2, Real.sin θ * z.1 + Real.cos θ * z.2)
theorem planarRot_def (θ : ℝ) (z : ℝ × ℝ) : planarRot θ z =
    (Real.cos θ * z.1 - Real.sin θ * z.2, Real.sin θ * z.1 + Real.cos θ * z.2) := rfl
@[simp, grind =] theorem planarRot_zero (z : ℝ × ℝ) : planarRot 0 z = z := by
  ext <;> simp [planarRot_def]
/-- Group law `planarRot θ₁ (planarRot θ₂ z) = planarRot (θ₁ + θ₂) z`. -/
@[grind =] theorem planarRot_planarRot (θ₁ θ₂ : ℝ) (z : ℝ × ℝ) :
    planarRot θ₁ (planarRot θ₂ z) = planarRot (θ₁ + θ₂) z := by
  ext <;> simp [planarRot_def, Real.cos_add, Real.sin_add] <;> ring
private lemma planarRot_norm_sq (θ : ℝ) (z : ℝ × ℝ) :
    (planarRot θ z).1 ^ 2 + (planarRot θ z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  simp only [planarRot_def]; linear_combination (z.1 ^ 2 + z.2 ^ 2) * Real.sin_sq_add_cos_sq θ
private lemma planarRot_int_mul_two_pi (k : ℤ) (z : ℝ × ℝ) :
    planarRot ((k : ℝ) * (2 * Real.pi)) z = z := by
  have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
  ext <;> simp [planarRot_def, Real.cos_int_mul_two_pi, hsin]
/-- Exact linear conjugacy of `stripMapP2 r` to planar rotation by $-\beta(r)$. -/
theorem ellipseChart_stripMapP2 {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) (w : ℝ × ℝ) :
    ellipseChart r (stripMapP2 r w) = planarRot (-rotAngleBeta r) (ellipseChart r w) := by
  have hr_pos : 0 < r := three_sub_two_sqrt_two_pos.trans hr.1
  have hsq := Real.sq_sqrt (two_mul_sub_restitutionAlpha_sq_pos hr).le
  ext <;> simp only [ellipseChart_def, stripMapP2_def, planarRot_def, Real.cos_neg, Real.sin_neg,
    cos_rotAngleBeta hr, sin_rotAngleBeta hr]
  · field_simp [hr_pos.ne']; ring
  · field_simp [hr_pos.ne']; rw [hsq]; ring
/-- Iterated rotation conjugacy of `(stripMapP2 r)^[n]` by angle $-n \beta(r)$. -/
theorem ellipseChart_stripMapP2_iterate {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1)
    (n : ℕ) (w : ℝ × ℝ) : ellipseChart r ((stripMapP2 r)^[n] w) =
      planarRot (-(n : ℝ) * rotAngleBeta r) (ellipseChart r w) := by
  induction n with | zero => simp | succ n ih =>
    rw [Function.iterate_succ_apply', ellipseChart_stripMapP2 hr, ih, planarRot_planarRot]
    congr 1; push_cast; ring
/-- Closed-form expression for `(stripMapP2 r)^[n] w` via planar rotation. -/
theorem stripMapP2_iterate_eq {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) (n : ℕ)
    (w : ℝ × ℝ) : (stripMapP2 r)^[n] w =
      ellipseChartInv r (planarRot (-(n : ℝ) * rotAngleBeta r) (ellipseChart r w)) := by
  rw [← ellipseChart_stripMapP2_iterate hr n w, ellipseChartInv_ellipseChart hr]
/-- Invariant quadratic form $(2 r - \alpha^2) w_1^2 + (w_2 - \alpha w_1)^2$ of `stripMapP2 r`. -/
def ellipseEnergy (r : ℝ) (w : ℝ × ℝ) : ℝ :=
  (2 * r - restitutionAlpha r ^ 2) * w.1 ^ 2 + (w.2 - restitutionAlpha r * w.1) ^ 2
theorem ellipseEnergy_def (r : ℝ) (w : ℝ × ℝ) : ellipseEnergy r w =
    (2 * r - restitutionAlpha r ^ 2) * w.1 ^ 2 + (w.2 - restitutionAlpha r * w.1) ^ 2 := rfl
/-- In `ellipseChart r` coordinates, `ellipseEnergy r w` is the squared Euclidean norm. -/
theorem ellipseEnergy_eq_norm_sq_ellipseChart {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1)
    (w : ℝ × ℝ) : ellipseEnergy r w = (ellipseChart r w).1 ^ 2 + (ellipseChart r w).2 ^ 2 := by
  rw [ellipseEnergy_def, ellipseChart_def, mul_pow,
    Real.sq_sqrt (two_mul_sub_restitutionAlpha_sq_pos hr).le]
/-- Exact invariance `ellipseEnergy r (stripMapP2 r w) = ellipseEnergy r w` for all $r \neq 0$. -/
@[simp, grind =] theorem ellipseEnergy_stripMapP2 {r : ℝ} (hr : r ≠ 0) (w : ℝ × ℝ) :
    ellipseEnergy r (stripMapP2 r w) = ellipseEnergy r w := by
  rw [ellipseEnergy_def, ellipseEnergy_def, stripMapP2_def]; field_simp [hr]; ring
/-- Invariance of `ellipseEnergy r` along all forward iterates of `stripMapP2 r` for $r \neq 0$. -/
theorem ellipseEnergy_stripMapP2_iterate {r : ℝ} (hr : r ≠ 0) (n : ℕ) (w : ℝ × ℝ) :
    ellipseEnergy r ((stripMapP2 r)^[n] w) = ellipseEnergy r w := by
  induction n with | zero => rfl | succ n ih =>
    rw [Function.iterate_succ_apply', ellipseEnergy_stripMapP2 hr, ih]
/-- Nonnegativity of `ellipseEnergy r w` in the elliptic regime $r \in (3 - 2\sqrt{2}, 1]$. -/
theorem ellipseEnergy_nonneg {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) (w : ℝ × ℝ) :
    0 ≤ ellipseEnergy r w := by rw [ellipseEnergy_eq_norm_sq_ellipseChart hr]; positivity
/-- Positive-definiteness of `ellipseEnergy r` for $r \in (3 - 2\sqrt{2}, 1]$. -/
@[simp, grind =] theorem ellipseEnergy_eq_zero_iff {r : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) (w : ℝ × ℝ) : ellipseEnergy r w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, ellipseEnergy_def]⟩
  set z := ellipseChart r w; rw [ellipseEnergy_eq_norm_sq_ellipseChart hr] at h
  have hz : z = 0 := Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z.1, sq_nonneg z.2]))
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z.1, sq_nonneg z.2]))
  rw [← ellipseChartInv_ellipseChart hr w]; change ellipseChartInv r z = 0
  rw [hz]; ext <;> simp [ellipseChartInv_def]
/-- Maximal inscribed ellipse energy $(2 r - \alpha^2) / (2 r)$ tangent to the $P_2$ strip. -/
def maxEllipseRadiusSq (r : ℝ) : ℝ := (2 * r - restitutionAlpha r ^ 2) / (2 * r)
theorem maxEllipseRadiusSq_def (r : ℝ) :
    maxEllipseRadiusSq r = (2 * r - restitutionAlpha r ^ 2) / (2 * r) := rfl
/-- Positivity of `maxEllipseRadiusSq r` for $r \in (3 - 2\sqrt{2}, 1]$. -/
theorem maxEllipseRadiusSq_pos {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) :
    0 < maxEllipseRadiusSq r := div_pos (two_mul_sub_restitutionAlpha_sq_pos hr)
  (mul_pos zero_lt_two (three_sub_two_sqrt_two_pos.trans hr.1))
/-- Maximal inscribed ellipse radius $\sqrt{(2 r - \alpha^2) / (2 r)}$ in `ellipseChart`. -/
def maxEllipseRadius (r : ℝ) : ℝ := Real.sqrt (maxEllipseRadiusSq r)
theorem maxEllipseRadius_def (r : ℝ) : maxEllipseRadius r = Real.sqrt (maxEllipseRadiusSq r) := rfl
/-- Positivity of `maxEllipseRadius r` for $r \in (3 - 2\sqrt{2}, 1]$. -/
theorem maxEllipseRadius_pos {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) :
    0 < maxEllipseRadius r := Real.sqrt_pos.mpr (maxEllipseRadiusSq_pos hr)
/-- Sharp Cauchy-Schwarz bound on $w_2^2$ controlling the strip boundaries $w_2 = \pm 1$. -/
theorem snd_sq_le_mul_ellipseEnergy {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1)
    (w : ℝ × ℝ) : w.2 ^ 2 ≤ 2 * r / (2 * r - restitutionAlpha r ^ 2) * ellipseEnergy r w := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (two_mul_sub_restitutionAlpha_sq_pos hr), ellipseEnergy_def]
  nlinarith [sq_nonneg (2 * r * w.1 - restitutionAlpha r * w.2)]
/-- Sharp Cauchy-Schwarz bound on $(w_2 - 2\alpha w_1)^2$ controlling $w_2 = 2\alpha w_1 \pm 1$. -/
theorem sub_two_alpha_sq_le_mul_ellipseEnergy {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1)
    (w : ℝ × ℝ) : (w.2 - 2 * restitutionAlpha r * w.1) ^ 2 ≤
      2 * r / (2 * r - restitutionAlpha r ^ 2) * ellipseEnergy r w := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (two_mul_sub_restitutionAlpha_sq_pos hr), ellipseEnergy_def]
  nlinarith [sq_nonneg ((2 * r - 2 * restitutionAlpha r ^ 2) * w.1 + restitutionAlpha r * w.2)]
/-- Every point with `ellipseEnergy r w < maxEllipseRadiusSq r` lifts into `branchCone r .two`. -/
theorem fromStripCoord_mem_branchCone_two_of_ellipseEnergy_lt {r : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) {w : ℝ × ℝ}
    (hw : ellipseEnergy r w < maxEllipseRadiusSq r) : fromStripCoord w ∈ branchCone r .two := by
  have hr_pos : 0 < r := three_sub_two_sqrt_two_pos.trans hr.1
  have hpos := two_mul_sub_restitutionAlpha_sq_pos hr
  have hlt : 2 * r / (2 * r - restitutionAlpha r ^ 2) * ellipseEnergy r w < 1 := by
    rw [maxEllipseRadiusSq_def] at hw
    exact (mul_lt_mul_of_pos_left hw (div_pos (by linarith) hpos)).trans_eq
      (by field_simp [hr_pos.ne', hpos.ne'])
  have ha1 : |w.2| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]; exact (snd_sq_le_mul_ellipseEnergy hr w).trans_lt hlt
  have ha2 : |w.2 - 2 * restitutionAlpha r * w.1| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]; exact (sub_two_alpha_sq_le_mul_ellipseEnergy hr w).trans_lt hlt
  rw [abs_lt] at ha1 ha2; rw [fromStripCoord_mem_branchCone_two_iff, Set.mem_Ioo]
  exact ⟨ha1, by linarith, by linarith⟩
/-- Sharpness of `maxEllipseRadiusSq r`: $(\alpha / (2 r), 1)$ lies outside `branchCone r .two`. -/
theorem exists_ellipseEnergy_eq_maxEllipseRadiusSq_notMem_branchCone_two {r : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) : ∃ w : ℝ × ℝ,
      ellipseEnergy r w = maxEllipseRadiusSq r ∧
        w.2 = 1 ∧ fromStripCoord w ∉ branchCone r .two := by
  have hr_pos : 0 < r := three_sub_two_sqrt_two_pos.trans hr.1
  refine ⟨(restitutionAlpha r / (2 * r), 1),
    by rw [ellipseEnergy_def, maxEllipseRadiusSq_def]; field_simp [hr_pos.ne']; ring, rfl,
    by rw [fromStripCoord_mem_branchCone_two_iff, Set.mem_Ioo]; simp⟩

/-! ### Positive-measure foliation by invariant ellipses -/

/-- Invariant ellipse $\{w \in \mathbb{R}^2 \mid \mathrm{ellipseEnergy}(r, w) = \rho^2\}$. -/
def invariantEllipse (r ρ : ℝ) : Set (ℝ × ℝ) := { w | ellipseEnergy r w = ρ ^ 2 }
theorem invariantEllipse_def (r ρ : ℝ) :
    invariantEllipse r ρ = { w | ellipseEnergy r w = ρ ^ 2 } := rfl
@[simp, grind =] theorem mem_invariantEllipse_iff (r ρ : ℝ) (w : ℝ × ℝ) :
    w ∈ invariantEllipse r ρ ↔ ellipseEnergy r w = ρ ^ 2 := Iff.rfl
/-- Open punctured elliptic island foliated by invariant ellipses inside the $P_2$ strip. -/
def ellipticRegion (r : ℝ) : Set (ℝ × ℝ) :=
  { w | 0 < ellipseEnergy r w ∧ ellipseEnergy r w < maxEllipseRadiusSq r }
theorem ellipticRegion_def (r : ℝ) : ellipticRegion r =
    { w | 0 < ellipseEnergy r w ∧ ellipseEnergy r w < maxEllipseRadiusSq r } := rfl
@[simp, grind =] theorem mem_ellipticRegion_iff (r : ℝ) (w : ℝ × ℝ) :
    w ∈ ellipticRegion r ↔ 0 < ellipseEnergy r w ∧ ellipseEnergy r w < maxEllipseRadiusSq r :=
  Iff.rfl
/-- Lift of `invariantEllipse r ρ` to a closed invariant curve on $X_+ \subseteq \mathbb{S}^2$. -/
def sphericalInvariantCurve (r ρ : ℝ) : Set Vec3 :=
  (fun w ↦ ‖fromStripCoord w‖⁻¹ • fromStripCoord w) '' invariantEllipse r ρ
theorem sphericalInvariantCurve_def (r ρ : ℝ) : sphericalInvariantCurve r ρ =
    (fun w ↦ ‖fromStripCoord w‖⁻¹ • fromStripCoord w) '' invariantEllipse r ρ := rfl
/-- Lift of `ellipticRegion r` to the positive spherical billiard domain $X_+$. -/
def sphericalEllipticRegion (r : ℝ) : Set Vec3 :=
  (fun w ↦ ‖fromStripCoord w‖⁻¹ • fromStripCoord w) '' ellipticRegion r
theorem sphericalEllipticRegion_def (r : ℝ) : sphericalEllipticRegion r =
    (fun w ↦ ‖fromStripCoord w‖⁻¹ • fromStripCoord w) '' ellipticRegion r := rfl
private lemma fromStripCoord_ne_zero (w : ℝ × ℝ) : fromStripCoord w ≠ 0 := fun h0 ↦ by
  have hsub := fromStripCoord_sub_zero_two w; simp [h0] at hsub
private lemma stripCoord_unitFromStripCoord (w : ℝ × ℝ) :
    stripCoord (‖fromStripCoord w‖⁻¹ • fromStripCoord w) = w := by
  rw [stripCoord_smul_of_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (fromStripCoord_ne_zero w))),
    stripCoord_fromStripCoord]
private lemma continuous_unitFromStripCoord :
    Continuous (fun w : ℝ × ℝ ↦ ‖fromStripCoord w‖⁻¹ • fromStripCoord w) := by
  have hc : Continuous fromStripCoord := by
    have heq : fromStripCoord = fun w : ℝ × ℝ ↦
        ((1 + w.2) / 2) • basisEx + w.1 • basisEy + ((w.2 - 1) / 2) • basisEz := funext fun w ↦ by
      apply vec3_ext <;> simp [fromStripCoord_def, basisEx_def, basisEy_def, basisEz_def]
    rw [heq]; fun_prop
  exact (hc.norm.inv₀ fun w ↦ norm_ne_zero_iff.mpr (fromStripCoord_ne_zero w)).smul hc
private lemma invariantEllipse_subset_ellipticRegion {r ρ : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) (hρ : ρ ∈ Set.Ioo 0 (maxEllipseRadius r)) :
    invariantEllipse r ρ ⊆ ellipticRegion r := fun w hw ↦ by
  rw [mem_invariantEllipse_iff] at hw; rw [mem_ellipticRegion_iff, hw]
  have hlt : ρ < Real.sqrt (maxEllipseRadiusSq r) := hρ.2
  have h1 : 0 < Real.sqrt (maxEllipseRadiusSq r) - ρ := by linarith
  have h2 : 0 < Real.sqrt (maxEllipseRadiusSq r) + ρ :=
    by linarith [hρ.1, Real.sqrt_nonneg (maxEllipseRadiusSq r)]
  exact ⟨sq_pos_of_pos hρ.1,
    by nlinarith [mul_pos h1 h2, Real.sq_sqrt (maxEllipseRadiusSq_pos hr).le]⟩
/-- Exact foliation of `ellipticRegion r` by `invariantEllipse r ρ`. -/
theorem ellipticRegion_eq_biUnion_invariantEllipse {r : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) :
    ellipticRegion r = ⋃ ρ ∈ Set.Ioo 0 (maxEllipseRadius r), invariantEllipse r ρ := by
  refine Set.Subset.antisymm (fun w hw ↦ ?_)
    (Set.iUnion₂_subset fun ρ hρ ↦ invariantEllipse_subset_ellipticRegion hr hρ)
  rcases (mem_ellipticRegion_iff r w).mp hw with ⟨hpos, hlt⟩
  exact Set.mem_iUnion₂.mpr ⟨Real.sqrt (ellipseEnergy r w),
    ⟨Real.sqrt_pos.mpr hpos, by rw [maxEllipseRadius_def]; exact Real.sqrt_lt_sqrt hpos.le hlt⟩,
    by rw [mem_invariantEllipse_iff, Real.sq_sqrt hpos.le]⟩
/-- Exact foliation of `sphericalEllipticRegion r` by `sphericalInvariantCurve r ρ`. -/
theorem sphericalEllipticRegion_eq_biUnion {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) :
    sphericalEllipticRegion r =
      ⋃ ρ ∈ Set.Ioo 0 (maxEllipseRadius r), sphericalInvariantCurve r ρ := by
  simp only [sphericalEllipticRegion_def, sphericalInvariantCurve_def,
    ellipticRegion_eq_biUnion_invariantEllipse hr, Set.image_iUnion]
/-- Pairwise disjointness of `invariantEllipse r` across $(0, \mathrm{maxEllipseRadius}\,r)$. -/
theorem pairwiseDisjoint_invariantEllipse (r : ℝ) :
    (Set.Ioo 0 (maxEllipseRadius r)).PairwiseDisjoint (invariantEllipse r) :=
  fun _ hρ₁ _ hρ₂ hne ↦ Set.disjoint_left.mpr fun _ hw1 hw2 ↦
    hne (by nlinarith [hρ₁.1, hρ₂.1, hw1.symm.trans hw2])
/-- Pairwise disjointness of `sphericalInvariantCurve r` on $(0, \mathrm{maxEllipseRadius}\,r)$. -/
theorem pairwiseDisjoint_sphericalInvariantCurve (r : ℝ) :
    (Set.Ioo 0 (maxEllipseRadius r)).PairwiseDisjoint (sphericalInvariantCurve r) :=
  fun _ hρ₁ _ hρ₂ hne ↦ Set.disjoint_image_of_injective
    (Function.LeftInverse.injective stripCoord_unitFromStripCoord)
    (pairwiseDisjoint_invariantEllipse r hρ₁ hρ₂ hne)
/-- Uncountability of $(0, \mathrm{maxEllipseRadius}\,r)$ for $r \in (3 - 2\sqrt{2}, 1]$. -/
theorem uncountable_Ioo_maxEllipseRadius {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) :
    Uncountable (Set.Ioo 0 (maxEllipseRadius r)) := by
  rw [← not_countable_iff, Set.countable_coe_iff]; intro hcnt
  have hvol := hcnt.measure_zero MeasureTheory.volume
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hvol; linarith [maxEllipseRadius_pos hr]
private lemma piecewiseBToB_iterate_fromStripCoord {r : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) {w : ℝ × ℝ}
    (hw : ellipseEnergy r w < maxEllipseRadiusSq r) (n : ℕ) :
    (piecewiseBToB r)^[n] (fromStripCoord w) = r ^ n • fromStripCoord ((stripMapP2 r)^[n] w) := by
  have hr_pos : 0 < r := three_sub_two_sqrt_two_pos.trans hr.1
  induction n with | zero => simp | succ n ih =>
    have hwn : ellipseEnergy r ((stripMapP2 r)^[n] w) < maxEllipseRadiusSq r := by
      rwa [ellipseEnergy_stripMapP2_iterate hr_pos.ne' n w]
    rw [Function.iterate_succ_apply', ih, piecewiseBToB_smul, abs_of_pos (pow_pos hr_pos n),
      piecewiseBToB_eq_matAct_of_mem_branchCone
        (fromStripCoord_mem_branchCone_two_of_ellipseEnergy_lt hr hwn),
      bToBMatrix_two, matAct_bToBMatrix2_fromStripCoord hr_pos.ne', smul_smul, pow_succ,
      Function.iterate_succ_apply']
/-- Every point with `ellipseEnergy r w < maxEllipseRadiusSq r` follows word $2^n$ for all $n$. -/
theorem followsWord_replicate_two_fromStripCoord {r : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) {w : ℝ × ℝ}
    (hw : ellipseEnergy r w < maxEllipseRadiusSq r) (n : ℕ) :
    FollowsWord r (List.replicate n .two) (fromStripCoord w) := by
  have hr_pos : 0 < r := three_sub_two_sqrt_two_pos.trans hr.1
  rw [followsWord_def]; intro k hk; rw [List.length_replicate] at hk
  rw [List.getElem_replicate, piecewiseBToB_iterate_fromStripCoord hr hw k]
  exact smul_mem_branchCone (pow_pos hr_pos k)
    (fromStripCoord_mem_branchCone_two_of_ellipseEnergy_lt hr
      (by rwa [ellipseEnergy_stripMapP2_iterate hr_pos.ne' k w]))
private lemma piecewiseBToB_iterate_smul (r : ℝ) {c : ℝ} (hc : 0 ≤ c) (u : Vec3) (n : ℕ) :
    (piecewiseBToB r)^[n] (c • u) = c • (piecewiseBToB r)^[n] u := by
  induction n with | zero => rfl | succ n ih =>
    rw [Function.iterate_succ_apply', ih, piecewiseBToB_smul, abs_of_nonneg hc,
      Function.iterate_succ_apply']
private lemma sphericalBToB_iterate_fromStripCoord {r : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) {w : ℝ × ℝ}
    (hw : ellipseEnergy r w < maxEllipseRadiusSq r) (n : ℕ) :
    (sphericalBToB r)^[n] (‖fromStripCoord w‖⁻¹ • fromStripCoord w) =
      ‖fromStripCoord ((stripMapP2 r)^[n] w)‖⁻¹ • fromStripCoord ((stripMapP2 r)^[n] w) := by
  have hc : 0 < ‖fromStripCoord w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (fromStripCoord_ne_zero w))
  have hu1 : ‖‖fromStripCoord w‖⁻¹ • fromStripCoord w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (fromStripCoord_ne_zero w))]
  have ha := mul_pos hc (pow_pos (three_sub_two_sqrt_two_pos.trans hr.1) n)
  have hiter : (piecewiseBToB r)^[n] (‖fromStripCoord w‖⁻¹ • fromStripCoord w) =
      (‖fromStripCoord w‖⁻¹ * r ^ n) • fromStripCoord ((stripMapP2 r)^[n] w) := by
    rw [piecewiseBToB_iterate_smul r hc.le, piecewiseBToB_iterate_fromStripCoord hr hw n, smul_smul]
  rw [sphericalBToB_iterate_of_norm_eq_one r hu1 n, hiter, norm_smul, Real.norm_eq_abs,
    abs_of_pos ha, mul_inv, smul_smul]
  have hn_ne := norm_ne_zero_iff.mpr (fromStripCoord_ne_zero ((stripMapP2 r)^[n] w))
  have hw_ne := norm_ne_zero_iff.mpr (fromStripCoord_ne_zero w)
  have hrn_ne := pow_ne_zero n (three_sub_two_sqrt_two_pos.trans hr.1).ne'
  congr 1; field_simp [hw_ne, hrn_ne, hn_ne]
/-- Every `sphericalInvariantCurve r ρ` on $(0, \mathrm{maxEllipseRadius}\,r)$ lies in $X_+$. -/
theorem sphericalInvariantCurve_subset_posBilliardDomainX {r ρ : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) (hρ : ρ ∈ Set.Ioo 0 (maxEllipseRadius r)) :
    sphericalInvariantCurve r ρ ⊆ posBilliardDomainX := by
  rintro _ ⟨w, hw, rfl⟩
  have hcone := fromStripCoord_mem_branchCone_two_of_ellipseEnergy_lt hr
    (invariantEllipse_subset_ellipticRegion hr hρ hw).2
  have hc_pos := inv_pos.mpr (norm_pos_iff.mpr (fromStripCoord_ne_zero w))
  have hopen := branchCone_subset_openQuadrantCone r .two (smul_mem_branchCone hc_pos hcone)
  rw [mem_posBilliardDomainX_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (fromStripCoord_ne_zero w))]
  exact ⟨rfl, hopen.1.le, hopen.2.le⟩
/-- Forward invariance of `invariantEllipse r ρ` under `stripMapP2 r` on $(3 - 2\sqrt{2}, 1]$. -/
theorem stripMapP2_iterate_mem_invariantEllipse {r ρ : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) {w : ℝ × ℝ}
    (hw : w ∈ invariantEllipse r ρ) (n : ℕ) : (stripMapP2 r)^[n] w ∈ invariantEllipse r ρ := by
  rw [mem_invariantEllipse_iff,
    ellipseEnergy_stripMapP2_iterate (three_sub_two_sqrt_two_pos.trans hr.1).ne' n w]; exact hw
/-- Complete forward invariance of `sphericalInvariantCurve r ρ` under `sphericalBToB r`. -/
theorem sphericalBToB_iterate_mem_sphericalInvariantCurve {r ρ : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) (hρ : ρ ∈ Set.Ioo 0 (maxEllipseRadius r))
    {u : Vec3} (hu : u ∈ sphericalInvariantCurve r ρ) (n : ℕ) :
    (sphericalBToB r)^[n] u ∈ sphericalInvariantCurve r ρ := by
  rcases hu with ⟨w, hw, rfl⟩
  rw [sphericalBToB_iterate_fromStripCoord hr (invariantEllipse_subset_ellipticRegion hr hρ hw).2 n]
  exact ⟨(stripMapP2 r)^[n] w, stripMapP2_iterate_mem_invariantEllipse hr hw n, rfl⟩
/-- Along `invariantEllipse r ρ`, `stripCoord` projects `(sphericalBToB r)^[n]` to
`(stripMapP2 r)^[n] w ∈ invariantEllipse r ρ`. -/
theorem stripCoord_sphericalBToB_iterate_of_mem_sphericalInvariantCurve {r ρ : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) (hρ : ρ ∈ Set.Ioo 0 (maxEllipseRadius r))
    {w : ℝ × ℝ} (hw : w ∈ invariantEllipse r ρ) (n : ℕ) :
    stripCoord ((sphericalBToB r)^[n] (‖fromStripCoord w‖⁻¹ • fromStripCoord w)) =
      (stripMapP2 r)^[n] w ∧ (stripMapP2 r)^[n] w ∈ invariantEllipse r ρ := by
  rw [sphericalBToB_iterate_fromStripCoord hr (invariantEllipse_subset_ellipticRegion hr hρ hw).2 n,
    stripCoord_unitFromStripCoord]
  exact ⟨rfl, stripMapP2_iterate_mem_invariantEllipse hr hw n⟩
private lemma continuous_ellipseEnergy (r : ℝ) : Continuous (ellipseEnergy r) := by
  rw [funext (ellipseEnergy_def r)]; fun_prop
/-- For every $r \in (3 - 2\sqrt{2}, 1]$, `ellipticRegion r` has positive 2D Lebesgue measure. -/
theorem volume_ellipticRegion_pos {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) :
    0 < MeasureTheory.volume (ellipticRegion r) := by
  have hopen : IsOpen (ellipticRegion r) := isOpen_Ioo.preimage (continuous_ellipseEnergy r)
  refine hopen.measure_pos MeasureTheory.volume ⟨(0, maxEllipseRadius r / 2), ?_⟩
  have hR := maxEllipseRadius_pos hr; have hmax := Real.sq_sqrt (maxEllipseRadiusSq_pos hr).le
  have he : ellipseEnergy r (0, maxEllipseRadius r / 2) = (maxEllipseRadius r / 2) ^ 2 := by
    rw [ellipseEnergy_def]; ring
  rw [mem_ellipticRegion_iff, he]
  exact ⟨by positivity, by rw [← hmax, ← maxEllipseRadius_def]; nlinarith⟩

/-! ### Resonant thin-stripe periodic orbits and irrational quasi-periodic orbits -/

/-- Resonant thin-stripe restitution $r(q) = 1 + 2\xi - 2\sqrt{\xi + \xi^2}$ for
$\xi = \cos(\pi - 2\pi q)$. -/
def thinStripeRestitution (q : ℝ) : ℝ :=
  let ξ := Real.cos (Real.pi - 2 * Real.pi * q); 1 + 2 * ξ - 2 * Real.sqrt (ξ + ξ ^ 2)
theorem thinStripeRestitution_def (q : ℝ) : thinStripeRestitution q =
    let ξ := Real.cos (Real.pi - 2 * Real.pi * q); 1 + 2 * ξ - 2 * Real.sqrt (ξ + ξ ^ 2) := rfl
/-- At $q = 1 / 2$, `thinStripeRestitution (1 / 2)` equals $3 - 2\sqrt{2}$. -/
@[grind =] theorem thinStripeRestitution_half :
    thinStripeRestitution (1 / 2) = 3 - 2 * Real.sqrt 2 := by
  rw [thinStripeRestitution_def]; dsimp only
  rw [show Real.pi - 2 * Real.pi * (1 / 2 : ℝ) = 0 by ring, Real.cos_zero]; norm_num
private lemma thinStripe_mul_conj {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (1 + 2 * ξ - 2 * Real.sqrt (ξ + ξ ^ 2)) * (1 + 2 * ξ + 2 * Real.sqrt (ξ + ξ ^ 2)) = 1 := by
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ ξ + ξ ^ 2); linear_combination -4 * hsq
private lemma three_sub_mul_three_add_sqrt_two :
    (3 - 2 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) = 1 := by
  have h2 := Real.sq_sqrt zero_le_two; linear_combination -4 * h2
private lemma thinStripe_one_sub_sq {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (1 - (1 + 2 * ξ - 2 * Real.sqrt (ξ + ξ ^ 2))) ^ 2 =
      4 * ξ * (1 + 2 * ξ - 2 * Real.sqrt (ξ + ξ ^ 2)) := by
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ ξ + ξ ^ 2); linear_combination 4 * hsq
/-- For $q \in (1/4, 3/4) \setminus \{1/2\}$, $r(q)$ lies strictly in $(3 - 2\sqrt{2}, 1)$. -/
theorem thinStripeRestitution_mem_Ioo {q : ℝ} (hq : q ∈ Set.Ioo (1 / 4) (3 / 4))
    (hq_ne : q ≠ 1 / 2) : thinStripeRestitution q ∈ Set.Ioo (3 - 2 * Real.sqrt 2) 1 := by
  set θ := Real.pi - 2 * Real.pi * q
  have hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [Real.pi_pos, hq.2], by nlinarith [Real.pi_pos, hq.1]⟩
  set ξ := Real.cos θ; have hξ_pos : 0 < ξ := Real.cos_pos_of_mem_Ioo hθ
  have hξ_lt : ξ < 1 := lt_of_le_of_ne (Real.cos_le_one θ) fun h1 ↦ hq_ne <| by
    have hθ0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos, hθ.1])
      (by linarith [Real.pi_pos, hθ.2])).mp h1
    have := mul_left_cancel₀ Real.pi_ne_zero
      (by dsimp [θ] at hθ0; linarith : Real.pi * (2 * q) = Real.pi * 1); linarith
  rw [thinStripeRestitution_def]; change 1 + 2 * ξ - 2 * Real.sqrt (ξ + ξ ^ 2) ∈ _
  have hprod1 := thinStripe_mul_conj hξ_pos.le
  have hsq_lt := Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hξ_pos, hξ_lt] : ξ + ξ ^ 2 < 2)
  have hpos_conj : 0 < 1 + 2 * ξ + 2 * Real.sqrt (ξ + ξ ^ 2) := by positivity
  have hpos_r : 0 < 1 + 2 * ξ - 2 * Real.sqrt (ξ + ξ ^ 2) := by nlinarith
  have hlt_sqrt : ξ < Real.sqrt (ξ + ξ ^ 2) := (Real.sqrt_sq hξ_pos.le).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg ξ) (by linarith : ξ ^ 2 < ξ + ξ ^ 2))
  exact ⟨by nlinarith [three_sub_two_sqrt_two_pos, three_sub_mul_three_add_sqrt_two], by linarith⟩
/-- For $q \in (1 / 4, 3 / 4)$, `thinStripeRestitution q` lies in $[3 - 2\sqrt{2}, 1)$. -/
theorem thinStripeRestitution_mem_Ico {q : ℝ} (hq : q ∈ Set.Ioo (1 / 4) (3 / 4)) :
    thinStripeRestitution q ∈ Set.Ico (3 - 2 * Real.sqrt 2) 1 := by
  by_cases hq_ne : q = 1 / 2
  · rw [hq_ne, thinStripeRestitution_half]; exact ⟨le_rfl, three_sub_two_sqrt_two_lt_one⟩
  · exact Set.Ioo_subset_Ico_self (thinStripeRestitution_mem_Ioo hq hq_ne)
/-- For $q \in [1 / 4, 3 / 4]$, $\beta(r(q)) = 2\pi \min(q, 1 - q)$. -/
theorem rotAngleBeta_thinStripeRestitution {q : ℝ} (hq : q ∈ Set.Icc (1 / 4) (3 / 4)) :
    rotAngleBeta (thinStripeRestitution q) = 2 * Real.pi * (if q ≤ 1 / 2 then q else 1 - q) := by
  set ξ := Real.cos (Real.pi - 2 * Real.pi * q)
  have hξ : 0 ≤ ξ := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos, hq.2], by nlinarith [Real.pi_pos, hq.1]⟩
  set r := 1 + 2 * ξ - 2 * Real.sqrt (ξ + ξ ^ 2)
  have hr_pos : 0 < r := by
    have : 0 < 1 + 2 * ξ + 2 * Real.sqrt (ξ + ξ ^ 2) := by positivity
    nlinarith [thinStripe_mul_conj hξ]
  have hcos_arg : -(1 - r) ^ 2 / (4 * r) = Real.cos (2 * Real.pi * q) := by
    rw [thinStripe_one_sub_sq hξ, show -(4 * ξ * r) / (4 * r) = -ξ by field_simp [hr_pos.ne']]
    dsimp [ξ]; rw [Real.cos_pi_sub, neg_neg]
  rw [rotAngleBeta_def, thinStripeRestitution_def]; change Real.arccos (-(1 - r) ^ 2 / (4 * r)) = _
  rw [hcos_arg]; split_ifs with hle
  · exact Real.arccos_cos (by nlinarith [Real.pi_pos, hq.1]) (by nlinarith [Real.pi_pos, hle])
  · rw [show 2 * Real.pi * q = -(2 * Real.pi * (1 - q)) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg]
    exact Real.arccos_cos (by nlinarith [Real.pi_pos, hq.2]) (by nlinarith [Real.pi_pos, hle])
/-- For $q \in [1 / 4, 3 / 4]$, $\cos(\beta(r(q))) = \cos(2\pi q)$. -/
theorem cos_rotAngleBeta_thinStripeRestitution {q : ℝ} (hq : q ∈ Set.Icc (1 / 4) (3 / 4)) :
    Real.cos (rotAngleBeta (thinStripeRestitution q)) = Real.cos (2 * Real.pi * q) := by
  rw [rotAngleBeta_thinStripeRestitution hq]; split_ifs
  · rfl
  · rw [show 2 * Real.pi * (1 - q) = -(2 * Real.pi * q) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg]
/-- Resonant thin-stripe periodicity: for $l \in \mathbb{Z}$, $m \geq 1$, and
$l / m \in (1 / 4, 3 / 4)$, every point in `sphericalEllipticRegion (r(l/m))` is $m$-periodic. -/
theorem sphericalBToB_iterate_eq_self_of_thinStripeRestitution {l : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hq : (l : ℝ) / m ∈ Set.Ioo (1 / 4) (3 / 4)) {u : Vec3}
    (hu : u ∈ sphericalEllipticRegion (thinStripeRestitution ((l : ℝ) / m))) :
    (sphericalBToB (thinStripeRestitution ((l : ℝ) / m)))^[m] u = u := by
  set q := (l : ℝ) / m; set r := thinStripeRestitution q; rcases hu with ⟨w, hw, rfl⟩
  by_cases hq_half : q = 1 / 2
  · exfalso
    have hr_eq : r = 3 - 2 * Real.sqrt 2 := by dsimp [r]; rw [hq_half, thinStripeRestitution_half]
    have hdisc : 2 * r - restitutionAlpha r ^ 2 = 0 := by
      rw [hr_eq, two_mul_sub_alpha_sq_eq]; linear_combination -(Real.sq_sqrt zero_le_two)
    have hmax0 : maxEllipseRadiusSq r = 0 := by rw [maxEllipseRadiusSq_def, hdisc, zero_div]
    rcases (mem_ellipticRegion_iff r w).mp hw with ⟨hpos, hlt⟩; linarith
  · have hr_mem := Set.Ioo_subset_Ioc_self (thinStripeRestitution_mem_Ioo hq hq_half)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sphericalBToB_iterate_fromStripCoord hr_mem hw.2 m]
    suffices hwm : (stripMapP2 r)^[m] w = w by rw [hwm]
    rw [stripMapP2_iterate_eq hr_mem m w]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, -(m : ℝ) * rotAngleBeta r = (k : ℝ) * (2 * Real.pi) := by
      dsimp only [r]; rw [rotAngleBeta_thinStripeRestitution (Set.Ioo_subset_Icc_self hq)]
      split_ifs
      · exact ⟨-l, by dsimp [q]; push_cast; field_simp [hm_ne]⟩
      · exact ⟨l - m, by dsimp [q]; push_cast; field_simp [hm_ne]; ring⟩
    rw [hk, planarRot_int_mul_two_pi, ellipseChartInv_ellipseChart hr_mem]
/-- Positive 2D Lebesgue measure of the period-$m$ elliptic region for $l / m \neq 1 / 2$. -/
theorem volume_ellipticRegion_thinStripeRestitution_pos {l : ℤ} {m : ℕ}
    (hq : (l : ℝ) / m ∈ Set.Ioo (1 / 4) (3 / 4)) (hq_ne : (l : ℝ) / m ≠ 1 / 2) :
    0 < MeasureTheory.volume (ellipticRegion (thinStripeRestitution ((l : ℝ) / m))) :=
  volume_ellipticRegion_pos (Set.Ioo_subset_Ioc_self (thinStripeRestitution_mem_Ioo hq hq_ne))
private lemma injective_stripMapP2_iterate_of_irrational {r ρ : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) (hirr : Irrational (rotAngleBeta r / (2 * Real.pi)))
    (hρ : 0 < ρ) {w : ℝ × ℝ} (hw : w ∈ invariantEllipse r ρ) :
    Function.Injective (fun n : ℕ ↦ (stripMapP2 r)^[n] w) := by
  intro m n hmn; dsimp only at hmn; by_contra hne; set z := ellipseChart r w
  have huv : planarRot (-(m : ℝ) * rotAngleBeta r) z = planarRot (-(n : ℝ) * rotAngleBeta r) z := by
    dsimp only [z]
    rw [← ellipseChart_stripMapP2_iterate hr m w, ← ellipseChart_stripMapP2_iterate hr n w, hmn]
  have hz_norm : z.1 ^ 2 + z.2 ^ 2 = ρ ^ 2 := by
    rw [← ellipseEnergy_eq_norm_sq_ellipseChart hr w]; exact hw
  have hdot : (planarRot (-(m : ℝ) * rotAngleBeta r) z).1 *
      (planarRot (-(n : ℝ) * rotAngleBeta r) z).1 + (planarRot (-(m : ℝ) * rotAngleBeta r) z).2 *
      (planarRot (-(n : ℝ) * rotAngleBeta r) z).2 =
      Real.cos (((n : ℝ) - (m : ℝ)) * rotAngleBeta r) * (z.1 ^ 2 + z.2 ^ 2) := by
    simp only [planarRot_def]; rw [show ((n : ℝ) - (m : ℝ)) * rotAngleBeta r =
      -(m : ℝ) * rotAngleBeta r - -(n : ℝ) * rotAngleBeta r by ring, Real.cos_sub]; ring
  rw [huv, ← sq, ← sq, planarRot_norm_sq, hz_norm] at hdot
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp
    (mul_right_cancel₀ (sq_pos_of_pos hρ).ne' (by linarith : Real.cos _ * ρ ^ 2 = 1 * ρ ^ 2))
  have hnm_ne : (n : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm hne))
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  refine hirr ⟨k / ((n : ℤ) - (m : ℤ)), ?_⟩
  push_cast; field_simp [hpi, hnm_ne]; linear_combination hk
/-- When $\beta(r) / (2\pi)$ is irrational, every forward orbit of `sphericalBToB r` on
`sphericalInvariantCurve r ρ` ($\rho \in (0, \mathrm{maxEllipseRadius}\,r)$) is injective. -/
theorem injective_sphericalBToB_iterate_of_irrational {r ρ : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) (hirr : Irrational (rotAngleBeta r / (2 * Real.pi)))
    (hρ : ρ ∈ Set.Ioo 0 (maxEllipseRadius r)) {u : Vec3} (hu : u ∈ sphericalInvariantCurve r ρ) :
    Function.Injective (fun n : ℕ ↦ (sphericalBToB r)^[n] u) := by
  rcases hu with ⟨w, hw, rfl⟩; intro m n hmn; dsimp only at hmn
  have hm := (stripCoord_sphericalBToB_iterate_of_mem_sphericalInvariantCurve hr hρ hw m).1
  have hn := (stripCoord_sphericalBToB_iterate_of_mem_sphericalInvariantCurve hr hρ hw n).1
  exact injective_stripMapP2_iterate_of_irrational hr hirr hρ.1 hw
    (hm.symm.trans ((congrArg stripCoord hmn).trans hn))
private lemma denseRange_nsmul_addCircle {p : ℝ} [Fact (0 < p)] {x : ℝ}
    (hirr : Irrational (x / p)) : DenseRange (fun n : ℕ ↦ n • (x : AddCircle p)) := by
  set a : AddCircle p := (x : AddCircle p)
  have hdZ : DenseRange (fun z : ℤ ↦ z • a) := by
    simpa only [QuotientAddGroup.mk_zsmul] using
      (AddCircle.denseRange_zsmul_coe_iff (a := x) (p := p)).mpr hirr
  have hsmall : ∀ ε > 0, ∃ k : ℕ, 1 ≤ k ∧ ‖k • a‖ < ε := fun ε hε ↦ by
    obtain ⟨_, _, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_univ.tendsto_subseq (fun n : ℕ ↦ Set.mem_univ (n • a))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq ε hε
    have hlt := hφ_mono (lt_add_one N); refine ⟨φ (N + 1) - φ N, by omega, ?_⟩
    rw [show (φ (N + 1) - φ N) • a = φ (N + 1) • a - φ N • a by
      rw [← Nat.add_sub_of_le hlt.le, add_nsmul, add_sub_cancel_left, Nat.add_sub_of_le hlt.le],
      ← dist_eq_norm]; exact hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [Metric.denseRange_iff]; intro y δ hδ
  obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp hdZ y (δ / 2) (half_pos hδ)
  set M : ℕ := z.natAbs + 1; have hM_pos : (0 : ℝ) < M := by positivity
  obtain ⟨k, hk1, hk_norm⟩ := hsmall ((δ / 2) / M) (div_pos (half_pos hδ) hM_pos)
  have hnonneg : (0 : ℤ) ≤ (M * k : ℕ) + z := by
    have := Nat.le_mul_of_pos_right M hk1
    have : -(z.natAbs : ℤ) ≤ z := neg_le_of_abs_le (by simp); omega
  set n : ℕ := ((M * k : ℕ) + z).toNat
  refine ⟨n, (dist_triangle_right y (n • a) (z • a)).trans_lt ?_⟩
  rw [← add_halves δ]; refine add_lt_add hz ?_
  rw [dist_eq_norm, show n • a - z • a = M • (k • a) by
    rw [← natCast_zsmul, Int.toNat_of_nonneg hnonneg, add_zsmul, add_sub_cancel_right,
      natCast_zsmul, mul_nsmul']]
  exact norm_nsmul_le.trans_lt
    ((mul_lt_mul_of_pos_left hk_norm hM_pos).trans_eq (mul_div_cancel₀ _ hM_pos.ne'))
private lemma exists_planarRot_eq {ρ : ℝ} (hρ : 0 < ρ) {z₀ z' : ℝ × ℝ}
    (hz₀ : z₀.1 ^ 2 + z₀.2 ^ 2 = ρ ^ 2) (hz' : z'.1 ^ 2 + z'.2 ^ 2 = ρ ^ 2) :
    ∃ θ : ℝ, planarRot θ z₀ = z' := by
  have hρ2 : ρ ^ 2 ≠ 0 := (sq_pos_of_pos hρ).ne'
  set c := (z₀.1 * z'.1 + z₀.2 * z'.2) / ρ ^ 2; set s := (z₀.1 * z'.2 - z₀.2 * z'.1) / ρ ^ 2
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; field_simp [hρ2]; linear_combination (z₀.1 ^ 2 + z₀.2 ^ 2) * hz' + ρ ^ 2 * hz₀
  have hc_bd : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩
  set θ := if 0 ≤ s then Real.arccos c else -Real.arccos c
  have hcos : Real.cos θ = c := by dsimp [θ]; split_ifs <;> simp [Real.cos_arccos hc_bd.1 hc_bd.2]
  have hsin : Real.sin θ = s := by
    have h1c : 1 - c ^ 2 = s ^ 2 := by linarith
    dsimp [θ]; split_ifs with hs
    · rw [Real.sin_arccos, h1c, Real.sqrt_sq hs]
    · rw [Real.sin_neg, Real.sin_arccos, h1c, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hs),
        neg_neg]
  refine ⟨θ, ?_⟩; ext <;> simp only [planarRot_def, hcos, hsin] <;>
    dsimp [c, s] <;> field_simp [hρ2]
  · linear_combination z'.1 * hz₀
  · linear_combination z'.2 * hz₀
private lemma exists_addCircle_param {r ρ : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1)
    (hρ : 0 < ρ) {w : ℝ × ℝ} (hw : w ∈ invariantEllipse r ρ) :
    ∃ g : AddCircle (2 * Real.pi) → invariantEllipse r ρ, Continuous g ∧ Function.Surjective g ∧
      ∀ n : ℕ, g (n • ((-rotAngleBeta r : ℝ) : AddCircle (2 * Real.pi))) =
        ⟨(stripMapP2 r)^[n] w, stripMapP2_iterate_mem_invariantEllipse hr hw n⟩ := by
  let Φ : ℝ → invariantEllipse r ρ := fun θ ↦
    ⟨ellipseChartInv r (planarRot θ (ellipseChart r w)), by
      rw [mem_invariantEllipse_iff, ellipseEnergy_eq_norm_sq_ellipseChart hr,
        ellipseChart_ellipseChartInv hr, planarRot_norm_sq,
        ← ellipseEnergy_eq_norm_sq_ellipseChart hr]; exact hw⟩
  have hΦ_cont : Continuous Φ := by
    refine Continuous.subtype_mk ?_ _; dsimp [ellipseChartInv_def, planarRot_def]; fun_prop
  have hΦ_per : Function.Periodic Φ (2 * Real.pi) := fun θ ↦ by
    apply Subtype.ext; dsimp [Φ]; congr 1
    ext <;> simp [planarRot_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  refine ⟨hΦ_per.lift, hΦ_cont.quotient_liftOn' _, ?_, fun n ↦ Subtype.ext ?_⟩
  · rintro ⟨w', hw'⟩
    have hz₀ : (ellipseChart r w).1 ^ 2 + (ellipseChart r w).2 ^ 2 = ρ ^ 2 := by
      rw [← ellipseEnergy_eq_norm_sq_ellipseChart hr]; exact hw
    have hz' : (ellipseChart r w').1 ^ 2 + (ellipseChart r w').2 ^ 2 = ρ ^ 2 := by
      rw [← ellipseEnergy_eq_norm_sq_ellipseChart hr]; exact hw'
    obtain ⟨θ, hθ⟩ := exists_planarRot_eq hρ hz₀ hz'
    refine ⟨(θ : AddCircle (2 * Real.pi)), Subtype.ext ?_⟩
    rw [hΦ_per.lift_coe]; dsimp [Φ]; rw [hθ, ellipseChartInv_ellipseChart hr]
  · rw [← QuotientAddGroup.mk_nsmul, hΦ_per.lift_coe]; dsimp [Φ]
    rw [nsmul_eq_mul, mul_neg, ← neg_mul, ← stripMapP2_iterate_eq hr n w]
/-- When $\beta(r) / (2\pi)$ is irrational, every forward orbit `n ↦ (stripMapP2 r)^[n] w` on a
positive-radius ellipse `invariantEllipse r ρ` is topologically dense in `invariantEllipse r ρ`. -/
theorem denseRange_stripMapP2_iterate_of_irrational {r ρ : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) (hirr : Irrational (rotAngleBeta r / (2 * Real.pi)))
    (hρ : 0 < ρ) {w : ℝ × ℝ} (hw : w ∈ invariantEllipse r ρ) : DenseRange (fun n : ℕ ↦
      (⟨(stripMapP2 r)^[n] w, stripMapP2_iterate_mem_invariantEllipse hr hw n⟩ :
        invariantEllipse r ρ)) := by
  have hp : Fact (0 < 2 * Real.pi) := ⟨mul_pos zero_lt_two Real.pi_pos⟩
  obtain ⟨g, hg_cont, hg_surj, hg_iter⟩ := exists_addCircle_param hr hρ hw
  have hd_circle := denseRange_nsmul_addCircle (p := 2 * Real.pi)
    (by rw [neg_div, irrational_neg_iff]; exact hirr : Irrational (-rotAngleBeta r / (2 * Real.pi)))
  simpa only [Function.comp_def, hg_iter] using DenseRange.comp hg_surj.denseRange hd_circle hg_cont
/-- When $\beta(r) / (2\pi)$ is irrational, the closure of every forward orbit of `sphericalBToB r`
starting on `sphericalInvariantCurve r ρ` ($\rho \in (0, \mathrm{maxEllipseRadius}\,r)$) is the
entire curve `sphericalInvariantCurve r ρ`. -/
theorem closure_range_sphericalBToB_iterate_eq_of_irrational {r ρ : ℝ}
    (hr : r ∈ Set.Ioc (3 - 2 * Real.sqrt 2) 1) (hirr : Irrational (rotAngleBeta r / (2 * Real.pi)))
    (hρ : ρ ∈ Set.Ioo 0 (maxEllipseRadius r)) {u : Vec3} (hu : u ∈ sphericalInvariantCurve r ρ) :
    closure (Set.range fun n : ℕ ↦ (sphericalBToB r)^[n] u) = sphericalInvariantCurve r ρ := by
  rcases hu with ⟨w, hw, rfl⟩; have hwE := invariantEllipse_subset_ellipticRegion hr hρ hw
  have hp : Fact (0 < 2 * Real.pi) := ⟨mul_pos zero_lt_two Real.pi_pos⟩
  obtain ⟨g, hg_cont, hg_surj, _⟩ := exists_addCircle_param hr hρ.1 hw
  have hK_compact : IsCompact (invariantEllipse r ρ) := by
    have hrng : Set.range (Subtype.val ∘ g) = invariantEllipse r ρ := by
      rw [Set.range_comp, hg_surj.range_eq, Set.image_univ, Subtype.range_coe]
    rw [← hrng]; exact isCompact_range (continuous_subtype_val.comp hg_cont)
  set f : ℝ × ℝ → Vec3 := fun v ↦ ‖fromStripCoord v‖⁻¹ • fromStripCoord v
  have hrange : (Set.range fun n : ℕ ↦ (sphericalBToB r)^[n] (f w)) =
      f '' (Set.range fun n : ℕ ↦ (stripMapP2 r)^[n] w) := by
    ext v; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by dsimp only [f] at hn ⊢
                                rwa [← sphericalBToB_iterate_fromStripCoord hr hwE.2 n]⟩,
      fun ⟨n, hn⟩ ↦ ⟨n, by dsimp only [f] at hn ⊢
                           rwa [sphericalBToB_iterate_fromStripCoord hr hwE.2 n]⟩⟩
  have hcl_strip : invariantEllipse r ρ ⊆
      closure (Set.range fun n : ℕ ↦ (stripMapP2 r)^[n] w) := fun y hy ↦ by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp
      (denseRange_stripMapP2_iterate_of_irrational hr hirr hρ.1 hw) ⟨y, hy⟩ ε hε
    exact ⟨(stripMapP2 r)^[n] w, ⟨n, rfl⟩, hn⟩
  rw [hrange]
  refine Set.Subset.antisymm ((hK_compact.image continuous_unitFromStripCoord).isClosed
      |>.closure_subset_iff.mpr ?_) ((Set.image_mono hcl_strip).trans
      (image_closure_subset_closure_image continuous_unitFromStripCoord))
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨(stripMapP2 r)^[n] w, stripMapP2_iterate_mem_invariantEllipse hr hw n, rfl⟩
/-- Strict monotonic decrease of `rotAngleBeta` on $[3 - 2\sqrt{2}, 1]$. -/
theorem strictAntiOn_rotAngleBeta :
    StrictAntiOn rotAngleBeta (Set.Icc (3 - 2 * Real.sqrt 2) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁_pos : 0 < r₁ := three_sub_two_sqrt_two_pos.trans_le hr₁.1
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
  have hdiff : -(1 - r₂) ^ 2 / (4 * r₂) - (-(1 - r₁) ^ 2 / (4 * r₁)) =
      (r₂ - r₁) * (1 - r₁ * r₂) / (4 * r₁ * r₂) := by field_simp [hr₁_pos.ne', hr₂_pos.ne']; ring
  have harg_lt : -(1 - r₁) ^ 2 / (4 * r₁) < -(1 - r₂) ^ 2 / (4 * r₂) := by
    have hpos := div_pos (mul_pos (sub_pos.mpr hlt) (by nlinarith [hr₁.2, hr₂.2] : 0 < 1 - r₁ * r₂))
      (by positivity : 0 < 4 * r₁ * r₂)
    linarith [hdiff]
  have hge_neg_one : -1 ≤ -(1 - r₁) ^ 2 / (4 * r₁) := by
    have hsum : 1 + -(1 - r₁) ^ 2 / (4 * r₁) = (2 * r₁ - restitutionAlpha r₁ ^ 2) / r₁ := by
      rw [restitutionAlpha_def]; field_simp [hr₁_pos.ne']; ring
    have hnonneg : 0 ≤ 2 * r₁ - restitutionAlpha r₁ ^ 2 := by
      rw [two_mul_sub_alpha_sq_eq]
      have h1 : 0 ≤ 2 * Real.sqrt 2 - (3 - r₁) := by linarith [hr₁.1]
      have h2 : 0 ≤ 2 * Real.sqrt 2 + (3 - r₁) := by linarith [hr₁.2, Real.sqrt_nonneg 2]
      nlinarith [mul_nonneg h1 h2, Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
    linarith [div_nonneg hnonneg hr₁_pos.le]
  have hle_one : -(1 - r₂) ^ 2 / (4 * r₂) ≤ 1 := (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity)).trans zero_le_one
  rw [rotAngleBeta_def, rotAngleBeta_def]; exact Real.arccos_lt_arccos hge_neg_one harg_lt hle_one
/-- Uncountably many $r \in (3 - 2\sqrt{2}, 1)$ yield irrational rotation numbers $\beta(r)/(2\pi)$,
hence dense quasi-periodic orbits on positive-measure families of invariant curves. -/
theorem uncountable_irrational_rotAngleBeta : Uncountable
    ↥(Set.Ioo (3 - 2 * Real.sqrt 2) 1 ∩ { r | Irrational (rotAngleBeta r / (2 * Real.pi)) }) := by
  rw [← not_countable_iff, Set.countable_coe_iff]
  set I := Set.Ioo (3 - 2 * Real.sqrt 2) 1; set f : ℝ → ℝ := fun r ↦ rotAngleBeta r / (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hinj_I : Set.InjOn f I := StrictAntiOn.injOn fun x hx y hy hxy ↦ div_lt_div_of_pos_right
    (strictAntiOn_rotAngleBeta (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hxy) hpi
  have hB_cnt : (I ∩ { r | ¬ Irrational (f r) }).Countable :=
    Set.MapsTo.countable_of_injOn (fun r hr ↦ by
      have hnot : ¬ Irrational (f r) := hr.2; rw [Irrational] at hnot; push Not at hnot; exact hnot)
      (hinj_I.mono Set.inter_subset_left) (Set.countable_range ((↑) : ℚ → ℝ))
  intro hA_cnt
  have hI_cnt : I.Countable := (hA_cnt.union hB_cnt).mono fun r hr ↦
    (em (Irrational (f r))).elim (fun h ↦ Or.inl ⟨hr, h⟩) (fun h ↦ Or.inr ⟨hr, h⟩)
  have hvol0 := hI_cnt.measure_zero MeasureTheory.volume
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0; linarith [three_sub_two_sqrt_two_lt_one]

end
end Papers.arxiv_2512_24812
