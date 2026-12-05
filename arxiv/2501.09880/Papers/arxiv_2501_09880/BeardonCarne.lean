module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Svetlik, "A Strengthening of the
   Harnack Inequality", arXiv:2501.09880 (v1), https://arxiv.org/abs/2501.09880. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09880.HyperbolicMetric
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz

/-!
# The Hyperbolic Derivative, Hyperbolic Closed Discs, and the Beardon–Carne Theorem

This module formalizes the hyperbolic derivative, hyperbolic closed discs on the unit disc and
right half-plane, the hyperbolic distance identity for $z \mapsto |z|\varphi_c(|z|)$, and the
Beardon–Carne strengthening of the Schwarz–Pick inequality from Sections 1 and 2 of Marek Svetlik,
"A Strengthening of the Harnack Inequality", `arXiv:2501.09880v1`, under standard Lean axioms.

For a holomorphic map $f : \Omega_1 \to \Omega_2$ between simply connected hyperbolic domains in
$\mathbb{C}$, the hyperbolic derivative
$$f^h(z) = \frac{\rho_{\Omega_2}(f(z))}{\rho_{\Omega_1}(z)} f'(z)$$
satisfies $|f^h(z)| \le 1$ by the infinitesimal Schwarz–Pick inequality, and refines the distance
Schwarz–Pick inequality via the Beardon–Carne estimate
$$d_{\Omega_2}(f(z_1), f(z_2)) \le
  \log\bigl(\cosh d_{\Omega_1}(z_1, z_2) + |f^h(z_1)| \sinh d_{\Omega_1}(z_1, z_2)\bigr)$$
(and symmetrically with $|f^h(z_2)|$ or $\min(|f^h(z_1)|, |f^h(z_2)|)$). On the open unit disc
$\mathbb{U}$ and right half-plane $\mathbb{K}$, hyperbolic closed discs $\overline{D}_{\mathbb{K}}
(b, 2\,\mathrm{artanh}\,r)$ map to explicit Euclidean closed discs, yielding sharp real-part bounds
and the logarithmic identity relating $\cosh d_{\mathbb{U}}(z, 0) + c \sinh d_{\mathbb{U}}(z, 0)$
to $d_{\mathbb{U}}(|z|\varphi_c(|z|), 0)$.

## Main declarations

* `Papers.arxiv_2501_09880.hyperbolicDeriv`,
  `Papers.arxiv_2501_09880.norm_hyperbolicDeriv`,
  `Papers.arxiv_2501_09880.norm_hyperbolicDeriv_le_one`,
  `Papers.arxiv_2501_09880.norm_hyperbolicDeriv_eq_of_isConformalIso`: hyperbolic derivative
  $f^h(z)$, norm formula, Schwarz–Pick bound $|f^h(z)| \le 1$, and conformal chart representation.
* `Papers.arxiv_2501_09880.hyperbolicClosedDisc`,
  `Papers.arxiv_2501_09880.hyperbolicClosedDisc_ball_zero_two_artanh`,
  `Papers.arxiv_2501_09880.hyperbolicClosedDisc_ball_zero_two_artanh_of_mem_Ico`: hyperbolic
  closed discs $\overline{D}_\Omega(a, r)$ and identification of
  $\overline{D}_{\mathbb{U}}(0, 2\,\mathrm{artanh}\,r)$ with $\{z \in \mathbb{U} : |z| \le r\}$.
* `Papers.arxiv_2501_09880.cayleyRightHalfPlaneAt`,
  `Papers.arxiv_2501_09880.isConformalIso_cayleyRightHalfPlaneAt`,
  `Papers.arxiv_2501_09880.image_closedBall_cayleyRightHalfPlaneAt_eq_closedBall`,
  `Papers.arxiv_2501_09880.re_mem_Icc_of_mem_hyperbolicClosedDisc_rightHalfPlane`,
  `Papers.arxiv_2501_09880.re_mem_Icc_of_mem_hyperbolicClosedDisc_rightHalfPlane_of_mem_Ico`:
  centered Cayley isomorphism $\kappa_b = \kappa \circ \varphi_{\psi(b)} : \mathbb{U} \to
  \mathbb{K}$, Euclidean closed-disc image formula, and real-part enclosure on
  $\overline{D}_{\mathbb{K}}(b, 2\,\mathrm{artanh}\,r)$.
* `Papers.arxiv_2501_09880.norm_mul_discAut_ofReal_mem_Ico`,
  `Papers.arxiv_2501_09880.log_cosh_add_mul_sinh_hyperbolicDist_ball`: unit-disc hyperbolic
  distance identity $\log(\cosh d_{\mathbb{U}}(z, 0) + c \sinh d_{\mathbb{U}}(z, 0)) =
  \log((1 + |z|^2 + 2c|z|)/(1 - |z|^2)) = d_{\mathbb{U}}(|z|\varphi_c(|z|), 0)$.
* `Papers.arxiv_2501_09880.beardon_carne_left`,
  `Papers.arxiv_2501_09880.beardon_carne_right`,
  `Papers.arxiv_2501_09880.beardon_carne_min`,
  `Papers.arxiv_2501_09880.exists_counterexample_beardonCarne_unbound_point`: the Beardon–Carne
  inequality across simply connected hyperbolic domains and a concrete unit-disc counterexample to
  the typographical unbound-$z$ variant (see `README.md#formalization-notes`).

## Source correspondence

* `main.tex` lines 155–160: hyperbolic derivative $f^h(z)$ (`hyperbolicDeriv`,
  `norm_hyperbolicDeriv`) and unit bound $|f^h(z)| \le 1$ (`norm_hyperbolicDeriv_le_one`).
* `main.tex` lines 164–171, Theorem 2 (Eq. (8)): Beardon–Carne inequality (`beardon_carne_left`,
  `beardon_carne_right`, `beardon_carne_min`).
* `main.tex` lines 232–236, Eq. (14): hyperbolic closed discs (`hyperbolicClosedDisc`) and
  unit-disc Euclidean description (`hyperbolicClosedDisc_ball_zero_two_artanh`,
  `hyperbolicClosedDisc_ball_zero_two_artanh_of_mem_Ico`).
* `main.tex` lines 239–260, Lemma 1: centered Cayley map $\kappa_b$ (`cayleyRightHalfPlaneAt`),
  Euclidean closed-disc image (`image_closedBall_cayleyRightHalfPlaneAt_eq_closedBall`), and
  real-part bounds on $\overline{D}_{\mathbb{K}}(b, 2\,\mathrm{artanh}\,r)$
  (`re_mem_Icc_of_mem_hyperbolicClosedDisc_rightHalfPlane`,
  `re_mem_Icc_of_mem_hyperbolicClosedDisc_rightHalfPlane_of_mem_Ico`).
* `main.tex` lines 263–289, Lemma 2 (Eq. (15)): logarithmic and unit-disc distance identities for
  $\cosh d_{\mathbb{U}}(z, 0) + c \sinh d_{\mathbb{U}}(z, 0)$
  (`log_cosh_add_mul_sinh_hyperbolicDist_ball`,
  `log_cosh_add_mul_sinh_hyperbolicDist_ball_eq_log`,
  `log_cosh_add_mul_sinh_hyperbolicDist_ball_eq_hyperbolicDist`,
  `log_cosh_add_mul_sinh_hyperbolicDist_ball_eq_two_artanh`).
-/

public section

namespace Papers.arxiv_2501_09880

/-! ### Hyperbolic Derivative -/

/-- The hyperbolic derivative $f^h(z) = (\rho_{\Omega_2}(f(z)) / \rho_{\Omega_1}(z)) f'(z)$ of a
map $f : \mathbb{C} \to \mathbb{C}$ from $\Omega_1$ into $\Omega_2$ at $z \in \mathbb{C}$. -/
noncomputable def hyperbolicDeriv (Ω₁ Ω₂ : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((hyperbolicDensity Ω₂ (f z) / hyperbolicDensity Ω₁ z : ℝ) : ℂ) * deriv f z

/-- Unfolding lemma for `hyperbolicDeriv`. -/
theorem hyperbolicDeriv_def (Ω₁ Ω₂ : Set ℂ) (f : ℂ → ℂ) (z : ℂ) :
    hyperbolicDeriv Ω₁ Ω₂ f z =
      ((hyperbolicDensity Ω₂ (f z) / hyperbolicDensity Ω₁ z : ℝ) : ℂ) * deriv f z := by rfl

/-- Pointwise evaluation of `hyperbolicDeriv`. -/
@[simp, grind =]
theorem hyperbolicDeriv_apply (Ω₁ Ω₂ : Set ℂ) (f : ℂ → ℂ) (z : ℂ) :
    hyperbolicDeriv Ω₁ Ω₂ f z =
      ((hyperbolicDensity Ω₂ (f z) / hyperbolicDensity Ω₁ z : ℝ) : ℂ) * deriv f z := by rfl

/-- At every point `z` of a simply connected hyperbolic domain `Ω₁`, the norm of the hyperbolic
derivative equals `hyperbolicDensity Ω₂ (f z) * ‖deriv f z‖ / hyperbolicDensity Ω₁ z`. -/
theorem norm_hyperbolicDeriv {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hΩ₁ : IsSimplyConnectedHyperbolicDomain Ω₁) {z : ℂ} (hz : z ∈ Ω₁) :
    ‖hyperbolicDeriv Ω₁ Ω₂ f z‖ =
      hyperbolicDensity Ω₂ (f z) * ‖deriv f z‖ / hyperbolicDensity Ω₁ z := by
  have hnn : 0 ≤ hyperbolicDensity Ω₂ (f z) / hyperbolicDensity Ω₁ z :=
    div_nonneg (hyperbolicDensity_nonneg Ω₂ (f z)) (hyperbolicDensity_pos hΩ₁ hz).le
  rw [hyperbolicDeriv_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn,
    div_mul_eq_mul_div]

/-- Under conformal charts `φ₁ : Ω₁ → Metric.ball 0 1` and `φ₂ : Ω₂ → Metric.ball 0 1` on open
domains, the norm of the hyperbolic derivative of `f : Ω₁ → Ω₂` at `z ∈ Ω₁` equals the unit-disc
Poincaré distortion `‖deriv F (φ₁ z)‖ * (1 - ‖φ₁ z‖ ^ 2) / (1 - ‖F (φ₁ z)‖ ^ 2)` of the chart
representation `F = φ₂ ∘ f ∘ Function.invFunOn φ₁ Ω₁`. -/
theorem norm_hyperbolicDeriv_eq_of_isConformalIso
    {Ω₁ Ω₂ : Set ℂ} {φ₁ φ₂ f : ℂ → ℂ}
    (hΩ₁ : IsSimplyConnectedHyperbolicDomain Ω₁)
    (hΩ₂ : IsSimplyConnectedHyperbolicDomain Ω₂)
    (hφ₁ : IsConformalIso φ₁ Ω₁ (Metric.ball (0 : ℂ) 1))
    (hφ₂ : IsConformalIso φ₂ Ω₂ (Metric.ball (0 : ℂ) 1))
    (hf : DifferentiableOn ℂ f Ω₁) (hmaps : Set.MapsTo f Ω₁ Ω₂)
    {z : ℂ} (hz : z ∈ Ω₁) :
    ‖hyperbolicDeriv Ω₁ Ω₂ f z‖ =
      ‖deriv (φ₂ ∘ f ∘ Function.invFunOn φ₁ Ω₁) (φ₁ z)‖ * (1 - ‖φ₁ z‖ ^ 2) /
        (1 - ‖(φ₂ ∘ f ∘ Function.invFunOn φ₁ Ω₁) (φ₁ z)‖ ^ 2) := by
  let F : ℂ → ℂ := φ₂ ∘ f ∘ Function.invFunOn φ₁ Ω₁
  let w : ℂ := φ₁ z
  have hinv_w : Function.invFunOn φ₁ Ω₁ w = z := hφ₁.leftInvOn_invFunOn hz
  have hFw : F w = φ₂ (f z) := by simp [F, w, hinv_w]
  have hd_inv : HasDerivAt (Function.invFunOn φ₁ Ω₁) (deriv φ₁ z)⁻¹ w :=
    hφ₁.hasDerivAt_invFunOn hΩ₁.isOpen hz
  have hd_f : HasDerivAt f (deriv f z) (Function.invFunOn φ₁ Ω₁ w) := by
    rw [hinv_w]
    exact (hf.differentiableAt (hΩ₁.isOpen.mem_nhds hz)).hasDerivAt
  have hd_φ₂ : HasDerivAt φ₂ (deriv φ₂ (f z)) ((f ∘ Function.invFunOn φ₁ Ω₁) w) := by
    simp only [Function.comp_apply, hinv_w]
    exact (hφ₂.differentiableOn.differentiableAt (hΩ₂.isOpen.mem_nhds (hmaps hz))).hasDerivAt
  have hd_F : HasDerivAt F (deriv φ₂ (f z) * (deriv f z * (deriv φ₁ z)⁻¹)) w :=
    hd_φ₂.comp w (hd_f.comp w hd_inv)
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp (hφ₁.mapsTo hz)
  have hfz_lt : ‖φ₂ (f z)‖ < 1 := mem_ball_zero_iff.mp (hφ₂.mapsTo (hmaps hz))
  have h1w : 1 - ‖w‖ ^ 2 ≠ 0 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw_lt).ne'
  have h1fz : 1 - ‖φ₂ (f z)‖ ^ 2 ≠ 0 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfz_lt).ne'
  have hdφ₁_ne : ‖deriv φ₁ z‖ ≠ 0 := norm_ne_zero_iff.mpr (hφ₁.deriv_ne_zero hΩ₁.isOpen hz)
  change ‖hyperbolicDeriv Ω₁ Ω₂ f z‖ = ‖deriv F w‖ * (1 - ‖w‖ ^ 2) / (1 - ‖F w‖ ^ 2)
  rw [norm_hyperbolicDeriv hΩ₁ hz,
    hyperbolicDensity_eq_of_isConformalIso hΩ₂.isOpen hφ₂ (hmaps hz),
    hyperbolicDensity_eq_of_isConformalIso hΩ₁.isOpen hφ₁ hz,
    unitDiscDensity_def, unitDiscDensity_def, hd_F.deriv, hFw, norm_mul, norm_mul, norm_inv]
  change 2 / (1 - ‖φ₂ (f z)‖ ^ 2) * ‖deriv φ₂ (f z)‖ * ‖deriv f z‖ /
      (2 / (1 - ‖w‖ ^ 2) * ‖deriv φ₁ z‖) =
    ‖deriv φ₂ (f z)‖ * (‖deriv f z‖ * ‖deriv φ₁ z‖⁻¹) * (1 - ‖w‖ ^ 2) / (1 - ‖φ₂ (f z)‖ ^ 2)
  field_simp

/-- Schwarz–Pick bound for the hyperbolic derivative: every holomorphic map `f : Ω₁ → Ω₂` between
simply connected hyperbolic domains satisfies `‖hyperbolicDeriv Ω₁ Ω₂ f z‖ ≤ 1` for all `z ∈ Ω₁`. -/
theorem norm_hyperbolicDeriv_le_one {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hΩ₁ : IsSimplyConnectedHyperbolicDomain Ω₁)
    (hΩ₂ : IsSimplyConnectedHyperbolicDomain Ω₂)
    (hf : DifferentiableOn ℂ f Ω₁) (hmaps : Set.MapsTo f Ω₁ Ω₂)
    {z : ℂ} (hz : z ∈ Ω₁) :
    ‖hyperbolicDeriv Ω₁ Ω₂ f z‖ ≤ 1 := by
  rw [norm_hyperbolicDeriv hΩ₁ hz, div_le_one (hyperbolicDensity_pos hΩ₁ hz)]
  exact schwarz_pick_density hΩ₁ hΩ₂ hf hmaps hz

/-! ### Hyperbolic Closed Discs and Centered Right-Half-Plane Cayley Maps -/

/-- The hyperbolic closed disc $\overline{D}_\Omega(a, r) = \{z \in \Omega : d_\Omega(z, a) \le r\}$
in $\Omega$ with center $a$ and radius $r$. -/
def hyperbolicClosedDisc (Ω : Set ℂ) (a : ℂ) (r : ℝ) : Set ℂ :=
  {z ∈ Ω | hyperbolicDist Ω z a ≤ r}

/-- Unfolding lemma for `hyperbolicClosedDisc`. -/
theorem hyperbolicClosedDisc_def (Ω : Set ℂ) (a : ℂ) (r : ℝ) :
    hyperbolicClosedDisc Ω a r = {z ∈ Ω | hyperbolicDist Ω z a ≤ r} := by rfl

/-- Membership characterization for `hyperbolicClosedDisc`. -/
@[simp, grind =]
theorem mem_hyperbolicClosedDisc_iff {Ω : Set ℂ} {a : ℂ} {r : ℝ} {z : ℂ} :
    z ∈ hyperbolicClosedDisc Ω a r ↔ z ∈ Ω ∧ hyperbolicDist Ω z a ≤ r := Iff.rfl

/-- Every conformal isomorphism `f : Ω₁ → Ω₂` between simply connected hyperbolic domains maps
`hyperbolicClosedDisc Ω₁ a r` onto `hyperbolicClosedDisc Ω₂ (f a) r` for `a ∈ Ω₁`. -/
theorem IsConformalIso.image_hyperbolicClosedDisc_eq {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hΩ₁ : IsSimplyConnectedHyperbolicDomain Ω₁)
    (hΩ₂ : IsSimplyConnectedHyperbolicDomain Ω₂)
    (hf : IsConformalIso f Ω₁ Ω₂) {a : ℂ} (ha : a ∈ Ω₁) (r : ℝ) :
    f '' hyperbolicClosedDisc Ω₁ a r = hyperbolicClosedDisc Ω₂ (f a) r := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hdist⟩, rfl⟩
    exact ⟨hf.mapsTo hz,
      (hyperbolicDist_map_eq_of_isConformalIso hΩ₁ hΩ₂ hf hz ha).trans_le hdist⟩
  · rintro ⟨hw, hdist⟩
    obtain ⟨z, hz, rfl⟩ := hf.surjOn hw
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rwa [← hyperbolicDist_map_eq_of_isConformalIso hΩ₁ hΩ₂ hf hz ha]

/-- For `r ∈ [0, 1)`, the hyperbolic closed disc in the open unit disc centered at `0` with radius
`2 * Real.artanh r` coincides with `{z ∈ Metric.ball 0 1 | ‖z‖ ≤ r}`. -/
theorem hyperbolicClosedDisc_ball_zero_two_artanh_of_mem_Ico {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    hyperbolicClosedDisc (Metric.ball (0 : ℂ) 1) 0 (2 * Real.artanh r) =
      {z ∈ Metric.ball (0 : ℂ) 1 | ‖z‖ ≤ r} := by
  have hr_ioo : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  ext z
  simp only [mem_hyperbolicClosedDisc_iff, Set.mem_sep_iff]
  refine and_congr_right fun hz ↦ ?_
  have hz_ioo : ‖z‖ ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [norm_nonneg z], mem_ball_zero_iff.mp hz⟩
  rw [hyperbolicDist_ball_zero_right_eq_two_artanh hz,
    mul_le_mul_iff_right₀ two_pos, Real.artanh_le_artanh_iff hz_ioo hr_ioo]

/-- For `r ∈ (0, 1)`, the hyperbolic closed disc in the open unit disc centered at `0` with radius
`2 * Real.artanh r` coincides with `{z ∈ Metric.ball 0 1 | ‖z‖ ≤ r}`. -/
theorem hyperbolicClosedDisc_ball_zero_two_artanh {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    hyperbolicClosedDisc (Metric.ball (0 : ℂ) 1) 0 (2 * Real.artanh r) =
      {z ∈ Metric.ball (0 : ℂ) 1 | ‖z‖ ≤ r} :=
  hyperbolicClosedDisc_ball_zero_two_artanh_of_mem_Ico (Set.Ioo_subset_Ico_self hr)

/-- The centered Cayley map $\kappa_b = \kappa \circ \varphi_{\psi(b)}$ sending the open unit disc
conformal-isomorphically onto `rightHalfPlane` with $0 \mapsto b$ for $b > 0$. -/
noncomputable def cayleyRightHalfPlaneAt (b : ℝ) (w : ℂ) : ℂ :=
  cayleyToRightHalfPlane (discAut (cayleyToDisc (b : ℂ)) w)

/-- Unfolding lemma for `cayleyRightHalfPlaneAt`. -/
theorem cayleyRightHalfPlaneAt_def (b : ℝ) (w : ℂ) :
    cayleyRightHalfPlaneAt b w = cayleyToRightHalfPlane (discAut (cayleyToDisc (b : ℂ)) w) := by rfl

/-- Pointwise evaluation of `cayleyRightHalfPlaneAt`. -/
@[simp, grind =]
theorem cayleyRightHalfPlaneAt_apply (b : ℝ) (w : ℂ) :
    cayleyRightHalfPlaneAt b w = cayleyToRightHalfPlane (discAut (cayleyToDisc (b : ℂ)) w) := by rfl

/-- For `b > 0`, `cayleyRightHalfPlaneAt b` is a conformal isomorphism from the open unit disc onto
`rightHalfPlane`. -/
theorem isConformalIso_cayleyRightHalfPlaneAt {b : ℝ} (hb : 0 < b) :
    IsConformalIso (cayleyRightHalfPlaneAt b) (Metric.ball (0 : ℂ) 1) rightHalfPlane := by
  have ha : cayleyToDisc (b : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    isConformalIso_cayleyToDisc.mapsTo (ofReal_mem_rightHalfPlane hb)
  exact isConformalIso_cayleyToRightHalfPlane.comp (isConformalIso_discAut ha)

/-- For `b > 0`, `cayleyRightHalfPlaneAt b` sends the origin `0` to `(b : ℂ)`. -/
theorem cayleyRightHalfPlaneAt_zero {b : ℝ} (hb : 0 < b) :
    cayleyRightHalfPlaneAt b 0 = (b : ℂ) := by
  rw [cayleyRightHalfPlaneAt_def, discAut_zero_right]
  exact leftInvOn_cayleyToRightHalfPlane_cayleyToDisc (ofReal_mem_rightHalfPlane hb)

/-- On the open unit disc, `cayleyRightHalfPlaneAt b w` simplifies to `(b : ℂ) *
cayleyToRightHalfPlane w` for every `b > 0`. -/
theorem cayleyRightHalfPlaneAt_eq_mul_cayleyToRightHalfPlane {b : ℝ} {w : ℂ}
    (hb : 0 < b) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    cayleyRightHalfPlaneAt b w = (b : ℂ) * cayleyToRightHalfPlane w := by
  let a : ℂ := cayleyToDisc (b : ℂ)
  have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 :=
    isConformalIso_cayleyToDisc.mapsTo (ofReal_mem_rightHalfPlane hb)
  have ha_conj : starRingEnd ℂ a = a := by simp [a, cayleyToDisc_apply]
  have hb1 : (b : ℂ) + 1 ≠ 0 := add_one_ne_zero_of_mem_rightHalfPlane (ofReal_mem_rightHalfPlane hb)
  have hw1 : 1 - w ≠ 0 := by
    intro h; have hw_eq : w = 1 := (sub_eq_zero.mp h).symm; subst hw_eq; simp at hw
  have hden_aut : 1 + a * w ≠ 0 := by
    simpa [ha_conj] using one_add_conj_mul_ne_zero_of_norm_le_one
      (mem_ball_zero_iff.mp ha_ball).le hw
  have h1a_add : 1 + a = 2 * (b : ℂ) / ((b : ℂ) + 1) := by
    dsimp only [a]; rw [cayleyToDisc_apply]; field_simp; ring
  have h1a_sub : 1 - a = 2 / ((b : ℂ) + 1) := by
    dsimp only [a]; rw [cayleyToDisc_apply]; field_simp; ring
  have hnum : 1 + discAut a w = 2 * (b : ℂ) * (1 + w) / (((b : ℂ) + 1) * (1 + a * w)) := by
    rw [discAut_apply, ha_conj, one_add_div hden_aut]
    have hfac : 1 + a * w + (w + a) = (1 + a) * (1 + w) := by ring
    rw [hfac, h1a_add]
    field_simp
  have hden : 1 - discAut a w = 2 * (1 - w) / (((b : ℂ) + 1) * (1 + a * w)) := by
    rw [discAut_apply, ha_conj, one_sub_div hden_aut]
    have hfac : 1 + a * w - (w + a) = (1 - a) * (1 - w) := by ring
    rw [hfac, h1a_sub]
    field_simp
  rw [cayleyRightHalfPlaneAt_apply, cayleyToRightHalfPlane_apply, cayleyToRightHalfPlane_apply]
  change (1 + discAut a w) / (1 - discAut a w) = (b : ℂ) * ((1 + w) / (1 - w))
  rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero hb1 hden_aut)]
  field_simp

private theorem sq_mul_norm_one_sub_sq_sub_norm_sub_sq (z : ℂ) (r : ℝ) :
    r ^ 2 * ‖1 - z‖ ^ 2 - ‖z - ((r ^ 2 : ℝ) : ℂ)‖ ^ 2 =
      (1 - r ^ 2) * (r ^ 2 - ‖z‖ ^ 2) := by
  have hz : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 : ‖1 - z‖ ^ 2 = (1 - z.re) * (1 - z.re) + (-z.im) * (-z.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp
  have h2 : ‖z - ((r ^ 2 : ℝ) : ℂ)‖ ^ 2 =
      (z.re - r ^ 2) * (z.re - r ^ 2) + z.im * z.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [hz, h1, h2]
  ring

private theorem cayleyToRightHalfPlane_sub_center {z : ℂ} {r : ℝ}
    (hz : 1 - z ≠ 0) (hr : 1 - r ^ 2 ≠ 0) :
    cayleyToRightHalfPlane z - (((1 + r ^ 2) / (1 - r ^ 2) : ℝ) : ℂ) =
      2 * (z - ((r ^ 2 : ℝ) : ℂ)) / ((1 - z) * ((1 - r ^ 2 : ℝ) : ℂ)) := by
  rw [cayleyToRightHalfPlane_apply]
  have hr_c : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hr
  push_cast
  field_simp
  ring

private theorem dist_cayleyToRightHalfPlane_le_iff {z : ℂ} {r : ℝ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    dist (cayleyToRightHalfPlane z) (((1 + r ^ 2) / (1 - r ^ 2) : ℝ) : ℂ) ≤
        2 * r / (1 - r ^ 2) ↔
      ‖z‖ ≤ r := by
  have hr_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hz1 : 1 - z ≠ 0 := by
    intro h; have hz_eq : z = 1 := (sub_eq_zero.mp h).symm; subst hz_eq; simp at hz
  have hz1_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr hz1
  rw [dist_eq_norm, cayleyToRightHalfPlane_sub_center hz1 hr_pos.ne', norm_div, norm_mul,
    norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
    div_le_div_iff₀ (mul_pos hz1_pos hr_pos) hr_pos]
  have hmul : (2 * ‖z - ((r ^ 2 : ℝ) : ℂ)‖ * (1 - r ^ 2) ≤ 2 * r * (‖1 - z‖ * (1 - r ^ 2))) ↔
      ‖z - ((r ^ 2 : ℝ) : ℂ)‖ ≤ r * ‖1 - z‖ := by
    constructor <;> intro h <;> nlinarith
  rw [hmul, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr.1.le hz1_pos.le), mul_pow,
    ← sub_nonneg, sq_mul_norm_one_sub_sq_sub_norm_sub_sq, mul_nonneg_iff_of_pos_left hr_pos,
    sub_nonneg, sq_le_sq₀ (norm_nonneg z) hr.1.le]

/-- For `b > 0` and `r ∈ (0, 1)`, `cayleyRightHalfPlaneAt b` maps the Euclidean closed disc
`{z ∈ Metric.ball 0 1 | ‖z‖ ≤ r}` onto the Euclidean closed disc centered at
`(1 + r ^ 2) / (1 - r ^ 2) * b` with radius `2 * r / (1 - r ^ 2) * b`. -/
theorem image_closedBall_cayleyRightHalfPlaneAt_eq_closedBall {b r : ℝ}
    (hb : 0 < b) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    cayleyRightHalfPlaneAt b '' {z ∈ Metric.ball (0 : ℂ) 1 | ‖z‖ ≤ r} =
      Metric.closedBall (((1 + r ^ 2) / (1 - r ^ 2) * b : ℝ) : ℂ)
        (2 * r / (1 - r ^ 2) * b) := by
  let c₀ : ℝ := (1 + r ^ 2) / (1 - r ^ 2)
  let R₀ : ℝ := 2 * r / (1 - r ^ 2)
  have hr_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hzr⟩, rfl⟩
    rw [Metric.mem_closedBall, cayleyRightHalfPlaneAt_eq_mul_cayleyToRightHalfPlane hb hz]
    have hdist : dist ((b : ℂ) * cayleyToRightHalfPlane z) (((c₀ * b : ℝ) : ℂ)) =
        b * dist (cayleyToRightHalfPlane z) (c₀ : ℂ) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : (b : ℂ) * cayleyToRightHalfPlane z - ((c₀ * b : ℝ) : ℂ) =
          (b : ℂ) * (cayleyToRightHalfPlane z - (c₀ : ℂ)) := by push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
    rw [hdist, mul_comm R₀ b]
    exact mul_le_mul_of_nonneg_left ((dist_cayleyToRightHalfPlane_le_iff hz hr).mpr hzr) hb.le
  · intro hw
    rw [Metric.mem_closedBall] at hw
    let ζ : ℂ := w / (b : ℂ)
    have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hw_eq : (b : ℂ) * ζ = w := mul_div_cancel₀ w hb_ne
    have hζ_dist : dist ζ (c₀ : ℂ) ≤ R₀ := by
      have hdist : b * dist ζ (c₀ : ℂ) = dist w (((c₀ * b : ℝ) : ℂ)) := by
        rw [← hw_eq, dist_eq_norm, dist_eq_norm]
        have hsub : (b : ℂ) * ζ - ((c₀ * b : ℝ) : ℂ) = (b : ℂ) * (ζ - (c₀ : ℂ)) := by
          push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
      nlinarith [hw, hdist]
    have hζ_re : ζ ∈ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff]
      have hre_abs : |ζ.re - c₀| ≤ dist ζ (c₀ : ℂ) := by
        rw [dist_eq_norm]
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (ζ - (c₀ : ℂ))
      have hlo : c₀ - R₀ ≤ ζ.re := by linarith [(abs_le.mp (hre_abs.trans hζ_dist)).1]
      have hpos_diff : 0 < c₀ - R₀ := by
        dsimp only [c₀, R₀]
        rw [← sub_div]
        exact div_pos (by nlinarith [hr.1, hr.2, sq_pos_of_pos (sub_pos.mpr hr.2)]) hr_pos
      linarith
    let z : ℂ := cayleyToDisc ζ
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := isConformalIso_cayleyToDisc.mapsTo hζ_re
    have hcz : cayleyToRightHalfPlane z = ζ :=
      leftInvOn_cayleyToRightHalfPlane_cayleyToDisc hζ_re
    have hzr : ‖z‖ ≤ r := by
      refine (dist_cayleyToRightHalfPlane_le_iff hz_ball hr).mp ?_
      rwa [hcz]
    refine ⟨z, ⟨hz_ball, hzr⟩, ?_⟩
    rw [cayleyRightHalfPlaneAt_eq_mul_cayleyToRightHalfPlane hb hz_ball, hcz, hw_eq]

/-- For `b > 0` and `r ∈ (0, 1)`, every `z` in the right-half-plane hyperbolic closed disc
`hyperbolicClosedDisc rightHalfPlane (b : ℂ) (2 * Real.artanh r)` has real part in
`[(1 - r) / (1 + r) * b, (1 + r) / (1 - r) * b]`. -/
theorem re_mem_Icc_of_mem_hyperbolicClosedDisc_rightHalfPlane {b r : ℝ} {z : ℂ}
    (hb : 0 < b) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ hyperbolicClosedDisc rightHalfPlane (b : ℂ) (2 * Real.artanh r)) :
    z.re ∈ Set.Icc ((1 - r) / (1 + r) * b) ((1 + r) / (1 - r) * b) := by
  have himg := (isConformalIso_cayleyRightHalfPlaneAt hb).image_hyperbolicClosedDisc_eq
    isSimplyConnectedHyperbolicDomain_ball_zero_one
    isSimplyConnectedHyperbolicDomain_rightHalfPlane (by simp : (0 : ℂ) ∈ Metric.ball 0 1)
    (2 * Real.artanh r)
  rw [cayleyRightHalfPlaneAt_zero hb, hyperbolicClosedDisc_ball_zero_two_artanh hr,
    image_closedBall_cayleyRightHalfPlaneAt_eq_closedBall hb hr] at himg
  rw [← himg, Metric.mem_closedBall, dist_eq_norm] at hz
  let c : ℝ := (1 + r ^ 2) / (1 - r ^ 2) * b
  let R : ℝ := 2 * r / (1 - r ^ 2) * b
  have hre : |z.re - c| ≤ R := by
    have h1 : |z.re - c| ≤ ‖z - (c : ℂ)‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (c : ℂ))
    exact h1.trans hz
  have hr_sub : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have hr_add : 1 + r ≠ 0 := by linarith [hr.1]
  have hr_sq : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hlo : c - R = (1 - r) / (1 + r) * b := by dsimp only [c, R]; field_simp; ring
  have hhi : c + R = (1 + r) / (1 - r) * b := by dsimp only [c, R]; field_simp; ring
  obtain ⟨hleft, hright⟩ := abs_le.mp hre
  exact ⟨by linarith, by linarith⟩

/-- Extension of `re_mem_Icc_of_mem_hyperbolicClosedDisc_rightHalfPlane` to `r ∈ [0, 1)`, covering
the `r = 0` endpoint via `hyperbolicDist_eq_zero_iff`. -/
theorem re_mem_Icc_of_mem_hyperbolicClosedDisc_rightHalfPlane_of_mem_Ico {b r : ℝ} {z : ℂ}
    (hb : 0 < b) (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hz : z ∈ hyperbolicClosedDisc rightHalfPlane (b : ℂ) (2 * Real.artanh r)) :
    z.re ∈ Set.Icc ((1 - r) / (1 + r) * b) ((1 + r) / (1 - r) * b) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · rw [mem_hyperbolicClosedDisc_iff, Real.artanh_zero, mul_zero] at hz
    have h0 : hyperbolicDist rightHalfPlane z (b : ℂ) = 0 :=
      le_antisymm hz.2 (hyperbolicDist_nonneg _ _ _)
    have heq : z = (b : ℂ) :=
      (hyperbolicDist_eq_zero_iff isSimplyConnectedHyperbolicDomain_rightHalfPlane
        hz.1 (ofReal_mem_rightHalfPlane hb)).mp h0
    subst heq
    simp
  · exact re_mem_Icc_of_mem_hyperbolicClosedDisc_rightHalfPlane hb ⟨hr0, hr.2⟩ hz

/-! ### Unit-Disc Hyperbolic Distance Identity for $|z|\varphi_c(|z|)$ -/

/-- For real `c` and complex `z`, `(‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ)` coincides with the real
expression `‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖)` coerced to `ℂ`. -/
theorem ofReal_norm_mul_discAut_ofReal_eq (c : ℝ) (z : ℂ) :
    (‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ) =
      ((‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖) : ℝ) : ℂ) := by
  rw [discAut_apply, Complex.conj_ofReal]
  push_cast
  exact (mul_div_assoc (‖z‖ : ℂ) ((‖z‖ : ℂ) + (c : ℂ)) (1 + (c : ℂ) * (‖z‖ : ℂ))).symm

/-- For `c ∈ [0, 1]` and `z` in the open unit disc, the radial Möbius expression
`‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖)` belongs to `[0, 1)`, and `(‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ)`
equals its coercion to `ℂ` and belongs to `Metric.ball (0 : ℂ) 1`. -/
theorem norm_mul_discAut_ofReal_mem_Ico {c : ℝ} {z : ℂ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖) ∈ Set.Ico (0 : ℝ) 1 ∧
      (‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ) =
        ((‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖) : ℝ) : ℂ) ∧
      (‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hden_pos : 0 < 1 + c * ‖z‖ := by nlinarith [hc.1]
  have hnum_nn : 0 ≤ ‖z‖ * (‖z‖ + c) := mul_nonneg hz_nn (by linarith [hc.1])
  have hquot_nn : 0 ≤ ‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖) := div_nonneg hnum_nn hden_pos.le
  have hquot_lt : ‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖) < 1 := by
    rw [div_lt_one hden_pos]
    nlinarith [TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz_lt, hc.2]
  have heq := ofReal_norm_mul_discAut_ofReal_eq c z
  refine ⟨⟨hquot_nn, hquot_lt⟩, heq, ?_⟩
  rw [mem_ball_zero_iff, heq, Complex.norm_real, Real.norm_of_nonneg hquot_nn]
  exact hquot_lt

/-- Algebraic Cayley ratio for `R = ‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖)` when `1 + c * ‖z‖ ≠ 0`:
`(1 + R) / (1 - R) = (1 + ‖z‖ ^ 2 + 2 * c * ‖z‖) / (1 - ‖z‖ ^ 2)`. -/
theorem one_add_div_one_sub_norm_mul_discAut {c : ℝ} {z : ℂ}
    (hden : 1 + c * ‖z‖ ≠ 0) :
    (1 + ‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖)) /
        (1 - ‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖)) =
      (1 + ‖z‖ ^ 2 + 2 * c * ‖z‖) / (1 - ‖z‖ ^ 2) := by
  have h1 : 1 + ‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖) =
      (1 + ‖z‖ ^ 2 + 2 * c * ‖z‖) / (1 + c * ‖z‖) := by
    rw [one_add_div hden]; congr 1; ring
  have h2 : 1 - ‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖) =
      (1 - ‖z‖ ^ 2) / (1 + c * ‖z‖) := by
    rw [one_sub_div hden]; congr 1; ring
  rw [h1, h2, div_div_div_cancel_right₀ hden]

/-- For `c ∈ [0, 1]` and `z` in the open unit disc, both
`log (cosh d_U(z, 0) + c * sinh d_U(z, 0))` and `log ((1 + ‖z‖ ^ 2 + 2 * c * ‖z‖) /
(1 - ‖z‖ ^ 2))` equal `hyperbolicDist (Metric.ball 0 1) ((‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ)) 0`.
-/
theorem log_cosh_add_mul_sinh_hyperbolicDist_ball {c : ℝ} {z : ℂ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Real.log (Real.cosh (hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0) +
        c * Real.sinh (hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0)) =
      Real.log ((1 + ‖z‖ ^ 2 + 2 * c * ‖z‖) / (1 - ‖z‖ ^ 2)) ∧
    Real.log ((1 + ‖z‖ ^ 2 + 2 * c * ‖z‖) / (1 - ‖z‖ ^ 2)) =
      hyperbolicDist (Metric.ball (0 : ℂ) 1) ((‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ)) 0 := by
  obtain ⟨hmem, heq, hball⟩ := norm_mul_discAut_ofReal_mem_Ico hc hz
  have h1 : Real.log (Real.cosh (hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0) +
        c * Real.sinh (hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0)) =
      Real.log ((1 + ‖z‖ ^ 2 + 2 * c * ‖z‖) / (1 - ‖z‖ ^ 2)) := by
    rw [cosh_hyperbolicDist_ball_zero_right hz, sinh_hyperbolicDist_ball_zero_right hz]
    congr 1; ring
  refine ⟨h1, ?_⟩
  have hnorm : ‖(‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ)‖ =
      ‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖) := by
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hmem.1]
  have hden : 1 + c * ‖z‖ ≠ 0 := by nlinarith [hc.1, norm_nonneg z]
  rw [hyperbolicDist_ball_zero_right_eq_log hball, hnorm,
    one_add_div_one_sub_norm_mul_discAut hden]

/-- Projection from `log_cosh_add_mul_sinh_hyperbolicDist_ball` equating
`log (cosh d_U(z, 0) + c * sinh d_U(z, 0))` with
`log ((1 + ‖z‖ ^ 2 + 2 * c * ‖z‖) / (1 - ‖z‖ ^ 2))`. -/
theorem log_cosh_add_mul_sinh_hyperbolicDist_ball_eq_log {c : ℝ} {z : ℂ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Real.log (Real.cosh (hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0) +
        c * Real.sinh (hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0)) =
      Real.log ((1 + ‖z‖ ^ 2 + 2 * c * ‖z‖) / (1 - ‖z‖ ^ 2)) :=
  (log_cosh_add_mul_sinh_hyperbolicDist_ball hc hz).1

/-- Projection from `log_cosh_add_mul_sinh_hyperbolicDist_ball` equating
`log (cosh d_U(z, 0) + c * sinh d_U(z, 0))` directly with
`hyperbolicDist (Metric.ball 0 1) ((‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ)) 0`. -/
theorem log_cosh_add_mul_sinh_hyperbolicDist_ball_eq_hyperbolicDist {c : ℝ} {z : ℂ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Real.log (Real.cosh (hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0) +
        c * Real.sinh (hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0)) =
      hyperbolicDist (Metric.ball (0 : ℂ) 1) ((‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ)) 0 := by
  obtain ⟨h1, h2⟩ := log_cosh_add_mul_sinh_hyperbolicDist_ball hc hz
  exact h1.trans h2

/-- Inverse hyperbolic tangent form of `log_cosh_add_mul_sinh_hyperbolicDist_ball`: for `c ∈ [0, 1]`
and `z ∈ Metric.ball 0 1`, `log (cosh d_U(z, 0) + c * sinh d_U(z, 0))` equals
`2 * Real.artanh (‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖))`. -/
theorem log_cosh_add_mul_sinh_hyperbolicDist_ball_eq_two_artanh {c : ℝ} {z : ℂ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Real.log (Real.cosh (hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0) +
        c * Real.sinh (hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0)) =
      2 * Real.artanh (‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖)) := by
  obtain ⟨hmem, heq, hball⟩ := norm_mul_discAut_ofReal_mem_Ico hc hz
  rw [log_cosh_add_mul_sinh_hyperbolicDist_ball_eq_hyperbolicDist hc hz,
    hyperbolicDist_ball_zero_right_eq_two_artanh hball, heq, Complex.norm_real,
    Real.norm_of_nonneg hmem.1]

/-! ### The Beardon–Carne Theorem and Unbound-Point Counterexample -/

private theorem norm_moebius_add_le_aux {ζ a : ℂ} (hζ : ‖ζ‖ < 1) (ha : ‖a‖ < 1) :
    ‖(ζ + a) / (1 + starRingEnd ℂ a * ζ)‖ ≤ (‖ζ‖ + ‖a‖) / (1 + ‖ζ‖ * ‖a‖) := by
  have hden_pos : 0 < ‖1 + starRingEnd ℂ a * ζ‖ := by
    simpa [sub_neg_eq_add, map_neg] using
      TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hζ.le
        (by simpa using ha : ‖-a‖ < 1)
  rw [norm_div, div_le_div_iff₀ hden_pos (by positivity),
    ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow]
  have hdef : ‖(1 : ℂ) + starRingEnd ℂ a * ζ‖ ^ 2 - ‖ζ + a‖ ^ 2 =
      (1 - ‖ζ‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
    simpa [sub_neg_eq_add, map_neg, neg_mul] using
      TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub ζ (-a)
  have hD : 0 < (1 - ‖ζ‖ ^ 2) * (1 - ‖a‖ ^ 2) :=
    mul_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hζ)
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha)
  have htri : ‖ζ + a‖ ^ 2 ≤ (‖ζ‖ + ‖a‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le ζ a)
  nlinarith

private theorem norm_le_div_of_mapsTo_ball_aux {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hmaps : Set.MapsTo h (Metric.ball 0 1) (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖h z‖ ≤ (‖z‖ + ‖h 0‖) / (1 + ‖z‖ * ‖h 0‖) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have ha : ‖h 0‖ < 1 := mem_ball_zero_iff.mp (hmaps h0)
  have hsp : TauCeti.pseudoHyperbolicExpr (h z) (h 0) ≤ ‖z‖ := by
    simpa using TauCeti.pseudoHyperbolicExpr_map_le hh hmaps hz h0
  let ζ : ℂ := (h z - h 0) / (1 - starRingEnd ℂ (h 0) * h z)
  have hζ_norm : ‖ζ‖ ≤ ‖z‖ := by rwa [TauCeti.pseudoHyperbolicExpr_def] at hsp
  have hinv : (ζ + h 0) / (1 + starRingEnd ℂ (h 0) * ζ) = h z := by
    simpa [ζ, sub_neg_eq_add, map_neg, neg_mul] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha (hmaps hz)
  calc ‖h z‖ = ‖(ζ + h 0) / (1 + starRingEnd ℂ (h 0) * ζ)‖ := by rw [hinv]
    _ ≤ (‖ζ‖ + ‖h 0‖) / (1 + ‖ζ‖ * ‖h 0‖) :=
        norm_moebius_add_le_aux (hζ_norm.trans_lt (mem_ball_zero_iff.mp hz)) ha
    _ ≤ (‖z‖ + ‖h 0‖) / (1 + ‖z‖ * ‖h 0‖) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha]

/-- Unconditional origin-fixing Dieudonné–Schwarz inequality on `Metric.ball 0 1`. -/
private theorem norm_le_mul_div_of_mapsTo_ball_zero_all {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (h0 : g 0 = 0) {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) :
    ‖g ξ‖ ≤ ‖ξ‖ * (‖ξ‖ + ‖deriv g 0‖) / (1 + ‖deriv g 0‖ * ‖ξ‖) := by
  have hmaps_cl : Set.MapsTo g (Metric.ball 0 1) (Metric.closedBall (g 0) 1) :=
    h0.symm ▸ fun _ hw ↦ Metric.ball_subset_closedBall (hmaps hw)
  by_cases hex : ∃ w ∈ Metric.ball (0 : ℂ) 1, ‖dslope g 0 w‖ = 1
  · obtain ⟨u, hu, haff⟩ :=
      Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hg hmaps_cl
        (by simpa using hex)
    have hu1 : ‖u‖ = 1 := by simpa using hu
    have heq : Set.EqOn g (fun ζ ↦ u * ζ) (Metric.ball (0 : ℂ) 1) := fun ζ hζ ↦ by
      simpa [h0, smul_eq_mul, mul_comm] using haff hζ
    have hev : g =ᶠ[nhds (0 : ℂ)] fun ζ ↦ u * ζ :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (by simp)) heq
    have hd : deriv g 0 = u := by
      rw [hev.deriv_eq]
      simp
    have hden : 1 + ‖ξ‖ ≠ 0 := by linarith [norm_nonneg ξ]
    rw [heq hξ, norm_mul, hd, hu1, one_mul, add_comm ‖ξ‖ 1,
      mul_div_cancel_right₀ _ hden]
  · push Not at hex
    have hd_diff : DifferentiableOn ℂ (dslope g 0) (Metric.ball 0 1) :=
      (Complex.differentiableOn_dslope
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).mpr hg
    have hd_maps : Set.MapsTo (dslope g 0) (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      have hle : ‖dslope g 0 w‖ ≤ 1 := by
        simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hg hmaps_cl hw
      exact hle.lt_of_ne (hex w hw)
    have hbound := norm_le_div_of_mapsTo_ball_aux hd_diff hd_maps hξ
    rw [dslope_same, mul_comm ‖ξ‖ ‖deriv g 0‖] at hbound
    rcases eq_or_ne ξ 0 with rfl | hne
    · simp [h0]
    · have hnorm_eq : ‖g ξ‖ = ‖ξ‖ * ‖dslope g 0 ξ‖ := by
        rw [dslope_of_ne _ hne, slope_def_field, h0, sub_zero, sub_zero, norm_div,
          mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
      rw [hnorm_eq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hbound (norm_nonneg ξ)

/-- **Beardon–Carne Theorem** (first-point form): for any holomorphic map `f : Ω₁ → Ω₂` between
simply connected hyperbolic domains and any `z₁, z₂ ∈ Ω₁`,
$$d_{\Omega_2}(f(z_1), f(z_2)) \le
  \log\bigl(\cosh d_{\Omega_1}(z_1, z_2) + |f^h(z_1)| \sinh d_{\Omega_1}(z_1, z_2)\bigr).$$ -/
theorem beardon_carne_left {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hΩ₁ : IsSimplyConnectedHyperbolicDomain Ω₁)
    (hΩ₂ : IsSimplyConnectedHyperbolicDomain Ω₂)
    (hf : DifferentiableOn ℂ f Ω₁) (hmaps : Set.MapsTo f Ω₁ Ω₂)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Ω₁) (hz₂ : z₂ ∈ Ω₁) :
    hyperbolicDist Ω₂ (f z₁) (f z₂) ≤
      Real.log (Real.cosh (hyperbolicDist Ω₁ z₁ z₂) +
        ‖hyperbolicDeriv Ω₁ Ω₂ f z₁‖ * Real.sinh (hyperbolicDist Ω₁ z₁ z₂)) := by
  obtain ⟨φ₁, hφ₁⟩ := hΩ₁.exists_isConformalIso_ball
  obtain ⟨φ₂, hφ₂⟩ := hΩ₂.exists_isConformalIso_ball
  have hinv : IsConformalIso (Function.invFunOn φ₁ Ω₁) (Metric.ball (0 : ℂ) 1) Ω₁ :=
    hφ₁.symm hΩ₁.isOpen
  let F : ℂ → ℂ := φ₂ ∘ f ∘ Function.invFunOn φ₁ Ω₁
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    hφ₂.differentiableOn.comp (hf.comp hinv.differentiableOn hinv.mapsTo) (hmaps.comp hinv.mapsTo)
  have hF_maps : Set.MapsTo F (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    hφ₂.mapsTo.comp (hmaps.comp hinv.mapsTo)
  let w₁ : ℂ := φ₁ z₁
  let w₂ : ℂ := φ₁ z₂
  have hw₁ : w₁ ∈ Metric.ball (0 : ℂ) 1 := hφ₁.mapsTo hz₁
  have hw₂ : w₂ ∈ Metric.ball (0 : ℂ) 1 := hφ₁.mapsTo hz₂
  have hw₁_lt : ‖w₁‖ < 1 := mem_ball_zero_iff.mp hw₁
  have hw₂_lt : ‖w₂‖ < 1 := mem_ball_zero_iff.mp hw₂
  have hFw₁ : F w₁ = φ₂ (f z₁) := by simp [F, w₁, hφ₁.leftInvOn_invFunOn hz₁]
  have hFw₂ : F w₂ = φ₂ (f z₂) := by simp [F, w₂, hφ₁.leftInvOn_invFunOn hz₂]
  have hFw₁_lt : ‖F w₁‖ < 1 := mem_ball_zero_iff.mp (hF_maps hw₁)
  let g : ℂ → ℂ := TauCeti.schwarzPickConjugate F w₁
  obtain ⟨hg_diff, hg_maps, hg_zero⟩ :=
    TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate
      hF_diff hF_maps hw₁_lt
  have hF_at : HasDerivAt F (deriv F w₁) w₁ :=
    (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw₁)).hasDerivAt
  have hdg : ‖deriv g 0‖ = ‖hyperbolicDeriv Ω₁ Ω₂ f z₁‖ := by
    have hp_outer : (1 : ℂ) - starRingEnd ℂ (F w₁) * F w₁ ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hFw₁_lt.le hFw₁_lt
    rw [(TauCeti.hasDerivAt_schwarzPickConjugate_zero hp_outer hF_at).deriv,
      norm_div, norm_mul,
      TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hw₁_lt.le,
      TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hFw₁_lt.le,
      norm_hyperbolicDeriv_eq_of_isConformalIso hΩ₁ hΩ₂ hφ₁ hφ₂ hf hmaps hz₁]
  let c : ℝ := ‖hyperbolicDeriv Ω₁ Ω₂ f z₁‖
  have hc : c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨norm_nonneg _, norm_hyperbolicDeriv_le_one hΩ₁ hΩ₂ hf hmaps hz₁⟩
  let ξ : ℂ := (w₂ - w₁) / (1 - starRingEnd ℂ w₁ * w₂)
  have hξ : ξ ∈ Metric.ball (0 : ℂ) 1 :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hw₁_lt hw₂
  have hg_ξ : g ξ = (φ₂ (f z₂) - φ₂ (f z₁)) / (1 - starRingEnd ℂ (φ₂ (f z₁)) * φ₂ (f z₂)) := by
    rw [← hFw₁, ← hFw₂]
    exact TauCeti.schwarzPickConjugate_apply_unitDiscMoebiusFormula hw₁_lt hw₂_lt
  have hbound : ‖g ξ‖ ≤ ‖ξ‖ * (‖ξ‖ + c) / (1 + c * ‖ξ‖) := by
    have hb := norm_le_mul_div_of_mapsTo_ball_zero_all hg_diff hg_maps hg_zero hξ
    change ‖g ξ‖ ≤ ‖ξ‖ * (‖ξ‖ + ‖deriv g 0‖) / (1 + ‖deriv g 0‖ * ‖ξ‖) at hb
    rwa [hdg] at hb
  have hRHS_lt : ‖ξ‖ * (‖ξ‖ + c) / (1 + c * ‖ξ‖) < 1 :=
    (norm_mul_discAut_ofReal_mem_Ico hc hξ).1.2
  have hartanh : Real.artanh ‖g ξ‖ ≤ Real.artanh (‖ξ‖ * (‖ξ‖ + c) / (1 + c * ‖ξ‖)) :=
    Real.artanh_le_artanh (by linarith [norm_nonneg (g ξ)]) hRHS_lt hbound
  have hdist_Ω₁ : hyperbolicDist Ω₁ z₁ z₂ = hyperbolicDist (Metric.ball (0 : ℂ) 1) ξ 0 := by
    rw [hyperbolicDist_eq_two_mul_tauCeti_of_isConformalIso hΩ₁.isOpen hφ₁ hz₁ hz₂,
      TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def,
      hyperbolicDist_ball_zero_right_eq_two_artanh hξ]
  have hdist_Ω₂ : hyperbolicDist Ω₂ (f z₁) (f z₂) = 2 * Real.artanh ‖g ξ‖ := by
    rw [hyperbolicDist_eq_two_mul_tauCeti_of_isConformalIso hΩ₂.isOpen hφ₂ (hmaps hz₁) (hmaps hz₂),
      TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def,
      hg_ξ]
  rw [hdist_Ω₂, hdist_Ω₁, log_cosh_add_mul_sinh_hyperbolicDist_ball_eq_two_artanh hc hξ]
  exact mul_le_mul_of_nonneg_left hartanh zero_le_two

/-- **Beardon–Carne Theorem** (second-point form): for any holomorphic map `f : Ω₁ → Ω₂` between
simply connected hyperbolic domains and any `z₁, z₂ ∈ Ω₁`,
$$d_{\Omega_2}(f(z_1), f(z_2)) \le
  \log\bigl(\cosh d_{\Omega_1}(z_1, z_2) + |f^h(z_2)| \sinh d_{\Omega_1}(z_1, z_2)\bigr).$$ -/
theorem beardon_carne_right {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hΩ₁ : IsSimplyConnectedHyperbolicDomain Ω₁)
    (hΩ₂ : IsSimplyConnectedHyperbolicDomain Ω₂)
    (hf : DifferentiableOn ℂ f Ω₁) (hmaps : Set.MapsTo f Ω₁ Ω₂)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Ω₁) (hz₂ : z₂ ∈ Ω₁) :
    hyperbolicDist Ω₂ (f z₁) (f z₂) ≤
      Real.log (Real.cosh (hyperbolicDist Ω₁ z₁ z₂) +
        ‖hyperbolicDeriv Ω₁ Ω₂ f z₂‖ * Real.sinh (hyperbolicDist Ω₁ z₁ z₂)) := by
  rw [hyperbolicDist_comm hΩ₂ (hmaps hz₁) (hmaps hz₂), hyperbolicDist_comm hΩ₁ hz₁ hz₂]
  exact beardon_carne_left hΩ₁ hΩ₂ hf hmaps hz₂ hz₁

/-- **Beardon–Carne Theorem** (symmetric minimum form): for any holomorphic map `f : Ω₁ → Ω₂`
between simply connected hyperbolic domains and any `z₁, z₂ ∈ Ω₁`,
$$d_{\Omega_2}(f(z_1), f(z_2)) \le
  \log\bigl(\cosh d_{\Omega_1}(z_1, z_2) +
    \min(|f^h(z_1)|, |f^h(z_2)|) \sinh d_{\Omega_1}(z_1, z_2)\bigr).$$ -/
theorem beardon_carne_min {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hΩ₁ : IsSimplyConnectedHyperbolicDomain Ω₁)
    (hΩ₂ : IsSimplyConnectedHyperbolicDomain Ω₂)
    (hf : DifferentiableOn ℂ f Ω₁) (hmaps : Set.MapsTo f Ω₁ Ω₂)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Ω₁) (hz₂ : z₂ ∈ Ω₁) :
    hyperbolicDist Ω₂ (f z₁) (f z₂) ≤
      Real.log (Real.cosh (hyperbolicDist Ω₁ z₁ z₂) +
        min ‖hyperbolicDeriv Ω₁ Ω₂ f z₁‖ ‖hyperbolicDeriv Ω₁ Ω₂ f z₂‖ *
          Real.sinh (hyperbolicDist Ω₁ z₁ z₂)) := by
  rcases min_cases ‖hyperbolicDeriv Ω₁ Ω₂ f z₁‖ ‖hyperbolicDeriv Ω₁ Ω₂ f z₂‖ with
    ⟨hmin, -⟩ | ⟨hmin, -⟩
  · rw [hmin]; exact beardon_carne_left hΩ₁ hΩ₂ hf hmaps hz₁ hz₂
  · rw [hmin]; exact beardon_carne_right hΩ₁ hΩ₂ hf hmaps hz₁ hz₂

/-- Counterexample showing that in the Beardon–Carne inequality the hyperbolic derivative point `z`
cannot vary independently of `z₁` and `z₂`: for `Ω₁ = Ω₂ = Metric.ball 0 1`, `f w = w ^ 2`,
`z₁ = 1 / 2`, `z₂ = 3 / 4`, and `z = 0`, `‖hyperbolicDeriv Ω₁ Ω₂ f 0‖ = 0` gives
`log (cosh d_U(1/2, 3/4)) = log (29 / 21) < log (45 / 21) = d_U(1/4, 9/16)`. -/
theorem exists_counterexample_beardonCarne_unbound_point :
    ∃ (Ω₁ Ω₂ : Set ℂ) (f : ℂ → ℂ) (z₁ z₂ z : ℂ),
      IsSimplyConnectedHyperbolicDomain Ω₁ ∧
      IsSimplyConnectedHyperbolicDomain Ω₂ ∧
      DifferentiableOn ℂ f Ω₁ ∧
      Set.MapsTo f Ω₁ Ω₂ ∧
      z₁ ∈ Ω₁ ∧ z₂ ∈ Ω₁ ∧ z ∈ Ω₁ ∧
      Real.log (Real.cosh (hyperbolicDist Ω₁ z₁ z₂) +
        ‖hyperbolicDeriv Ω₁ Ω₂ f z‖ * Real.sinh (hyperbolicDist Ω₁ z₁ z₂)) <
        hyperbolicDist Ω₂ (f z₁) (f z₂) := by
  let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
  let f : ℂ → ℂ := fun w ↦ w ^ 2
  have hn_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hn_34 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
  have hn_sub1 : ‖(1 / 2 : ℂ) - (3 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have hn_14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have hn_916 : ‖(9 / 16 : ℂ)‖ = 9 / 16 := by norm_num
  have hz₁ : (1 / 2 : ℂ) ∈ Ω := by rw [mem_ball_zero_iff, hn_half]; norm_num
  have hz₂ : (3 / 4 : ℂ) ∈ Ω := by rw [mem_ball_zero_iff, hn_34]; norm_num
  have hz₀ : (0 : ℂ) ∈ Ω := by simp [Ω]
  have hf_diff : DifferentiableOn ℂ f Ω := differentiableOn_id.pow 2
  have hf_maps : Set.MapsTo f Ω Ω := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    dsimp only [f]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg w) hw two_ne_zero
  refine ⟨Ω, Ω, f, 1 / 2, 3 / 4, 0,
    isSimplyConnectedHyperbolicDomain_ball_zero_one,
    isSimplyConnectedHyperbolicDomain_ball_zero_one,
    hf_diff, hf_maps, hz₁, hz₂, hz₀, ?_⟩
  have hdf0 : deriv f 0 = 0 := by simp [f]
  have hhd0 : ‖hyperbolicDeriv Ω Ω f 0‖ = 0 := by simp [hdf0]
  have hcosh : Real.cosh (hyperbolicDist Ω (1 / 2) (3 / 4)) = 29 / 21 := by
    rw [hyperbolicDist_ball_zero_one hz₁ hz₂,
      TauCeti.cosh_two_mul_hyperbolicDist (by rw [hn_half]; norm_num) (by rw [hn_34]; norm_num),
      hn_sub1, hn_half, hn_34]
    norm_num
  have hf12 : f (1 / 2) = (1 / 4 : ℂ) := by dsimp only [f]; ring
  have hf34 : f (3 / 4) = (9 / 16 : ℂ) := by dsimp only [f]; ring
  have hD : ‖(1 : ℂ) - starRingEnd ℂ (9 / 16 : ℂ) * (1 / 4 : ℂ)‖ = 55 / 64 := by
    have heq : (1 : ℂ) - starRingEnd ℂ (9 / 16 : ℂ) * (1 / 4 : ℂ) = ((55 / 64 : ℝ) : ℂ) := by
      simp only [map_div₀, map_ofNat]
      push_cast
      ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hN : ‖(1 / 4 : ℂ) - (9 / 16 : ℂ)‖ = 5 / 16 := by norm_num
  have hdist_rhs : hyperbolicDist Ω (f (1 / 2)) (f (3 / 4)) = Real.log (45 / 21) := by
    rw [hf12, hf34,
      hyperbolicDist_ball_zero_one (by rw [mem_ball_zero_iff, hn_14]; norm_num)
        (by rw [mem_ball_zero_iff, hn_916]; norm_num),
      TauCeti.hyperbolicDist_eq_half_log (by rw [hn_14]; norm_num) (by rw [hn_916]; norm_num),
      hD, hN, ← mul_assoc]
    norm_num
  rw [hhd0, zero_mul, add_zero, hcosh, hdist_rhs]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end Papers.arxiv_2501_09880
