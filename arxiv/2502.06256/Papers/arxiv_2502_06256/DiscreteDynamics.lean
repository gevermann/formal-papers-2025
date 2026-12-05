module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Fanto, Yuval Rosenblum, Ori Harel, M.
   Y. Ben Zion, Naomi Oppenheimer, "Dynamical Spreading and Memory Retention Under Power Law
   Potential", arXiv:2502.06256 (v1), https://arxiv.org/abs/2502.06256, DOI:
   https://doi.org/10.1103/v1nk-pfzj. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation

/-!
# Discrete Overdamped Power-Law Dynamics and Two-Particle Spreading

Formalization of the discrete overdamped dynamics, two-particle power-law spreading law,
perpendicular magnetic dipole-dipole repulsion, hexagonal bond-orientational order parameter,
Péclet number, and 1D Voronoi spacing density from `arXiv:2502.06256v1`.

## Main declarations

* `Papers.arxiv_2502_06256.pairRepulsionVelocity`: pairwise repulsive velocity contribution
  between two particles under an inverse power-law potential $U(r) \propto r^{-k}$.
* `Papers.arxiv_2502_06256.discreteVelocity`: total overdamped velocity of particle $i$ in an
  $N$-particle configuration (`mainArxiv.tex`).
* `Papers.arxiv_2502_06256.sum_discreteVelocity_eq_zero`: total velocity vanishes by pairwise
  antisymmetry, conserving the center of mass.
* `Papers.arxiv_2502_06256.twoParticleRadius`, `hasDerivAt_twoParticleRadius`,
  `tendsto_twoParticleRadius_div_rpow`: exact trajectory $r(t) = (r_0^{k+2} + c(k+2)t)^{1/(k+2)}$
  and asymptotic $t^{1/(k+2)}$ spreading independent of spatial dimension (`mainArxiv.tex`, L115).
* `Papers.arxiv_2502_06256.dipoleDipolePotential`, `dipoleDipolePotential_perp_z`:
  three-dimensional magnetic dipole-dipole potential (`mainArxiv.tex`)
  and its $1/r^3$ specialization for perpendicular moments in a plane.
* `Papers.arxiv_2502_06256.bondOrientationPsi6`, `pecletNumber`, `voronoiDensity1D`:
  six-fold bond-orientational order parameter $\Psi_6$, advective-to-diffusive Péclet number,
  and 1D nearest-neighbor Voronoi density (`mainArxiv.tex`, L96, L106, L246).

## Source correspondence

* `mainArxiv.tex`: `\label{discrete velocity}` (L83–87),
  `\label{eq_dipole-dipole}` (L93–96, L359–364), Péclet number (L96), $\Psi_6$ (L106),
  two-particle overdamped scaling (L115), and 1D Voronoi density (L246).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_06256

open Filter Topology

/-- Pairwise overdamped repulsive velocity exerted on a particle at `x` by a particle at `y`
under a power-law potential $U(r) \propto r^{-k}$ in $d$-dimensional Euclidean space, written in
singularity-safe form $v_0 l^{k+1} \|x - y\|^{-(k+2)} (x - y)$. -/
noncomputable def pairRepulsionVelocity {d : ℕ} (v₀ l k : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (v₀ * l ^ (k + 1) * ‖x - y‖ ^ (-(k + 2))) • (x - y)

/-- Unfolding lemma for `pairRepulsionVelocity`. -/
theorem pairRepulsionVelocity_def {d : ℕ} (v₀ l k : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pairRepulsionVelocity v₀ l k x y =
      (v₀ * l ^ (k + 1) * ‖x - y‖ ^ (-(k + 2))) • (x - y) := by
  unfold pairRepulsionVelocity
  rfl

@[simp]
theorem pairRepulsionVelocity_self {d : ℕ} (v₀ l k : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pairRepulsionVelocity v₀ l k x x = 0 := by
  simp [pairRepulsionVelocity]

/-- For distinct particle positions `x ≠ y`, `pairRepulsionVelocity` agrees with the unit-vector
form $v_0 l^{k+1} \|x - y\|^{-(k+1)} \hat{r}_{xy}$ where $\hat{r}_{xy} = \|x - y\|^{-1}(x - y)$. -/
theorem pairRepulsionVelocity_eq_unitDir {d : ℕ} (v₀ l k : ℝ)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    pairRepulsionVelocity v₀ l k x y =
      (v₀ * l ^ (k + 1) / ‖x - y‖ ^ (k + 1)) • (‖x - y‖⁻¹ • (x - y)) := by
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [pairRepulsionVelocity_def, smul_smul]
  congr 1
  have hrpow : ‖x - y‖ ^ (-(k + 2)) = (‖x - y‖ ^ (k + 1))⁻¹ * ‖x - y‖⁻¹ := by
    rw [show -(k + 2) = -(k + 1) + (-1 : ℝ) by ring, Real.rpow_add hnorm,
      Real.rpow_neg hnorm.le, Real.rpow_neg_one]
  rw [hrpow, div_eq_mul_inv]
  ring

/-- Pairwise repulsive velocity satisfies Newton's third law: `v(x, y) = -v(y, x)`. -/
theorem pairRepulsionVelocity_antisymm {d : ℕ} (v₀ l k : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pairRepulsionVelocity v₀ l k x y = -pairRepulsionVelocity v₀ l k y x := by
  rw [pairRepulsionVelocity_def, pairRepulsionVelocity_def, norm_sub_rev y x, ← neg_sub x y,
    smul_neg, neg_neg]

/-- Under positive spatial dilation `c > 0`, `pairRepulsionVelocity` scales by `c ^ (-(k + 1))`. -/
theorem pairRepulsionVelocity_smul {d : ℕ} (v₀ l k : ℝ) {c : ℝ} (hc : 0 < c)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pairRepulsionVelocity v₀ l k (c • x) (c • y) =
      c ^ (-(k + 1)) • pairRepulsionVelocity v₀ l k x y := by
  rw [pairRepulsionVelocity_def, pairRepulsionVelocity_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg _), smul_smul, smul_smul]
  congr 1
  have hpow : c ^ (-(k + 2)) * c = c ^ (-(k + 1)) := by
    conv_rhs => rw [show -(k + 1) = -(k + 2) + 1 by ring]
    rw [Real.rpow_add hc, Real.rpow_one]
  calc
    v₀ * l ^ (k + 1) * (c ^ (-(k + 2)) * ‖x - y‖ ^ (-(k + 2))) * c
      = (c ^ (-(k + 2)) * c) * (v₀ * l ^ (k + 1) * ‖x - y‖ ^ (-(k + 2))) := by ring
    _ = c ^ (-(k + 1)) * (v₀ * l ^ (k + 1) * ‖x - y‖ ^ (-(k + 2))) := by rw [hpow]

/-- Discrete overdamped velocity of particle `i` in an `N`-particle configuration `r` in `ℝ^d`
under repulsive power-law interactions (`mainArxiv.tex`). -/
noncomputable def discreteVelocity {N d : ℕ} (v₀ l k : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.univ.erase i, pairRepulsionVelocity v₀ l k (r i) (r j)

/-- Unfolding lemma for `discreteVelocity`. -/
theorem discreteVelocity_def {N d : ℕ} (v₀ l k : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    discreteVelocity v₀ l k r i =
      ∑ j ∈ Finset.univ.erase i, pairRepulsionVelocity v₀ l k (r i) (r j) := by
  unfold discreteVelocity
  rfl

/-- Total overdamped velocity of an isolated $N$-particle suspension vanishes, so the center of
mass is invariant under ideal pairwise power-law repulsion. -/
theorem sum_discreteVelocity_eq_zero {N d : ℕ} (v₀ l k : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, discreteVelocity v₀ l k r i = 0 := by
  have hrewrite : ∀ i : Fin N,
      discreteVelocity v₀ l k r i =
        ∑ j : Fin N, pairRepulsionVelocity v₀ l k (r i) (r j) := by
    intro i
    rw [discreteVelocity_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      pairRepulsionVelocity_self, zero_add]
  simp_rw [hrewrite]
  set S : EuclideanSpace ℝ (Fin d) :=
    ∑ i : Fin N, ∑ j : Fin N, pairRepulsionVelocity v₀ l k (r i) (r j)
  have hsymm : S = -S := by
    conv_rhs =>
      dsimp [S]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact pairRepulsionVelocity_antisymm v₀ l k (r i) (r j)
  have h2S : (2 : ℝ) • S = 0 := by
    rw [two_smul]
    nth_rw 2 [hsymm]
    exact add_neg_cancel S
  exact (smul_eq_zero.mp h2S).resolve_left (by norm_num)

/-- Scale covariance of the discrete overdamped velocity field under positive dilation `c > 0`. -/
theorem discreteVelocity_smul {N d : ℕ} (v₀ l k : ℝ) {c : ℝ} (hc : 0 < c)
    (r : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    discreteVelocity v₀ l k (fun j ↦ c • r j) i =
      c ^ (-(k + 1)) • discreteVelocity v₀ l k r i := by
  simp only [discreteVelocity_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ pairRepulsionVelocity_smul v₀ l k hc (r i) (r j)

/-- Exact separation trajectory $r(t) = (r_0^{k+2} + c(k+2)t)^{1/(k+2)}$ of two overdamped
particles repelled by a force $c r^{-(k+1)}$ (`mainArxiv.tex`, Continuum Model, L115). -/
noncomputable def twoParticleRadius (r₀ c k t : ℝ) : ℝ :=
  (r₀ ^ (k + 2) + c * (k + 2) * t) ^ (1 / (k + 2))

/-- Unfolding lemma for `twoParticleRadius`. -/
theorem twoParticleRadius_def (r₀ c k t : ℝ) :
    twoParticleRadius r₀ c k t = (r₀ ^ (k + 2) + c * (k + 2) * t) ^ (1 / (k + 2)) := by
  unfold twoParticleRadius
  rfl

/-- At `t = 0`, `twoParticleRadius` recovers the initial separation `r₀` whenever `r₀ > 0` and
`k + 2 ≠ 0`. -/
theorem twoParticleRadius_zero {r₀ c k : ℝ} (hr₀ : 0 < r₀) (hk : k + 2 ≠ 0) :
    twoParticleRadius r₀ c k 0 = r₀ := by
  rw [twoParticleRadius_def, mul_zero, add_zero, ← Real.rpow_mul hr₀.le,
    mul_one_div_cancel hk, Real.rpow_one]

/-- Positivity of the two-particle separation `twoParticleRadius` for `r₀ > 0`, `c > 0`, `k > -2`,
and `t ≥ 0`. -/
theorem twoParticleRadius_pos {r₀ c k t : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c)
    (hk : -2 < k) (ht : 0 ≤ t) :
    0 < twoParticleRadius r₀ c k t := by
  rw [twoParticleRadius_def]
  apply Real.rpow_pos_of_pos
  have hk2 : 0 < k + 2 := by linarith
  have h1 : 0 < r₀ ^ (k + 2) := Real.rpow_pos_of_pos hr₀ _
  have h2 : 0 ≤ c * (k + 2) * t := by positivity
  linarith

/-- The trajectory `twoParticleRadius r₀ c k` solves the overdamped two-particle ODE
$\dot{r}(t) = c \, r(t)^{-(k+1)}$ for all $t \ge 0$, independent of spatial dimension. -/
theorem hasDerivAt_twoParticleRadius {r₀ c k t : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c)
    (hk : -2 < k) (ht : 0 ≤ t) :
    HasDerivAt (twoParticleRadius r₀ c k)
      (c * (twoParticleRadius r₀ c k t) ^ (-(k + 1))) t := by
  have hk2 : 0 < k + 2 := by linarith
  have hk2_ne : k + 2 ≠ 0 := hk2.ne'
  set g : ℝ → ℝ := fun s ↦ r₀ ^ (k + 2) + c * (k + 2) * s
  have hg_pos : 0 < g t := by
    dsimp [g]
    have h1 : 0 < r₀ ^ (k + 2) := Real.rpow_pos_of_pos hr₀ _
    have h2 : 0 ≤ c * (k + 2) * t := by positivity
    linarith
  have hg_deriv : HasDerivAt g (c * (k + 2)) t := by
    simpa [g] using ((hasDerivAt_id t).const_mul (c * (k + 2))).const_add (r₀ ^ (k + 2))
  have hcomp := hg_deriv.rpow_const (p := 1 / (k + 2)) (Or.inl hg_pos.ne')
  convert hcomp using 1
  · ext s
    rw [twoParticleRadius_def]
  · rw [twoParticleRadius_def, ← Real.rpow_mul hg_pos.le]
    have hexp : 1 / (k + 2) * -(k + 1) = 1 / (k + 2) - 1 := by
      field_simp [hk2_ne]
      ring
    rw [hexp]
    field_simp [hk2_ne]

/-- Asymptotically as $t \to +\infty$, the two-particle separation grows as $t^{1/(k+2)}$ with
prefactor $(c(k+2))^{1/(k+2)}$, independent of spatial dimension (`mainArxiv.tex`, L115). -/
theorem tendsto_twoParticleRadius_div_rpow {r₀ c k : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c)
    (hk : -2 < k) :
    Tendsto (fun t ↦ twoParticleRadius r₀ c k t / t ^ (1 / (k + 2)))
      atTop (nhds ((c * (k + 2)) ^ (1 / (k + 2)))) := by
  have hk2 : 0 < k + 2 := by linarith
  have h_quot : Tendsto (fun t : ℝ ↦ r₀ ^ (k + 2) / t + c * (k + 2))
      atTop (nhds (c * (k + 2))) := by
    have h0 : Tendsto (fun t : ℝ ↦ r₀ ^ (k + 2) / t) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using h0.add_const (c * (k + 2))
  have h_rpow : Tendsto (fun t : ℝ ↦ (r₀ ^ (k + 2) / t + c * (k + 2)) ^ (1 / (k + 2)))
      atTop (nhds ((c * (k + 2)) ^ (1 / (k + 2)))) :=
    h_quot.rpow_const (Or.inl (by positivity))
  refine h_rpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [twoParticleRadius_def]
  have hnonneg : 0 ≤ r₀ ^ (k + 2) / t + c * (k + 2) := by positivity
  have hsplit : r₀ ^ (k + 2) + c * (k + 2) * t =
      (r₀ ^ (k + 2) / t + c * (k + 2)) * t := by
    field_simp [ht.ne']
  rw [hsplit, Real.mul_rpow hnonneg ht.le, mul_div_cancel_right₀]
  exact (Real.rpow_pos_of_pos ht _).ne'

/-- Three-dimensional magnetic dipole-dipole interaction potential
$U = \frac{\mu_0}{4\pi \|\mathbf{r}\|^3}[\mathbf{m}_1 \cdot \mathbf{m}_2 -
3(\mathbf{m}_1 \cdot \hat{\mathbf{r}})(\mathbf{m}_2 \cdot \hat{\mathbf{r}})]$
(`mainArxiv.tex`). -/
noncomputable def dipoleDipolePotential (μ₀ : ℝ)
    (m₁ m₂ rVec : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let r := ‖rVec‖
  let rHat := r⁻¹ • rVec
  (μ₀ / (4 * Real.pi * r ^ 3)) *
    (inner ℝ m₁ m₂ - 3 * inner ℝ m₁ rHat * inner ℝ m₂ rHat)

/-- Unfolding lemma for `dipoleDipolePotential`. -/
theorem dipoleDipolePotential_def (μ₀ : ℝ)
    (m₁ m₂ rVec : EuclideanSpace ℝ (Fin 3)) :
    dipoleDipolePotential μ₀ m₁ m₂ rVec =
      (μ₀ / (4 * Real.pi * ‖rVec‖ ^ 3)) *
        (inner ℝ m₁ m₂ -
          3 * inner ℝ m₁ (‖rVec‖⁻¹ • rVec) * inner ℝ m₂ (‖rVec‖⁻¹ • rVec)) := by
  unfold dipoleDipolePotential
  rfl

/-- When both magnetic moments point along $\hat{z}$ (`EuclideanSpace.single 2 1`) and the
separation vector `rVec` lies in the perpendicular $xy$-plane, the second term in the
dipole-dipole potential vanishes and $U = \frac{\mu_0 m_{1z} m_{2z}}{4\pi \|\mathbf{r}\|^3}$
(`mainArxiv.tex`, L93–96). -/
theorem dipoleDipolePotential_perp_z (μ₀ m₁z m₂z : ℝ)
    {rVec : EuclideanSpace ℝ (Fin 3)}
    (hperp : inner ℝ rVec (EuclideanSpace.single 2 1) = 0) :
    dipoleDipolePotential μ₀
      (m₁z • EuclideanSpace.single 2 (1 : ℝ))
      (m₂z • EuclideanSpace.single 2 (1 : ℝ)) rVec =
      μ₀ * m₁z * m₂z / (4 * Real.pi * ‖rVec‖ ^ 3) := by
  rw [dipoleDipolePotential_def]
  have h_in1 : inner ℝ (m₁z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (‖rVec‖⁻¹ • rVec) = 0 := by
    simp [inner_smul_left, inner_smul_right, real_inner_comm, hperp]
  have h_in2 : inner ℝ (m₂z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (‖rVec‖⁻¹ • rVec) = 0 := by
    simp [inner_smul_left, inner_smul_right, real_inner_comm, hperp]
  have h_m12 : inner ℝ (m₁z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (m₂z • EuclideanSpace.single 2 1) = m₁z * m₂z := by
    simp [inner_smul_left, inner_smul_right, mul_comm]
  rw [h_in1, h_in2, h_m12]
  ring

/-- Global six-fold bond-orientational order parameter
$\Psi_6 = N^{-1} \sum_{i, j \in \mathrm{nbrs}(i)} e^{6 i \theta_{ij}}$
(`mainArxiv.tex`, L106, L316). -/
noncomputable def bondOrientationPsi6 {N : ℕ}
    (nbrs : Fin N → Finset (Fin N)) (θ : Fin N → Fin N → ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ i : Fin N, ∑ j ∈ nbrs i, Complex.exp (Complex.I * 6 * (θ i j : ℂ))

/-- Unfolding lemma for `bondOrientationPsi6`. -/
theorem bondOrientationPsi6_def {N : ℕ}
    (nbrs : Fin N → Finset (Fin N)) (θ : Fin N → Fin N → ℝ) :
    bondOrientationPsi6 nbrs θ =
      ((N : ℂ))⁻¹ *
        ∑ i : Fin N, ∑ j ∈ nbrs i, Complex.exp (Complex.I * 6 * (θ i j : ℂ)) := by
  unfold bondOrientationPsi6
  rfl

/-- Triangle-inequality upper bound on the magnitude of $\Psi_6$. -/
theorem norm_bondOrientationPsi6_le {N : ℕ}
    (nbrs : Fin N → Finset (Fin N)) (θ : Fin N → Fin N → ℝ) :
    ‖bondOrientationPsi6 nbrs θ‖ ≤ (∑ i : Fin N, ((nbrs i).card : ℝ)) / N := by
  rw [bondOrientationPsi6_def, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  gcongr
  calc
    ‖∑ i : Fin N, ∑ j ∈ nbrs i, Complex.exp (Complex.I * 6 * (θ i j : ℂ))‖
      ≤ ∑ i : Fin N, ‖∑ j ∈ nbrs i, Complex.exp (Complex.I * 6 * (θ i j : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ j ∈ nbrs i, ‖Complex.exp (Complex.I * 6 * (θ i j : ℂ))‖ := by
        refine Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ = ∑ i : Fin N, ((nbrs i).card : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hunit : ∀ j ∈ nbrs i,
            ‖Complex.exp (Complex.I * 6 * (θ i j : ℂ))‖ = 1 := by
          intro j _
          have hexp : Complex.I * 6 * (θ i j : ℂ) = ((6 * θ i j : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [hexp, Complex.norm_exp_ofReal_mul_I]
        rw [Finset.sum_congr rfl hunit, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- In an ideal triangular lattice where every particle has `6` neighbors with bond angles
$\theta_{ij} = \theta_0 + m_{ij} \frac{\pi}{3}$ ($m_{ij} \in \mathbb{Z}$),
`‖bondOrientationPsi6 nbrs θ‖ = 6` (`1` per bond). -/
theorem norm_bondOrientationPsi6_hexagonal {N : ℕ} (hN : 0 < N)
    (nbrs : Fin N → Finset (Fin N)) (θ : Fin N → Fin N → ℝ)
    (θ₀ : ℝ) (m : Fin N → Fin N → ℤ)
    (hcard : ∀ i : Fin N, (nbrs i).card = 6)
    (hang : ∀ i : Fin N, ∀ j ∈ nbrs i, θ i j = θ₀ + (m i j : ℝ) * (Real.pi / 3)) :
    ‖bondOrientationPsi6 nbrs θ‖ = 6 := by
  rw [bondOrientationPsi6_def]
  have hterm : ∀ i : Fin N, ∀ j ∈ nbrs i,
      Complex.exp (Complex.I * 6 * (θ i j : ℂ)) =
        Complex.exp (((6 * θ₀ : ℝ) : ℂ) * Complex.I) := by
    intro i j hj
    rw [hang i j hj]
    have hsplit : Complex.I * 6 * ((θ₀ + (m i j : ℝ) * (Real.pi / 3) : ℝ) : ℂ) =
        ((6 * θ₀ : ℝ) : ℂ) * Complex.I + (m i j : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsum :
      (∑ i : Fin N, ∑ j ∈ nbrs i, Complex.exp (Complex.I * 6 * (θ i j : ℂ))) =
        (6 * N : ℂ) * Complex.exp (((6 * θ₀ : ℝ) : ℂ) * Complex.I) := by
    calc
      (∑ i : Fin N, ∑ j ∈ nbrs i, Complex.exp (Complex.I * 6 * (θ i j : ℂ)))
        = ∑ i : Fin N, ∑ j ∈ nbrs i, Complex.exp (((6 * θ₀ : ℝ) : ℂ) * Complex.I) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl (hterm i)
      _ = ∑ i : Fin N, (6 : ℂ) * Complex.exp (((6 * θ₀ : ℝ) : ℂ) * Complex.I) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_const, hcard i, nsmul_eq_mul]
            norm_num
      _ = (6 * N : ℂ) * Complex.exp (((6 * θ₀ : ℝ) : ℂ) * Complex.I) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  rw [hsum, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h6N : ‖(6 * N : ℂ)‖ = 6 * (N : ℝ) := by
    have : (6 * N : ℂ) = ((6 * (N : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h6N]
  field_simp [hN_ne]

/-- Péclet number $\mathrm{Pe} = v a / D$ measuring advective speed $v$ across particle diameter
$a$ relative to thermal diffusivity $D$ (`mainArxiv.tex`, L96). -/
noncomputable def pecletNumber (v a D : ℝ) : ℝ := v * a / D

/-- Unfolding lemma for `pecletNumber`. -/
theorem pecletNumber_def (v a D : ℝ) : pecletNumber v a D = v * a / D := by
  unfold pecletNumber
  rfl

/-- Positivity of `pecletNumber` when `v > 0`, `a > 0`, and `D > 0`. -/
theorem pecletNumber_pos {v a D : ℝ} (hv : 0 < v) (ha : 0 < a) (hD : 0 < D) :
    0 < pecletNumber v a D := by
  rw [pecletNumber_def]
  positivity

/-- One-dimensional Voronoi cell length $\frac{1}{2}(x_{i+1} - x_{i-1})$ assigned to an interior
particle at index `i` (`1 ≤ i`, `i + 1 < N`) in an ordered 1D configuration
(`mainArxiv.tex`, L246). -/
noncomputable def voronoiCellLength1D {N : ℕ} (x : Fin N → ℝ) (i : ℕ)
    (hlo : 1 ≤ i) (hhi : i + 1 < N) : ℝ :=
  (x ⟨i + 1, hhi⟩ - x ⟨i - 1, by omega⟩) / 2

/-- One-dimensional nearest-neighbor Voronoi density
$\rho_i = (\frac{1}{2}(x_{i+1} - x_{i-1}))^{-1}$ for an interior particle
(`mainArxiv.tex`, L246). -/
noncomputable def voronoiDensity1D {N : ℕ} (x : Fin N → ℝ) (i : ℕ)
    (hlo : 1 ≤ i) (hhi : i + 1 < N) : ℝ :=
  (voronoiCellLength1D x i hlo hhi)⁻¹

/-- Positivity of `voronoiDensity1D` for strictly ordered particle positions. -/
theorem voronoiDensity1D_pos {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x)
    (i : ℕ) (hlo : 1 ≤ i) (hhi : i + 1 < N) :
    0 < voronoiDensity1D x i hlo hhi := by
  rw [voronoiDensity1D, voronoiCellLength1D, inv_pos]
  have hlt : x ⟨i - 1, by omega⟩ < x ⟨i + 1, hhi⟩ := hx (by simp)
  linarith

/-- For a strictly increasing 1D particle configuration `x : Fin N → ℝ`, the Voronoi cell
`Metric.voronoiCell (Set.range x) (x i)` of an interior particle `i` is the closed interval
`[(x_{i-1} + x_i)/2, (x_i + x_{i+1})/2]`, whose width equals `voronoiCellLength1D x i`. -/
theorem voronoiCell_range_eq_Icc {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x)
    (i : ℕ) (hlo : 1 ≤ i) (hhi : i + 1 < N) :
    Metric.voronoiCell (Set.range x) (x ⟨i, by omega⟩) =
      Set.Icc ((x ⟨i - 1, by omega⟩ + x ⟨i, by omega⟩) / 2)
        ((x ⟨i, by omega⟩ + x ⟨i + 1, hhi⟩) / 2) ∧
      ((x ⟨i, by omega⟩ + x ⟨i + 1, hhi⟩) / 2 -
        (x ⟨i - 1, by omega⟩ + x ⟨i, by omega⟩) / 2) =
        voronoiCellLength1D x i hlo hhi := by
  refine ⟨?_, ?_⟩
  · ext y
    simp only [Metric.mem_voronoiCell_iff, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, Real.dist_eq, ← sq_le_sq, Set.mem_Icc]
    have hlt_left : x ⟨i - 1, by omega⟩ < x ⟨i, by omega⟩ := hx (Fin.mk_lt_mk.mpr (by omega))
    have hlt_right : x ⟨i, by omega⟩ < x ⟨i + 1, hhi⟩ := hx (Fin.mk_lt_mk.mpr (by omega))
    constructor
    · intro h
      have h1 := h ⟨i - 1, by omega⟩
      have h2 := h ⟨i + 1, hhi⟩
      constructor <;> nlinarith
    · rintro ⟨hy1, hy2⟩ j
      by_cases hj : j.1 < i
      · have hle : x j ≤ x ⟨i - 1, by omega⟩ := hx.monotone (Fin.mk_le_mk.mpr (by omega))
        nlinarith
      · by_cases hjeq : j.1 = i
        · have hj_eq : j = ⟨i, by omega⟩ := Fin.ext hjeq
          rw [hj_eq]
        · have hge : x ⟨i + 1, hhi⟩ ≤ x j := hx.monotone (Fin.mk_le_mk.mpr (by omega))
          nlinarith
  · rw [voronoiCellLength1D]
    ring

end Papers.arxiv_2502_06256
