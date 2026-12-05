module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarissa Astuto, "Standard versus
   Asymptotic Preserving Time Discretizations for the Poisson-Nernst-Planck System in the
   Quasi-Neutral Limit", arXiv:2511.07964, https://arxiv.org/abs/2511.07964. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2511_07964.Parameters

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Level-Set Domain Geometry, Ghost-FEM Grid, and Gaussian Initial Data (`arXiv:2511.07964`)

Formalizes the punctured rectangular computational domain $\Omega = R \setminus \mathcal{B}$, the
signed-distance level-set function $\phi(x,y) = \sqrt{(x - x_c)^2 + (y - y_c)^2} - r_{\mathcal{B}}$,
the ghost-FEM Cartesian grid node classification $\mathcal{N} = \mathcal{I} \sqcup \mathcal{G}
\sqcup \mathcal{O}$ and snapping-back-to-grid criterion $\phi(P) < h^2$, and the two-dimensional
Gaussian initial conditions for species concentrations and quasi-neutral limit variables from
Clarissa Astuto, *"Standard versus Asymptotic Preserving Time Discretizations for the
Poisson-Nernst-Planck System in the Quasi-Neutral Limit"* (`arXiv:2511.07964`).

## Main declarations

- **Signed circle level set & punctured rectangular domain**:
  `Papers.arxiv_2511_07964.SignedCircleLevelSet`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.levelSetPhi`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.levelSetPhi_lt_zero_iff`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.levelSetPhi_eq_zero_iff`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.levelSetPhi_pos_iff`,
  `Papers.arxiv_2511_07964.rectBox`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.puncturedBoxOpens`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.circleBoundary`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.outerRegion`.
- **Ghost-FEM Cartesian grid & snapping classification**:
  `Papers.arxiv_2511_07964.GridNode`, `Papers.arxiv_2511_07964.GridCell`,
  `Papers.arxiv_2511_07964.gridPoint`, `Papers.arxiv_2511_07964.isEightNeighbor`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.internalNodes`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.outerNodes`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.ghostNodes`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.activeNodes`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.inactiveNodes`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.snappedInternalNodes`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.snappedActiveNodes`,
  `Papers.arxiv_2511_07964.SignedCircleLevelSet.snappedInactiveNodes`.
- **Gaussian initial conditions & Section 4 benchmark constants**:
  `Papers.arxiv_2511_07964.gaussianInitConc`,
  `Papers.arxiv_2511_07964.gaussianInitQnlC`,
  `Papers.arxiv_2511_07964.gaussianInitQnlQ`,
  `Papers.arxiv_2511_07964.gaussianInitConc_pos`,
  `Papers.arxiv_2511_07964.abs_eps_mul_gaussianInitQnlQ_lt_gaussianInitQnlC`,
  `Papers.arxiv_2511_07964.gaussianInitQnlQ_eq_zero_of_symmetric`,
  `Papers.arxiv_2511_07964.benchInitV0`, `Papers.arxiv_2511_07964.benchInitXPlus`,
  `Papers.arxiv_2511_07964.benchInitXMinus`, `Papers.arxiv_2511_07964.benchInitYPlus`,
  `Papers.arxiv_2511_07964.benchInitYMinus`, `Papers.arxiv_2511_07964.benchInitSigma`,
  `Papers.arxiv_2511_07964.benchGridCells`.

## Source correspondence

Corresponds to `main_arx.tex` (compiled text):
- Section 3.1 (`lines 248–255`): rectangular region $R = [-L_x/2, L_x/2] \times [-L_y/2, L_y/2]$,
  open computational domain $\Omega$, and circular boundary $\Gamma_{\mathcal{B}}$.
- Section 4 (`lines 584–597`): Gaussian initial concentrations
  $c_\pm^{\mathrm{in}}(x, y, 0)$, QNL initial data $(\mathcal{C}^{\mathrm{in}},
  \mathcal{Q}^{\mathrm{in}})$, and benchmark parameters $v_0 = 10^{-6}$,
  $x_\pm^{\mathrm{in}} = 0.5 \mp 0.1$, $y_\pm^{\mathrm{in}} = 0.2$, $\sigma = 0.05$, $N = 100$.
- Appendix (`\label{sec:app_space_discr}`, `lines 851–860`, `925`): signed distance function
  $\phi(x,y) = \sqrt{(x - x_c)^2 + (y - y_c)^2} - r_{\mathcal{B}}$, Cartesian grid node and cell
  sets $\mathcal{N}, \mathcal{C}$, ghost node stencil $\mathcal{G}$, active/inactive partition
  $\mathcal{A} \sqcup \mathcal{O} = \mathcal{N}$, and snapping criterion $|\phi(P)| < h^2$.

## Formalization Notes

- `main_arx.tex` (Section 3.1 lines 248–254 and Appendix lines 851–853) writes both
  $\Omega = R \setminus \mathcal{B}$ and $\Omega = \{(x, y) : \phi(x, y) < 0\}$ with
  $\phi(x, y) = \sqrt{(x - x_c)^2 + (y - y_c)^2} - r_{\mathcal{B}}$ (which is negative inside
  $\mathcal{B}$ and positive in $R \setminus \overline{\mathcal{B}}$). Here `holeDiskOpens`
  models $\{\phi < 0\} \cap \mathrm{interior}(R)$ and `puncturedBoxOpens` models
  $\{0 < \phi\} \cap \mathrm{interior}(R) = \mathrm{interior}(R) \setminus \overline{\mathcal{B}}$;
  see `README.md#formalization-notes` Item 1.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_07964

open scoped Topology

/-! ### 1. Signed Circle Level Set and Punctured Rectangular Domain -/

/-- Geometric parameters of a circular inclusion $\mathcal{B}$ centered at $(x_c, y_c)$ with
strictly positive radius $r_{\mathcal{B}} > 0$. -/
@[ext]
structure SignedCircleLevelSet where
  /-- Center $x$-coordinate $x_c$. -/
  xC : ℝ
  /-- Center $y$-coordinate $y_c$. -/
  yC : ℝ
  /-- Circle radius $r_{\mathcal{B}} > 0$. -/
  rB : ℝ
  /-- Strict positivity of the radius $r_{\mathcal{B}}$. -/
  hrB : 0 < rB

namespace SignedCircleLevelSet

/-- Signed distance level-set function
$\phi(x, y) = \sqrt{(x - x_c)^2 + (y - y_c)^2} - r_{\mathcal{B}}$. -/
def levelSetPhi (s : SignedCircleLevelSet) (x y : ℝ) : ℝ :=
  Real.sqrt ((x - s.xC) ^ 2 + (y - s.yC) ^ 2) - s.rB

/-- Definitional formula for `SignedCircleLevelSet.levelSetPhi`. -/
theorem levelSetPhi_def (s : SignedCircleLevelSet) (x y : ℝ) :
    s.levelSetPhi x y = Real.sqrt ((x - s.xC) ^ 2 + (y - s.yC) ^ 2) - s.rB :=
  rfl

/-- Lower bound $\phi(x, y) \ge -r_{\mathcal{B}}$ everywhere on $\mathbb{R}^2$. -/
theorem levelSetPhi_ge_neg_rB (s : SignedCircleLevelSet) (x y : ℝ) :
    -s.rB ≤ s.levelSetPhi x y := by
  rw [levelSetPhi_def]
  linarith [Real.sqrt_nonneg ((x - s.xC) ^ 2 + (y - s.yC) ^ 2)]

/-- Value of the signed distance function at the circle center:
$\phi(x_c, y_c) = -r_{\mathcal{B}}$. -/
@[simp, grind =]
theorem levelSetPhi_center (s : SignedCircleLevelSet) :
    s.levelSetPhi s.xC s.yC = -s.rB := by
  rw [levelSetPhi_def]
  simp

/-- Strict negativity $\phi(x_c, y_c) < 0$ at the circle center. -/
theorem levelSetPhi_center_lt_zero (s : SignedCircleLevelSet) :
    s.levelSetPhi s.xC s.yC < 0 := by
  rw [levelSetPhi_center]
  linarith [s.hrB]

/-- Sub-level equivalence $\phi(x, y) < 0 \iff (x - x_c)^2 + (y - y_c)^2 < r_{\mathcal{B}}^2$. -/
theorem levelSetPhi_lt_zero_iff (s : SignedCircleLevelSet) (x y : ℝ) :
    s.levelSetPhi x y < 0 ↔ (x - s.xC) ^ 2 + (y - s.yC) ^ 2 < s.rB ^ 2 := by
  rw [levelSetPhi_def, sub_lt_zero]
  have hd : 0 ≤ (x - s.xC) ^ 2 + (y - s.yC) ^ 2 := by positivity
  constructor
  · intro h
    have hsq : Real.sqrt ((x - s.xC) ^ 2 + (y - s.yC) ^ 2) ^ 2 < s.rB ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg ((x - s.xC) ^ 2 + (y - s.yC) ^ 2), s.hrB]) h
    rwa [Real.sq_sqrt hd] at hsq
  · intro h
    calc
      Real.sqrt ((x - s.xC) ^ 2 + (y - s.yC) ^ 2) < Real.sqrt (s.rB ^ 2) :=
        Real.sqrt_lt_sqrt hd h
      _ = s.rB := Real.sqrt_sq s.hrB.le

/-- Zero-level equivalence $\phi(x, y) = 0 \iff (x - x_c)^2 + (y - y_c)^2 = r_{\mathcal{B}}^2$. -/
theorem levelSetPhi_eq_zero_iff (s : SignedCircleLevelSet) (x y : ℝ) :
    s.levelSetPhi x y = 0 ↔ (x - s.xC) ^ 2 + (y - s.yC) ^ 2 = s.rB ^ 2 := by
  rw [levelSetPhi_def, sub_eq_zero]
  have hd : 0 ≤ (x - s.xC) ^ 2 + (y - s.yC) ^ 2 := by positivity
  constructor
  · intro h
    rw [← Real.sq_sqrt hd, h]
  · intro h
    rw [h, Real.sqrt_sq s.hrB.le]

/-- Super-level equivalence $0 < \phi(x, y) \iff r_{\mathcal{B}}^2 < (x - x_c)^2 + (y - y_c)^2$. -/
theorem levelSetPhi_pos_iff (s : SignedCircleLevelSet) (x y : ℝ) :
    0 < s.levelSetPhi x y ↔ s.rB ^ 2 < (x - s.xC) ^ 2 + (y - s.yC) ^ 2 := by
  rw [levelSetPhi_def, sub_pos]
  have hd : 0 ≤ (x - s.xC) ^ 2 + (y - s.yC) ^ 2 := by positivity
  constructor
  · intro h
    have hsq : s.rB ^ 2 < Real.sqrt ((x - s.xC) ^ 2 + (y - s.yC) ^ 2) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg ((x - s.xC) ^ 2 + (y - s.yC) ^ 2), s.hrB]) h
    rwa [Real.sq_sqrt hd] at hsq
  · intro h
    calc
      s.rB = Real.sqrt (s.rB ^ 2) := (Real.sqrt_sq s.hrB.le).symm
      _ < Real.sqrt ((x - s.xC) ^ 2 + (y - s.yC) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) h

/-- Continuity of $(x, y) \mapsto \phi(x, y)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_levelSetPhi (s : SignedCircleLevelSet) :
    Continuous (fun p : ℝ × ℝ ↦ s.levelSetPhi p.1 p.2) := by
  unfold levelSetPhi
  have h1 : Continuous (fun p : ℝ × ℝ ↦ (p.1 - s.xC) ^ 2) :=
    (continuous_fst.sub continuous_const).pow 2
  have h2 : Continuous (fun p : ℝ × ℝ ↦ (p.2 - s.yC) ^ 2) :=
    (continuous_snd.sub continuous_const).pow 2
  exact ((h1.add h2).sqrt).sub continuous_const

/-- Continuity of $p \mapsto \phi(p_0, p_1)$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_levelSetPhi_euclidean (s : SignedCircleLevelSet) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ s.levelSetPhi (p 0) (p 1)) := by
  have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact s.continuous_levelSetPhi.comp (h0.prodMk h1)

/-- Circular boundary $\Gamma_{\mathcal{B}} = \{(x, y) \in \mathbb{R}^2 : \phi(x, y) = 0\}$. -/
def circleBoundary (s : SignedCircleLevelSet) : Set (ℝ × ℝ) :=
  {p | s.levelSetPhi p.1 p.2 = 0}

/-- Characterization of points on the circular boundary $\Gamma_{\mathcal{B}}$. -/
theorem mem_circleBoundary_iff (s : SignedCircleLevelSet) (p : ℝ × ℝ) :
    p ∈ s.circleBoundary ↔ (p.1 - s.xC) ^ 2 + (p.2 - s.yC) ^ 2 = s.rB ^ 2 :=
  s.levelSetPhi_eq_zero_iff p.1 p.2

end SignedCircleLevelSet

/-- Closed rectangular box $R = [-L_x/2, L_x/2] \times [-L_y/2, L_y/2]$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def rectBox (lx ly : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (-lx / 2 ≤ p 0 ∧ p 0 ≤ lx / 2) ∧ (-ly / 2 ≤ p 1 ∧ p 1 ≤ ly / 2)}

/-- Open rectangular box $(-L_x/2, L_x/2) \times (-L_y/2, L_y/2)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def rectBoxInterior (lx ly : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (-lx / 2 < p 0 ∧ p 0 < lx / 2) ∧ (-ly / 2 < p 1 ∧ p 1 < ly / 2)}

/-- The open rectangular box `rectBoxInterior lx ly` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_rectBoxInterior (lx ly : ℝ) : IsOpen (rectBoxInterior lx ly) := by
  have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hx : IsOpen {p : EuclideanSpace ℝ (Fin 2) | -lx / 2 < p 0 ∧ p 0 < lx / 2} :=
    (isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)
  have hy : IsOpen {p : EuclideanSpace ℝ (Fin 2) | -ly / 2 < p 1 ∧ p 1 < ly / 2} :=
    (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)
  exact hx.inter hy

/-- `rectBoxInterior lx ly` is contained in `rectBox lx ly`. -/
theorem rectBoxInterior_subset_rectBox (lx ly : ℝ) :
    rectBoxInterior lx ly ⊆ rectBox lx ly := by
  intro p ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  exact ⟨⟨hx1.le, hx2.le⟩, ⟨hy1.le, hy2.le⟩⟩

/-- The topological interior of $R = [-L_x/2, L_x/2] \times [-L_y/2, L_y/2]$ equals
$(-L_x/2, L_x/2) \times (-L_y/2, L_y/2)$. -/
theorem interior_rectBox_eq (lx ly : ℝ) :
    interior (rectBox lx ly) = rectBoxInterior lx ly := by
  apply Set.Subset.antisymm
  · intro p hp
    rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨δ, hδ, hball⟩
    have hδ2 : 0 < δ / 2 := half_pos hδ
    have hstep (i : Fin 2) (sgn : ℝ) (hsgn : |sgn| = 1) :
        p + (sgn * (δ / 2)) • PiLp.single (p := 2) i (1 : ℝ) ∈ rectBox lx ly := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        PiLp.norm_single, Real.norm_eq_abs, abs_mul, hsgn, one_mul,
        abs_of_pos hδ2, norm_one, mul_one]
      exact half_lt_self hδ
    have hx_pos := hstep 0 1 (by norm_num)
    have hx_neg := hstep 0 (-1) (by norm_num)
    have hy_pos := hstep 1 1 (by norm_num)
    have hy_neg := hstep 1 (-1) (by norm_num)
    simp only [rectBox, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, zero_ne_one, one_ne_zero,
      ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero] at hx_pos hx_neg hy_pos hy_neg
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · exact interior_maximal (rectBoxInterior_subset_rectBox lx ly) (isOpen_rectBoxInterior lx ly)

namespace SignedCircleLevelSet

/-- Open circular inclusion $\mathcal{B} \cap \mathrm{interior}(R) =
\{(x, y) \in \mathrm{interior}(R) : \phi(x, y) < 0\}$ inside the rectangular box $R$. -/
def holeDiskOpens (s : SignedCircleLevelSet) (lx ly : ℝ) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p ∈ interior (rectBox lx ly) ∧ s.levelSetPhi (p 0) (p 1) < 0}
  is_open' :=
    isOpen_interior.inter (isOpen_lt s.continuous_levelSetPhi_euclidean continuous_const)

/-- Membership characterization for `SignedCircleLevelSet.holeDiskOpens`. -/
theorem mem_holeDiskOpens_iff (s : SignedCircleLevelSet) (lx ly : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ s.holeDiskOpens lx ly ↔
      p ∈ interior (rectBox lx ly) ∧ s.levelSetPhi (p 0) (p 1) < 0 :=
  Iff.rfl

/-- Explicit coordinate characterization of `holeDiskOpens`. -/
theorem mem_holeDiskOpens_iff_coords (s : SignedCircleLevelSet) (lx ly : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ s.holeDiskOpens lx ly ↔
      ((-lx / 2 < p 0 ∧ p 0 < lx / 2) ∧ (-ly / 2 < p 1 ∧ p 1 < ly / 2)) ∧
        (p 0 - s.xC) ^ 2 + (p 1 - s.yC) ^ 2 < s.rB ^ 2 := by
  rw [mem_holeDiskOpens_iff, interior_rectBox_eq, s.levelSetPhi_lt_zero_iff]
  rfl

/-- Open punctured rectangular fluid domain
$\Omega = \mathrm{interior}(R) \setminus \overline{\mathcal{B}} =
\{(x, y) \in \mathrm{interior}(R) : 0 < \phi(x, y)\}$ in `EuclideanSpace ℝ (Fin 2)`. -/
def puncturedBoxOpens (s : SignedCircleLevelSet) (lx ly : ℝ) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p ∈ interior (rectBox lx ly) ∧ 0 < s.levelSetPhi (p 0) (p 1)}
  is_open' :=
    isOpen_interior.inter (isOpen_lt continuous_const s.continuous_levelSetPhi_euclidean)

/-- Membership characterization for `SignedCircleLevelSet.puncturedBoxOpens`. -/
theorem mem_puncturedBoxOpens_iff (s : SignedCircleLevelSet) (lx ly : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ s.puncturedBoxOpens lx ly ↔
      p ∈ interior (rectBox lx ly) ∧ 0 < s.levelSetPhi (p 0) (p 1) :=
  Iff.rfl

/-- Explicit coordinate characterization of `puncturedBoxOpens`. -/
theorem mem_puncturedBoxOpens_iff_coords (s : SignedCircleLevelSet) (lx ly : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ s.puncturedBoxOpens lx ly ↔
      ((-lx / 2 < p 0 ∧ p 0 < lx / 2) ∧ (-ly / 2 < p 1 ∧ p 1 < ly / 2)) ∧
        s.rB ^ 2 < (p 0 - s.xC) ^ 2 + (p 1 - s.yC) ^ 2 := by
  rw [mem_puncturedBoxOpens_iff, interior_rectBox_eq, s.levelSetPhi_pos_iff]
  rfl

/-- Outer region $\Omega_c = R \setminus \Omega$ inside the rectangular box $R$ (comprising the
closed circular obstacle $\overline{\mathcal{B}} \cap R$ together with $\partial R$). -/
def outerRegion (s : SignedCircleLevelSet) (lx ly : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  rectBox lx ly \ (s.puncturedBoxOpens lx ly : Set (EuclideanSpace ℝ (Fin 2)))

/-- Membership characterization for `SignedCircleLevelSet.outerRegion`. -/
theorem mem_outerRegion_iff (s : SignedCircleLevelSet) (lx ly : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ s.outerRegion lx ly ↔
      p ∈ rectBox lx ly ∧ p ∉ s.puncturedBoxOpens lx ly :=
  Iff.rfl

/-- The open circular hole `holeDiskOpens` is contained in `outerRegion`. -/
theorem holeDisk_subset_outerRegion (s : SignedCircleLevelSet) (lx ly : ℝ) :
    (s.holeDiskOpens lx ly : Set (EuclideanSpace ℝ (Fin 2))) ⊆ s.outerRegion lx ly := by
  intro p hp
  refine ⟨interior_subset hp.1, ?_⟩
  intro hmem
  linarith [hp.2, hmem.2]

/-- Disjointness of $\Omega$ and $\Omega_c = R \setminus \Omega$. -/
theorem disjoint_puncturedBox_outerRegion (s : SignedCircleLevelSet) (lx ly : ℝ) :
    Disjoint (s.puncturedBoxOpens lx ly : Set (EuclideanSpace ℝ (Fin 2)))
      (s.outerRegion lx ly) :=
  disjoint_sdiff_self_right

/-- Partition $R = \Omega \cup (R \setminus \Omega)$ of the rectangular box. -/
theorem puncturedBox_union_outerRegion (s : SignedCircleLevelSet) (lx ly : ℝ) :
    (s.puncturedBoxOpens lx ly : Set (EuclideanSpace ℝ (Fin 2))) ∪ s.outerRegion lx ly =
      rectBox lx ly := by
  apply Set.union_sdiff_cancel
  intro p hp
  exact interior_subset hp.1

end SignedCircleLevelSet

/-! ### 2. Ghost-FEM Cartesian Grid and Node Classification -/

/-- Cartesian grid node index set $\mathcal{N} = \{0, \dots, N\} \times \{0, \dots, N\}$. -/
abbrev GridNode (N : ℕ) := Fin (N + 1) × Fin (N + 1)

/-- Cartesian grid cell index set $\mathcal{C} = \{0, \dots, N - 1\} \times \{0, \dots, N - 1\}$. -/
abbrev GridCell (N : ℕ) := Fin N × Fin N

/-- Cardinality $\#\mathcal{N} = (N + 1)^2$ of the grid node index set. -/
theorem card_gridNode (N : ℕ) : Fintype.card (GridNode N) = (N + 1) ^ 2 := by
  simp [sq]

/-- Cardinality $\#\mathcal{C} = N^2$ of the grid cell index set. -/
theorem card_gridCell (N : ℕ) : Fintype.card (GridCell N) = N ^ 2 := by
  simp [sq]

/-- Physical coordinates $(x_{\min} + i h, y_{\min} + j h)$ of a Cartesian grid node $(i, j)$. -/
def gridPoint (xMin yMin h : ℝ) {N : ℕ} (p : GridNode N) : ℝ × ℝ :=
  (xMin + p.1.1 * h, yMin + p.2.1 * h)

/-- Definitional formula for `gridPoint`. -/
theorem gridPoint_def (xMin yMin h : ℝ) {N : ℕ} (p : GridNode N) :
    gridPoint xMin yMin h p = (xMin + p.1.1 * h, yMin + p.2.1 * h) :=
  rfl

/-- Eight-neighbor stencil adjacency $|p_1 - q_1| \le 1 \wedge |p_2 - q_2| \le 1$ on the
Cartesian grid. -/
def isEightNeighbor {N : ℕ} (p q : GridNode N) : Prop :=
  |(p.1.1 : ℤ) - (q.1.1 : ℤ)| ≤ 1 ∧ |(p.2.1 : ℤ) - (q.2.1 : ℤ)| ≤ 1

/-- Symmetry of the 8-neighbor relation. -/
theorem isEightNeighbor_comm {N : ℕ} (p q : GridNode N) :
    isEightNeighbor p q ↔ isEightNeighbor q p := by
  simp only [isEightNeighbor, abs_sub_comm]

/-- Complement $\mathcal{N} \setminus \mathcal{I}$ of a finite set of internal grid nodes. -/
def outerOf {N : ℕ} (internal : Finset (GridNode N)) : Finset (GridNode N) :=
  Finset.univ \ internal

/-- Ghost nodes $\mathcal{G}(\mathcal{I})$: outer nodes in $\mathcal{N} \setminus \mathcal{I}$
adjacent to at least one internal node in $\mathcal{I}$ under the 8-neighbor stencil. -/
def ghostOf {N : ℕ} (internal : Finset (GridNode N)) : Finset (GridNode N) := by
  classical
  exact (outerOf internal).filter (fun p ↦ ∃ q ∈ internal, isEightNeighbor p q)

/-- Active nodes $\mathcal{A}(\mathcal{I}) = \mathcal{I} \cup \mathcal{G}(\mathcal{I})$. -/
def activeOf {N : ℕ} (internal : Finset (GridNode N)) : Finset (GridNode N) :=
  internal ∪ ghostOf internal

/-- Inactive nodes $\mathcal{O}(\mathcal{I}) = \mathcal{N} \setminus \mathcal{A}(\mathcal{I})$. -/
def inactiveOf {N : ℕ} (internal : Finset (GridNode N)) : Finset (GridNode N) :=
  Finset.univ \ activeOf internal

/-- Disjointness of $\mathcal{I}$ and $\mathcal{G}(\mathcal{I})$. -/
theorem disjoint_internal_ghostOf {N : ℕ} (internal : Finset (GridNode N)) :
    Disjoint internal (ghostOf internal) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hghost
  have hpOuter : p ∈ outerOf internal := (Finset.mem_filter.mp hghost).1
  exact (Finset.mem_sdiff.mp hpOuter).2 hp

/-- Any ghost node $p \in \mathcal{G}(\mathcal{I})$ has a distinct 8-neighbor
$q \in \mathcal{I}$ with $q \neq p$. -/
theorem exists_eightNeighbor_ne_of_mem_ghostOf {N : ℕ} {internal : Finset (GridNode N)}
    {p : GridNode N} (hp : p ∈ ghostOf internal) :
    ∃ q ∈ internal, q ≠ p ∧ isEightNeighbor p q := by
  classical
  rcases Finset.mem_filter.mp hp with ⟨hpOuter, q, hqInt, hadj⟩
  refine ⟨q, hqInt, ?_, hadj⟩
  rintro rfl
  exact (Finset.mem_sdiff.mp hpOuter).2 hqInt

/-- Disjointness of $\mathcal{A}(\mathcal{I})$ and $\mathcal{O}(\mathcal{I})$. -/
theorem disjoint_activeOf_inactiveOf {N : ℕ} (internal : Finset (GridNode N)) :
    Disjoint (activeOf internal) (inactiveOf internal) :=
  Finset.disjoint_sdiff

/-- Exact cover $\mathcal{A}(\mathcal{I}) \cup \mathcal{O}(\mathcal{I}) = \mathcal{N}$. -/
theorem activeOf_union_inactiveOf {N : ℕ} (internal : Finset (GridNode N)) :
    activeOf internal ∪ inactiveOf internal = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

namespace SignedCircleLevelSet

/-- Internal grid nodes $\mathcal{I} = \{p \in \mathcal{N} : 0 < \phi(p)\}$ lying strictly inside
the punctured fluid domain $\Omega = R \setminus \overline{\mathcal{B}}$. -/
def internalNodes (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ) :
    Finset (GridNode N) :=
  Finset.univ.filter (fun p ↦
    0 < s.levelSetPhi (gridPoint xMin yMin h p).1 (gridPoint xMin yMin h p).2)

/-- Outer grid nodes $\mathcal{N} \setminus \mathcal{I} = \{p \in \mathcal{N} : \phi(p) \le 0\}$
lying inside the closed circular obstacle $\overline{\mathcal{B}}$. -/
def outerNodes (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ) :
    Finset (GridNode N) :=
  outerOf (s.internalNodes xMin yMin h N)

/-- Ghost grid nodes $\mathcal{G} = \{p \in \mathcal{N} \setminus \mathcal{I} :
\exists q \in \mathcal{I},\ |p_1 - q_1| \le 1 \wedge |p_2 - q_2| \le 1\}$. -/
def ghostNodes (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ) :
    Finset (GridNode N) :=
  ghostOf (s.internalNodes xMin yMin h N)

/-- Active grid nodes $\mathcal{A} = \mathcal{I} \cup \mathcal{G}$. -/
def activeNodes (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ) :
    Finset (GridNode N) :=
  activeOf (s.internalNodes xMin yMin h N)

/-- Inactive grid nodes $\mathcal{O} = \mathcal{N} \setminus \mathcal{A}$. -/
def inactiveNodes (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ) :
    Finset (GridNode N) :=
  inactiveOf (s.internalNodes xMin yMin h N)

/-- Membership characterization for `SignedCircleLevelSet.internalNodes`. -/
theorem mem_internalNodes_iff (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ)
    (p : GridNode N) :
    p ∈ s.internalNodes xMin yMin h N ↔
      0 < s.levelSetPhi (gridPoint xMin yMin h p).1 (gridPoint xMin yMin h p).2 := by
  simp [internalNodes]

/-- Membership characterization for `SignedCircleLevelSet.outerNodes`. -/
theorem mem_outerNodes_iff (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ)
    (p : GridNode N) :
    p ∈ s.outerNodes xMin yMin h N ↔
      s.levelSetPhi (gridPoint xMin yMin h p).1 (gridPoint xMin yMin h p).2 ≤ 0 := by
  simp [outerNodes, outerOf, internalNodes]

/-- Disjointness of internal and ghost nodes: $\mathcal{I} \cap \mathcal{G} = \emptyset$. -/
theorem disjoint_internalNodes_ghostNodes (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ) :
    Disjoint (s.internalNodes xMin yMin h N) (s.ghostNodes xMin yMin h N) :=
  disjoint_internal_ghostOf _

/-- Disjointness of active and inactive nodes: $\mathcal{A} \cap \mathcal{O} = \emptyset$. -/
theorem disjoint_activeNodes_inactiveNodes (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ) :
    Disjoint (s.activeNodes xMin yMin h N) (s.inactiveNodes xMin yMin h N) :=
  disjoint_activeOf_inactiveOf _

/-- Exact partition $\mathcal{A} \cup \mathcal{O} = \mathcal{N}$ of grid nodes into active and
inactive nodes. -/
theorem activeNodes_union_inactiveNodes (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ) :
    s.activeNodes xMin yMin h N ∪ s.inactiveNodes xMin yMin h N = Finset.univ :=
  activeOf_union_inactiveOf _

/-- Snapped internal nodes obtained by reclassifying internal fluid nodes with
$|\phi(x_p, y_p)| < h^2$ from internal to outer/ghost. -/
def snappedInternalNodes (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ) :
    Finset (GridNode N) :=
  (s.internalNodes xMin yMin h N).filter (fun p ↦
    ¬(|s.levelSetPhi (gridPoint xMin yMin h p).1 (gridPoint xMin yMin h p).2| < h ^ 2))

/-- Snapped outer nodes $\mathcal{N} \setminus \mathcal{I}_{\mathrm{snap}}$. -/
def snappedOuterNodes (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ) :
    Finset (GridNode N) :=
  outerOf (s.snappedInternalNodes xMin yMin h N)

/-- Snapped ghost nodes $\mathcal{G}(\mathcal{I}_{\mathrm{snap}})$. -/
def snappedGhostNodes (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ) :
    Finset (GridNode N) :=
  ghostOf (s.snappedInternalNodes xMin yMin h N)

/-- Snapped active nodes $\mathcal{A}_{\mathrm{snap}} = \mathcal{I}_{\mathrm{snap}} \cup
\mathcal{G}(\mathcal{I}_{\mathrm{snap}})$. -/
def snappedActiveNodes (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ) :
    Finset (GridNode N) :=
  activeOf (s.snappedInternalNodes xMin yMin h N)

/-- Snapped inactive nodes $\mathcal{O}_{\mathrm{snap}} = \mathcal{N} \setminus
\mathcal{A}_{\mathrm{snap}}$. -/
def snappedInactiveNodes (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ) :
    Finset (GridNode N) :=
  inactiveOf (s.snappedInternalNodes xMin yMin h N)

/-- Membership characterization for `SignedCircleLevelSet.snappedInternalNodes`:
$p \in \mathcal{I}_{\mathrm{snap}} \iff h^2 \le \phi(x_p, y_p)$ when $h \neq 0$. -/
theorem mem_snappedInternalNodes_iff (s : SignedCircleLevelSet) (xMin yMin : ℝ) {h : ℝ}
    (hh : h ≠ 0) (N : ℕ) (p : GridNode N) :
    p ∈ s.snappedInternalNodes xMin yMin h N ↔
      h ^ 2 ≤ s.levelSetPhi (gridPoint xMin yMin h p).1 (gridPoint xMin yMin h p).2 := by
  simp only [snappedInternalNodes, internalNodes, Finset.mem_filter, Finset.mem_univ, true_and,
    not_lt, le_abs]
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  constructor
  · rintro ⟨hlt, hge | hle⟩ <;> linarith
  · intro hge
    exact ⟨by linarith, Or.inl hge⟩

/-- Snapping shrinks the internal node set: $\mathcal{I}_{\mathrm{snap}} \subseteq \mathcal{I}$. -/
theorem snappedInternalNodes_subset_internalNodes (s : SignedCircleLevelSet) (xMin yMin h : ℝ)
    (N : ℕ) :
    s.snappedInternalNodes xMin yMin h N ⊆ s.internalNodes xMin yMin h N :=
  Finset.filter_subset _ _

/-- Any node with $|\phi(x_p, y_p)| < h^2$ belongs to the snapped outer node set. -/
theorem mem_snappedOuterNodes_of_abs_lt_sq (s : SignedCircleLevelSet) (xMin yMin h : ℝ) (N : ℕ)
    {p : GridNode N}
    (hp : |s.levelSetPhi (gridPoint xMin yMin h p).1 (gridPoint xMin yMin h p).2| < h ^ 2) :
    p ∈ s.snappedOuterNodes xMin yMin h N := by
  simp only [snappedOuterNodes, outerOf, Finset.mem_sdiff, Finset.mem_univ, true_and,
    snappedInternalNodes, Finset.mem_filter, not_and, not_not]
  intro _
  exact hp

/-- Disjointness of snapped internal and snapped ghost nodes. -/
theorem disjoint_snappedInternalNodes_snappedGhostNodes (s : SignedCircleLevelSet)
    (xMin yMin h : ℝ) (N : ℕ) :
    Disjoint (s.snappedInternalNodes xMin yMin h N) (s.snappedGhostNodes xMin yMin h N) :=
  disjoint_internal_ghostOf _

/-- Disjointness of snapped active and snapped inactive nodes. -/
theorem disjoint_snappedActiveNodes_snappedInactiveNodes (s : SignedCircleLevelSet)
    (xMin yMin h : ℝ) (N : ℕ) :
    Disjoint (s.snappedActiveNodes xMin yMin h N) (s.snappedInactiveNodes xMin yMin h N) :=
  disjoint_activeOf_inactiveOf _

/-- Exact partition $\mathcal{A}_{\mathrm{snap}} \cup \mathcal{O}_{\mathrm{snap}} = \mathcal{N}$
after snapping. -/
theorem snappedActiveNodes_union_snappedInactiveNodes (s : SignedCircleLevelSet)
    (xMin yMin h : ℝ) (N : ℕ) :
    s.snappedActiveNodes xMin yMin h N ∪ s.snappedInactiveNodes xMin yMin h N = Finset.univ :=
  activeOf_union_inactiveOf _

end SignedCircleLevelSet

/-! ### 3. Two-Dimensional Gaussian Initial Conditions and Section 4 Benchmark Data -/

/-- Two-dimensional Gaussian initial concentration
$c^{\mathrm{in}}(x, y) = \frac{v_0}{2 \sigma^2}
\exp\!\left(-\frac{(x - x^{\mathrm{in}})^2 + (y - y^{\mathrm{in}})^2}{2 \sigma^2}\right)$. -/
def gaussianInitConc (v0 sigma xIn yIn x y : ℝ) : ℝ :=
  (v0 / (2 * sigma ^ 2)) *
    Real.exp (-(((x - xIn) ^ 2 + (y - yIn) ^ 2) / (2 * sigma ^ 2)))

/-- Definitional formula for `gaussianInitConc`. -/
theorem gaussianInitConc_def (v0 sigma xIn yIn x y : ℝ) :
    gaussianInitConc v0 sigma xIn yIn x y =
      (v0 / (2 * sigma ^ 2)) *
        Real.exp (-(((x - xIn) ^ 2 + (y - yIn) ^ 2) / (2 * sigma ^ 2))) :=
  rfl

/-- Initial total scaled concentration $\mathcal{C}^{\mathrm{in}}(x, y) =
c_+^{\mathrm{in}}(x, y) / m_+ + c_-^{\mathrm{in}}(x, y) / m_-$. -/
def gaussianInitQnlC (c : AdimPnpCoeff) (v0 sigma xPlusIn yPlusIn xMinusIn yMinusIn x y : ℝ) : ℝ :=
  c.toQnlC (gaussianInitConc v0 sigma xPlusIn yPlusIn x y)
    (gaussianInitConc v0 sigma xMinusIn yMinusIn x y)

/-- Definitional formula for `gaussianInitQnlC`. -/
theorem gaussianInitQnlC_def (c : AdimPnpCoeff)
    (v0 sigma xPlusIn yPlusIn xMinusIn yMinusIn x y : ℝ) :
    gaussianInitQnlC c v0 sigma xPlusIn yPlusIn xMinusIn yMinusIn x y =
      c.toQnlC (gaussianInitConc v0 sigma xPlusIn yPlusIn x y)
        (gaussianInitConc v0 sigma xMinusIn yMinusIn x y) :=
  rfl

/-- Initial scaled charge density $\mathcal{Q}^{\mathrm{in}}(x, y) =
\varepsilon^{-1} (c_+^{\mathrm{in}}(x, y) / m_+ - c_-^{\mathrm{in}}(x, y) / m_-)$. -/
def gaussianInitQnlQ (c : AdimPnpCoeff) (v0 sigma xPlusIn yPlusIn xMinusIn yMinusIn x y : ℝ) : ℝ :=
  c.toQnlQ (gaussianInitConc v0 sigma xPlusIn yPlusIn x y)
    (gaussianInitConc v0 sigma xMinusIn yMinusIn x y)

/-- Definitional formula for `gaussianInitQnlQ`. -/
theorem gaussianInitQnlQ_def (c : AdimPnpCoeff)
    (v0 sigma xPlusIn yPlusIn xMinusIn yMinusIn x y : ℝ) :
    gaussianInitQnlQ c v0 sigma xPlusIn yPlusIn xMinusIn yMinusIn x y =
      c.toQnlQ (gaussianInitConc v0 sigma xPlusIn yPlusIn x y)
        (gaussianInitConc v0 sigma xMinusIn yMinusIn x y) :=
  rfl

/-- Strict positivity $0 < c^{\mathrm{in}}(x, y)$ of the Gaussian initial concentration whenever
$v_0 > 0$ and $\sigma > 0$. -/
theorem gaussianInitConc_pos {v0 sigma : ℝ} (hv0 : 0 < v0) (hsigma : 0 < sigma)
    (xIn yIn x y : ℝ) :
    0 < gaussianInitConc v0 sigma xIn yIn x y := by
  rw [gaussianInitConc_def]
  exact mul_pos (div_pos hv0 (by positivity)) (Real.exp_pos _)

/-- Peak value $c^{\mathrm{in}}(x^{\mathrm{in}}, y^{\mathrm{in}}) = v_0 / (2 \sigma^2)$ at the
Gaussian center. -/
@[simp, grind =]
theorem gaussianInitConc_self (v0 sigma xIn yIn : ℝ) :
    gaussianInitConc v0 sigma xIn yIn xIn yIn = v0 / (2 * sigma ^ 2) := by
  rw [gaussianInitConc_def]
  simp

/-- Global upper bound $c^{\mathrm{in}}(x, y) \le v_0 / (2 \sigma^2)$ for $v_0 \ge 0$. -/
theorem gaussianInitConc_le_peak {v0 : ℝ} (hv0 : 0 ≤ v0) (sigma xIn yIn x y : ℝ) :
    gaussianInitConc v0 sigma xIn yIn x y ≤ v0 / (2 * sigma ^ 2) := by
  rw [gaussianInitConc_def]
  have hamp : 0 ≤ v0 / (2 * sigma ^ 2) := div_nonneg hv0 (by positivity)
  have hexp : Real.exp (-(((x - xIn) ^ 2 + (y - yIn) ^ 2) / (2 * sigma ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff, Right.neg_nonpos_iff]
    positivity
  exact mul_le_of_le_one_right hamp hexp

/-- Strict positivity $0 < \mathcal{C}^{\mathrm{in}}(x, y)$ of the initial total concentration. -/
theorem gaussianInitQnlC_pos (c : AdimPnpCoeff) {v0 sigma : ℝ} (hv0 : 0 < v0) (hsigma : 0 < sigma)
    (xPlusIn yPlusIn xMinusIn yMinusIn x y : ℝ) :
    0 < gaussianInitQnlC c v0 sigma xPlusIn yPlusIn xMinusIn yMinusIn x y :=
  c.toQnlC_pos (gaussianInitConc_pos hv0 hsigma xPlusIn yPlusIn x y)
    (gaussianInitConc_pos hv0 hsigma xMinusIn yMinusIn x y)

/-- Strict charge-balance bound $|\varepsilon \mathcal{Q}^{\mathrm{in}}(x, y)| <
\mathcal{C}^{\mathrm{in}}(x, y)$ for strictly positive Gaussian initial concentrations. -/
theorem abs_eps_mul_gaussianInitQnlQ_lt_gaussianInitQnlC (c : AdimPnpCoeff)
    {v0 sigma : ℝ} (hv0 : 0 < v0) (hsigma : 0 < sigma)
    (xPlusIn yPlusIn xMinusIn yMinusIn x y : ℝ) :
    |c.eps * gaussianInitQnlQ c v0 sigma xPlusIn yPlusIn xMinusIn yMinusIn x y| <
      gaussianInitQnlC c v0 sigma xPlusIn yPlusIn xMinusIn yMinusIn x y :=
  c.abs_eps_mul_toQnlQ_lt_toQnlC (gaussianInitConc_pos hv0 hsigma xPlusIn yPlusIn x y)
    (gaussianInitConc_pos hv0 hsigma xMinusIn yMinusIn x y)

/-- Exact initial quasi-neutrality $\mathcal{Q}^{\mathrm{in}}(x, y) = 0$ when the two Gaussian
peaks coincide ($x_+^{\mathrm{in}} = x_-^{\mathrm{in}}$, $y_+^{\mathrm{in}} = y_-^{\mathrm{in}}$)
and the molar mass factors are equal ($m_+ = m_-$). -/
theorem gaussianInitQnlQ_eq_zero_of_symmetric (c : AdimPnpCoeff)
    (v0 sigma xPlusIn yPlusIn xMinusIn yMinusIn x y : ℝ)
    (hx : xPlusIn = xMinusIn) (hy : yPlusIn = yMinusIn) (hm : c.mPlus = c.mMinus) :
    gaussianInitQnlQ c v0 sigma xPlusIn yPlusIn xMinusIn yMinusIn x y = 0 := by
  rw [gaussianInitQnlQ_def, AdimPnpCoeff.toQnlQ_def, hx, hy, hm]
  ring

/-- Section 4 benchmark total volume per unit surface $v_0 = 10^{-6}$. -/
def benchInitV0 : ℝ :=
  10 ^ (-6 : ℤ)

/-- Section 4 benchmark initial cation center $x_+^{\mathrm{in}} = 0.5 - 0.1$. -/
def benchInitXPlus : ℝ :=
  (1 / 2 : ℝ) - (1 / 10 : ℝ)

/-- Section 4 benchmark initial anion center $x_-^{\mathrm{in}} = 0.5 + 0.1$. -/
def benchInitXMinus : ℝ :=
  (1 / 2 : ℝ) + (1 / 10 : ℝ)

/-- Section 4 benchmark initial cation $y$-center $y_+^{\mathrm{in}} = 0.2$. -/
def benchInitYPlus : ℝ :=
  1 / 5

/-- Section 4 benchmark initial anion $y$-center $y_-^{\mathrm{in}} = 0.2$. -/
def benchInitYMinus : ℝ :=
  1 / 5

/-- Section 4 benchmark Gaussian width $\sigma = 0.05$. -/
def benchInitSigma : ℝ :=
  1 / 20

/-- Section 4 benchmark spatial cell count $N = 100$. -/
def benchGridCells : ℕ :=
  100

/-- Strict positivity of `benchInitV0`. -/
theorem benchInitV0_pos : 0 < benchInitV0 := by
  rw [benchInitV0]
  positivity

/-- Strict positivity of `benchInitSigma`. -/
theorem benchInitSigma_pos : 0 < benchInitSigma := by
  rw [benchInitSigma]
  norm_num

/-- Rational value $x_+^{\mathrm{in}} = 2 / 5$ of the Section 4 cation peak center. -/
theorem benchInitXPlus_eq : benchInitXPlus = 2 / 5 := by
  rw [benchInitXPlus]
  norm_num

/-- Rational value $x_-^{\mathrm{in}} = 3 / 5$ of the Section 4 anion peak center. -/
theorem benchInitXMinus_eq : benchInitXMinus = 3 / 5 := by
  rw [benchInitXMinus]
  norm_num

/-- Strict positivity of the Section 4 benchmark cation initial concentration everywhere. -/
theorem benchGaussianInitPlus_pos (x y : ℝ) :
    0 < gaussianInitConc benchInitV0 benchInitSigma benchInitXPlus benchInitYPlus x y :=
  gaussianInitConc_pos benchInitV0_pos benchInitSigma_pos benchInitXPlus benchInitYPlus x y

/-- Strict positivity of the Section 4 benchmark anion initial concentration everywhere. -/
theorem benchGaussianInitMinus_pos (x y : ℝ) :
    0 < gaussianInitConc benchInitV0 benchInitSigma benchInitXMinus benchInitYMinus x y :=
  gaussianInitConc_pos benchInitV0_pos benchInitSigma_pos benchInitXMinus benchInitYMinus x y

/-- Strict charge-balance bound $|\varepsilon \mathcal{Q}^{\mathrm{in}}(x, y)| <
\mathcal{C}^{\mathrm{in}}(x, y)$ instantiated on the Table 1 and Section 4 benchmark
parameters. -/
theorem bench_abs_eps_mul_gaussianInitQnlQ_lt_gaussianInitQnlC (eps : ℝ) (heps : 0 < eps)
    (x y : ℝ) :
    |eps * gaussianInitQnlQ (tableOneCoeff eps heps) benchInitV0 benchInitSigma
        benchInitXPlus benchInitYPlus benchInitXMinus benchInitYMinus x y| <
      gaussianInitQnlC (tableOneCoeff eps heps) benchInitV0 benchInitSigma
        benchInitXPlus benchInitYPlus benchInitXMinus benchInitYMinus x y := by
  simpa using abs_eps_mul_gaussianInitQnlQ_lt_gaussianInitQnlC (tableOneCoeff eps heps)
    benchInitV0_pos benchInitSigma_pos benchInitXPlus benchInitYPlus
    benchInitXMinus benchInitYMinus x y

/-- Concrete circular gas-bubble inclusion $\mathcal{B}$ centered at $(0, 0)$ of radius
$r_{\mathcal{B}} = 1/4$ inside the unit square $R = [-1/2, 1/2]^2$. -/
def benchBubbleCircle : SignedCircleLevelSet where
  xC := 0
  yC := 0
  rB := 1 / 4
  hrB := by norm_num

/-- The fluid point $(1/3, 0)$ lies outside the circular inclusion of radius $r_{\mathcal{B}} = 1/4$
inside $(-1/2, 1/2)^2$, hence belongs to `benchBubbleCircle.puncturedBoxOpens 1 1`. -/
theorem fluidPoint_mem_benchPuncturedBox :
    WithLp.toLp 2 (![1 / 3, 0] : Fin 2 → ℝ) ∈ benchBubbleCircle.puncturedBoxOpens 1 1 := by
  rw [benchBubbleCircle.mem_puncturedBoxOpens_iff_coords]
  simp only [benchBubbleCircle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- The inclusion center $(0, 0)$ satisfies $\phi(0, 0) = -1/4 < 0$ and therefore does not belong
to the punctured fluid domain `benchBubbleCircle.puncturedBoxOpens 1 1`. -/
theorem zero_not_mem_benchPuncturedBox :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ benchBubbleCircle.puncturedBoxOpens 1 1 := by
  rw [benchBubbleCircle.mem_puncturedBoxOpens_iff_coords]
  simp only [benchBubbleCircle, PiLp.zero_apply]
  norm_num

/-- The inclusion center $(0, 0)$ belongs to the outer region
`benchBubbleCircle.outerRegion 1 1`. -/
theorem zero_mem_benchOuterRegion :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ benchBubbleCircle.outerRegion 1 1 := by
  refine ⟨?_, zero_not_mem_benchPuncturedBox⟩
  simp only [rectBox, Set.mem_ofPred_eq, PiLp.zero_apply]
  norm_num

/-- The inclusion center $(0, 0)$ belongs to the open sublevel disk
`benchBubbleCircle.holeDiskOpens 1 1` ($\{(x, y) \in \mathrm{interior}(R) : \phi(x, y) < 0\}$). -/
theorem zero_mem_benchHoleDisk :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ benchBubbleCircle.holeDiskOpens 1 1 := by
  rw [benchBubbleCircle.mem_holeDiskOpens_iff_coords]
  simp only [benchBubbleCircle, PiLp.zero_apply]
  norm_num

end Papers.arxiv_2511_07964
