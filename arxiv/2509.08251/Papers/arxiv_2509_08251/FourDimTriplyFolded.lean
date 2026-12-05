module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jizhou Li, Keisuke Fujioka, Akira Shudo,
   "Paperfolding Structures as Templates for Horseshoes in Multidimensional Hénon Maps",
   arXiv:2509.08251 (v1), https://arxiv.org/abs/2509.08251. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08251.HenonMaps
public import Papers.arxiv_2509_08251.TopologicalHorseshoe

/-!
# Four-Dimensional Triply Folded Hénon Horseshoe

This module formalizes the four-dimensional hypercube splitting, the analytic horizontal-disk
image equations, the three-tier parabola hierarchy ($\Gamma_z$, $\Lambda_z^{\pm}$,
$\Theta_z^{\pm\pm}$) in the two-dimensional $(z, w)$-slice $\Sigma^2(x, y)$ together with their
strict eight-parabola ordering and envelope identities, the eight-slice horseshoe theorem, and the
eight-shift topological semi-conjugacy for the triply folded four-dimensional Hénon map
$f_{\mathrm{IV}}$ from Jizhou Li, Keisuke Fujioka, and Akira Shudo, *Paperfolding Structures as
Templates for Horseshoes in Multidimensional Hénon Maps* (`arXiv:2509.08251v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2509_08251.split4_3_1_image_hypercube`: identification of $[-r, r]^4$ with the
  product hypercylinder $[-r, r]^3 \times [-r, r]^1$ under `split4_3_1`.
* `Papers.arxiv_2509_08251.henonMapIV_image_horizontalDisk`,
  `Papers.arxiv_2509_08251.henonMapIV_image_horizontalDisk_inter_hypercube`: exact polynomial
  equations characterizing $f_{\mathrm{IV}}(d(v))$ and $f_{\mathrm{IV}}(d(v)) \cap [-r, r]^4$.
* `Papers.arxiv_2509_08251.gammaZ`, `Papers.arxiv_2509_08251.lambdaZPos`,
  `Papers.arxiv_2509_08251.lambdaZNeg`, `Papers.arxiv_2509_08251.thetaZPP`,
  `Papers.arxiv_2509_08251.thetaZPM`, `Papers.arxiv_2509_08251.thetaZMP`,
  `Papers.arxiv_2509_08251.thetaZMM`: nested parabola families in $\Sigma^2(x, y)$ and their
  slicewise and uniform extremal curves.
* `Papers.arxiv_2509_08251.thetaZ_eight_parabola_ordering`,
  `Papers.arxiv_2509_08251.thetaZ_band_bounds`: strict left-to-right ordering of the eight
  extremal $\Theta_z$ parabolas and their containment within the $\Lambda_z^{\pm}$ and $\Gamma_z$
  bands.
* `Papers.arxiv_2509_08251.henonMapIV_hasDisjointHorizontalSlices`,
  `Papers.arxiv_2509_08251.henonMapIV_disjoint_horizontalSlabs`,
  `Papers.arxiv_2509_08251.henonMapIV_semiconj_eightShift`: eight-slice horizontal crossing
  theorem, eight-slab decomposition of $f_{\mathrm{IV}}(a, a, a)([-r, r]^4) \cap [-r, r]^4$,
  and eight-shift topological semi-conjugacy for $f_{\mathrm{IV}}(a, a, a)$ whenever
  $a > 5 + 2\sqrt{5}$.

## Source correspondence

* Triply folded 4D Hénon map $f_{\mathrm{IV}}$, analytic image characterizations, nested parabola
  families $\Gamma_z$, $\Lambda_z^{\pm}$, $\Theta_z^{\pm\pm}$, strict eight-parabola ordering,
  eight-slice crossing theorem, and eight-shift semi-conjugacy remark (`\label{f IV}`,
  `\label{eq:Gamma z in terms of w s f_V}`–
  `\label{eq:Theta z final bounds 4}`): `Paperfolding.tex:1333-1747`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_08251

open Function Set

/-! ### Four-Dimensional Hypercube Splitting and Analytic Disk Images -/

/-- Under `split4_3_1`, the hypercube $[-r, r]^4$ corresponds to the hypercylinder
$[-r, r]^3 \times [-r, r]^1$. -/
theorem split4_3_1_image_hypercube (r : ℝ) :
    split4_3_1 '' hypercube 4 r = hypercylinder (hypercube 3 r) (hypercube 1 r) := by
  ext ⟨u, v⟩
  simp only [mem_image, mem_hypercube_iff, mem_hypercylinder_iff]
  constructor
  · rintro ⟨p, hp, hsplit⟩
    rw [split4_3_1_apply] at hsplit
    have hu : u = vec3 (p 0) (p 1) (p 2) := (Prod.mk.inj hsplit).1.symm
    have hv : v = vec1 (p 3) := (Prod.mk.inj hsplit).2.symm
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · simpa [hu] using hp 0
      · simpa [hu] using hp 1
      · simpa [hu] using hp 2
    · fin_cases i; simpa [hv] using hp 3
  · rintro ⟨hu, hv⟩
    refine ⟨vec4 (u 0) (u 1) (u 2) (v 0), fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simpa using hu 0
      · simpa using hu 1
      · simpa using hu 2
      · simpa using hv 0
    · simp [vec3_eta, vec1_eta]

/-- Inverse image identity sending $[-r, r]^3 \times [-r, r]^1$ onto $[-r, r]^4$ via
`split4_3_1.symm`. -/
theorem split4_3_1_symm_image_hypercylinder (r : ℝ) :
    split4_3_1.symm '' hypercylinder (hypercube 3 r) (hypercube 1 r) = hypercube 4 r := by
  rw [← split4_3_1_image_hypercube]
  exact split4_3_1.toEquiv.symm_image_image _

/-- Analytic description of the forward image $f_{\mathrm{IV}}(d(v))$ of the horizontal disk at
vertical coordinate $w_v$ in $\mathbb{R}^4$. -/
theorem henonMapIV_image_horizontalDisk (a r w_v : ℝ) :
    henonMapIV a a a '' (split4_3_1.symm '' horizontalDisk (hypercube 3 r) (vec1 w_v)) =
      {p : EuclideanSpace ℝ (Fin 4) |
        |p 3| ≤ r ∧
        |a - p 2 - p 3 ^ 2| ≤ r ∧
        |a - p 1 - (a - p 2 - p 3 ^ 2) ^ 2| ≤ r ∧
        a - p 0 - (a - p 1 - (a - p 2 - p 3 ^ 2) ^ 2) ^ 2 = w_v} := by
  ext p
  rw [← coe_henonMapIVHomeomorph a a a, Homeomorph.image_eq_preimage_symm]
  simp only [mem_preimage, coe_henonMapIVHomeomorph_symm, mem_ofPred_eq]
  rw [Homeomorph.image_eq_preimage_symm]
  simp only [Homeomorph.symm_symm, mem_preimage]
  rw [← vec4_eta p, henonMapIVInv_apply, split4_3_1_apply, mem_horizontalDisk_iff,
    mem_hypercube_iff]
  simp only [vec4_zero, vec4_one, vec4_two, vec4_three]
  constructor
  · rintro ⟨hu, hw⟩
    have hx0 : |a - p 1 - (a - p 2 - p 3 ^ 2) ^ 2| ≤ r := by simpa using hu 0
    have hy0 : |a - p 2 - p 3 ^ 2| ≤ r := by simpa using hu 1
    have hz0 : |p 3| ≤ r := by simpa using hu 2
    have hw0 := congr_arg (fun q ↦ q 0) hw
    simp only [vec1_zero] at hw0
    exact ⟨hz0, hy0, hx0, hw0⟩
  · rintro ⟨hz0, hy0, hx0, hw0⟩
    refine ⟨fun i ↦ ?_, ext_fin1 ?_⟩
    · fin_cases i
      · simpa using hx0
      · simpa using hy0
      · simpa using hz0
    · simpa using hw0

/-- Analytic description of the intersection $f_{\mathrm{IV}}(d(v)) \cap [-r, r]^4$ in
$\mathbb{R}^4$. -/
theorem henonMapIV_image_horizontalDisk_inter_hypercube (a r w_v : ℝ) :
    henonMapIV a a a '' (split4_3_1.symm '' horizontalDisk (hypercube 3 r) (vec1 w_v)) ∩
        hypercube 4 r =
      {p : EuclideanSpace ℝ (Fin 4) |
        |p 0| ≤ r ∧ |p 1| ≤ r ∧ |p 2| ≤ r ∧ |p 3| ≤ r ∧
        |a - p 2 - p 3 ^ 2| ≤ r ∧
        |a - p 1 - (a - p 2 - p 3 ^ 2) ^ 2| ≤ r ∧
        a - p 0 - (a - p 1 - (a - p 2 - p 3 ^ 2) ^ 2) ^ 2 = w_v} := by
  rw [henonMapIV_image_horizontalDisk]
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, mem_hypercube_iff]
  constructor
  · rintro ⟨⟨_, hy0, hx0, hw0⟩, hp⟩
    exact ⟨hp 0, hp 1, hp 2, hp 3, hy0, hx0, hw0⟩
  · rintro ⟨hp0, hp1, hp2, hp3, hy0, hx0, hw0⟩
    refine ⟨⟨hp3, hy0, hx0, hw0⟩, fun i ↦ ?_⟩
    fin_cases i <;> assumption

/-! ### Private Monotonicity and Radical Helpers -/

/-- Nonnegativity-guarded monotonicity of `Real.sqrt` avoiding negative-radicand totalization. -/
private theorem sqrt_le_sqrt_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.sqrt x ≤ Real.sqrt y := by
  rw [← Real.sqrt_sq (Real.sqrt_nonneg y)]
  exact Real.sqrt_le_sqrt (by rw [Real.sq_sqrt (hx.trans hxy)]; exact hxy)

/-- Square-root bound deduced from `devaney_radicand_bounds`: for $a > 5 + 2\sqrt{5}$ and
$|u|, |t| \le r(a)$, the positive root $\sqrt{a - u - t}$ lies in $(0, r(a)]$. -/
private theorem sqrt_devaney_radicand_bounds {a u t : ℝ} (ha : devaneyThreshold < a)
    (hu : |u| ≤ devaneyRadius a) (ht : |t| ≤ devaneyRadius a) :
    0 < Real.sqrt (a - u - t) ∧ Real.sqrt (a - u - t) ≤ devaneyRadius a := by
  obtain ⟨hpos, hle⟩ := devaney_radicand_bounds ha hu ht
  have hr : 0 ≤ devaneyRadius a := (devaneyRadius_pos a).le
  exact ⟨Real.sqrt_pos.mpr hpos, (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hr)⟩

/-- If a finite family of vertical graph maps $\psi_i : \mathbb{R}^{n_u} \to \mathbb{R}^1$ has
strictly increasing scalar coordinate $i \mapsto (\psi_i(u))_0$ at every $u \in I^u$, then the
corresponding horizontal slice graphs over $I^u$ are pairwise disjoint. -/
private theorem pairwise_disjoint_horizontalSliceGraph_of_strictMono {n_u N : ℕ}
    {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
    {ψ : Fin N → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin 1)}
    (hmono : ∀ u ∈ I_u, StrictMono (fun i : Fin N ↦ ψ i u 0)) :
    Pairwise (Disjoint on fun i : Fin N ↦ horizontalSliceGraph I_u (ψ i)) := by
  intro i j hij
  rw [Function.onFun, disjoint_left]
  rintro ⟨u, v⟩ hi hj
  obtain ⟨hu, hv1⟩ := mem_horizontalSliceGraph_iff.mp hi
  obtain ⟨_, hv2⟩ := mem_horizontalSliceGraph_iff.mp hj
  have heq : ψ i u 0 = ψ j u 0 := by rw [← hv1, ← hv2]
  exact hij ((hmono u hu).injective heq)

/-! ### Three-Tier Parabola Hierarchy in $\Sigma^2(x, y)$ -/

/-- First-tier parabola family $\Gamma_z(w, s) = -w^2 + a + s$ in $\Sigma^2(x, y)$. -/
noncomputable def gammaZ (a w s : ℝ) : ℝ := -w ^ 2 + a + s

/-- Function-level definition of `gammaZ`. -/
theorem gammaZ_def : gammaZ = fun a w s ↦ -w ^ 2 + a + s := by rfl

/-- Pointwise evaluation of `gammaZ`. -/
@[simp]
theorem gammaZ_apply (a w s : ℝ) : gammaZ a w s = -w ^ 2 + a + s := by rfl

/-- Lower envelope $\Gamma_z^{\min}(w) = -w^2 + a - r$ of $\Gamma_z(w, s)$ over $|s| \le r$. -/
noncomputable def gammaZMin (a r w : ℝ) : ℝ := -w ^ 2 + a - r

/-- Function-level definition of `gammaZMin`. -/
theorem gammaZMin_def : gammaZMin = fun a r w ↦ -w ^ 2 + a - r := by rfl

/-- Pointwise evaluation of `gammaZMin`. -/
@[simp]
theorem gammaZMin_apply (a r w : ℝ) : gammaZMin a r w = -w ^ 2 + a - r := by rfl

/-- Upper envelope $\Gamma_z^{\max}(w) = -w^2 + a + r$ of $\Gamma_z(w, s)$ over $|s| \le r$. -/
noncomputable def gammaZMax (a r w : ℝ) : ℝ := -w ^ 2 + a + r

/-- Function-level definition of `gammaZMax`. -/
theorem gammaZMax_def : gammaZMax = fun a r w ↦ -w ^ 2 + a + r := by rfl

/-- Pointwise evaluation of `gammaZMax`. -/
@[simp]
theorem gammaZMax_apply (a r w : ℝ) : gammaZMax a r w = -w ^ 2 + a + r := by rfl

/-- Second-tier upper parabola family $\Lambda_z^+(w, y, s) = -w^2 + a + \sqrt{s - y + a}$. -/
noncomputable def lambdaZPos (a w y s : ℝ) : ℝ := -w ^ 2 + a + Real.sqrt (s - y + a)

/-- Function-level definition of `lambdaZPos`. -/
theorem lambdaZPos_def : lambdaZPos = fun a w y s ↦ -w ^ 2 + a + Real.sqrt (s - y + a) := by rfl

/-- Pointwise evaluation of `lambdaZPos`. -/
@[simp]
theorem lambdaZPos_apply (a w y s : ℝ) :
    lambdaZPos a w y s = -w ^ 2 + a + Real.sqrt (s - y + a) := by rfl

/-- Second-tier lower parabola family $\Lambda_z^-(w, y, s) = -w^2 + a - \sqrt{s - y + a}$. -/
noncomputable def lambdaZNeg (a w y s : ℝ) : ℝ := -w ^ 2 + a - Real.sqrt (s - y + a)

/-- Function-level definition of `lambdaZNeg`. -/
theorem lambdaZNeg_def : lambdaZNeg = fun a w y s ↦ -w ^ 2 + a - Real.sqrt (s - y + a) := by rfl

/-- Pointwise evaluation of `lambdaZNeg`. -/
@[simp]
theorem lambdaZNeg_apply (a w y s : ℝ) :
    lambdaZNeg a w y s = -w ^ 2 + a - Real.sqrt (s - y + a) := by rfl

/-- Slicewise lower bound $\Lambda_z^{+,1}(w, y) = -w^2 + a + \sqrt{a - y - r}$ of
$\Lambda_z^+$. -/
noncomputable def lambdaZPos1 (a r w y : ℝ) : ℝ := -w ^ 2 + a + Real.sqrt (a - y - r)

/-- Function-level definition of `lambdaZPos1`. -/
theorem lambdaZPos1_def :
    lambdaZPos1 = fun a r w y ↦ -w ^ 2 + a + Real.sqrt (a - y - r) := by rfl

/-- Pointwise evaluation of `lambdaZPos1`. -/
@[simp]
theorem lambdaZPos1_apply (a r w y : ℝ) :
    lambdaZPos1 a r w y = -w ^ 2 + a + Real.sqrt (a - y - r) := by rfl

/-- Slicewise upper bound $\Lambda_z^{+,2}(w, y) = -w^2 + a + \sqrt{a - y + r}$ of
$\Lambda_z^+$. -/
noncomputable def lambdaZPos2 (a r w y : ℝ) : ℝ := -w ^ 2 + a + Real.sqrt (a - y + r)

/-- Function-level definition of `lambdaZPos2`. -/
theorem lambdaZPos2_def :
    lambdaZPos2 = fun a r w y ↦ -w ^ 2 + a + Real.sqrt (a - y + r) := by rfl

/-- Pointwise evaluation of `lambdaZPos2`. -/
@[simp]
theorem lambdaZPos2_apply (a r w y : ℝ) :
    lambdaZPos2 a r w y = -w ^ 2 + a + Real.sqrt (a - y + r) := by rfl

/-- Slicewise lower bound $\Lambda_z^{-,1}(w, y) = -w^2 + a - \sqrt{a - y + r}$ of
$\Lambda_z^-$. -/
noncomputable def lambdaZNeg1 (a r w y : ℝ) : ℝ := -w ^ 2 + a - Real.sqrt (a - y + r)

/-- Function-level definition of `lambdaZNeg1`. -/
theorem lambdaZNeg1_def :
    lambdaZNeg1 = fun a r w y ↦ -w ^ 2 + a - Real.sqrt (a - y + r) := by rfl

/-- Pointwise evaluation of `lambdaZNeg1`. -/
@[simp]
theorem lambdaZNeg1_apply (a r w y : ℝ) :
    lambdaZNeg1 a r w y = -w ^ 2 + a - Real.sqrt (a - y + r) := by rfl

/-- Slicewise upper bound $\Lambda_z^{-,2}(w, y) = -w^2 + a - \sqrt{a - y - r}$ of
$\Lambda_z^-$. -/
noncomputable def lambdaZNeg2 (a r w y : ℝ) : ℝ := -w ^ 2 + a - Real.sqrt (a - y - r)

/-- Function-level definition of `lambdaZNeg2`. -/
theorem lambdaZNeg2_def :
    lambdaZNeg2 = fun a r w y ↦ -w ^ 2 + a - Real.sqrt (a - y - r) := by rfl

/-- Pointwise evaluation of `lambdaZNeg2`. -/
@[simp]
theorem lambdaZNeg2_apply (a r w y : ℝ) :
    lambdaZNeg2 a r w y = -w ^ 2 + a - Real.sqrt (a - y - r) := by rfl

/-- Uniform lower envelope $\Lambda_z^{+,\min}(w) = -w^2 + a + \sqrt{a - 2r}$ of $\Lambda_z^+$. -/
noncomputable def lambdaZPosMin (a r w : ℝ) : ℝ := -w ^ 2 + a + Real.sqrt (a - 2 * r)

/-- Function-level definition of `lambdaZPosMin`. -/
theorem lambdaZPosMin_def :
    lambdaZPosMin = fun a r w ↦ -w ^ 2 + a + Real.sqrt (a - 2 * r) := by rfl

/-- Pointwise evaluation of `lambdaZPosMin`. -/
@[simp]
theorem lambdaZPosMin_apply (a r w : ℝ) :
    lambdaZPosMin a r w = -w ^ 2 + a + Real.sqrt (a - 2 * r) := by rfl

/-- Uniform upper envelope $\Lambda_z^{+,\max}(w) = -w^2 + a + \sqrt{a + 2r}$ of $\Lambda_z^+$. -/
noncomputable def lambdaZPosMax (a r w : ℝ) : ℝ := -w ^ 2 + a + Real.sqrt (a + 2 * r)

/-- Function-level definition of `lambdaZPosMax`. -/
theorem lambdaZPosMax_def :
    lambdaZPosMax = fun a r w ↦ -w ^ 2 + a + Real.sqrt (a + 2 * r) := by rfl

/-- Pointwise evaluation of `lambdaZPosMax`. -/
@[simp]
theorem lambdaZPosMax_apply (a r w : ℝ) :
    lambdaZPosMax a r w = -w ^ 2 + a + Real.sqrt (a + 2 * r) := by rfl

/-- Uniform lower envelope $\Lambda_z^{-,\min}(w) = -w^2 + a - \sqrt{a + 2r}$ of $\Lambda_z^-$. -/
noncomputable def lambdaZNegMin (a r w : ℝ) : ℝ := -w ^ 2 + a - Real.sqrt (a + 2 * r)

/-- Function-level definition of `lambdaZNegMin`. -/
theorem lambdaZNegMin_def :
    lambdaZNegMin = fun a r w ↦ -w ^ 2 + a - Real.sqrt (a + 2 * r) := by rfl

/-- Pointwise evaluation of `lambdaZNegMin`. -/
@[simp]
theorem lambdaZNegMin_apply (a r w : ℝ) :
    lambdaZNegMin a r w = -w ^ 2 + a - Real.sqrt (a + 2 * r) := by rfl

/-- Uniform upper envelope $\Lambda_z^{-,\max}(w) = -w^2 + a - \sqrt{a - 2r}$ of $\Lambda_z^-$. -/
noncomputable def lambdaZNegMax (a r w : ℝ) : ℝ := -w ^ 2 + a - Real.sqrt (a - 2 * r)

/-- Function-level definition of `lambdaZNegMax`. -/
theorem lambdaZNegMax_def :
    lambdaZNegMax = fun a r w ↦ -w ^ 2 + a - Real.sqrt (a - 2 * r) := by rfl

/-- Pointwise evaluation of `lambdaZNegMax`. -/
@[simp]
theorem lambdaZNegMax_apply (a r w : ℝ) :
    lambdaZNegMax a r w = -w ^ 2 + a - Real.sqrt (a - 2 * r) := by rfl

/-- Third-tier $(+,+)$ parabola family
$\Theta_z^{++}(w, x, y, s) = -w^2 + a + \sqrt{a - y + \sqrt{s - x + a}}$. -/
noncomputable def thetaZPP (a w x y s : ℝ) : ℝ :=
  -w ^ 2 + a + Real.sqrt (a - y + Real.sqrt (s - x + a))

/-- Function-level definition of `thetaZPP`. -/
theorem thetaZPP_def :
    thetaZPP = fun a w x y s ↦ -w ^ 2 + a + Real.sqrt (a - y + Real.sqrt (s - x + a)) := by rfl

/-- Pointwise evaluation of `thetaZPP`. -/
@[simp]
theorem thetaZPP_apply (a w x y s : ℝ) :
    thetaZPP a w x y s = -w ^ 2 + a + Real.sqrt (a - y + Real.sqrt (s - x + a)) := by rfl

/-- Third-tier $(+,-)$ parabola family
$\Theta_z^{+-}(w, x, y, s) = -w^2 + a + \sqrt{a - y - \sqrt{s - x + a}}$. -/
noncomputable def thetaZPM (a w x y s : ℝ) : ℝ :=
  -w ^ 2 + a + Real.sqrt (a - y - Real.sqrt (s - x + a))

/-- Function-level definition of `thetaZPM`. -/
theorem thetaZPM_def :
    thetaZPM = fun a w x y s ↦ -w ^ 2 + a + Real.sqrt (a - y - Real.sqrt (s - x + a)) := by rfl

/-- Pointwise evaluation of `thetaZPM`. -/
@[simp]
theorem thetaZPM_apply (a w x y s : ℝ) :
    thetaZPM a w x y s = -w ^ 2 + a + Real.sqrt (a - y - Real.sqrt (s - x + a)) := by rfl

/-- Third-tier $(-,+)$ parabola family
$\Theta_z^{-+}(w, x, y, s) = -w^2 + a - \sqrt{a - y + \sqrt{s - x + a}}$. -/
noncomputable def thetaZMP (a w x y s : ℝ) : ℝ :=
  -w ^ 2 + a - Real.sqrt (a - y + Real.sqrt (s - x + a))

/-- Function-level definition of `thetaZMP`. -/
theorem thetaZMP_def :
    thetaZMP = fun a w x y s ↦ -w ^ 2 + a - Real.sqrt (a - y + Real.sqrt (s - x + a)) := by rfl

/-- Pointwise evaluation of `thetaZMP`. -/
@[simp]
theorem thetaZMP_apply (a w x y s : ℝ) :
    thetaZMP a w x y s = -w ^ 2 + a - Real.sqrt (a - y + Real.sqrt (s - x + a)) := by rfl

/-- Third-tier $(-,-)$ parabola family
$\Theta_z^{--}(w, x, y, s) = -w^2 + a - \sqrt{a - y - \sqrt{s - x + a}}$. -/
noncomputable def thetaZMM (a w x y s : ℝ) : ℝ :=
  -w ^ 2 + a - Real.sqrt (a - y - Real.sqrt (s - x + a))

/-- Function-level definition of `thetaZMM`. -/
theorem thetaZMM_def :
    thetaZMM = fun a w x y s ↦ -w ^ 2 + a - Real.sqrt (a - y - Real.sqrt (s - x + a)) := by rfl

/-- Pointwise evaluation of `thetaZMM`. -/
@[simp]
theorem thetaZMM_apply (a w x y s : ℝ) :
    thetaZMM a w x y s = -w ^ 2 + a - Real.sqrt (a - y - Real.sqrt (s - x + a)) := by rfl

/-- Slicewise $s$-lower bound $\Theta_z^{++,1}(w, x, y)$ of $\Theta_z^{++}$. -/
noncomputable def thetaZPP1 (a r w x y : ℝ) : ℝ :=
  -w ^ 2 + a + Real.sqrt (a - y + Real.sqrt (-r - x + a))

/-- Function-level definition of `thetaZPP1`. -/
theorem thetaZPP1_def :
    thetaZPP1 = fun a r w x y ↦ -w ^ 2 + a + Real.sqrt (a - y + Real.sqrt (-r - x + a)) := by rfl

/-- Pointwise evaluation of `thetaZPP1`. -/
@[simp]
theorem thetaZPP1_apply (a r w x y : ℝ) :
    thetaZPP1 a r w x y = -w ^ 2 + a + Real.sqrt (a - y + Real.sqrt (-r - x + a)) := by rfl

/-- Slicewise $s$-upper bound $\Theta_z^{++,2}(w, x, y)$ of $\Theta_z^{++}$. -/
noncomputable def thetaZPP2 (a r w x y : ℝ) : ℝ :=
  -w ^ 2 + a + Real.sqrt (a - y + Real.sqrt (r - x + a))

/-- Function-level definition of `thetaZPP2`. -/
theorem thetaZPP2_def :
    thetaZPP2 = fun a r w x y ↦ -w ^ 2 + a + Real.sqrt (a - y + Real.sqrt (r - x + a)) := by rfl

/-- Pointwise evaluation of `thetaZPP2`. -/
@[simp]
theorem thetaZPP2_apply (a r w x y : ℝ) :
    thetaZPP2 a r w x y = -w ^ 2 + a + Real.sqrt (a - y + Real.sqrt (r - x + a)) := by rfl

/-- Slicewise $s$-lower bound $\Theta_z^{+-,1}(w, x, y)$ of $\Theta_z^{+-}$. -/
noncomputable def thetaZPM1 (a r w x y : ℝ) : ℝ :=
  -w ^ 2 + a + Real.sqrt (a - y - Real.sqrt (r - x + a))

/-- Function-level definition of `thetaZPM1`. -/
theorem thetaZPM1_def :
    thetaZPM1 = fun a r w x y ↦ -w ^ 2 + a + Real.sqrt (a - y - Real.sqrt (r - x + a)) := by rfl

/-- Pointwise evaluation of `thetaZPM1`. -/
@[simp]
theorem thetaZPM1_apply (a r w x y : ℝ) :
    thetaZPM1 a r w x y = -w ^ 2 + a + Real.sqrt (a - y - Real.sqrt (r - x + a)) := by rfl

/-- Slicewise $s$-upper bound $\Theta_z^{+-,2}(w, x, y)$ of $\Theta_z^{+-}$. -/
noncomputable def thetaZPM2 (a r w x y : ℝ) : ℝ :=
  -w ^ 2 + a + Real.sqrt (a - y - Real.sqrt (-r - x + a))

/-- Function-level definition of `thetaZPM2`. -/
theorem thetaZPM2_def :
    thetaZPM2 = fun a r w x y ↦ -w ^ 2 + a + Real.sqrt (a - y - Real.sqrt (-r - x + a)) := by rfl

/-- Pointwise evaluation of `thetaZPM2`. -/
@[simp]
theorem thetaZPM2_apply (a r w x y : ℝ) :
    thetaZPM2 a r w x y = -w ^ 2 + a + Real.sqrt (a - y - Real.sqrt (-r - x + a)) := by rfl

/-- Slicewise $s$-lower bound $\Theta_z^{-+,1}(w, x, y)$ of $\Theta_z^{-+}$. -/
noncomputable def thetaZMP1 (a r w x y : ℝ) : ℝ :=
  -w ^ 2 + a - Real.sqrt (a - y + Real.sqrt (r - x + a))

/-- Function-level definition of `thetaZMP1`. -/
theorem thetaZMP1_def :
    thetaZMP1 = fun a r w x y ↦ -w ^ 2 + a - Real.sqrt (a - y + Real.sqrt (r - x + a)) := by rfl

/-- Pointwise evaluation of `thetaZMP1`. -/
@[simp]
theorem thetaZMP1_apply (a r w x y : ℝ) :
    thetaZMP1 a r w x y = -w ^ 2 + a - Real.sqrt (a - y + Real.sqrt (r - x + a)) := by rfl

/-- Slicewise $s$-upper bound $\Theta_z^{-+,2}(w, x, y)$ of $\Theta_z^{-+}$. -/
noncomputable def thetaZMP2 (a r w x y : ℝ) : ℝ :=
  -w ^ 2 + a - Real.sqrt (a - y + Real.sqrt (-r - x + a))

/-- Function-level definition of `thetaZMP2`. -/
theorem thetaZMP2_def :
    thetaZMP2 = fun a r w x y ↦ -w ^ 2 + a - Real.sqrt (a - y + Real.sqrt (-r - x + a)) := by rfl

/-- Pointwise evaluation of `thetaZMP2`. -/
@[simp]
theorem thetaZMP2_apply (a r w x y : ℝ) :
    thetaZMP2 a r w x y = -w ^ 2 + a - Real.sqrt (a - y + Real.sqrt (-r - x + a)) := by rfl

/-- Slicewise $s$-lower bound $\Theta_z^{--,1}(w, x, y)$ of $\Theta_z^{--}$. -/
noncomputable def thetaZMM1 (a r w x y : ℝ) : ℝ :=
  -w ^ 2 + a - Real.sqrt (a - y - Real.sqrt (-r - x + a))

/-- Function-level definition of `thetaZMM1`. -/
theorem thetaZMM1_def :
    thetaZMM1 = fun a r w x y ↦ -w ^ 2 + a - Real.sqrt (a - y - Real.sqrt (-r - x + a)) := by rfl

/-- Pointwise evaluation of `thetaZMM1`. -/
@[simp]
theorem thetaZMM1_apply (a r w x y : ℝ) :
    thetaZMM1 a r w x y = -w ^ 2 + a - Real.sqrt (a - y - Real.sqrt (-r - x + a)) := by rfl

/-- Slicewise $s$-upper bound $\Theta_z^{--,2}(w, x, y)$ of $\Theta_z^{--}$. -/
noncomputable def thetaZMM2 (a r w x y : ℝ) : ℝ :=
  -w ^ 2 + a - Real.sqrt (a - y - Real.sqrt (r - x + a))

/-- Function-level definition of `thetaZMM2`. -/
theorem thetaZMM2_def :
    thetaZMM2 = fun a r w x y ↦ -w ^ 2 + a - Real.sqrt (a - y - Real.sqrt (r - x + a)) := by rfl

/-- Pointwise evaluation of `thetaZMM2`. -/
@[simp]
theorem thetaZMM2_apply (a r w x y : ℝ) :
    thetaZMM2 a r w x y = -w ^ 2 + a - Real.sqrt (a - y - Real.sqrt (r - x + a)) := by rfl

/-- Uniform $(x, y, s)$-lower envelope $\Theta_z^{++,\min}(w)$ of $\Theta_z^{++}$. -/
noncomputable def thetaZPPMin (a r w : ℝ) : ℝ :=
  -w ^ 2 + a + Real.sqrt (a - r + Real.sqrt (a - 2 * r))

/-- Function-level definition of `thetaZPPMin`. -/
theorem thetaZPPMin_def :
    thetaZPPMin = fun a r w ↦ -w ^ 2 + a + Real.sqrt (a - r + Real.sqrt (a - 2 * r)) := by rfl

/-- Pointwise evaluation of `thetaZPPMin`. -/
@[simp]
theorem thetaZPPMin_apply (a r w : ℝ) :
    thetaZPPMin a r w = -w ^ 2 + a + Real.sqrt (a - r + Real.sqrt (a - 2 * r)) := by rfl

/-- Uniform $(x, y, s)$-upper envelope $\Theta_z^{++,\max}(w)$ of $\Theta_z^{++}$. -/
noncomputable def thetaZPPMax (a r w : ℝ) : ℝ :=
  -w ^ 2 + a + Real.sqrt (a + r + Real.sqrt (a + 2 * r))

/-- Function-level definition of `thetaZPPMax`. -/
theorem thetaZPPMax_def :
    thetaZPPMax = fun a r w ↦ -w ^ 2 + a + Real.sqrt (a + r + Real.sqrt (a + 2 * r)) := by rfl

/-- Pointwise evaluation of `thetaZPPMax`. -/
@[simp]
theorem thetaZPPMax_apply (a r w : ℝ) :
    thetaZPPMax a r w = -w ^ 2 + a + Real.sqrt (a + r + Real.sqrt (a + 2 * r)) := by rfl

/-- Uniform $(x, y, s)$-lower envelope $\Theta_z^{+-,\min}(w)$ of $\Theta_z^{+-}$. -/
noncomputable def thetaZPMMin (a r w : ℝ) : ℝ :=
  -w ^ 2 + a + Real.sqrt (a - r - Real.sqrt (a + 2 * r))

/-- Function-level definition of `thetaZPMMin`. -/
theorem thetaZPMMin_def :
    thetaZPMMin = fun a r w ↦ -w ^ 2 + a + Real.sqrt (a - r - Real.sqrt (a + 2 * r)) := by rfl

/-- Pointwise evaluation of `thetaZPMMin`. -/
@[simp]
theorem thetaZPMMin_apply (a r w : ℝ) :
    thetaZPMMin a r w = -w ^ 2 + a + Real.sqrt (a - r - Real.sqrt (a + 2 * r)) := by rfl

/-- Uniform $(x, y, s)$-upper envelope $\Theta_z^{+-,\max}(w)$ of $\Theta_z^{+-}$. -/
noncomputable def thetaZPMMax (a r w : ℝ) : ℝ :=
  -w ^ 2 + a + Real.sqrt (a + r - Real.sqrt (a - 2 * r))

/-- Function-level definition of `thetaZPMMax`. -/
theorem thetaZPMMax_def :
    thetaZPMMax = fun a r w ↦ -w ^ 2 + a + Real.sqrt (a + r - Real.sqrt (a - 2 * r)) := by rfl

/-- Pointwise evaluation of `thetaZPMMax`. -/
@[simp]
theorem thetaZPMMax_apply (a r w : ℝ) :
    thetaZPMMax a r w = -w ^ 2 + a + Real.sqrt (a + r - Real.sqrt (a - 2 * r)) := by rfl

/-- Uniform $(x, y, s)$-lower envelope $\Theta_z^{-+,\min}(w)$ of $\Theta_z^{-+}$. -/
noncomputable def thetaZMPMin (a r w : ℝ) : ℝ :=
  -w ^ 2 + a - Real.sqrt (a + r + Real.sqrt (a + 2 * r))

/-- Function-level definition of `thetaZMPMin`. -/
theorem thetaZMPMin_def :
    thetaZMPMin = fun a r w ↦ -w ^ 2 + a - Real.sqrt (a + r + Real.sqrt (a + 2 * r)) := by rfl

/-- Pointwise evaluation of `thetaZMPMin`. -/
@[simp]
theorem thetaZMPMin_apply (a r w : ℝ) :
    thetaZMPMin a r w = -w ^ 2 + a - Real.sqrt (a + r + Real.sqrt (a + 2 * r)) := by rfl

/-- Uniform $(x, y, s)$-upper envelope $\Theta_z^{-+,\max}(w)$ of $\Theta_z^{-+}$. -/
noncomputable def thetaZMPMax (a r w : ℝ) : ℝ :=
  -w ^ 2 + a - Real.sqrt (a - r + Real.sqrt (a - 2 * r))

/-- Function-level definition of `thetaZMPMax`. -/
theorem thetaZMPMax_def :
    thetaZMPMax = fun a r w ↦ -w ^ 2 + a - Real.sqrt (a - r + Real.sqrt (a - 2 * r)) := by rfl

/-- Pointwise evaluation of `thetaZMPMax`. -/
@[simp]
theorem thetaZMPMax_apply (a r w : ℝ) :
    thetaZMPMax a r w = -w ^ 2 + a - Real.sqrt (a - r + Real.sqrt (a - 2 * r)) := by rfl

/-- Uniform $(x, y, s)$-lower envelope $\Theta_z^{--,\min}(w)$ of $\Theta_z^{--}$. -/
noncomputable def thetaZMMMin (a r w : ℝ) : ℝ :=
  -w ^ 2 + a - Real.sqrt (a + r - Real.sqrt (a - 2 * r))

/-- Function-level definition of `thetaZMMMin`. -/
theorem thetaZMMMin_def :
    thetaZMMMin = fun a r w ↦ -w ^ 2 + a - Real.sqrt (a + r - Real.sqrt (a - 2 * r)) := by rfl

/-- Pointwise evaluation of `thetaZMMMin`. -/
@[simp]
theorem thetaZMMMin_apply (a r w : ℝ) :
    thetaZMMMin a r w = -w ^ 2 + a - Real.sqrt (a + r - Real.sqrt (a - 2 * r)) := by rfl

/-- Uniform $(x, y, s)$-upper envelope $\Theta_z^{--,\max}(w)$ of $\Theta_z^{--}$. -/
noncomputable def thetaZMMMax (a r w : ℝ) : ℝ :=
  -w ^ 2 + a - Real.sqrt (a - r - Real.sqrt (a + 2 * r))

/-- Function-level definition of `thetaZMMMax`. -/
theorem thetaZMMMax_def :
    thetaZMMMax = fun a r w ↦ -w ^ 2 + a - Real.sqrt (a - r - Real.sqrt (a + 2 * r)) := by rfl

/-- Pointwise evaluation of `thetaZMMMax`. -/
@[simp]
theorem thetaZMMMax_apply (a r w : ℝ) :
    thetaZMMMax a r w = -w ^ 2 + a - Real.sqrt (a - r - Real.sqrt (a + 2 * r)) := by rfl

/-! ### Envelope Bounds, Strict Eight-Parabola Ordering, and Boundary Identities -/

/-- Envelope bounds $\Gamma_z^{\min}(w) \le \Gamma_z(w, s) \le \Gamma_z^{\max}(w)$ for
$|s| \le r$. -/
theorem gammaZ_bounds {a r w s : ℝ} (hs : |s| ≤ r) :
    gammaZMin a r w ≤ gammaZ a w s ∧ gammaZ a w s ≤ gammaZMax a r w := by
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  simp only [gammaZMin_apply, gammaZ_apply, gammaZMax_apply]
  exact ⟨by linarith, by linarith⟩

/-- Vertex property (a) of $\Gamma_z^{\min}$: for $a > 5 + 2\sqrt{5}$ and $r = 1 + \sqrt{1 + a}$,
the vertex $\Gamma_z^{\min}(0) = a - r$ lies strictly above $r$. -/
theorem devaneyRadius_lt_gammaZMin_zero {a : ℝ} (ha : devaneyThreshold < a) :
    devaneyRadius a < gammaZMin a (devaneyRadius a) 0 := by
  simp only [gammaZMin_apply]
  linarith [sub_two_mul_devaneyRadius_pos ha]

/-- Corner property (b) of $\Gamma_z^{\max}$: for $a > 5 + 2\sqrt{5}$ and $r = 1 + \sqrt{1 + a}$,
the parabola $\Gamma_z^{\max}$ meets $z = -r$ at $w = \pm r$. -/
theorem gammaZMax_at_corners {a : ℝ} (ha : devaneyThreshold < a) :
    gammaZMax a (devaneyRadius a) (devaneyRadius a) = -devaneyRadius a ∧
      gammaZMax a (devaneyRadius a) (-devaneyRadius a) = -devaneyRadius a := by
  have ha1 : -1 ≤ a := by linarith [nine_lt_devaneyThreshold.trans ha]
  have hsq := devaneyRadius_sq ha1
  simp only [gammaZMax_apply, even_two.neg_pow]
  exact ⟨by linarith, by linarith⟩

/-- Slicewise $s$-bounds
$\Lambda_z^{+,1}(w, y) \le \Lambda_z^+(w, y, s) \le \Lambda_z^{+,2}(w, y)$ for
$a > 5 + 2\sqrt{5}$ and $|y|, |s| \le r(a)$. -/
theorem lambdaZPos_slice_bounds {a w y s : ℝ} (ha : devaneyThreshold < a)
    (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    lambdaZPos1 a (devaneyRadius a) w y ≤ lambdaZPos a w y s ∧
      lambdaZPos a w y s ≤ lambdaZPos2 a (devaneyRadius a) w y := by
  have hr_abs : |devaneyRadius a| ≤ devaneyRadius a :=
    le_of_eq (abs_of_pos (devaneyRadius_pos a))
  have h0 : 0 ≤ a - y - devaneyRadius a := (devaney_radicand_bounds ha hy hr_abs).1.le
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hle1 := sqrt_le_sqrt_of_nonneg h0 (show a - y - devaneyRadius a ≤ s - y + a by linarith)
  have hle2 := sqrt_le_sqrt_of_nonneg (h0.trans (by linarith))
    (show s - y + a ≤ a - y + devaneyRadius a by linarith)
  simp only [lambdaZPos1_apply, lambdaZPos_apply, lambdaZPos2_apply]
  exact ⟨by linarith, by linarith⟩

/-- Slicewise $s$-bounds
$\Lambda_z^{-,1}(w, y) \le \Lambda_z^-(w, y, s) \le \Lambda_z^{-,2}(w, y)$ for
$a > 5 + 2\sqrt{5}$ and $|y|, |s| \le r(a)$. -/
theorem lambdaZNeg_slice_bounds {a w y s : ℝ} (ha : devaneyThreshold < a)
    (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    lambdaZNeg1 a (devaneyRadius a) w y ≤ lambdaZNeg a w y s ∧
      lambdaZNeg a w y s ≤ lambdaZNeg2 a (devaneyRadius a) w y := by
  have hr_abs : |devaneyRadius a| ≤ devaneyRadius a :=
    le_of_eq (abs_of_pos (devaneyRadius_pos a))
  have h0 : 0 ≤ a - y - devaneyRadius a := (devaney_radicand_bounds ha hy hr_abs).1.le
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hle1 := sqrt_le_sqrt_of_nonneg h0 (show a - y - devaneyRadius a ≤ s - y + a by linarith)
  have hle2 := sqrt_le_sqrt_of_nonneg (h0.trans (by linarith))
    (show s - y + a ≤ a - y + devaneyRadius a by linarith)
  simp only [lambdaZNeg1_apply, lambdaZNeg_apply, lambdaZNeg2_apply]
  exact ⟨by linarith, by linarith⟩

/-- Uniform $(y, s)$-bounds $\Lambda_z^{+,\min}(w) \le \Lambda_z^+(w, y, s) \le
\Lambda_z^{+,\max}(w)$ for $a > 5 + 2\sqrt{5}$ and $|y|, |s| \le r(a)$. -/
theorem lambdaZPos_bounds {a w y s : ℝ} (ha : devaneyThreshold < a)
    (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    lambdaZPosMin a (devaneyRadius a) w ≤ lambdaZPos a w y s ∧
      lambdaZPos a w y s ≤ lambdaZPosMax a (devaneyRadius a) w := by
  have h0 : 0 ≤ a - 2 * devaneyRadius a := (sub_two_mul_devaneyRadius_pos ha).le
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hle1 := sqrt_le_sqrt_of_nonneg h0 (show a - 2 * devaneyRadius a ≤ s - y + a by linarith)
  have hle2 := sqrt_le_sqrt_of_nonneg (h0.trans (by linarith))
    (show s - y + a ≤ a + 2 * devaneyRadius a by linarith)
  simp only [lambdaZPosMin_apply, lambdaZPos_apply, lambdaZPosMax_apply]
  exact ⟨by linarith, by linarith⟩

/-- Uniform $(y, s)$-bounds $\Lambda_z^{-,\min}(w) \le \Lambda_z^-(w, y, s) \le
\Lambda_z^{-,\max}(w)$ for $a > 5 + 2\sqrt{5}$ and $|y|, |s| \le r(a)$. -/
theorem lambdaZNeg_bounds {a w y s : ℝ} (ha : devaneyThreshold < a)
    (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    lambdaZNegMin a (devaneyRadius a) w ≤ lambdaZNeg a w y s ∧
      lambdaZNeg a w y s ≤ lambdaZNegMax a (devaneyRadius a) w := by
  have h0 : 0 ≤ a - 2 * devaneyRadius a := (sub_two_mul_devaneyRadius_pos ha).le
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hle1 := sqrt_le_sqrt_of_nonneg h0 (show a - 2 * devaneyRadius a ≤ s - y + a by linarith)
  have hle2 := sqrt_le_sqrt_of_nonneg (h0.trans (by linarith))
    (show s - y + a ≤ a + 2 * devaneyRadius a by linarith)
  simp only [lambdaZNegMin_apply, lambdaZNeg_apply, lambdaZNegMax_apply]
  exact ⟨by linarith, by linarith⟩

/-- Strict separation $\Lambda_z^{-,\max}(w) < \Lambda_z^{+,\min}(w)$ when $a > 5 + 2\sqrt{5}$. -/
theorem lambdaZNegMax_lt_lambdaZPosMin {a : ℝ} (ha : devaneyThreshold < a) (w : ℝ) :
    lambdaZNegMax a (devaneyRadius a) w < lambdaZPosMin a (devaneyRadius a) w := by
  simp only [lambdaZNegMax_apply, lambdaZPosMin_apply]
  have hsqrt : 0 < Real.sqrt (a - 2 * devaneyRadius a) :=
    Real.sqrt_pos.mpr (sub_two_mul_devaneyRadius_pos ha)
  linarith

/-- Outer second-tier boundary identity $\Lambda_z^{+,\max}(w) = \Gamma_z^{\max}(w)$ at
$r = r(a)$. -/
theorem lambdaZPosMax_eq_gammaZMax {a : ℝ} (ha : devaneyThreshold < a) (w : ℝ) :
    lambdaZPosMax a (devaneyRadius a) w = gammaZMax a (devaneyRadius a) w := by
  have ha1 : -1 ≤ a := by linarith [nine_lt_devaneyThreshold.trans ha]
  have hr : 0 ≤ devaneyRadius a := (devaneyRadius_pos a).le
  simp only [lambdaZPosMax_apply, gammaZMax_apply, ← devaneyRadius_sq ha1, Real.sqrt_sq hr]

/-- Inner second-tier boundary identity $\Lambda_z^{-,\min}(w) = \Gamma_z^{\min}(w)$ at
$r = r(a)$. -/
theorem lambdaZNegMin_eq_gammaZMin {a : ℝ} (ha : devaneyThreshold < a) (w : ℝ) :
    lambdaZNegMin a (devaneyRadius a) w = gammaZMin a (devaneyRadius a) w := by
  have ha1 : -1 ≤ a := by linarith [nine_lt_devaneyThreshold.trans ha]
  have hr : 0 ≤ devaneyRadius a := (devaneyRadius_pos a).le
  simp only [lambdaZNegMin_apply, gammaZMin_apply, ← devaneyRadius_sq ha1, Real.sqrt_sq hr]

/-- Strict positivity and $r(a)^2$ upper bounds for both inner and outer radicands of
$\Theta_z^{\pm\pm}(w, x, y, s)$ when $a > 5 + 2\sqrt{5}$ and $|x|, |y|, |s| \le r(a)$. -/
theorem thetaZ_radicand_bounds {a x y s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    (0 < s - x + a ∧ s - x + a ≤ devaneyRadius a ^ 2) ∧
      (0 < a - y - Real.sqrt (s - x + a) ∧
        a - y - Real.sqrt (s - x + a) ≤ devaneyRadius a ^ 2) ∧
      (0 < a - y + Real.sqrt (s - x + a) ∧
        a - y + Real.sqrt (s - x + a) ≤ devaneyRadius a ^ 2) := by
  have hneg_s : |-s| ≤ devaneyRadius a := by simpa using hs
  have hinner : 0 < s - x + a ∧ s - x + a ≤ devaneyRadius a ^ 2 := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm] using devaney_radicand_bounds ha hx hneg_s
  have hr_nonneg : 0 ≤ devaneyRadius a := (devaneyRadius_pos a).le
  have hsqrt_pos : 0 < Real.sqrt (s - x + a) := Real.sqrt_pos.mpr hinner.1
  have hsqrt_le : Real.sqrt (s - x + a) ≤ devaneyRadius a :=
    (Real.sqrt_le_sqrt hinner.2).trans_eq (Real.sqrt_sq hr_nonneg)
  have hsqrt_abs : |Real.sqrt (s - x + a)| ≤ devaneyRadius a := by
    rw [abs_of_pos hsqrt_pos]; exact hsqrt_le
  have hsqrt_neg_abs : |-Real.sqrt (s - x + a)| ≤ devaneyRadius a := by simpa using hsqrt_abs
  have houter_minus := devaney_radicand_bounds ha hy hsqrt_abs
  have houter_plus : 0 < a - y + Real.sqrt (s - x + a) ∧
      a - y + Real.sqrt (s - x + a) ≤ devaneyRadius a ^ 2 := by
    simpa [sub_eq_add_neg] using devaney_radicand_bounds ha hy hsqrt_neg_abs
  exact ⟨hinner, houter_minus, houter_plus⟩

/-- Slicewise $s$-bounds on the outer radicals $\sqrt{a - y \pm \sqrt{s - x + a}}$ for
$a > 5 + 2\sqrt{5}$ and $|x|, |y|, |s| \le r(a)$. -/
private theorem thetaZ_outer_sqrt_slice_bounds {a x y s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    (Real.sqrt (a - y + Real.sqrt (-devaneyRadius a - x + a)) ≤
        Real.sqrt (a - y + Real.sqrt (s - x + a)) ∧
      Real.sqrt (a - y + Real.sqrt (s - x + a)) ≤
        Real.sqrt (a - y + Real.sqrt (devaneyRadius a - x + a))) ∧
    (Real.sqrt (a - y - Real.sqrt (devaneyRadius a - x + a)) ≤
        Real.sqrt (a - y - Real.sqrt (s - x + a)) ∧
      Real.sqrt (a - y - Real.sqrt (s - x + a)) ≤
        Real.sqrt (a - y - Real.sqrt (-devaneyRadius a - x + a))) := by
  let r := devaneyRadius a
  have hr_abs : |r| ≤ r := le_of_eq (abs_of_pos (devaneyRadius_pos a))
  have hr_neg_abs : |-r| ≤ r := by simpa using hr_abs
  have hin1_pos : 0 ≤ -r - x + a :=
    (thetaZ_radicand_bounds ha hx hy hr_neg_abs).1.1.le
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hsq1 := sqrt_le_sqrt_of_nonneg hin1_pos (show -r - x + a ≤ s - x + a by linarith)
  have hsq2 := sqrt_le_sqrt_of_nonneg (hin1_pos.trans (by linarith))
    (show s - x + a ≤ r - x + a by linarith)
  have hout_plus_pos : 0 ≤ a - y + Real.sqrt (-r - x + a) :=
    (thetaZ_radicand_bounds ha hx hy hr_neg_abs).2.2.1.le
  have hout_minus_pos : 0 ≤ a - y - Real.sqrt (r - x + a) :=
    (thetaZ_radicand_bounds ha hx hy hr_abs).2.1.1.le
  refine ⟨⟨sqrt_le_sqrt_of_nonneg hout_plus_pos
      (show a - y + Real.sqrt (-r - x + a) ≤ a - y + Real.sqrt (s - x + a) by linarith),
    sqrt_le_sqrt_of_nonneg
      (hout_plus_pos.trans
        (show a - y + Real.sqrt (-r - x + a) ≤ a - y + Real.sqrt (s - x + a) by linarith))
      (show a - y + Real.sqrt (s - x + a) ≤ a - y + Real.sqrt (r - x + a) by linarith)⟩,
    ⟨sqrt_le_sqrt_of_nonneg hout_minus_pos
      (show a - y - Real.sqrt (r - x + a) ≤ a - y - Real.sqrt (s - x + a) by linarith),
    sqrt_le_sqrt_of_nonneg
      (hout_minus_pos.trans
        (show a - y - Real.sqrt (r - x + a) ≤ a - y - Real.sqrt (s - x + a) by linarith))
      (show a - y - Real.sqrt (s - x + a) ≤ a - y - Real.sqrt (-r - x + a) by linarith)⟩⟩

/-- Slicewise $s$-bounds $\Theta_z^{++,1}(w, x, y) \le \Theta_z^{++}(w, x, y, s) \le
\Theta_z^{++,2}(w, x, y)$ for $a > 5 + 2\sqrt{5}$ and $|x|, |y|, |s| \le r(a)$. -/
theorem thetaZPP_slice_bounds {a w x y s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    thetaZPP1 a (devaneyRadius a) w x y ≤ thetaZPP a w x y s ∧
      thetaZPP a w x y s ≤ thetaZPP2 a (devaneyRadius a) w x y := by
  obtain ⟨⟨h1, h2⟩, _⟩ := thetaZ_outer_sqrt_slice_bounds ha hx hy hs
  simp only [thetaZPP1_apply, thetaZPP_apply, thetaZPP2_apply]
  exact ⟨by linarith, by linarith⟩

/-- Slicewise $s$-bounds $\Theta_z^{+-,1}(w, x, y) \le \Theta_z^{+-}(w, x, y, s) \le
\Theta_z^{+-,2}(w, x, y)$ for $a > 5 + 2\sqrt{5}$ and $|x|, |y|, |s| \le r(a)$. -/
theorem thetaZPM_slice_bounds {a w x y s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    thetaZPM1 a (devaneyRadius a) w x y ≤ thetaZPM a w x y s ∧
      thetaZPM a w x y s ≤ thetaZPM2 a (devaneyRadius a) w x y := by
  obtain ⟨_, h1, h2⟩ := thetaZ_outer_sqrt_slice_bounds ha hx hy hs
  simp only [thetaZPM1_apply, thetaZPM_apply, thetaZPM2_apply]
  exact ⟨by linarith, by linarith⟩

/-- Slicewise $s$-bounds $\Theta_z^{-+,1}(w, x, y) \le \Theta_z^{-+}(w, x, y, s) \le
\Theta_z^{-+,2}(w, x, y)$ for $a > 5 + 2\sqrt{5}$ and $|x|, |y|, |s| \le r(a)$. -/
theorem thetaZMP_slice_bounds {a w x y s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    thetaZMP1 a (devaneyRadius a) w x y ≤ thetaZMP a w x y s ∧
      thetaZMP a w x y s ≤ thetaZMP2 a (devaneyRadius a) w x y := by
  obtain ⟨⟨h1, h2⟩, _⟩ := thetaZ_outer_sqrt_slice_bounds ha hx hy hs
  simp only [thetaZMP1_apply, thetaZMP_apply, thetaZMP2_apply]
  exact ⟨by linarith, by linarith⟩

/-- Slicewise $s$-bounds $\Theta_z^{--,1}(w, x, y) \le \Theta_z^{--}(w, x, y, s) \le
\Theta_z^{--,2}(w, x, y)$ for $a > 5 + 2\sqrt{5}$ and $|x|, |y|, |s| \le r(a)$. -/
theorem thetaZMM_slice_bounds {a w x y s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    thetaZMM1 a (devaneyRadius a) w x y ≤ thetaZMM a w x y s ∧
      thetaZMM a w x y s ≤ thetaZMM2 a (devaneyRadius a) w x y := by
  obtain ⟨_, h1, h2⟩ := thetaZ_outer_sqrt_slice_bounds ha hx hy hs
  simp only [thetaZMM1_apply, thetaZMM_apply, thetaZMM2_apply]
  exact ⟨by linarith, by linarith⟩

/-- Strict ordering of the eight slicewise extremal $\Theta_z$ parabolas at any fixed $(w, x, y)$
with $a > 5 + 2\sqrt{5}$ and $|x|, |y| \le r(a)$. -/
theorem thetaZ_eight_parabola_ordering {a x y : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hy : |y| ≤ devaneyRadius a) (w : ℝ) :
    thetaZMP1 a (devaneyRadius a) w x y < thetaZMP2 a (devaneyRadius a) w x y ∧
      thetaZMP2 a (devaneyRadius a) w x y < thetaZMM1 a (devaneyRadius a) w x y ∧
      thetaZMM1 a (devaneyRadius a) w x y < thetaZMM2 a (devaneyRadius a) w x y ∧
      thetaZMM2 a (devaneyRadius a) w x y < thetaZPM1 a (devaneyRadius a) w x y ∧
      thetaZPM1 a (devaneyRadius a) w x y < thetaZPM2 a (devaneyRadius a) w x y ∧
      thetaZPM2 a (devaneyRadius a) w x y < thetaZPP1 a (devaneyRadius a) w x y ∧
      thetaZPP1 a (devaneyRadius a) w x y < thetaZPP2 a (devaneyRadius a) w x y := by
  set r := devaneyRadius a
  have hr_pos : 0 < r := devaneyRadius_pos a
  have hr_abs : |r| ≤ r := le_of_eq (abs_of_pos hr_pos)
  have hr_neg_abs : |-r| ≤ r := by simpa using hr_abs
  have hu1_pos : 0 < -r - x + a := (thetaZ_radicand_bounds ha hx hy hr_neg_abs).1.1
  have hsu1_pos : 0 < Real.sqrt (-r - x + a) := Real.sqrt_pos.mpr hu1_pos
  have hsu1_lt_su2 : Real.sqrt (-r - x + a) < Real.sqrt (r - x + a) :=
    Real.sqrt_lt_sqrt hu1_pos.le (by linarith)
  have hb1_rad_pos : 0 < a - y - Real.sqrt (r - x + a) :=
    (thetaZ_radicand_bounds ha hx hy hr_abs).2.1.1
  have hb1_pos : 0 < Real.sqrt (a - y - Real.sqrt (r - x + a)) := Real.sqrt_pos.mpr hb1_rad_pos
  have hb1_lt_b2 : Real.sqrt (a - y - Real.sqrt (r - x + a)) <
      Real.sqrt (a - y - Real.sqrt (-r - x + a)) :=
    Real.sqrt_lt_sqrt hb1_rad_pos.le (by linarith)
  have hb2_lt_b3 : Real.sqrt (a - y - Real.sqrt (-r - x + a)) <
      Real.sqrt (a - y + Real.sqrt (-r - x + a)) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hb3_lt_b4 : Real.sqrt (a - y + Real.sqrt (-r - x + a)) <
      Real.sqrt (a - y + Real.sqrt (r - x + a)) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  simp only [thetaZMP1_apply, thetaZMP2_apply, thetaZMM1_apply, thetaZMM2_apply,
    thetaZPM1_apply, thetaZPM2_apply, thetaZPP1_apply, thetaZPP2_apply]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩

/-- Uniform $(x, y, s)$-bounds on the outer radicals $\sqrt{a - y \pm \sqrt{s - x + a}}$ for
$a > 5 + 2\sqrt{5}$ and $|x|, |y|, |s| \le r(a)$. -/
private theorem thetaZ_outer_sqrt_uniform_bounds {a x y s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    (Real.sqrt (a - devaneyRadius a + Real.sqrt (a - 2 * devaneyRadius a)) ≤
        Real.sqrt (a - y + Real.sqrt (s - x + a)) ∧
      Real.sqrt (a - y + Real.sqrt (s - x + a)) ≤
        Real.sqrt (a + devaneyRadius a + Real.sqrt (a + 2 * devaneyRadius a))) ∧
    (Real.sqrt (a - devaneyRadius a - Real.sqrt (a + 2 * devaneyRadius a)) ≤
        Real.sqrt (a - y - Real.sqrt (s - x + a)) ∧
      Real.sqrt (a - y - Real.sqrt (s - x + a)) ≤
        Real.sqrt (a + devaneyRadius a - Real.sqrt (a - 2 * devaneyRadius a))) := by
  let r := devaneyRadius a
  have ha1 : -1 ≤ a := by linarith [nine_lt_devaneyThreshold.trans ha]
  have hr_nonneg : 0 ≤ r := (devaneyRadius_pos a).le
  have ha2r_pos : 0 < a - 2 * r := sub_two_mul_devaneyRadius_pos ha
  have hsa2r_pos : 0 < Real.sqrt (a - 2 * r) := Real.sqrt_pos.mpr ha2r_pos
  have h_sqrt_add : Real.sqrt (a + 2 * r) = r := by
    rw [← devaneyRadius_sq ha1, Real.sqrt_sq hr_nonneg]
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hsq1 := sqrt_le_sqrt_of_nonneg ha2r_pos.le (show a - 2 * r ≤ s - x + a by linarith)
  have hsq2 := sqrt_le_sqrt_of_nonneg (ha2r_pos.le.trans (by linarith))
    (show s - x + a ≤ a + 2 * r by linarith)
  have hout_plus_pos : 0 ≤ a - r + Real.sqrt (a - 2 * r) := by linarith
  have hout_minus_pos : 0 ≤ a - r - Real.sqrt (a + 2 * r) := by linarith
  refine ⟨⟨sqrt_le_sqrt_of_nonneg hout_plus_pos
      (show a - r + Real.sqrt (a - 2 * r) ≤ a - y + Real.sqrt (s - x + a) by linarith),
    sqrt_le_sqrt_of_nonneg
      (hout_plus_pos.trans
        (show a - r + Real.sqrt (a - 2 * r) ≤ a - y + Real.sqrt (s - x + a) by linarith))
      (show a - y + Real.sqrt (s - x + a) ≤ a + r + Real.sqrt (a + 2 * r) by linarith)⟩,
    ⟨sqrt_le_sqrt_of_nonneg hout_minus_pos
      (show a - r - Real.sqrt (a + 2 * r) ≤ a - y - Real.sqrt (s - x + a) by linarith),
    sqrt_le_sqrt_of_nonneg
      (hout_minus_pos.trans
        (show a - r - Real.sqrt (a + 2 * r) ≤ a - y - Real.sqrt (s - x + a) by linarith))
      (show a - y - Real.sqrt (s - x + a) ≤ a + r - Real.sqrt (a - 2 * r) by linarith)⟩⟩

/-- Uniform $(x, y, s)$-bounds $\Theta_z^{++,\min}(w) \le \Theta_z^{++}(w, x, y, s) \le
\Theta_z^{++,\max}(w)$ for $a > 5 + 2\sqrt{5}$ and $|x|, |y|, |s| \le r(a)$. -/
theorem thetaZPP_bounds {a w x y s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    thetaZPPMin a (devaneyRadius a) w ≤ thetaZPP a w x y s ∧
      thetaZPP a w x y s ≤ thetaZPPMax a (devaneyRadius a) w := by
  obtain ⟨⟨h1, h2⟩, _⟩ := thetaZ_outer_sqrt_uniform_bounds ha hx hy hs
  simp only [thetaZPPMin_apply, thetaZPP_apply, thetaZPPMax_apply]
  exact ⟨by linarith, by linarith⟩

/-- Uniform $(x, y, s)$-bounds $\Theta_z^{+-,\min}(w) \le \Theta_z^{+-}(w, x, y, s) \le
\Theta_z^{+-,\max}(w)$ for $a > 5 + 2\sqrt{5}$ and $|x|, |y|, |s| \le r(a)$. -/
theorem thetaZPM_bounds {a w x y s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    thetaZPMMin a (devaneyRadius a) w ≤ thetaZPM a w x y s ∧
      thetaZPM a w x y s ≤ thetaZPMMax a (devaneyRadius a) w := by
  obtain ⟨_, h1, h2⟩ := thetaZ_outer_sqrt_uniform_bounds ha hx hy hs
  simp only [thetaZPMMin_apply, thetaZPM_apply, thetaZPMMax_apply]
  exact ⟨by linarith, by linarith⟩

/-- Uniform $(x, y, s)$-bounds $\Theta_z^{-+,\min}(w) \le \Theta_z^{-+}(w, x, y, s) \le
\Theta_z^{-+,\max}(w)$ for $a > 5 + 2\sqrt{5}$ and $|x|, |y|, |s| \le r(a)$. -/
theorem thetaZMP_bounds {a w x y s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    thetaZMPMin a (devaneyRadius a) w ≤ thetaZMP a w x y s ∧
      thetaZMP a w x y s ≤ thetaZMPMax a (devaneyRadius a) w := by
  obtain ⟨⟨h1, h2⟩, _⟩ := thetaZ_outer_sqrt_uniform_bounds ha hx hy hs
  simp only [thetaZMPMin_apply, thetaZMP_apply, thetaZMPMax_apply]
  exact ⟨by linarith, by linarith⟩

/-- Uniform $(x, y, s)$-bounds $\Theta_z^{--,\min}(w) \le \Theta_z^{--}(w, x, y, s) \le
\Theta_z^{--,\max}(w)$ for $a > 5 + 2\sqrt{5}$ and $|x|, |y|, |s| \le r(a)$. -/
theorem thetaZMM_bounds {a w x y s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hy : |y| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    thetaZMMMin a (devaneyRadius a) w ≤ thetaZMM a w x y s ∧
      thetaZMM a w x y s ≤ thetaZMMMax a (devaneyRadius a) w := by
  obtain ⟨_, h1, h2⟩ := thetaZ_outer_sqrt_uniform_bounds ha hx hy hs
  simp only [thetaZMMMin_apply, thetaZMM_apply, thetaZMMMax_apply]
  exact ⟨by linarith, by linarith⟩

/-- Boundary identity $\Theta_z^{++,\max}(w) = \Lambda_z^{+,\max}(w)$ at $r = r(a)$. -/
theorem thetaZPPMax_eq_lambdaZPosMax {a : ℝ} (ha : devaneyThreshold < a) (w : ℝ) :
    thetaZPPMax a (devaneyRadius a) w = lambdaZPosMax a (devaneyRadius a) w := by
  set r := devaneyRadius a
  have ha1 : -1 ≤ a := by linarith [nine_lt_devaneyThreshold.trans ha]
  have hr : 0 ≤ r := (devaneyRadius_pos a).le
  have h1 : Real.sqrt (a + 2 * r) = r := by rw [← devaneyRadius_sq ha1, Real.sqrt_sq hr]
  have h2 : a + r + r = a + 2 * r := by ring
  simp only [thetaZPPMax_apply, lambdaZPosMax_apply, h1, h2]

/-- Boundary identity $\Theta_z^{++,\max}(w) = \Gamma_z^{\max}(w)$ at $r = r(a)$. -/
theorem thetaZPPMax_eq_gammaZMax {a : ℝ} (ha : devaneyThreshold < a) (w : ℝ) :
    thetaZPPMax a (devaneyRadius a) w = gammaZMax a (devaneyRadius a) w :=
  (thetaZPPMax_eq_lambdaZPosMax ha w).trans (lambdaZPosMax_eq_gammaZMax ha w)

/-- Boundary identity $\Theta_z^{+-,\min}(w) = \Lambda_z^{+,\min}(w)$ at $r = r(a)$. -/
theorem thetaZPMMin_eq_lambdaZPosMin {a : ℝ} (ha : devaneyThreshold < a) (w : ℝ) :
    thetaZPMMin a (devaneyRadius a) w = lambdaZPosMin a (devaneyRadius a) w := by
  set r := devaneyRadius a
  have ha1 : -1 ≤ a := by linarith [nine_lt_devaneyThreshold.trans ha]
  have hr : 0 ≤ r := (devaneyRadius_pos a).le
  have h1 : Real.sqrt (a + 2 * r) = r := by rw [← devaneyRadius_sq ha1, Real.sqrt_sq hr]
  have h2 : a - r - r = a - 2 * r := by ring
  simp only [thetaZPMMin_apply, lambdaZPosMin_apply, h1, h2]

/-- Boundary identity $\Theta_z^{-+,\min}(w) = \Lambda_z^{-,\min}(w)$ at $r = r(a)$. -/
theorem thetaZMPMin_eq_lambdaZNegMin {a : ℝ} (ha : devaneyThreshold < a) (w : ℝ) :
    thetaZMPMin a (devaneyRadius a) w = lambdaZNegMin a (devaneyRadius a) w := by
  set r := devaneyRadius a
  have ha1 : -1 ≤ a := by linarith [nine_lt_devaneyThreshold.trans ha]
  have hr : 0 ≤ r := (devaneyRadius_pos a).le
  have h1 : Real.sqrt (a + 2 * r) = r := by rw [← devaneyRadius_sq ha1, Real.sqrt_sq hr]
  have h2 : a + r + r = a + 2 * r := by ring
  simp only [thetaZMPMin_apply, lambdaZNegMin_apply, h1, h2]

/-- Boundary identity $\Theta_z^{-+,\min}(w) = \Gamma_z^{\min}(w)$ at $r = r(a)$. -/
theorem thetaZMPMin_eq_gammaZMin {a : ℝ} (ha : devaneyThreshold < a) (w : ℝ) :
    thetaZMPMin a (devaneyRadius a) w = gammaZMin a (devaneyRadius a) w :=
  (thetaZMPMin_eq_lambdaZNegMin ha w).trans (lambdaZNegMin_eq_gammaZMin ha w)

/-- Boundary identity $\Theta_z^{--,\max}(w) = \Lambda_z^{-,\max}(w)$ at $r = r(a)$. -/
theorem thetaZMMMax_eq_lambdaZNegMax {a : ℝ} (ha : devaneyThreshold < a) (w : ℝ) :
    thetaZMMMax a (devaneyRadius a) w = lambdaZNegMax a (devaneyRadius a) w := by
  set r := devaneyRadius a
  have ha1 : -1 ≤ a := by linarith [nine_lt_devaneyThreshold.trans ha]
  have hr : 0 ≤ r := (devaneyRadius_pos a).le
  have h1 : Real.sqrt (a + 2 * r) = r := by rw [← devaneyRadius_sq ha1, Real.sqrt_sq hr]
  have h2 : a - r - r = a - 2 * r := by ring
  simp only [thetaZMMMax_apply, lambdaZNegMax_apply, h1, h2]

/-- Band-containment inequalities confining the upper four $\Theta_z$ parabolas between
$\Lambda_z^{+,\min}$ and $\Lambda_z^{+,\max}$ and the lower four $\Theta_z$ parabolas between
$\Lambda_z^{-,\min}$ and $\Lambda_z^{-,\max}$ for $a > 5 + 2\sqrt{5}$ and $|x|, |y| \le r(a)$. -/
theorem thetaZ_band_bounds {a x y : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hy : |y| ≤ devaneyRadius a) (w : ℝ) :
    thetaZPP2 a (devaneyRadius a) w x y ≤ lambdaZPosMax a (devaneyRadius a) w ∧
      lambdaZPosMin a (devaneyRadius a) w ≤ thetaZPM1 a (devaneyRadius a) w x y ∧
      thetaZMM2 a (devaneyRadius a) w x y ≤ lambdaZNegMax a (devaneyRadius a) w ∧
      lambdaZNegMin a (devaneyRadius a) w ≤ thetaZMP1 a (devaneyRadius a) w x y := by
  set r := devaneyRadius a
  have hr_abs : |r| ≤ r := le_of_eq (abs_of_pos (devaneyRadius_pos a))
  have h1 : thetaZPP2 a r w x y = thetaZPP a w x y r := rfl
  have h2 : thetaZPM1 a r w x y = thetaZPM a w x y r := rfl
  have h3 : thetaZMM2 a r w x y = thetaZMM a w x y r := rfl
  have h4 : thetaZMP1 a r w x y = thetaZMP a w x y r := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, ← thetaZPPMax_eq_lambdaZPosMax ha w]
    exact (thetaZPP_bounds ha hx hy hr_abs).2
  · rw [h2, ← thetaZPMMin_eq_lambdaZPosMin ha w]
    exact (thetaZPM_bounds ha hx hy hr_abs).1
  · rw [h3, ← thetaZMMMax_eq_lambdaZNegMax ha w]
    exact (thetaZMM_bounds ha hx hy hr_abs).2
  · rw [h4, ← thetaZMPMin_eq_lambdaZNegMin ha w]
    exact (thetaZMP_bounds ha hx hy hr_abs).1

/-! ### Eight-Slice Crossing Theorem for $f_{\mathrm{IV}}$ -/

/-- Eight strictly ordered continuous vertical branch maps $\psi_0 < \psi_1 < \dots < \psi_7$ over
$(x, y, z) \in [-r, r]^3$ solving $f_{\mathrm{IV}}(x_0, y_0, z_0, w_v) = (x, y, z, w)$ in
$[-r, r]^4$. -/
private noncomputable def henonMapIVBranch (a w_v : ℝ) (i : Fin 8)
    (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 1) :=
  let r1 := Real.sqrt (a - u 0 - w_v)
  let r2m := Real.sqrt (a - u 1 - r1)
  let r2p := Real.sqrt (a - u 1 + r1)
  match i with
  | ⟨0, _⟩ => vec1 (-Real.sqrt (a - u 2 + r2p))
  | ⟨1, _⟩ => vec1 (-Real.sqrt (a - u 2 + r2m))
  | ⟨2, _⟩ => vec1 (-Real.sqrt (a - u 2 - r2m))
  | ⟨3, _⟩ => vec1 (-Real.sqrt (a - u 2 - r2p))
  | ⟨4, _⟩ => vec1 (Real.sqrt (a - u 2 - r2p))
  | ⟨5, _⟩ => vec1 (Real.sqrt (a - u 2 - r2m))
  | ⟨6, _⟩ => vec1 (Real.sqrt (a - u 2 + r2m))
  | ⟨7, _⟩ => vec1 (Real.sqrt (a - u 2 + r2p))

/-- Four-dimensional triply folded horseshoe crossing theorem: for $a > 5 + 2\sqrt{5}$ and
$r = 1 + \sqrt{1 + a}$, the image of every horizontal disk
$d(v) \subseteq [-r, r]^3 \times [-r, r]$ under $f_{\mathrm{IV}}(a, a, a)$ intersects the
hypercube $[-r, r]^4$ in eight pairwise disjoint horizontal slices. -/
theorem henonMapIV_hasDisjointHorizontalSlices {a : ℝ} (ha : devaneyThreshold < a) :
    HasDisjointHorizontalSlices 8
      (split4_3_1 ∘ henonMapIV a a a ∘ split4_3_1.symm)
      (hypercube 3 (devaneyRadius a)) (hypercube 1 (devaneyRadius a)) := by
  let r := devaneyRadius a
  have hr_nonneg : 0 ≤ r := (devaneyRadius_pos a).le
  rw [hasDisjointHorizontalSlices_iff]
  intro v hv
  let w_v := v 0
  have hw_v : |w_v| ≤ r := mem_hypercube_iff.mp hv 0
  let ψ : Fin 8 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) := henonMapIVBranch a w_v
  have hrad3 : ∀ u : EuclideanSpace ℝ (Fin 3), u ∈ hypercube 3 r →
      let r1 := Real.sqrt (a - u 0 - w_v)
      let r2m := Real.sqrt (a - u 1 - r1)
      let r2p := Real.sqrt (a - u 1 + r1)
      let c1 := Real.sqrt (a - u 2 - r2p)
      let c2 := Real.sqrt (a - u 2 - r2m)
      let c3 := Real.sqrt (a - u 2 + r2m)
      let c4 := Real.sqrt (a - u 2 + r2p)
      0 < c1 ∧ c1 < c2 ∧ c2 < c3 ∧ c3 < c4 ∧ c4 ≤ r := by
    intro u hu
    have hx : |u 0| ≤ r := mem_hypercube_iff.mp hu 0
    have hy : |u 1| ≤ r := mem_hypercube_iff.mp hu 1
    have hz : |u 2| ≤ r := mem_hypercube_iff.mp hu 2
    obtain ⟨hr1_pos, hr1_le⟩ := sqrt_devaney_radicand_bounds ha hx hw_v
    have hr1_abs : |Real.sqrt (a - u 0 - w_v)| ≤ r := by rw [abs_of_pos hr1_pos]; exact hr1_le
    have hr1_neg_abs : |-Real.sqrt (a - u 0 - w_v)| ≤ r := by simpa using hr1_abs
    obtain ⟨hr2m_rad_pos, _⟩ := devaney_radicand_bounds ha hy hr1_abs
    obtain ⟨_, hr2p_rad_le⟩ := devaney_radicand_bounds ha hy hr1_neg_abs
    have hr2p_rad_eq : a - u 1 - -Real.sqrt (a - u 0 - w_v) =
        a - u 1 + Real.sqrt (a - u 0 - w_v) := by ring
    rw [hr2p_rad_eq] at hr2p_rad_le
    have hr2m_pos : 0 < Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v)) :=
      Real.sqrt_pos.mpr hr2m_rad_pos
    have hr2m_lt_r2p : Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v)) <
        Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v)) :=
      Real.sqrt_lt_sqrt hr2m_rad_pos.le (by linarith)
    have hr2p_le : Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v)) ≤ r :=
      (Real.sqrt_le_sqrt hr2p_rad_le).trans_eq (Real.sqrt_sq hr_nonneg)
    have hr2p_pos : 0 < Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v)) :=
      hr2m_pos.trans hr2m_lt_r2p
    have hr2p_abs : |Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v))| ≤ r := by
      rw [abs_of_pos hr2p_pos]; exact hr2p_le
    have hr2p_neg_abs : |-Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v))| ≤ r := by
      simpa using hr2p_abs
    obtain ⟨hc1_rad_pos, _⟩ := devaney_radicand_bounds ha hz hr2p_abs
    obtain ⟨_, hc4_rad_le⟩ := devaney_radicand_bounds ha hz hr2p_neg_abs
    have hc4_rad_eq :
        a - u 2 - -Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v)) =
          a - u 2 + Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v)) := by ring
    rw [hc4_rad_eq] at hc4_rad_le
    refine ⟨Real.sqrt_pos.mpr hc1_rad_pos,
      Real.sqrt_lt_sqrt hc1_rad_pos.le (by linarith),
      Real.sqrt_lt_sqrt (by linarith) (by linarith),
      Real.sqrt_lt_sqrt (by linarith) (by linarith),
      (Real.sqrt_le_sqrt hc4_rad_le).trans_eq (Real.sqrt_sq hr_nonneg)⟩
  refine ⟨fun i ↦ horizontalSliceGraph (hypercube 3 r) (ψ i), ?_, ?_, ?_⟩
  · intro i
    refine isHorizontalSlice_horizontalSliceGraph ?_ ?_
    · have c0 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) := continuous_coord 0
      have c1 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) := continuous_coord 1
      have c2 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) := continuous_coord 2
      have cr1 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (a - u 0 - w_v)) :=
        Real.continuous_sqrt.comp ((continuous_const.sub c0).sub continuous_const)
      have cr2m : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦
          Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v))) :=
        Real.continuous_sqrt.comp ((continuous_const.sub c1).sub cr1)
      have cr2p : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦
          Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v))) :=
        Real.continuous_sqrt.comp ((continuous_const.sub c1).add cr1)
      have cc1 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦
          Real.sqrt (a - u 2 - Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v)))) :=
        Real.continuous_sqrt.comp ((continuous_const.sub c2).sub cr2p)
      have cc2 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦
          Real.sqrt (a - u 2 - Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v)))) :=
        Real.continuous_sqrt.comp ((continuous_const.sub c2).sub cr2m)
      have cc3 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦
          Real.sqrt (a - u 2 + Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v)))) :=
        Real.continuous_sqrt.comp ((continuous_const.sub c2).add cr2m)
      have cc4 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦
          Real.sqrt (a - u 2 + Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v)))) :=
        Real.continuous_sqrt.comp ((continuous_const.sub c2).add cr2p)
      fin_cases i
      · exact (continuous_vec1 cc4.neg).continuousOn
      · exact (continuous_vec1 cc3.neg).continuousOn
      · exact (continuous_vec1 cc2.neg).continuousOn
      · exact (continuous_vec1 cc1.neg).continuousOn
      · exact (continuous_vec1 cc1).continuousOn
      · exact (continuous_vec1 cc2).continuousOn
      · exact (continuous_vec1 cc3).continuousOn
      · exact (continuous_vec1 cc4).continuousOn
    · intro u hu
      obtain ⟨hc1_pos, hc12, hc23, hc34, hc4_le⟩ := hrad3 u hu
      have hc2_pos := hc1_pos.trans hc12
      have hc3_pos := hc2_pos.trans hc23
      have hc4_pos := hc3_pos.trans hc34
      have hc3_le := hc34.le.trans hc4_le
      have hc2_le := hc23.le.trans hc3_le
      have hc1_le := hc12.le.trans hc2_le
      rw [mem_hypercube_iff]
      intro j; fin_cases j
      fin_cases i
      · simpa [ψ, henonMapIVBranch, abs_of_pos hc4_pos] using hc4_le
      · simpa [ψ, henonMapIVBranch, abs_of_pos hc3_pos] using hc3_le
      · simpa [ψ, henonMapIVBranch, abs_of_pos hc2_pos] using hc2_le
      · simpa [ψ, henonMapIVBranch, abs_of_pos hc1_pos] using hc1_le
      · simpa [ψ, henonMapIVBranch, abs_of_pos hc1_pos] using hc1_le
      · simpa [ψ, henonMapIVBranch, abs_of_pos hc2_pos] using hc2_le
      · simpa [ψ, henonMapIVBranch, abs_of_pos hc3_pos] using hc3_le
      · simpa [ψ, henonMapIVBranch, abs_of_pos hc4_pos] using hc4_le
  · refine pairwise_disjoint_horizontalSliceGraph_of_strictMono fun u hu ↦ ?_
    obtain ⟨hc1_pos, hc12, hc23, hc34, _⟩ := hrad3 u hu
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i <;>
      · simp only [Fin.castSucc_mk, Fin.succ, ψ, henonMapIVBranch, vec1_zero]
        linarith
  · ext ⟨u, w⟩
    simp only [mem_inter_iff, mem_image, mem_horizontalDisk_iff, mem_hypercylinder_iff,
      mem_iUnion, mem_horizontalSliceGraph_iff, Function.comp_apply]
    constructor
    · rintro ⟨⟨⟨u₀, v₀⟩, ⟨_, hv₀⟩, hmap⟩, hu, _⟩
      dsimp only at hv₀
      rw [hv₀, split4_3_1_symm_apply, henonMapIV_apply, split4_3_1_apply, Prod.mk.injEq] at hmap
      obtain ⟨hu_eq, hw_eq⟩ := hmap
      have hx_eq : u 0 = a - u₀ 0 ^ 2 - w_v := by simpa using congr_arg (fun p ↦ p 0) hu_eq.symm
      have hy_eq : u 1 = a - u₀ 1 ^ 2 - u₀ 0 := by simpa using congr_arg (fun p ↦ p 1) hu_eq.symm
      have hz_eq : u 2 = a - u₀ 2 ^ 2 - u₀ 1 := by simpa using congr_arg (fun p ↦ p 2) hu_eq.symm
      have hw0_eq : w 0 = u₀ 2 := by simpa using congr_arg (fun p ↦ p 0) hw_eq.symm
      have hx_abs : |u 0| ≤ r := mem_hypercube_iff.mp hu 0
      have hy_abs : |u 1| ≤ r := mem_hypercube_iff.mp hu 1
      have hz_abs : |u 2| ≤ r := mem_hypercube_iff.mp hu 2
      obtain ⟨hr1_pos, hr1_le⟩ := sqrt_devaney_radicand_bounds ha hx_abs hw_v
      have hrad1_nonneg : 0 ≤ a - u 0 - w_v := (devaney_radicand_bounds ha hx_abs hw_v).1.le
      have hx0_sq : u₀ 0 ^ 2 = Real.sqrt (a - u 0 - w_v) ^ 2 := by
        rw [Real.sq_sqrt hrad1_nonneg]; linarith
      have hr1_abs : |Real.sqrt (a - u 0 - w_v)| ≤ r := by rw [abs_of_pos hr1_pos]; exact hr1_le
      have hr1_neg_abs : |-Real.sqrt (a - u 0 - w_v)| ≤ r := by simpa using hr1_abs
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx0_sq with hx0_pos | hx0_neg
      · obtain ⟨hr2m_pos, hr2m_le⟩ := sqrt_devaney_radicand_bounds ha hy_abs hr1_abs
        have hrad2m_nonneg : 0 ≤ a - u 1 - Real.sqrt (a - u 0 - w_v) :=
          (devaney_radicand_bounds ha hy_abs hr1_abs).1.le
        have hy0_sq : u₀ 1 ^ 2 = Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v)) ^ 2 := by
          rw [Real.sq_sqrt hrad2m_nonneg]; linarith
        have hr2m_abs : |Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v))| ≤ r := by
          rw [abs_of_pos hr2m_pos]; exact hr2m_le
        have hr2m_neg_abs : |-Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v))| ≤ r := by
          simpa using hr2m_abs
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy0_sq with hy0_pos | hy0_neg
        · have hrad3_nonneg :
              0 ≤ a - u 2 - Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v)) :=
            (devaney_radicand_bounds ha hz_abs hr2m_abs).1.le
          have hw_sq : w 0 ^ 2 =
              Real.sqrt (a - u 2 - Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v))) ^ 2 := by
            rw [Real.sq_sqrt hrad3_nonneg, hw0_eq]; linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq with hw_pos | hw_neg
          · exact ⟨5, hu, ext_fin1 (by simp [ψ, henonMapIVBranch, hw_pos])⟩
          · exact ⟨2, hu, ext_fin1 (by simp [ψ, henonMapIVBranch, hw_neg])⟩
        · have hrad3_nonneg :
              0 ≤ a - u 2 + Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v)) := by
            linarith [(devaney_radicand_bounds ha hz_abs hr2m_neg_abs).1]
          have hw_sq : w 0 ^ 2 =
              Real.sqrt (a - u 2 + Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v))) ^ 2 := by
            rw [Real.sq_sqrt hrad3_nonneg, hw0_eq]; linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq with hw_pos | hw_neg
          · exact ⟨6, hu, ext_fin1 (by simp [ψ, henonMapIVBranch, hw_pos])⟩
          · exact ⟨1, hu, ext_fin1 (by simp [ψ, henonMapIVBranch, hw_neg])⟩
      · obtain ⟨hr2p_pos_sub, hr2p_le_sub⟩ := sqrt_devaney_radicand_bounds ha hy_abs hr1_neg_abs
        have hr2p_eq : a - u 1 - -Real.sqrt (a - u 0 - w_v) =
            a - u 1 + Real.sqrt (a - u 0 - w_v) := by ring
        rw [hr2p_eq] at hr2p_pos_sub hr2p_le_sub
        have hrad2p_nonneg : 0 ≤ a - u 1 + Real.sqrt (a - u 0 - w_v) := by
          linarith [(devaney_radicand_bounds ha hy_abs hr1_neg_abs).1]
        have hy0_sq : u₀ 1 ^ 2 = Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v)) ^ 2 := by
          rw [Real.sq_sqrt hrad2p_nonneg]; linarith
        have hr2p_abs : |Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v))| ≤ r := by
          rw [abs_of_pos hr2p_pos_sub]; exact hr2p_le_sub
        have hr2p_neg_abs : |-Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v))| ≤ r := by
          simpa using hr2p_abs
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy0_sq with hy0_pos | hy0_neg
        · have hrad3_nonneg :
              0 ≤ a - u 2 - Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v)) :=
            (devaney_radicand_bounds ha hz_abs hr2p_abs).1.le
          have hw_sq : w 0 ^ 2 =
              Real.sqrt (a - u 2 - Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v))) ^ 2 := by
            rw [Real.sq_sqrt hrad3_nonneg, hw0_eq]; linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq with hw_pos | hw_neg
          · exact ⟨4, hu, ext_fin1 (by simp [ψ, henonMapIVBranch, hw_pos])⟩
          · exact ⟨3, hu, ext_fin1 (by simp [ψ, henonMapIVBranch, hw_neg])⟩
        · have hrad3_nonneg :
              0 ≤ a - u 2 + Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v)) := by
            linarith [(devaney_radicand_bounds ha hz_abs hr2p_neg_abs).1]
          have hw_sq : w 0 ^ 2 =
              Real.sqrt (a - u 2 + Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v))) ^ 2 := by
            rw [Real.sq_sqrt hrad3_nonneg, hw0_eq]; linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq with hw_pos | hw_neg
          · exact ⟨7, hu, ext_fin1 (by simp [ψ, henonMapIVBranch, hw_pos])⟩
          · exact ⟨0, hu, ext_fin1 (by simp [ψ, henonMapIVBranch, hw_neg])⟩
    · rintro ⟨i, hu, rfl⟩
      have hx_abs : |u 0| ≤ r := mem_hypercube_iff.mp hu 0
      have hy_abs : |u 1| ≤ r := mem_hypercube_iff.mp hu 1
      have hz_abs : |u 2| ≤ r := mem_hypercube_iff.mp hu 2
      obtain ⟨hr1_pos, hr1_le⟩ := sqrt_devaney_radicand_bounds ha hx_abs hw_v
      have hrad1_nonneg : 0 ≤ a - u 0 - w_v := (devaney_radicand_bounds ha hx_abs hw_v).1.le
      have hr1_abs : |Real.sqrt (a - u 0 - w_v)| ≤ r := by rw [abs_of_pos hr1_pos]; exact hr1_le
      have hr1_neg_abs : |-Real.sqrt (a - u 0 - w_v)| ≤ r := by simpa using hr1_abs
      obtain ⟨hr2m_pos, hr2m_le⟩ := sqrt_devaney_radicand_bounds ha hy_abs hr1_abs
      obtain ⟨hr2p_pos, hr2p_le⟩ := sqrt_devaney_radicand_bounds ha hy_abs hr1_neg_abs
      have hr2p_eq : a - u 1 - -Real.sqrt (a - u 0 - w_v) =
          a - u 1 + Real.sqrt (a - u 0 - w_v) := by ring
      rw [hr2p_eq] at hr2p_pos hr2p_le
      have hrad2m_nonneg : 0 ≤ a - u 1 - Real.sqrt (a - u 0 - w_v) :=
        (devaney_radicand_bounds ha hy_abs hr1_abs).1.le
      have hrad2p_nonneg : 0 ≤ a - u 1 + Real.sqrt (a - u 0 - w_v) := by
        linarith [(devaney_radicand_bounds ha hy_abs hr1_neg_abs).1]
      have hr2m_abs : |Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v))| ≤ r := by
        rw [abs_of_pos hr2m_pos]; exact hr2m_le
      have hr2m_neg_abs : |-Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v))| ≤ r := by
        simpa using hr2m_abs
      have hr2p_abs : |Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v))| ≤ r := by
        rw [abs_of_pos hr2p_pos]; exact hr2p_le
      have hr2p_neg_abs : |-Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v))| ≤ r := by
        simpa using hr2p_abs
      have hc1_nonneg : 0 ≤ a - u 2 - Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v)) :=
        (devaney_radicand_bounds ha hz_abs hr2p_abs).1.le
      have hc2_nonneg : 0 ≤ a - u 2 - Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v)) :=
        (devaney_radicand_bounds ha hz_abs hr2m_abs).1.le
      have hc3_nonneg : 0 ≤ a - u 2 + Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v)) := by
        linarith [(devaney_radicand_bounds ha hz_abs hr2m_neg_abs).1]
      have hc4_nonneg : 0 ≤ a - u 2 + Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v)) := by
        linarith [(devaney_radicand_bounds ha hz_abs hr2p_neg_abs).1]
      obtain ⟨hc1_pos, hc12, hc23, hc34, hc4_le⟩ := hrad3 u hu
      have hc2_pos := hc1_pos.trans hc12
      have hc3_pos := hc2_pos.trans hc23
      have hc4_pos := hc3_pos.trans hc34
      have hc3_le := hc34.le.trans hc4_le
      have hc2_le := hc23.le.trans hc3_le
      have hc1_le := hc12.le.trans hc2_le
      have hψ_mem : ψ i u ∈ hypercube 1 r := by
        rw [mem_hypercube_iff]
        intro j; fin_cases j
        fin_cases i
        · simpa [ψ, henonMapIVBranch, abs_of_pos hc4_pos] using hc4_le
        · simpa [ψ, henonMapIVBranch, abs_of_pos hc3_pos] using hc3_le
        · simpa [ψ, henonMapIVBranch, abs_of_pos hc2_pos] using hc2_le
        · simpa [ψ, henonMapIVBranch, abs_of_pos hc1_pos] using hc1_le
        · simpa [ψ, henonMapIVBranch, abs_of_pos hc1_pos] using hc1_le
        · simpa [ψ, henonMapIVBranch, abs_of_pos hc2_pos] using hc2_le
        · simpa [ψ, henonMapIVBranch, abs_of_pos hc3_pos] using hc3_le
        · simpa [ψ, henonMapIVBranch, abs_of_pos hc4_pos] using hc4_le
      let x₀ : ℝ := match i with
        | ⟨0, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨7, _⟩ => -Real.sqrt (a - u 0 - w_v)
        | ⟨1, _⟩ | ⟨2, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => Real.sqrt (a - u 0 - w_v)
      let y₀ : ℝ := match i with
        | ⟨0, _⟩ | ⟨7, _⟩ => -Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v))
        | ⟨1, _⟩ | ⟨6, _⟩ => -Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v))
        | ⟨2, _⟩ | ⟨5, _⟩ => Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - w_v))
        | ⟨3, _⟩ | ⟨4, _⟩ => Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - w_v))
      have hx₀_abs : |x₀| ≤ r := by
        fin_cases i <;> simp only [x₀, abs_neg, abs_of_pos hr1_pos] <;> exact hr1_le
      have hy₀_abs : |y₀| ≤ r := by
        fin_cases i
        · simp only [y₀, abs_neg, abs_of_pos hr2p_pos]; exact hr2p_le
        · simp only [y₀, abs_neg, abs_of_pos hr2m_pos]; exact hr2m_le
        · simp only [y₀, abs_of_pos hr2m_pos]; exact hr2m_le
        · simp only [y₀, abs_of_pos hr2p_pos]; exact hr2p_le
        · simp only [y₀, abs_of_pos hr2p_pos]; exact hr2p_le
        · simp only [y₀, abs_of_pos hr2m_pos]; exact hr2m_le
        · simp only [y₀, abs_neg, abs_of_pos hr2m_pos]; exact hr2m_le
        · simp only [y₀, abs_neg, abs_of_pos hr2p_pos]; exact hr2p_le
      have hu₀_mem : vec3 x₀ y₀ (ψ i u 0) ∈ hypercube 3 r := by
        rw [mem_hypercube_iff]
        intro j; fin_cases j
        · simpa using hx₀_abs
        · simpa using hy₀_abs
        · simpa using mem_hypercube_iff.mp hψ_mem 0
      refine ⟨⟨(vec3 x₀ y₀ (ψ i u 0), v), ⟨hu₀_mem, rfl⟩, ?_⟩, hu, hψ_mem⟩
      rw [split4_3_1_symm_apply, vec3_zero, vec3_one, vec3_two, henonMapIV_apply,
        split4_3_1_apply, Prod.mk.injEq]
      refine ⟨ext_fin3 ?_ ?_ ?_, by simp⟩
      · fin_cases i <;>
          simp only [vec3_zero, vec4_zero, x₀, even_two.neg_pow,
            Real.sq_sqrt hrad1_nonneg, w_v] <;> ring
      · fin_cases i <;>
          simp only [vec3_one, vec4_one, x₀, y₀, even_two.neg_pow,
            Real.sq_sqrt hrad2m_nonneg, Real.sq_sqrt hrad2p_nonneg] <;> ring
      · fin_cases i <;>
          simp only [vec3_two, vec4_two, y₀, ψ, henonMapIVBranch, vec1_zero, even_two.neg_pow,
            Real.sq_sqrt hc1_nonneg, Real.sq_sqrt hc2_nonneg,
            Real.sq_sqrt hc3_nonneg, Real.sq_sqrt hc4_nonneg] <;> ring

/-! ### Concrete Intended-Domain Instantiation -/

/-- Explicit parameter witness $5 + 2\sqrt{5} < 10$ for the four-dimensional triply folded Hénon
regime. -/
private theorem ten_gt_devaneyThreshold_iv : devaneyThreshold < 10 := by
  rw [devaneyThreshold_def]
  have h : 2 * Real.sqrt 5 < 5 := by
    have hsq : Real.sqrt 5 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  linarith

/-- Concrete instantiation of the eight-slice triply folded horseshoe theorem at
$a_0 = a_1 = a_2 = 10$. -/
theorem henonMapIV_ten_hasDisjointHorizontalSlices :
    HasDisjointHorizontalSlices 8
      (split4_3_1 ∘ henonMapIV 10 10 10 ∘ split4_3_1.symm)
      (hypercube 3 (devaneyRadius 10)) (hypercube 1 (devaneyRadius 10)) :=
  henonMapIV_hasDisjointHorizontalSlices ten_gt_devaneyThreshold_iv

/-- For $a > 5 + 2\sqrt{5}$ and $r = 1 + \sqrt{1 + a}$, the intersection
$f_{\mathrm{IV}}(a, a, a)([-r, r]^4) \cap [-r, r]^4$ decomposes into eight pairwise disjoint
horizontal slabs of $[-r, r]^3 \times [-r, r]$. -/
theorem henonMapIV_disjoint_horizontalSlabs {a : ℝ} (ha : devaneyThreshold < a) :
    let f := henonMapIVHomeomorph a a a
    let R := hypercube 4 (devaneyRadius a)
    ∃ H : Fin 8 → Set (EuclideanSpace ℝ (Fin 4)),
      (∀ i : Fin 8,
        IsHorizontalSlab (hypercube 3 (devaneyRadius a)) (hypercube 1 (devaneyRadius a))
          (split4_3_1 '' H i)) ∧
      Pairwise (Disjoint on H) ∧
      f '' R ∩ R = ⋃ i : Fin 8, H i := by
  have hr : 0 < devaneyRadius a := devaneyRadius_pos a
  refine exists_disjoint_horizontalSlabs_of_split split4_3_1 (henonMapIVHomeomorph a a a)
    (split4_3_1_image_hypercube _) (isTopologicalDisk_hypercube hr)
    (isTopologicalDisk_hypercube hr) ?_
  have hfn : ⇑(split4_3_1.symm.trans ((henonMapIVHomeomorph a a a).trans split4_3_1)) =
      split4_3_1 ∘ henonMapIV a a a ∘ split4_3_1.symm := by
    funext q; simp
  rw [hfn]
  exact henonMapIV_hasDisjointHorizontalSlices ha

/-- For $a > 5 + 2\sqrt{5}$ and $r = 1 + \sqrt{1 + a}$, the four-dimensional triply folded Hénon
homeomorphism $f_{\mathrm{IV}}(a, a, a)$ admits a nonempty compact invariant set
$\Lambda \subseteq \bigcap_{k \in \mathbb{Z}} f_{\mathrm{IV}}^k([-r, r]^4)$ on which
$f_{\mathrm{IV}}|_{\Lambda}$ is semi-conjugate to the full shift on eight symbols. -/
theorem henonMapIV_semiconj_eightShift {a : ℝ} (ha : devaneyThreshold < a) :
    let f := henonMapIVHomeomorph a a a
    let R := hypercube 4 (devaneyRadius a)
    ∃ (Λ : Set (EuclideanSpace ℝ (Fin 4))) (hmaps : MapsTo f Λ Λ),
      Λ.Nonempty ∧ IsCompact Λ ∧ f '' Λ = Λ ∧
      Λ ⊆ (⋂ k : ℤ, ⇑(f ^ k) '' R) ∧
      Dynamics.IsTopologicalFactor
        (SymbolicDynamics.FullShift.shift (A := Fin 8) (1 : ℤ))
        (hmaps.restrict f Λ Λ) := by
  have hr : 0 < devaneyRadius a := devaneyRadius_pos a
  refine exists_invariant_semiconj_fullShift_of_split split4_3_1 (henonMapIVHomeomorph a a a)
    (split4_3_1_image_hypercube _) (isTopologicalDisk_hypercube hr)
    (isTopologicalDisk_hypercube hr) ?_
  have hfn : ⇑(split4_3_1.symm.trans ((henonMapIVHomeomorph a a a).trans split4_3_1)) =
      split4_3_1 ∘ henonMapIV a a a ∘ split4_3_1.symm := by
    funext q; simp
  rw [hfn]
  exact henonMapIV_hasDisjointHorizontalSlices ha

end Papers.arxiv_2509_08251
