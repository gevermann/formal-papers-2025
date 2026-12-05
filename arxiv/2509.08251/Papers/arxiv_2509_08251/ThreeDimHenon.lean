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
# Three-Dimensional Singly and Doubly Folded Hénon Horseshoes

This module formalizes the hypercube product decompositions, the classical two-dimensional
Devaney–Nitecki Hénon slice crossing and topological conjugacy, the three-dimensional singly
folded Hénon horseshoe and conjugacy for $f_{\mathrm{I}}$, and the three-dimensional doubly
folded parabola geometry, four-slice horseshoe theorem, horizontal slab decompositions, and
full-shift semi-conjugacies for $f_{\mathrm{I}}$ and $f_{\mathrm{II}}$ from Jizhou Li,
Keisuke Fujioka, and Akira Shudo, *Paperfolding Structures as Templates for Horseshoes in
Multidimensional Hénon Maps* (`arXiv:2509.08251v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_08251.split2_1_1_image_hypercube`,
  `Papers.arxiv_2509_08251.split3_2_1_image_hypercube`: identification of coordinate hypercubes
  with product hypercylinders under `split2_1_1` and `split3_2_1`.
* `Papers.arxiv_2509_08251.sub_two_mul_devaneyRadius_gt_one`: strong Devaney–Nitecki gap bound
  $a - 2 r(a) > 1$ for $a > 5 + 2\sqrt{5}$.
* `Papers.arxiv_2509_08251.henon2D_hasDisjointHorizontalSlices`,
  `Papers.arxiv_2509_08251.henon2D_semiconj_twoShift`,
  `Papers.arxiv_2509_08251.henon2D_conjugate_twoShift`: two-slice horizontal crossing,
  two-shift topological semi-conjugacy, and exact Devaney–Nitecki topological conjugacy for the
  classical two-dimensional Hénon map in the regime $a_0 > 5 + 2\sqrt{5}$.
* `Papers.arxiv_2509_08251.henonMapI_hasDisjointHorizontalSlices`,
  `Papers.arxiv_2509_08251.henonMapI_disjoint_horizontalSlabs`,
  `Papers.arxiv_2509_08251.henonMapI_semiconj_twoShift`,
  `Papers.arxiv_2509_08251.henonMapI_conjugate_twoShift`: two-slice horizontal crossing,
  two-slab decomposition of $f_{\mathrm{I}}(R) \cap R$, two-shift semi-conjugacy, and exact
  two-shift topological conjugacy for the three-dimensional singly folded map $f_{\mathrm{I}}$
  when $a_0 > 5 + 2\sqrt{5}$ and $b > 1$.
* `Papers.arxiv_2509_08251.gammaY`, `Papers.arxiv_2509_08251.lambdaYPos`,
  `Papers.arxiv_2509_08251.lambdaYNeg`, `Papers.arxiv_2509_08251.gammaY_bounds`,
  `Papers.arxiv_2509_08251.lambdaYPos_bounds`, `Papers.arxiv_2509_08251.lambdaYNeg_bounds`,
  `Papers.arxiv_2509_08251.lambdaYPosMax_eq_gammaYMax`,
  `Papers.arxiv_2509_08251.lambdaYNegMin_eq_gammaYMin`: explicit parabola families in the
  $(y, z)$-slice $\Sigma^2(x)$ and their uniform extremal envelopes.
* `Papers.arxiv_2509_08251.henonMapII_hasDisjointHorizontalSlices`,
  `Papers.arxiv_2509_08251.henonMapII_disjoint_horizontalSlabs`,
  `Papers.arxiv_2509_08251.henonMapII_semiconj_fourShift`: four-slice horizontal crossing
  theorem, four-slab decomposition of $f_{\mathrm{II}}(R) \cap R$, and four-shift topological
  semi-conjugacy for the three-dimensional doubly folded Hénon map $f_{\mathrm{II}}(a, a)$
  whenever $a > 5 + 2\sqrt{5}$.

## Source correspondence

* Singly folded 3D Hénon map $f_{\mathrm{I}}$, classical 2D Hénon horseshoe, horizontal slab
  decomposition, and two-shift topological conjugacies:
  `Paperfolding.tex:463-512` (`495`, `505`, `509`, `511`).
* Doubly folded 3D Hénon map $f_{\mathrm{II}}$, four-slab decomposition of
  $f_{\mathrm{II}}(R) \cap R$, analytic disk images, parabola envelopes $\Gamma_y$ and
  $\Lambda^{\pm}_y$, main four-slice crossing theorem, and four-shift semi-conjugacy
  (`\label{f II}`,
  `\label{eq:Gamma y in terms of z s f_II}`–`\label{eq:Identical parabola bounds min}`):
  `Paperfolding.tex:604`, `608-780`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_08251

open Function Set

/-! ### Hypercube Product Decompositions -/

/-- Under `split2_1_1`, the planar square $[-r, r]^2$ corresponds to the hypercylinder
$[-r, r]^1 \times [-r, r]^1$. -/
theorem split2_1_1_image_hypercube (r : ℝ) :
    split2_1_1 '' hypercube 2 r = hypercylinder (hypercube 1 r) (hypercube 1 r) := by
  ext ⟨u, v⟩
  simp only [mem_image, mem_hypercube_iff, mem_hypercylinder_iff]
  constructor
  · rintro ⟨p, hp, hsplit⟩
    rw [split2_1_1_apply] at hsplit
    have hp0 : u = vec1 (p 0) := (Prod.mk.inj hsplit).1.symm
    have hp1 : v = vec1 (p 1) := (Prod.mk.inj hsplit).2.symm
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i; simpa [hp0] using hp 0
    · fin_cases i; simpa [hp1] using hp 1
  · rintro ⟨hu, hv⟩
    refine ⟨vec2 (u 0) (v 0), fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simpa using hu 0
      · simpa using hv 0
    · simp [vec1_eta]

/-- Inverse image identity sending $[-r, r]^1 \times [-r, r]^1$ onto $[-r, r]^2$ via
`split2_1_1.symm`. -/
theorem split2_1_1_symm_image_hypercylinder (r : ℝ) :
    split2_1_1.symm '' hypercylinder (hypercube 1 r) (hypercube 1 r) = hypercube 2 r := by
  rw [← split2_1_1_image_hypercube]
  exact split2_1_1.toEquiv.symm_image_image _

/-- Under `split3_2_1`, the cube $[-r, r]^3$ corresponds to the hypercylinder
$[-r, r]^2 \times [-r, r]^1$. -/
theorem split3_2_1_image_hypercube (r : ℝ) :
    split3_2_1 '' hypercube 3 r = hypercylinder (hypercube 2 r) (hypercube 1 r) := by
  ext ⟨u, v⟩
  simp only [mem_image, mem_hypercube_iff, mem_hypercylinder_iff]
  constructor
  · rintro ⟨p, hp, hsplit⟩
    rw [split3_2_1_apply] at hsplit
    have hu : u = vec2 (p 0) (p 1) := (Prod.mk.inj hsplit).1.symm
    have hv : v = vec1 (p 2) := (Prod.mk.inj hsplit).2.symm
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · simpa [hu] using hp 0
      · simpa [hu] using hp 1
    · fin_cases i; simpa [hv] using hp 2
  · rintro ⟨hu, hv⟩
    refine ⟨vec3 (u 0) (u 1) (v 0), fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simpa using hu 0
      · simpa using hu 1
      · simpa using hv 0
    · simp [vec2_eta, vec1_eta]

/-- Inverse image identity sending $[-r, r]^2 \times [-r, r]^1$ onto $[-r, r]^3$ via
`split3_2_1.symm`. -/
theorem split3_2_1_symm_image_hypercylinder (r : ℝ) :
    split3_2_1.symm '' hypercylinder (hypercube 2 r) (hypercube 1 r) = hypercube 3 r := by
  rw [← split3_2_1_image_hypercube]
  exact split3_2_1.toEquiv.symm_image_image _

/-! ### Private Helpers for Radical Branches and Strictly Ordered Slices -/

/-- Nonnegativity-guarded monotonicity of `Real.sqrt` avoiding negative-radicand totalization. -/
private theorem sqrt_le_sqrt_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.sqrt x ≤ Real.sqrt y := by
  rw [← Real.sqrt_sq (Real.sqrt_nonneg y)]
  exact Real.sqrt_le_sqrt (by rw [Real.sq_sqrt (hx.trans hxy)]; exact hxy)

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

/-- Square-root bound deduced from `devaney_radicand_bounds`: for $a > 5 + 2\sqrt{5}$ and
$|u|, |t| \le r(a)$, the positive root $\sqrt{a - u - t}$ lies in $(0, r(a)]$. -/
private theorem sqrt_devaney_radicand_bounds {a u t : ℝ} (ha : devaneyThreshold < a)
    (hu : |u| ≤ devaneyRadius a) (ht : |t| ≤ devaneyRadius a) :
    0 < Real.sqrt (a - u - t) ∧ Real.sqrt (a - u - t) ≤ devaneyRadius a := by
  obtain ⟨hpos, hle⟩ := devaney_radicand_bounds ha hu ht
  have hr : 0 ≤ devaneyRadius a := (devaneyRadius_pos a).le
  exact ⟨Real.sqrt_pos.mpr hpos, (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hr)⟩

/-- Strong Devaney–Nitecki gap bound $a - 2 r(a) > 1$ whenever $a > 5 + 2\sqrt{5}$. -/
theorem sub_two_mul_devaneyRadius_gt_one {a : ℝ} (ha : devaneyThreshold < a) :
    1 < a - 2 * devaneyRadius a := by
  have ha9 : 9 < a := nine_lt_devaneyThreshold.trans ha
  have h1a : 0 ≤ 1 + a := by linarith
  have hs5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsub : 1 + Real.sqrt 5 < Real.sqrt (1 + a) := by
    have hsq1 : (1 + Real.sqrt 5) ^ 2 = 6 + 2 * Real.sqrt 5 := by
      have : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hlt : (1 + Real.sqrt 5) ^ 2 < 1 + a := by
      rw [devaneyThreshold_def] at ha
      linarith
    exact (Real.lt_sqrt (by positivity)).mpr hlt
  have hkey : 2 * (1 + Real.sqrt (1 + a)) + 1 < Real.sqrt (1 + a) ^ 2 - 1 := by
    have hdiff : 0 < (Real.sqrt (1 + a) - (1 + Real.sqrt 5)) *
        (Real.sqrt (1 + a) - (1 - Real.sqrt 5)) :=
      mul_pos (by linarith) (by linarith)
    have hs5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [devaneyRadius_def]
  have hsq : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt h1a
  linarith

/-! ### Classical 2D Hénon Horseshoe and 3D Singly Folded Map $f_{\mathrm{I}}$ -/

/-- Upper and lower branch maps $\psi_{\pm}(x) = (\pm\sqrt{a_0 - x_0 - s_0})$ for the classical
two-dimensional Hénon map. -/
private noncomputable def henon2DBranch (a₀ s₀ : ℝ) (i : Fin 2)
    (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  match i with
  | ⟨0, _⟩ => vec1 (-Real.sqrt (a₀ - u 0 - s₀))
  | ⟨1, _⟩ => vec1 (Real.sqrt (a₀ - u 0 - s₀))

/-- Classical Devaney–Nitecki two-slice crossing property for `henon2D` on $[-r, r]^2$: for
$a_0 > 5 + 2\sqrt{5}$ and $r = 1 + \sqrt{1 + a_0}$, the image of every horizontal disk intersects
the square in two disjoint horizontal slices. -/
theorem henon2D_hasDisjointHorizontalSlices {a₀ : ℝ} (ha₀ : devaneyThreshold < a₀) :
    HasDisjointHorizontalSlices 2
      (split2_1_1 ∘ henon2D a₀ ∘ split2_1_1.symm)
      (hypercube 1 (devaneyRadius a₀)) (hypercube 1 (devaneyRadius a₀)) := by
  let r := devaneyRadius a₀
  rw [hasDisjointHorizontalSlices_iff]
  intro s hs
  have hs0 : |s 0| ≤ r := mem_hypercube_iff.mp hs 0
  let ψ : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := henon2DBranch a₀ (s 0)
  refine ⟨fun i ↦ horizontalSliceGraph (hypercube 1 r) (ψ i), ?_, ?_, ?_⟩
  · intro i
    refine isHorizontalSlice_horizontalSliceGraph ?_ ?_
    · have c0 : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) := continuous_coord 0
      have hrad : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦
          Real.sqrt (a₀ - u 0 - s 0)) :=
        Real.continuous_sqrt.comp ((continuous_const.sub c0).sub continuous_const)
      fin_cases i
      · exact (continuous_vec1 hrad.neg).continuousOn
      · exact (continuous_vec1 hrad).continuousOn
    · intro u hu
      rw [mem_hypercube_iff] at hu ⊢
      obtain ⟨hpos, hle⟩ := sqrt_devaney_radicand_bounds ha₀ (hu 0) hs0
      intro j; fin_cases j
      fin_cases i <;> simpa [ψ, henon2DBranch, abs_of_pos hpos] using hle
  · refine pairwise_disjoint_horizontalSliceGraph_of_strictMono fun u hu ↦ ?_
    rw [mem_hypercube_iff] at hu
    obtain ⟨hpos, _⟩ := sqrt_devaney_radicand_bounds ha₀ (hu 0) hs0
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ψ, henon2DBranch]
  · ext ⟨u, v⟩
    simp only [mem_inter_iff, mem_image, mem_horizontalDisk_iff, mem_hypercylinder_iff,
      mem_iUnion, mem_horizontalSliceGraph_iff, Function.comp_apply]
    constructor
    · rintro ⟨⟨⟨u₀, s₀⟩, ⟨_, hs₀⟩, hmap⟩, hu, _⟩
      dsimp only at hs₀
      rw [hs₀, split2_1_1_symm_apply, henon2D_apply, split2_1_1_apply, Prod.mk.injEq] at hmap
      obtain ⟨hu_eq, hv_eq⟩ := hmap
      have hu0_eq : u 0 = a₀ - u₀ 0 ^ 2 - s 0 := by
        simpa using congr_arg (fun p ↦ p 0) hu_eq.symm
      have hv0_eq : v 0 = u₀ 0 := by simpa using congr_arg (fun p ↦ p 0) hv_eq.symm
      have hrad_pos : 0 ≤ a₀ - u 0 - s 0 :=
        (devaney_radicand_bounds ha₀ (mem_hypercube_iff.mp hu 0) hs0).1.le
      have hsq : v 0 ^ 2 = Real.sqrt (a₀ - u 0 - s 0) ^ 2 := by
        rw [Real.sq_sqrt hrad_pos, hv0_eq]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hvpos | hvneg
      · exact ⟨1, hu, ext_fin1 (by simp [ψ, henon2DBranch, hvpos])⟩
      · exact ⟨0, hu, ext_fin1 (by simp [ψ, henon2DBranch, hvneg])⟩
    · rintro ⟨i, hu, rfl⟩
      have hu0 : |u 0| ≤ r := mem_hypercube_iff.mp hu 0
      obtain ⟨hpos, hle⟩ := sqrt_devaney_radicand_bounds ha₀ hu0 hs0
      have hrad_nonneg : 0 ≤ a₀ - u 0 - s 0 := (devaney_radicand_bounds ha₀ hu0 hs0).1.le
      have hψ_mem : ψ i u ∈ hypercube 1 r := by
        rw [mem_hypercube_iff]
        intro j; fin_cases j
        fin_cases i <;> simpa [ψ, henon2DBranch, abs_of_pos hpos] using hle
      have hψ_sq : (ψ i u 0) ^ 2 = a₀ - u 0 - s 0 := by
        fin_cases i <;> simp [ψ, henon2DBranch, Real.sq_sqrt hrad_nonneg]
      refine ⟨⟨(ψ i u, s), ⟨hψ_mem, rfl⟩, ?_⟩, hu, hψ_mem⟩
      rw [split2_1_1_symm_apply, henon2D_apply, split2_1_1_apply, Prod.mk.injEq]
      refine ⟨ext_fin1 ?_, by simp⟩
      simp only [vec1_zero, vec2_zero]
      linarith

/-- Two-branch map $\psi_{\pm}(x, y) = (\pm\sqrt{a_0 - x - s_0})$ for the three-dimensional singly
folded Hénon map $f_{\mathrm{I}}$. -/
private noncomputable def henonMapIBranch (a₀ s₀ : ℝ) (i : Fin 2)
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  match i with
  | ⟨0, _⟩ => vec1 (-Real.sqrt (a₀ - u 0 - s₀))
  | ⟨1, _⟩ => vec1 (Real.sqrt (a₀ - u 0 - s₀))

/-- Two-slice crossing property for the three-dimensional singly folded Hénon map $f_{\mathrm{I}}$
under $a_0 > 5 + 2\sqrt{5}$ and $|b| \ge 1$. -/
theorem henonMapI_hasDisjointHorizontalSlices_of_one_le_abs {a₀ b : ℝ}
    (ha₀ : devaneyThreshold < a₀) (hb : 1 ≤ |b|) :
    HasDisjointHorizontalSlices 2
      (split3_2_1 ∘ henonMapI a₀ b ∘ split3_2_1.symm)
      (hypercube 2 (devaneyRadius a₀)) (hypercube 1 (devaneyRadius a₀)) := by
  let r := devaneyRadius a₀
  have hb_ne : b ≠ 0 := fun h0 ↦ by simp [h0] at hb; linarith
  rw [hasDisjointHorizontalSlices_iff]
  intro s hs
  have hs0 : |s 0| ≤ r := mem_hypercube_iff.mp hs 0
  let ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := henonMapIBranch a₀ (s 0)
  refine ⟨fun i ↦ horizontalSliceGraph (hypercube 2 r) (ψ i), ?_, ?_, ?_⟩
  · intro i
    refine isHorizontalSlice_horizontalSliceGraph ?_ ?_
    · have c0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) := continuous_coord 0
      have hrad : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt (a₀ - u 0 - s 0)) :=
        Real.continuous_sqrt.comp ((continuous_const.sub c0).sub continuous_const)
      fin_cases i
      · exact (continuous_vec1 hrad.neg).continuousOn
      · exact (continuous_vec1 hrad).continuousOn
    · intro u hu
      rw [mem_hypercube_iff] at hu
      rw [mem_hypercube_iff]
      obtain ⟨hpos, hle⟩ := sqrt_devaney_radicand_bounds ha₀ (hu 0) hs0
      intro j; fin_cases j
      fin_cases i <;> simpa [ψ, henonMapIBranch, abs_of_pos hpos] using hle
  · refine pairwise_disjoint_horizontalSliceGraph_of_strictMono fun u hu ↦ ?_
    rw [mem_hypercube_iff] at hu
    obtain ⟨hpos, _⟩ := sqrt_devaney_radicand_bounds ha₀ (hu 0) hs0
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ψ, henonMapIBranch]
  · ext ⟨u, v⟩
    simp only [mem_inter_iff, mem_image, mem_horizontalDisk_iff, mem_hypercylinder_iff,
      mem_iUnion, mem_horizontalSliceGraph_iff, Function.comp_apply]
    constructor
    · rintro ⟨⟨⟨u₀, s₀⟩, ⟨_, hs₀⟩, hmap⟩, hu, _⟩
      dsimp only at hs₀
      rw [hs₀, split3_2_1_symm_apply, henonMapI_apply, split3_2_1_apply, Prod.mk.injEq] at hmap
      obtain ⟨hu_eq, hv_eq⟩ := hmap
      have hu0_eq : u 0 = a₀ - u₀ 0 ^ 2 - s 0 := by
        simpa using congr_arg (fun p ↦ p 0) hu_eq.symm
      have hv0_eq : v 0 = u₀ 0 := by simpa using congr_arg (fun p ↦ p 0) hv_eq.symm
      have hrad_pos : 0 ≤ a₀ - u 0 - s 0 :=
        (devaney_radicand_bounds ha₀ (mem_hypercube_iff.mp hu 0) hs0).1.le
      have hsq : v 0 ^ 2 = Real.sqrt (a₀ - u 0 - s 0) ^ 2 := by
        rw [Real.sq_sqrt hrad_pos, hv0_eq]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hvpos | hvneg
      · exact ⟨1, hu, ext_fin1 (by simp [ψ, henonMapIBranch, hvpos])⟩
      · exact ⟨0, hu, ext_fin1 (by simp [ψ, henonMapIBranch, hvneg])⟩
    · rintro ⟨i, hu, rfl⟩
      have hu0 : |u 0| ≤ r := mem_hypercube_iff.mp hu 0
      have hu1 : |u 1| ≤ r := mem_hypercube_iff.mp hu 1
      obtain ⟨hpos, hle⟩ := sqrt_devaney_radicand_bounds ha₀ hu0 hs0
      have hrad_nonneg : 0 ≤ a₀ - u 0 - s 0 := (devaney_radicand_bounds ha₀ hu0 hs0).1.le
      have hψ_mem : ψ i u ∈ hypercube 1 r := by
        rw [mem_hypercube_iff]
        intro j; fin_cases j
        fin_cases i <;> simpa [ψ, henonMapIBranch, abs_of_pos hpos] using hle
      have hψ_sq : (ψ i u 0) ^ 2 = a₀ - u 0 - s 0 := by
        fin_cases i <;> simp [ψ, henonMapIBranch, Real.sq_sqrt hrad_nonneg]
      have hy_div : |u 1 / b| ≤ r := by
        rw [abs_div]
        exact (div_le_self (abs_nonneg _) hb).trans hu1
      have hu_pre : vec2 (ψ i u 0) (u 1 / b) ∈ hypercube 2 r := by
        rw [mem_hypercube_iff]
        intro j; fin_cases j
        · simpa using mem_hypercube_iff.mp hψ_mem 0
        · simpa using hy_div
      refine ⟨⟨(vec2 (ψ i u 0) (u 1 / b), s), ⟨hu_pre, rfl⟩, ?_⟩, hu, hψ_mem⟩
      rw [split3_2_1_symm_apply, vec2_zero, vec2_one, henonMapI_apply, split3_2_1_apply,
        Prod.mk.injEq]
      refine ⟨ext_fin2 ?_ ?_, by simp⟩
      · simp only [vec2_zero, vec3_zero]; linarith
      · simp [mul_div_cancel₀ _ hb_ne]

/-- Two-slice crossing property for the three-dimensional singly folded Hénon map $f_{\mathrm{I}}$
in the uniform $y$-expansion regime $a_0 > 5 + 2\sqrt{5}$ and $b > 1$. -/
theorem henonMapI_hasDisjointHorizontalSlices {a₀ b : ℝ}
    (ha₀ : devaneyThreshold < a₀) (hb : 1 < b) :
    HasDisjointHorizontalSlices 2
      (split3_2_1 ∘ henonMapI a₀ b ∘ split3_2_1.symm)
      (hypercube 2 (devaneyRadius a₀)) (hypercube 1 (devaneyRadius a₀)) :=
  henonMapI_hasDisjointHorizontalSlices_of_one_le_abs ha₀ (hb.le.trans (le_abs_self b))

/-! ### Analytic Disk Images and $(y, z)$-Parabola Geometry for $f_{\mathrm{II}}$ -/

/-- Analytic description of the forward image $f_{\mathrm{II}}(d(c))$ of the horizontal disk at
height $z = c$ in $\mathbb{R}^3$. -/
theorem henonMapII_image_horizontalDisk (a r c : ℝ) :
    henonMapII a a '' (split3_2_1.symm '' horizontalDisk (hypercube 2 r) (vec1 c)) =
      {p : EuclideanSpace ℝ (Fin 3) |
        |p 2| ≤ r ∧
        |-p 1 - p 2 ^ 2 + a| ≤ r ∧
        -p 0 - p 1 ^ 2 - 2 * p 1 * p 2 ^ 2 - p 2 ^ 4 + a +
          2 * a * (p 1 + p 2 ^ 2) - a ^ 2 = c} := by
  ext p
  rw [← coe_henonMapIIHomeomorph a a, Homeomorph.image_eq_preimage_symm]
  simp only [mem_preimage, coe_henonMapIIHomeomorph_symm, mem_ofPred_eq]
  rw [Homeomorph.image_eq_preimage_symm]
  simp only [Homeomorph.symm_symm, mem_preimage]
  rw [← vec3_eta p, henonMapIIInv_apply, split3_2_1_apply, mem_horizontalDisk_iff,
    mem_hypercube_iff]
  simp only [vec3_zero, vec3_one, vec3_two]
  constructor
  · rintro ⟨hu, hc⟩
    have hx0 : |-p 1 - p 2 ^ 2 + a| ≤ r := by simpa using hu 0
    have hy0 : |p 2| ≤ r := by simpa using hu 1
    have hz0 := congr_arg (fun q ↦ q 0) hc
    simp only [vec1_zero] at hz0
    exact ⟨hy0, hx0, by linarith⟩
  · rintro ⟨hz, hxy, hc⟩
    refine ⟨fun i ↦ ?_, ext_fin1 ?_⟩
    · fin_cases i
      · simpa using hxy
      · simpa using hz
    · simp only [vec1_zero]; linarith

/-- Analytic description of the intersection $f_{\mathrm{II}}(d(c)) \cap [-r, r]^3$ in
$\mathbb{R}^3$. -/
theorem henonMapII_image_horizontalDisk_inter_hypercube (a r c : ℝ) :
    henonMapII a a '' (split3_2_1.symm '' horizontalDisk (hypercube 2 r) (vec1 c)) ∩
        hypercube 3 r =
      {p : EuclideanSpace ℝ (Fin 3) |
        |p 0| ≤ r ∧ |p 1| ≤ r ∧ |p 2| ≤ r ∧
        |-p 1 - p 2 ^ 2 + a| ≤ r ∧
        -p 0 - p 1 ^ 2 - 2 * p 1 * p 2 ^ 2 - p 2 ^ 4 + a +
          2 * a * (p 1 + p 2 ^ 2) - a ^ 2 = c} := by
  rw [henonMapII_image_horizontalDisk]
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, mem_hypercube_iff]
  constructor
  · rintro ⟨⟨_, hxy, hc⟩, hp⟩
    exact ⟨hp 0, hp 1, hp 2, hxy, hc⟩
  · rintro ⟨hp0, hp1, hp2, hxy, hc⟩
    refine ⟨⟨hp2, hxy, hc⟩, fun i ↦ ?_⟩
    fin_cases i <;> assumption

/-- Primary parabola family $\Gamma_y(z, s) = -z^2 + a + s$ in the $(y, z)$-slice
$\Sigma^2(x)$. -/
noncomputable def gammaY (a z s : ℝ) : ℝ := -z ^ 2 + a + s

/-- Function-level definition of `gammaY`. -/
theorem gammaY_def : gammaY = fun a z s ↦ -z ^ 2 + a + s := by rfl

/-- Pointwise evaluation of `gammaY`. -/
@[simp]
theorem gammaY_apply (a z s : ℝ) : gammaY a z s = -z ^ 2 + a + s := by rfl

/-- Lower envelope $\Gamma_y^{\min}(z) = -z^2 + a - r$ of $\Gamma_y(z, s)$ over $|s| \le r$. -/
noncomputable def gammaYMin (a r z : ℝ) : ℝ := -z ^ 2 + a - r

/-- Function-level definition of `gammaYMin`. -/
theorem gammaYMin_def : gammaYMin = fun a r z ↦ -z ^ 2 + a - r := by rfl

/-- Pointwise evaluation of `gammaYMin`. -/
@[simp]
theorem gammaYMin_apply (a r z : ℝ) : gammaYMin a r z = -z ^ 2 + a - r := by rfl

/-- Upper envelope $\Gamma_y^{\max}(z) = -z^2 + a + r$ of $\Gamma_y(z, s)$ over $|s| \le r$. -/
noncomputable def gammaYMax (a r z : ℝ) : ℝ := -z ^ 2 + a + r

/-- Function-level definition of `gammaYMax`. -/
theorem gammaYMax_def : gammaYMax = fun a r z ↦ -z ^ 2 + a + r := by rfl

/-- Pointwise evaluation of `gammaYMax`. -/
@[simp]
theorem gammaYMax_apply (a r z : ℝ) : gammaYMax a r z = -z ^ 2 + a + r := by rfl

/-- Upper refined parabola family $\Lambda_y^+(z, x, s) = -z^2 + a + \sqrt{s - x + a}$. -/
noncomputable def lambdaYPos (a z x s : ℝ) : ℝ := -z ^ 2 + a + Real.sqrt (s - x + a)

/-- Function-level definition of `lambdaYPos`. -/
theorem lambdaYPos_def : lambdaYPos = fun a z x s ↦ -z ^ 2 + a + Real.sqrt (s - x + a) := by rfl

/-- Pointwise evaluation of `lambdaYPos`. -/
@[simp]
theorem lambdaYPos_apply (a z x s : ℝ) :
    lambdaYPos a z x s = -z ^ 2 + a + Real.sqrt (s - x + a) := by rfl

/-- Lower refined parabola family $\Lambda_y^-(z, x, s) = -z^2 + a - \sqrt{s - x + a}$. -/
noncomputable def lambdaYNeg (a z x s : ℝ) : ℝ := -z ^ 2 + a - Real.sqrt (s - x + a)

/-- Function-level definition of `lambdaYNeg`. -/
theorem lambdaYNeg_def : lambdaYNeg = fun a z x s ↦ -z ^ 2 + a - Real.sqrt (s - x + a) := by rfl

/-- Pointwise evaluation of `lambdaYNeg`. -/
@[simp]
theorem lambdaYNeg_apply (a z x s : ℝ) :
    lambdaYNeg a z x s = -z ^ 2 + a - Real.sqrt (s - x + a) := by rfl

/-- Slicewise lower bound $\Lambda_y^{+,1}(z, x) = -z^2 + a + \sqrt{a - x - r}$ of
$\Lambda_y^+(z, x, s)$ over $|s| \le r$. -/
noncomputable def lambdaYPos1 (a r z x : ℝ) : ℝ := -z ^ 2 + a + Real.sqrt (a - x - r)

/-- Function-level definition of `lambdaYPos1`. -/
theorem lambdaYPos1_def :
    lambdaYPos1 = fun a r z x ↦ -z ^ 2 + a + Real.sqrt (a - x - r) := by rfl

/-- Pointwise evaluation of `lambdaYPos1`. -/
@[simp]
theorem lambdaYPos1_apply (a r z x : ℝ) :
    lambdaYPos1 a r z x = -z ^ 2 + a + Real.sqrt (a - x - r) := by rfl

/-- Slicewise upper bound $\Lambda_y^{+,2}(z, x) = -z^2 + a + \sqrt{a - x + r}$ of
$\Lambda_y^+(z, x, s)$ over $|s| \le r$. -/
noncomputable def lambdaYPos2 (a r z x : ℝ) : ℝ := -z ^ 2 + a + Real.sqrt (a - x + r)

/-- Function-level definition of `lambdaYPos2`. -/
theorem lambdaYPos2_def :
    lambdaYPos2 = fun a r z x ↦ -z ^ 2 + a + Real.sqrt (a - x + r) := by rfl

/-- Pointwise evaluation of `lambdaYPos2`. -/
@[simp]
theorem lambdaYPos2_apply (a r z x : ℝ) :
    lambdaYPos2 a r z x = -z ^ 2 + a + Real.sqrt (a - x + r) := by rfl

/-- Slicewise lower bound $\Lambda_y^{-,1}(z, x) = -z^2 + a - \sqrt{a - x + r}$ of
$\Lambda_y^-(z, x, s)$ over $|s| \le r$. -/
noncomputable def lambdaYNeg1 (a r z x : ℝ) : ℝ := -z ^ 2 + a - Real.sqrt (a - x + r)

/-- Function-level definition of `lambdaYNeg1`. -/
theorem lambdaYNeg1_def :
    lambdaYNeg1 = fun a r z x ↦ -z ^ 2 + a - Real.sqrt (a - x + r) := by rfl

/-- Pointwise evaluation of `lambdaYNeg1`. -/
@[simp]
theorem lambdaYNeg1_apply (a r z x : ℝ) :
    lambdaYNeg1 a r z x = -z ^ 2 + a - Real.sqrt (a - x + r) := by rfl

/-- Slicewise upper bound $\Lambda_y^{-,2}(z, x) = -z^2 + a - \sqrt{a - x - r}$ of
$\Lambda_y^-(z, x, s)$ over $|s| \le r$. -/
noncomputable def lambdaYNeg2 (a r z x : ℝ) : ℝ := -z ^ 2 + a - Real.sqrt (a - x - r)

/-- Function-level definition of `lambdaYNeg2`. -/
theorem lambdaYNeg2_def :
    lambdaYNeg2 = fun a r z x ↦ -z ^ 2 + a - Real.sqrt (a - x - r) := by rfl

/-- Pointwise evaluation of `lambdaYNeg2`. -/
@[simp]
theorem lambdaYNeg2_apply (a r z x : ℝ) :
    lambdaYNeg2 a r z x = -z ^ 2 + a - Real.sqrt (a - x - r) := by rfl

/-- Uniform lower envelope $\Lambda_y^{+,\min}(z) = -z^2 + a + \sqrt{a - 2r}$ of $\Lambda_y^+$. -/
noncomputable def lambdaYPosMin (a r z : ℝ) : ℝ := -z ^ 2 + a + Real.sqrt (a - 2 * r)

/-- Function-level definition of `lambdaYPosMin`. -/
theorem lambdaYPosMin_def :
    lambdaYPosMin = fun a r z ↦ -z ^ 2 + a + Real.sqrt (a - 2 * r) := by rfl

/-- Pointwise evaluation of `lambdaYPosMin`. -/
@[simp]
theorem lambdaYPosMin_apply (a r z : ℝ) :
    lambdaYPosMin a r z = -z ^ 2 + a + Real.sqrt (a - 2 * r) := by rfl

/-- Uniform upper envelope $\Lambda_y^{+,\max}(z) = -z^2 + a + \sqrt{a + 2r}$ of $\Lambda_y^+$. -/
noncomputable def lambdaYPosMax (a r z : ℝ) : ℝ := -z ^ 2 + a + Real.sqrt (a + 2 * r)

/-- Function-level definition of `lambdaYPosMax`. -/
theorem lambdaYPosMax_def :
    lambdaYPosMax = fun a r z ↦ -z ^ 2 + a + Real.sqrt (a + 2 * r) := by rfl

/-- Pointwise evaluation of `lambdaYPosMax`. -/
@[simp]
theorem lambdaYPosMax_apply (a r z : ℝ) :
    lambdaYPosMax a r z = -z ^ 2 + a + Real.sqrt (a + 2 * r) := by rfl

/-- Uniform lower envelope $\Lambda_y^{-,\min}(z) = -z^2 + a - \sqrt{a + 2r}$ of $\Lambda_y^-$. -/
noncomputable def lambdaYNegMin (a r z : ℝ) : ℝ := -z ^ 2 + a - Real.sqrt (a + 2 * r)

/-- Function-level definition of `lambdaYNegMin`. -/
theorem lambdaYNegMin_def :
    lambdaYNegMin = fun a r z ↦ -z ^ 2 + a - Real.sqrt (a + 2 * r) := by rfl

/-- Pointwise evaluation of `lambdaYNegMin`. -/
@[simp]
theorem lambdaYNegMin_apply (a r z : ℝ) :
    lambdaYNegMin a r z = -z ^ 2 + a - Real.sqrt (a + 2 * r) := by rfl

/-- Uniform upper envelope $\Lambda_y^{-,\max}(z) = -z^2 + a - \sqrt{a - 2r}$ of $\Lambda_y^-$. -/
noncomputable def lambdaYNegMax (a r z : ℝ) : ℝ := -z ^ 2 + a - Real.sqrt (a - 2 * r)

/-- Function-level definition of `lambdaYNegMax`. -/
theorem lambdaYNegMax_def :
    lambdaYNegMax = fun a r z ↦ -z ^ 2 + a - Real.sqrt (a - 2 * r) := by rfl

/-- Pointwise evaluation of `lambdaYNegMax`. -/
@[simp]
theorem lambdaYNegMax_apply (a r z : ℝ) :
    lambdaYNegMax a r z = -z ^ 2 + a - Real.sqrt (a - 2 * r) := by rfl

/-- Envelope bounds $\Gamma_y^{\min}(z) \le \Gamma_y(z, s) \le \Gamma_y^{\max}(z)$ for
$|s| \le r$. -/
theorem gammaY_bounds {a r z s : ℝ} (hs : |s| ≤ r) :
    gammaYMin a r z ≤ gammaY a z s ∧ gammaY a z s ≤ gammaYMax a r z := by
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  simp only [gammaYMin_apply, gammaY_apply, gammaYMax_apply]
  exact ⟨by linarith, by linarith⟩

/-- Vertex property (a) of $\Gamma_y^{\min}$: for $a > 5 + 2\sqrt{5}$ and $r = 1 + \sqrt{1 + a}$,
the vertex value $\Gamma_y^{\min}(0) = a - r$ lies strictly to the right of $y = r$. -/
theorem devaneyRadius_lt_gammaYMin_zero {a : ℝ} (ha : devaneyThreshold < a) :
    devaneyRadius a < gammaYMin a (devaneyRadius a) 0 := by
  simp only [gammaYMin_apply]
  linarith [sub_two_mul_devaneyRadius_pos ha]

/-- Corner property (b) of $\Gamma_y^{\max}$: for $a > 5 + 2\sqrt{5}$ and $r = 1 + \sqrt{1 + a}$,
the parabola $\Gamma_y^{\max}$ meets the left boundary $y = -r$ at $z = \pm r$. -/
theorem gammaYMax_at_corners {a : ℝ} (ha : devaneyThreshold < a) :
    gammaYMax a (devaneyRadius a) (devaneyRadius a) = -devaneyRadius a ∧
      gammaYMax a (devaneyRadius a) (-devaneyRadius a) = -devaneyRadius a := by
  have ha1 : -1 ≤ a := by linarith [nine_lt_devaneyThreshold.trans ha]
  have hsq := devaneyRadius_sq ha1
  simp only [gammaYMax_apply, even_two.neg_pow]
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity and upper bound $0 < s - x + a \le r(a)^2$ of the radicand in
$\Lambda_y^{\pm}(z, x, s)$ for $a > 5 + 2\sqrt{5}$ and $|x|, |s| \le r(a)$. -/
theorem lambdaY_radicand_bounds {a x s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    0 < s - x + a ∧ s - x + a ≤ devaneyRadius a ^ 2 := by
  have hneg : |-s| ≤ devaneyRadius a := by simpa using hs
  simpa [sub_eq_add_neg, add_comm, add_left_comm] using devaney_radicand_bounds ha hx hneg

/-- Slicewise $s$-bounds
$\Lambda_y^{+,1}(z, x) \le \Lambda_y^+(z, x, s) \le \Lambda_y^{+,2}(z, x)$ for
$a > 5 + 2\sqrt{5}$ and $|x|, |s| \le r(a)$. -/
theorem lambdaYPos_slice_bounds {a z x s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    lambdaYPos1 a (devaneyRadius a) z x ≤ lambdaYPos a z x s ∧
      lambdaYPos a z x s ≤ lambdaYPos2 a (devaneyRadius a) z x := by
  have hr_abs : |devaneyRadius a| ≤ devaneyRadius a :=
    le_of_eq (abs_of_pos (devaneyRadius_pos a))
  have h0 : 0 ≤ a - x - devaneyRadius a := (devaney_radicand_bounds ha hx hr_abs).1.le
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hle1 := sqrt_le_sqrt_of_nonneg h0 (show a - x - devaneyRadius a ≤ s - x + a by linarith)
  have hle2 := sqrt_le_sqrt_of_nonneg (h0.trans (by linarith))
    (show s - x + a ≤ a - x + devaneyRadius a by linarith)
  simp only [lambdaYPos1_apply, lambdaYPos_apply, lambdaYPos2_apply]
  exact ⟨by linarith, by linarith⟩

/-- Slicewise $s$-bounds
$\Lambda_y^{-,1}(z, x) \le \Lambda_y^-(z, x, s) \le \Lambda_y^{-,2}(z, x)$ for
$a > 5 + 2\sqrt{5}$ and $|x|, |s| \le r(a)$. -/
theorem lambdaYNeg_slice_bounds {a z x s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    lambdaYNeg1 a (devaneyRadius a) z x ≤ lambdaYNeg a z x s ∧
      lambdaYNeg a z x s ≤ lambdaYNeg2 a (devaneyRadius a) z x := by
  have hr_abs : |devaneyRadius a| ≤ devaneyRadius a :=
    le_of_eq (abs_of_pos (devaneyRadius_pos a))
  have h0 : 0 ≤ a - x - devaneyRadius a := (devaney_radicand_bounds ha hx hr_abs).1.le
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hle1 := sqrt_le_sqrt_of_nonneg h0 (show a - x - devaneyRadius a ≤ s - x + a by linarith)
  have hle2 := sqrt_le_sqrt_of_nonneg (h0.trans (by linarith))
    (show s - x + a ≤ a - x + devaneyRadius a by linarith)
  simp only [lambdaYNeg1_apply, lambdaYNeg_apply, lambdaYNeg2_apply]
  exact ⟨by linarith, by linarith⟩

/-- Uniform $(x, s)$-bounds $\Lambda_y^{+,\min}(z) \le \Lambda_y^+(z, x, s) \le
\Lambda_y^{+,\max}(z)$ for $a > 5 + 2\sqrt{5}$ and $|x|, |s| \le r(a)$. -/
theorem lambdaYPos_bounds {a z x s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    lambdaYPosMin a (devaneyRadius a) z ≤ lambdaYPos a z x s ∧
      lambdaYPos a z x s ≤ lambdaYPosMax a (devaneyRadius a) z := by
  have h0 : 0 ≤ a - 2 * devaneyRadius a := (sub_two_mul_devaneyRadius_pos ha).le
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hle1 := sqrt_le_sqrt_of_nonneg h0 (show a - 2 * devaneyRadius a ≤ s - x + a by linarith)
  have hle2 := sqrt_le_sqrt_of_nonneg (h0.trans (by linarith))
    (show s - x + a ≤ a + 2 * devaneyRadius a by linarith)
  simp only [lambdaYPosMin_apply, lambdaYPos_apply, lambdaYPosMax_apply]
  exact ⟨by linarith, by linarith⟩

/-- Uniform $(x, s)$-bounds $\Lambda_y^{-,\min}(z) \le \Lambda_y^-(z, x, s) \le
\Lambda_y^{-,\max}(z)$ for $a > 5 + 2\sqrt{5}$ and $|x|, |s| \le r(a)$. -/
theorem lambdaYNeg_bounds {a z x s : ℝ} (ha : devaneyThreshold < a)
    (hx : |x| ≤ devaneyRadius a) (hs : |s| ≤ devaneyRadius a) :
    lambdaYNegMin a (devaneyRadius a) z ≤ lambdaYNeg a z x s ∧
      lambdaYNeg a z x s ≤ lambdaYNegMax a (devaneyRadius a) z := by
  have h0 : 0 ≤ a - 2 * devaneyRadius a := (sub_two_mul_devaneyRadius_pos ha).le
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hle1 := sqrt_le_sqrt_of_nonneg h0 (show a - 2 * devaneyRadius a ≤ s - x + a by linarith)
  have hle2 := sqrt_le_sqrt_of_nonneg (h0.trans (by linarith))
    (show s - x + a ≤ a + 2 * devaneyRadius a by linarith)
  simp only [lambdaYNegMin_apply, lambdaYNeg_apply, lambdaYNegMax_apply]
  exact ⟨by linarith, by linarith⟩

/-- Strict separation $\Lambda_y^{-,\max}(z) < \Lambda_y^{+,\min}(z)$ between the lower and upper
refined parabola bands when $a > 5 + 2\sqrt{5}$. -/
theorem lambdaYNegMax_lt_lambdaYPosMin {a : ℝ} (ha : devaneyThreshold < a) (z : ℝ) :
    lambdaYNegMax a (devaneyRadius a) z < lambdaYPosMin a (devaneyRadius a) z := by
  simp only [lambdaYNegMax_apply, lambdaYPosMin_apply]
  have hsqrt : 0 < Real.sqrt (a - 2 * devaneyRadius a) :=
    Real.sqrt_pos.mpr (sub_two_mul_devaneyRadius_pos ha)
  linarith

/-- Outer boundary identity $\Lambda_y^{+,\max}(z) = \Gamma_y^{\max}(z)$ at $r = r(a)$. -/
theorem lambdaYPosMax_eq_gammaYMax {a : ℝ} (ha : devaneyThreshold < a) (z : ℝ) :
    lambdaYPosMax a (devaneyRadius a) z = gammaYMax a (devaneyRadius a) z := by
  have ha1 : -1 ≤ a := by linarith [nine_lt_devaneyThreshold.trans ha]
  have hr : 0 ≤ devaneyRadius a := (devaneyRadius_pos a).le
  simp only [lambdaYPosMax_apply, gammaYMax_apply, ← devaneyRadius_sq ha1, Real.sqrt_sq hr]

/-- Inner boundary identity $\Lambda_y^{-,\min}(z) = \Gamma_y^{\min}(z)$ at $r = r(a)$. -/
theorem lambdaYNegMin_eq_gammaYMin {a : ℝ} (ha : devaneyThreshold < a) (z : ℝ) :
    lambdaYNegMin a (devaneyRadius a) z = gammaYMin a (devaneyRadius a) z := by
  have ha1 : -1 ≤ a := by linarith [nine_lt_devaneyThreshold.trans ha]
  have hr : 0 ≤ devaneyRadius a := (devaneyRadius_pos a).le
  simp only [lambdaYNegMin_apply, gammaYMin_apply, ← devaneyRadius_sq ha1, Real.sqrt_sq hr]

/-! ### Four-Slice Crossing Theorem for $f_{\mathrm{II}}$ -/

/-- Four strictly ordered continuous vertical branch maps $\psi_0 < \psi_1 < \psi_2 < \psi_3$ over
$(x, y) \in [-r, r]^2$ solving $f_{\mathrm{II}}(x_0, y_0, c) = (x, y, z)$ in $[-r, r]^3$. -/
private noncomputable def henonMapIIBranch (a c : ℝ) (i : Fin 4)
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  let r1 := Real.sqrt (a - u 0 - c)
  match i with
  | ⟨0, _⟩ => vec1 (-Real.sqrt (a - u 1 + r1))
  | ⟨1, _⟩ => vec1 (-Real.sqrt (a - u 1 - r1))
  | ⟨2, _⟩ => vec1 (Real.sqrt (a - u 1 - r1))
  | ⟨3, _⟩ => vec1 (Real.sqrt (a - u 1 + r1))

/-- Three-dimensional doubly folded horseshoe crossing theorem: for $a > 5 + 2\sqrt{5}$ and
$r = 1 + \sqrt{1 + a}$, the image of every horizontal disk
$d(s) \subseteq [-r, r]^2 \times [-r, r]$ under $f_{\mathrm{II}}(a, a)$ intersects the cube
$[-r, r]^3$ in four pairwise disjoint horizontal slices. -/
theorem henonMapII_hasDisjointHorizontalSlices {a : ℝ} (ha : devaneyThreshold < a) :
    HasDisjointHorizontalSlices 4
      (split3_2_1 ∘ henonMapII a a ∘ split3_2_1.symm)
      (hypercube 2 (devaneyRadius a)) (hypercube 1 (devaneyRadius a)) := by
  let r := devaneyRadius a
  have hr_nonneg : 0 ≤ r := (devaneyRadius_pos a).le
  rw [hasDisjointHorizontalSlices_iff]
  intro s hs
  let c := s 0
  have hc : |c| ≤ r := mem_hypercube_iff.mp hs 0
  let ψ : Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := henonMapIIBranch a c
  have hrad2 : ∀ u : EuclideanSpace ℝ (Fin 2), u ∈ hypercube 2 r →
      0 < Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - c)) ∧
      Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - c)) <
        Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - c)) ∧
      Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - c)) ≤ r := by
    intro u hu
    have hx : |u 0| ≤ r := mem_hypercube_iff.mp hu 0
    have hy : |u 1| ≤ r := mem_hypercube_iff.mp hu 1
    obtain ⟨hr1_pos, hr1_le⟩ := sqrt_devaney_radicand_bounds ha hx hc
    have hr1_abs : |Real.sqrt (a - u 0 - c)| ≤ r := by rw [abs_of_pos hr1_pos]; exact hr1_le
    have hr1_neg_abs : |-Real.sqrt (a - u 0 - c)| ≤ r := by simpa using hr1_abs
    obtain ⟨hminus_pos, _⟩ := devaney_radicand_bounds ha hy hr1_abs
    obtain ⟨_, hplus_le⟩ := devaney_radicand_bounds ha hy hr1_neg_abs
    have hplus_eq : a - u 1 - -Real.sqrt (a - u 0 - c) = a - u 1 + Real.sqrt (a - u 0 - c) := by
      ring
    rw [hplus_eq] at hplus_le
    refine ⟨Real.sqrt_pos.mpr hminus_pos, ?_,
      (Real.sqrt_le_sqrt hplus_le).trans_eq (Real.sqrt_sq hr_nonneg)⟩
    exact Real.sqrt_lt_sqrt hminus_pos.le (by linarith)
  refine ⟨fun i ↦ horizontalSliceGraph (hypercube 2 r) (ψ i), ?_, ?_, ?_⟩
  · intro i
    refine isHorizontalSlice_horizontalSliceGraph ?_ ?_
    · have c0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) := continuous_coord 0
      have c1 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) := continuous_coord 1
      have cr1 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (a - u 0 - c)) :=
        Real.continuous_sqrt.comp ((continuous_const.sub c0).sub continuous_const)
      have cminus : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - c))) :=
        Real.continuous_sqrt.comp ((continuous_const.sub c1).sub cr1)
      have cplus : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - c))) :=
        Real.continuous_sqrt.comp ((continuous_const.sub c1).add cr1)
      fin_cases i
      · exact (continuous_vec1 cplus.neg).continuousOn
      · exact (continuous_vec1 cminus.neg).continuousOn
      · exact (continuous_vec1 cminus).continuousOn
      · exact (continuous_vec1 cplus).continuousOn
    · intro u hu
      obtain ⟨hb_pos, hb_lt, hb_le⟩ := hrad2 u hu
      have hb_plus_pos : 0 < Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - c)) := hb_pos.trans hb_lt
      have hb_minus_le : Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - c)) ≤ r := hb_lt.le.trans hb_le
      rw [mem_hypercube_iff]
      intro j; fin_cases j
      fin_cases i
      · simpa [ψ, henonMapIIBranch, abs_of_pos hb_plus_pos] using hb_le
      · simpa [ψ, henonMapIIBranch, abs_of_pos hb_pos] using hb_minus_le
      · simpa [ψ, henonMapIIBranch, abs_of_pos hb_pos] using hb_minus_le
      · simpa [ψ, henonMapIIBranch, abs_of_pos hb_plus_pos] using hb_le
  · refine pairwise_disjoint_horizontalSliceGraph_of_strictMono fun u hu ↦ ?_
    obtain ⟨hb_pos, hb_lt, _⟩ := hrad2 u hu
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i <;>
      · simp only [Fin.castSucc_mk, Fin.succ, ψ, henonMapIIBranch, vec1_zero]
        linarith
  · ext ⟨u, v⟩
    simp only [mem_inter_iff, mem_image, mem_horizontalDisk_iff, mem_hypercylinder_iff,
      mem_iUnion, mem_horizontalSliceGraph_iff, Function.comp_apply]
    constructor
    · rintro ⟨⟨⟨u₀, s₀⟩, ⟨_, hs₀⟩, hmap⟩, hu, _⟩
      dsimp only at hs₀
      rw [hs₀, split3_2_1_symm_apply, henonMapII_apply, split3_2_1_apply, Prod.mk.injEq] at hmap
      obtain ⟨hu_eq, hv_eq⟩ := hmap
      have hx_eq : u 0 = a - u₀ 0 ^ 2 - c := by simpa using congr_arg (fun p ↦ p 0) hu_eq.symm
      have hy_eq : u 1 = a - u₀ 1 ^ 2 - u₀ 0 := by simpa using congr_arg (fun p ↦ p 1) hu_eq.symm
      have hz_eq : v 0 = u₀ 1 := by simpa using congr_arg (fun p ↦ p 0) hv_eq.symm
      have hx_abs : |u 0| ≤ r := mem_hypercube_iff.mp hu 0
      have hy_abs : |u 1| ≤ r := mem_hypercube_iff.mp hu 1
      obtain ⟨hr1_pos, hr1_le⟩ := sqrt_devaney_radicand_bounds ha hx_abs hc
      have hrad1_nonneg : 0 ≤ a - u 0 - c := (devaney_radicand_bounds ha hx_abs hc).1.le
      have hx0_sq : u₀ 0 ^ 2 = Real.sqrt (a - u 0 - c) ^ 2 := by
        rw [Real.sq_sqrt hrad1_nonneg]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx0_sq with hx0_pos | hx0_neg
      · have hr1_abs : |Real.sqrt (a - u 0 - c)| ≤ r := by rw [abs_of_pos hr1_pos]; exact hr1_le
        have hrad2_nonneg : 0 ≤ a - u 1 - Real.sqrt (a - u 0 - c) :=
          (devaney_radicand_bounds ha hy_abs hr1_abs).1.le
        have hz_sq : v 0 ^ 2 = Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - c)) ^ 2 := by
          rw [Real.sq_sqrt hrad2_nonneg, hz_eq]; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz_sq with hz_pos | hz_neg
        · exact ⟨2, hu, ext_fin1 (by simp [ψ, henonMapIIBranch, hz_pos])⟩
        · exact ⟨1, hu, ext_fin1 (by simp [ψ, henonMapIIBranch, hz_neg])⟩
      · have hr1_neg_abs : |-Real.sqrt (a - u 0 - c)| ≤ r := by
          rw [abs_neg, abs_of_pos hr1_pos]; exact hr1_le
        have hrad2_nonneg : 0 ≤ a - u 1 + Real.sqrt (a - u 0 - c) := by
          have h := (devaney_radicand_bounds ha hy_abs hr1_neg_abs).1.le
          linarith
        have hz_sq : v 0 ^ 2 = Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - c)) ^ 2 := by
          rw [Real.sq_sqrt hrad2_nonneg, hz_eq]; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz_sq with hz_pos | hz_neg
        · exact ⟨3, hu, ext_fin1 (by simp [ψ, henonMapIIBranch, hz_pos])⟩
        · exact ⟨0, hu, ext_fin1 (by simp [ψ, henonMapIIBranch, hz_neg])⟩
    · rintro ⟨i, hu, rfl⟩
      have hx_abs : |u 0| ≤ r := mem_hypercube_iff.mp hu 0
      have hy_abs : |u 1| ≤ r := mem_hypercube_iff.mp hu 1
      obtain ⟨hr1_pos, hr1_le⟩ := sqrt_devaney_radicand_bounds ha hx_abs hc
      have hrad1_nonneg : 0 ≤ a - u 0 - c := (devaney_radicand_bounds ha hx_abs hc).1.le
      have hr1_abs : |Real.sqrt (a - u 0 - c)| ≤ r := by rw [abs_of_pos hr1_pos]; exact hr1_le
      have hr1_neg_abs : |-Real.sqrt (a - u 0 - c)| ≤ r := by simpa using hr1_abs
      have hminus_nonneg : 0 ≤ a - u 1 - Real.sqrt (a - u 0 - c) :=
        (devaney_radicand_bounds ha hy_abs hr1_abs).1.le
      have hplus_nonneg : 0 ≤ a - u 1 + Real.sqrt (a - u 0 - c) := by
        linarith [(devaney_radicand_bounds ha hy_abs hr1_neg_abs).1]
      obtain ⟨hb_pos, hb_lt, hb_le⟩ := hrad2 u hu
      have hb_plus_pos : 0 < Real.sqrt (a - u 1 + Real.sqrt (a - u 0 - c)) := hb_pos.trans hb_lt
      have hb_minus_le : Real.sqrt (a - u 1 - Real.sqrt (a - u 0 - c)) ≤ r := hb_lt.le.trans hb_le
      have hψ_mem : ψ i u ∈ hypercube 1 r := by
        rw [mem_hypercube_iff]
        intro j; fin_cases j
        fin_cases i
        · simpa [ψ, henonMapIIBranch, abs_of_pos hb_plus_pos] using hb_le
        · simpa [ψ, henonMapIIBranch, abs_of_pos hb_pos] using hb_minus_le
        · simpa [ψ, henonMapIIBranch, abs_of_pos hb_pos] using hb_minus_le
        · simpa [ψ, henonMapIIBranch, abs_of_pos hb_plus_pos] using hb_le
      let x₀ : ℝ := match i with
        | ⟨0, _⟩ | ⟨3, _⟩ => -Real.sqrt (a - u 0 - c)
        | ⟨1, _⟩ | ⟨2, _⟩ => Real.sqrt (a - u 0 - c)
      have hx₀_abs : |x₀| ≤ r := by
        fin_cases i <;> simp only [x₀, abs_neg, abs_of_pos hr1_pos] <;> exact hr1_le
      have hu₀_mem : vec2 x₀ (ψ i u 0) ∈ hypercube 2 r := by
        rw [mem_hypercube_iff]
        intro j; fin_cases j
        · simpa using hx₀_abs
        · simpa using mem_hypercube_iff.mp hψ_mem 0
      refine ⟨⟨(vec2 x₀ (ψ i u 0), s), ⟨hu₀_mem, rfl⟩, ?_⟩, hu, hψ_mem⟩
      rw [split3_2_1_symm_apply, vec2_zero, vec2_one, henonMapII_apply, split3_2_1_apply,
        Prod.mk.injEq]
      refine ⟨ext_fin2 ?_ ?_, by simp⟩
      · fin_cases i <;>
          simp only [vec2_zero, vec3_zero, x₀, even_two.neg_pow, Real.sq_sqrt hrad1_nonneg, c] <;>
          ring
      · fin_cases i <;>
          simp only [vec2_one, vec3_one, ψ, henonMapIIBranch, x₀, vec1_zero, even_two.neg_pow,
            Real.sq_sqrt hminus_nonneg, Real.sq_sqrt hplus_nonneg] <;> ring

/-! ### Concrete Intended-Domain Instantiation -/

/-- Explicit parameter witness $5 + 2\sqrt{5} < 10$ in the Devaney–Nitecki horseshoe regime. -/
theorem ten_gt_devaneyThreshold : devaneyThreshold < 10 := by
  rw [devaneyThreshold_def]
  have h : 2 * Real.sqrt 5 < 5 := by
    have hsq : Real.sqrt 5 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  linarith

/-- Concrete instantiation of the four-slice doubly folded horseshoe theorem at
$a_0 = a_1 = 10$. -/
theorem henonMapII_ten_hasDisjointHorizontalSlices :
    HasDisjointHorizontalSlices 4
      (split3_2_1 ∘ henonMapII 10 10 ∘ split3_2_1.symm)
      (hypercube 2 (devaneyRadius 10)) (hypercube 1 (devaneyRadius 10)) :=
  henonMapII_hasDisjointHorizontalSlices ten_gt_devaneyThreshold

/-! ### Full-Shift Topological Semi-Conjugacies -/

/-- For $a_0 > 5 + 2\sqrt{5}$ and $r = 1 + \sqrt{1 + a_0}$, the classical two-dimensional Hénon
homeomorphism admits a nonempty compact invariant set $\Lambda \subseteq \bigcap_{k \in \mathbb{Z}}
f_{\mathrm{2D}}^k([-r, r]^2)$ semi-conjugate to the full shift on two symbols. -/
theorem henon2D_semiconj_twoShift {a₀ : ℝ} (ha₀ : devaneyThreshold < a₀) :
    let f := henon2DHomeomorph a₀
    let R := hypercube 2 (devaneyRadius a₀)
    ∃ (Λ : Set (EuclideanSpace ℝ (Fin 2))) (hmaps : MapsTo f Λ Λ),
      Λ.Nonempty ∧ IsCompact Λ ∧ f '' Λ = Λ ∧
      Λ ⊆ (⋂ k : ℤ, ⇑(f ^ k) '' R) ∧
      Dynamics.IsTopologicalFactor
        (SymbolicDynamics.FullShift.shift (A := Fin 2) (1 : ℤ))
        (hmaps.restrict f Λ Λ) := by
  have hr : 0 < devaneyRadius a₀ := devaneyRadius_pos a₀
  refine exists_invariant_semiconj_fullShift_of_split split2_1_1 (henon2DHomeomorph a₀)
    (split2_1_1_image_hypercube _) (isTopologicalDisk_hypercube hr)
    (isTopologicalDisk_hypercube hr) ?_
  have hfn : ⇑(split2_1_1.symm.trans ((henon2DHomeomorph a₀).trans split2_1_1)) =
      split2_1_1 ∘ henon2D a₀ ∘ split2_1_1.symm := by
    funext q; simp
  rw [hfn]
  exact henon2D_hasDisjointHorizontalSlices ha₀

/-- For $a_0 > 5 + 2\sqrt{5}$, $|b| \ge 1$, and $r = 1 + \sqrt{1 + a_0}$, the three-dimensional
singly folded Hénon homeomorphism $f_{\mathrm{I}}$ admits a nonempty compact invariant set
$\Lambda \subseteq \bigcap_{k \in \mathbb{Z}} f_{\mathrm{I}}^k([-r, r]^3)$ semi-conjugate to the
full shift on two symbols. -/
theorem henonMapI_semiconj_twoShift_of_one_le_abs {a₀ b : ℝ}
    (ha₀ : devaneyThreshold < a₀) (hb : 1 ≤ |b|) :
    have hb_ne : b ≠ 0 := fun h0 ↦ by simp [h0] at hb; linarith
    let f := henonMapIHomeomorph a₀ b hb_ne
    let R := hypercube 3 (devaneyRadius a₀)
    ∃ (Λ : Set (EuclideanSpace ℝ (Fin 3))) (hmaps : MapsTo f Λ Λ),
      Λ.Nonempty ∧ IsCompact Λ ∧ f '' Λ = Λ ∧
      Λ ⊆ (⋂ k : ℤ, ⇑(f ^ k) '' R) ∧
      Dynamics.IsTopologicalFactor
        (SymbolicDynamics.FullShift.shift (A := Fin 2) (1 : ℤ))
        (hmaps.restrict f Λ Λ) := by
  have hb_ne : b ≠ 0 := fun h0 ↦ by simp [h0] at hb; linarith
  have hr : 0 < devaneyRadius a₀ := devaneyRadius_pos a₀
  refine exists_invariant_semiconj_fullShift_of_split split3_2_1
    (henonMapIHomeomorph a₀ b hb_ne) (split3_2_1_image_hypercube _)
    (isTopologicalDisk_hypercube hr) (isTopologicalDisk_hypercube hr) ?_
  have hfn : ⇑(split3_2_1.symm.trans ((henonMapIHomeomorph a₀ b hb_ne).trans split3_2_1)) =
      split3_2_1 ∘ henonMapI a₀ b ∘ split3_2_1.symm := by
    funext q; simp
  rw [hfn]
  exact henonMapI_hasDisjointHorizontalSlices_of_one_le_abs ha₀ hb

/-- For $a_0 > 5 + 2\sqrt{5}$, $b > 1$, and $r = 1 + \sqrt{1 + a_0}$, the three-dimensional singly
folded Hénon homeomorphism $f_{\mathrm{I}}$ admits a nonempty compact invariant set
$\Lambda \subseteq \bigcap_{k \in \mathbb{Z}} f_{\mathrm{I}}^k([-r, r]^3)$ semi-conjugate to the
full shift on two symbols. -/
theorem henonMapI_semiconj_twoShift {a₀ b : ℝ}
    (ha₀ : devaneyThreshold < a₀) (hb : 1 < b) :
    let f := henonMapIHomeomorph a₀ b (by linarith)
    let R := hypercube 3 (devaneyRadius a₀)
    ∃ (Λ : Set (EuclideanSpace ℝ (Fin 3))) (hmaps : MapsTo f Λ Λ),
      Λ.Nonempty ∧ IsCompact Λ ∧ f '' Λ = Λ ∧
      Λ ⊆ (⋂ k : ℤ, ⇑(f ^ k) '' R) ∧
      Dynamics.IsTopologicalFactor
        (SymbolicDynamics.FullShift.shift (A := Fin 2) (1 : ℤ))
        (hmaps.restrict f Λ Λ) :=
  henonMapI_semiconj_twoShift_of_one_le_abs ha₀ (le_trans (by linarith) (le_abs_self b))

/-- For $a > 5 + 2\sqrt{5}$ and $r = 1 + \sqrt{1 + a}$, the three-dimensional doubly folded Hénon
homeomorphism $f_{\mathrm{II}}(a, a)$ admits a nonempty compact invariant set
$\Omega \subseteq \bigcap_{k \in \mathbb{Z}} f_{\mathrm{II}}^k([-r, r]^3)$ on which
$f_{\mathrm{II}}|_{\Omega}$ is semi-conjugate to the full shift on four symbols. -/
theorem henonMapII_semiconj_fourShift {a : ℝ} (ha : devaneyThreshold < a) :
    let f := henonMapIIHomeomorph a a
    let R := hypercube 3 (devaneyRadius a)
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (hmaps : MapsTo f Ω Ω),
      Ω.Nonempty ∧ IsCompact Ω ∧ f '' Ω = Ω ∧
      Ω ⊆ (⋂ k : ℤ, ⇑(f ^ k) '' R) ∧
      Dynamics.IsTopologicalFactor
        (SymbolicDynamics.FullShift.shift (A := Fin 4) (1 : ℤ))
        (hmaps.restrict f Ω Ω) := by
  have hr : 0 < devaneyRadius a := devaneyRadius_pos a
  refine exists_invariant_semiconj_fullShift_of_split split3_2_1 (henonMapIIHomeomorph a a)
    (split3_2_1_image_hypercube _) (isTopologicalDisk_hypercube hr)
    (isTopologicalDisk_hypercube hr) ?_
  have hfn : ⇑(split3_2_1.symm.trans ((henonMapIIHomeomorph a a).trans split3_2_1)) =
      split3_2_1 ∘ henonMapII a a ∘ split3_2_1.symm := by
    funext q; simp
  rw [hfn]
  exact henonMapII_hasDisjointHorizontalSlices ha

/-! ### Disjoint Horizontal Slab Decompositions -/

/-- Decomposition of $f_{\mathrm{I}}(R) \cap R$ into two pairwise disjoint horizontal slabs for
$a_0 > 5 + 2\sqrt{5}$ and $b > 1$ (`Paperfolding.tex:509`). -/
theorem henonMapI_disjoint_horizontalSlabs {a₀ b : ℝ}
    (ha₀ : devaneyThreshold < a₀) (hb : 1 < b) :
    let f := henonMapIHomeomorph a₀ b (by linarith)
    let R := hypercube 3 (devaneyRadius a₀)
    ∃ H : Fin 2 → Set (EuclideanSpace ℝ (Fin 3)),
      (∀ i : Fin 2, IsHorizontalSlab (hypercube 2 (devaneyRadius a₀))
        (hypercube 1 (devaneyRadius a₀)) (split3_2_1 '' H i)) ∧
      Pairwise (Disjoint on H) ∧
      f '' R ∩ R = ⋃ i : Fin 2, H i := by
  have hr := devaneyRadius_pos a₀
  refine exists_disjoint_horizontalSlabs_of_split split3_2_1 _ (split3_2_1_image_hypercube _)
    (isTopologicalDisk_hypercube (d := 2) hr) (isTopologicalDisk_hypercube (d := 1) hr) ?_
  rw [show ⇑(split3_2_1.symm.trans ((henonMapIHomeomorph a₀ b (by linarith)).trans split3_2_1)) =
      split3_2_1 ∘ henonMapI a₀ b ∘ split3_2_1.symm from funext fun q ↦ by simp]
  exact henonMapI_hasDisjointHorizontalSlices ha₀ hb

/-- Decomposition of $f_{\mathrm{II}}(R) \cap R$ into four pairwise disjoint horizontal slabs for
$a > 5 + 2\sqrt{5}$ (`Paperfolding.tex:604`). -/
theorem henonMapII_disjoint_horizontalSlabs {a : ℝ} (ha : devaneyThreshold < a) :
    let f := henonMapIIHomeomorph a a
    let R := hypercube 3 (devaneyRadius a)
    ∃ H : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)),
      (∀ i : Fin 4, IsHorizontalSlab (hypercube 2 (devaneyRadius a))
        (hypercube 1 (devaneyRadius a)) (split3_2_1 '' H i)) ∧
      Pairwise (Disjoint on H) ∧
      f '' R ∩ R = ⋃ i : Fin 4, H i := by
  have hr := devaneyRadius_pos a
  refine exists_disjoint_horizontalSlabs_of_split split3_2_1 _ (split3_2_1_image_hypercube _)
    (isTopologicalDisk_hypercube (d := 2) hr) (isTopologicalDisk_hypercube (d := 1) hr) ?_
  rw [show ⇑(split3_2_1.symm.trans ((henonMapIIHomeomorph a a).trans split3_2_1)) =
      split3_2_1 ∘ henonMapII a a ∘ split3_2_1.symm from funext fun q ↦ by simp]
  exact henonMapII_hasDisjointHorizontalSlices ha

/-! ### Exact Full-Shift Topological Conjugacies -/

private theorem mem_maximalInvariant_iff {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (R : Set X) (p : X) :
    p ∈ (⋂ k : ℤ, ⇑(f ^ k) '' R) ↔ ∀ m : ℤ, (f ^ m) p ∈ R := by
  simp only [mem_iInter, mem_image]
  refine ⟨fun h m ↦ ?_, fun h k ↦ ⟨(f ^ (-k)) p, h (-k), ?_⟩⟩
  · obtain ⟨y, hy, hyp⟩ := h (-m)
    have heq : (f ^ m) p = y := by
      rw [← hyp, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
    rwa [heq]
  · rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl

private theorem maximalInvariant_props {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : X ≃ₜ X) {R : Set X} (hR : IsCompact R) :
    let Λ := ⋂ k : ℤ, ⇑(f ^ k) '' R
    MapsTo f Λ Λ ∧ IsCompact Λ ∧ f '' Λ = Λ ∧ (∀ p ∈ Λ, ∀ n : ℤ, (f ^ n) p ∈ R) := by
  intro Λ
  have hmaps : MapsTo f Λ Λ := fun p hp ↦ by
    rw [mem_maximalInvariant_iff] at hp ⊢; intro m
    rw [show (f ^ m) (f p) = (f ^ (m + 1)) p by rw [zpow_add, zpow_one, Homeomorph.mul_apply]]
    exact hp (m + 1)
  have hmaps_inv : MapsTo f.symm Λ Λ := fun p hp ↦ by
    rw [mem_maximalInvariant_iff] at hp ⊢; intro m
    have hstep : (f ^ m) (f.symm p) = (f ^ (m + (-1))) p := by
      rw [zpow_add, zpow_neg_one, Homeomorph.mul_apply]; rfl
    rw [hstep]; exact hp (m + (-1))
  have hsub : Λ ⊆ R := fun p hp ↦ by simpa using (mem_maximalInvariant_iff f R p).mp hp 0
  have hclosed : IsClosed Λ := isClosed_iInter fun k ↦ (hR.image (f ^ k).continuous).isClosed
  refine ⟨hmaps, hR.of_isClosed_subset hclosed hsub,
    Subset.antisymm hmaps.image_subset fun p hp ↦
      ⟨f.symm p, hmaps_inv hp, f.apply_symm_apply p⟩,
    fun p hp n ↦ (mem_maximalInvariant_iff f R p).mp hp n⟩

private theorem semiconj_homeomorph_zpow {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hfg : Semiconj h f g) (k : ℤ) :
    Semiconj h ⇑(f ^ k) ⇑(g ^ k) := by
  intro x
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply,
      zpow_add, zpow_one, Homeomorph.mul_apply, hfg _, ih]
  | pred n ih =>
    have hinv (z : X) : h (f⁻¹ z) = g⁻¹ (h z) := by
      apply g.injective
      change g (h (f.symm z)) = g (g.symm (h z))
      rw [g.apply_symm_apply, ← hfg (f.symm z), f.apply_symm_apply]
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Homeomorph.mul_apply,
      zpow_add, zpow_neg_one, Homeomorph.mul_apply, hinv _, ih]

private theorem mem_hypercube_fin1 {x r : ℝ} (h : |x| ≤ r) : vec1 x ∈ hypercube 1 r := by
  rw [mem_hypercube_iff]; intro j; fin_cases j; simpa using h

private theorem henon2D_exists_orbit_of_itinerary {a₀ : ℝ} (ha₀ : devaneyThreshold < a₀)
    (ω : ℤ → Fin 2) :
    let f := henon2DHomeomorph a₀
    let R := hypercube 2 (devaneyRadius a₀)
    ∃ p ∈ (⋂ k : ℤ, ⇑(f ^ k) '' R), ∀ n : ℤ,
      (ω n = 0 → (f ^ n) p 0 < 0) ∧ (ω n = 1 → 0 < (f ^ n) p 0) := by
  intro f R
  let r := devaneyRadius a₀
  let I := hypercube 1 r
  have hI : IsTopologicalDisk 1 I := isTopologicalDisk_hypercube (devaneyRadius_pos a₀)
  let f_prod := split2_1_1.symm.trans (f.trans split2_1_1)
  have hf_branch (x z : ℝ) :
      f_prod (vec1 x, vec1 z) = (vec1 (a₀ - x ^ 2 - z), vec1 x) := by
    simp only [f_prod, Homeomorph.trans_apply, split2_1_1_symm_apply, vec1_zero, f,
      coe_henon2DHomeomorph, henon2D_apply, split2_1_1_apply, vec2_zero, vec2_one]
  have crad : Continuous (fun q : I × I ↦ Real.sqrt (a₀ - q.1.1 0 - q.2.1 0)) :=
    Real.continuous_sqrt.comp (((continuous_const : Continuous fun _ : I × I ↦ a₀).sub
      ((continuous_coord 0).comp (continuous_subtype_val.comp continuous_fst))).sub
      ((continuous_coord 0).comp (continuous_subtype_val.comp continuous_snd)))
  have hmem_sqrt (q : I × I) : Real.sqrt (a₀ - q.1.1 0 - q.2.1 0) ≤ r :=
    (sqrt_devaney_radicand_bounds ha₀
      (mem_hypercube_iff.mp q.1.2 0) (mem_hypercube_iff.mp q.2.2 0)).2
  let φ : Fin 2 → C(I × I, I) := fun i ↦ match i with
    | ⟨0, _⟩ => ⟨fun q ↦ ⟨vec1 (-Real.sqrt (a₀ - q.1.1 0 - q.2.1 0)),
        mem_hypercube_fin1 (by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hmem_sqrt q)⟩,
      (continuous_vec1 crad.neg).subtype_mk _⟩
    | ⟨1, _⟩ => ⟨fun q ↦ ⟨vec1 (Real.sqrt (a₀ - q.1.1 0 - q.2.1 0)),
        mem_hypercube_fin1 (by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hmem_sqrt q)⟩,
      (continuous_vec1 crad).subtype_mk _⟩
  have hφφ : ∀ (i : Fin 2) (u' s : I),
      f_prod ((φ i (u', s)).1, s.1) = (u'.1, (φ i (u', s)).1) := by
    intro i u' s
    have hrad : 0 ≤ a₀ - u'.1 0 - s.1 0 :=
      (devaney_radicand_bounds ha₀ (mem_hypercube_iff.mp u'.2 0)
        (mem_hypercube_iff.mp s.2 0)).1.le
    fin_cases i
    · change f_prod (vec1 (-Real.sqrt (a₀ - u'.1 0 - s.1 0)), s.1) =
        (u'.1, vec1 (-Real.sqrt (a₀ - u'.1 0 - s.1 0)))
      rw [← vec1_eta s.1, hf_branch]
      refine Prod.ext (ext_fin1 ?_) (ext_fin1 (by simp))
      simp only [vec1_zero, even_two.neg_pow, Real.sq_sqrt hrad]; ring
    · change f_prod (vec1 (Real.sqrt (a₀ - u'.1 0 - s.1 0)), s.1) =
        (u'.1, vec1 (Real.sqrt (a₀ - u'.1 0 - s.1 0)))
      rw [← vec1_eta s.1, hf_branch]
      refine Prod.ext (ext_fin1 ?_) (ext_fin1 (by simp))
      simp only [vec1_zero, Real.sq_sqrt hrad]; ring
  have hunion : ∀ s : I,
      f_prod '' horizontalDisk I s.1 ∩ hypercylinder I I =
        ⋃ i : Fin 2, continuedHorizontalSlice (φ i) s := by
    intro s
    have hs0 : |s.1 0| ≤ r := mem_hypercube_iff.mp s.2 0
    ext ⟨u, v⟩
    simp only [mem_inter_iff, mem_image, mem_horizontalDisk_iff, mem_hypercylinder_iff,
      mem_iUnion, mem_continuedHorizontalSlice_iff]
    constructor
    · rintro ⟨⟨⟨u₀, s₀⟩, ⟨_, hs₀⟩, hmap⟩, hu, _⟩
      dsimp only at hs₀
      rw [hs₀, ← vec1_eta u₀, ← vec1_eta s.1, hf_branch, Prod.mk.injEq] at hmap
      have hu0 : u 0 = a₀ - u₀ 0 ^ 2 - s.1 0 :=
        (congr_arg (fun p ↦ p 0) hmap.1.symm).trans (vec1_zero _)
      have hv0 : v 0 = u₀ 0 := (congr_arg (fun p ↦ p 0) hmap.2.symm).trans (vec1_zero _)
      have hrad : 0 ≤ a₀ - u 0 - s.1 0 :=
        (devaney_radicand_bounds ha₀ (mem_hypercube_iff.mp hu 0) hs0).1.le
      have hsq : v 0 ^ 2 = Real.sqrt (a₀ - u 0 - s.1 0) ^ 2 := by
        rw [Real.sq_sqrt hrad, hv0]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hvpos | hvneg
      · exact ⟨1, hu, ext_fin1 (by simp [φ, hvpos])⟩
      · exact ⟨0, hu, ext_fin1 (by simp [φ, hvneg])⟩
    · rintro ⟨i, hu, hv⟩
      have hφ_mem : (φ i (⟨u, hu⟩, s)).1 ∈ I := (φ i (⟨u, hu⟩, s)).2
      exact ⟨⟨((φ i (⟨u, hu⟩, s)).1, s.1), ⟨hφ_mem, rfl⟩, hv ▸ hφφ i ⟨u, hu⟩ s⟩, hu, hv ▸ hφ_mem⟩
  obtain ⟨q, hq⟩ := (cylinder_nonempty hI hI f_prod hφφ ω).2
  have hq_max : q ∈ ⋂ k : ℤ, ⇑(f_prod ^ k) '' hypercylinder I I :=
    (horseshoeInvariantSet_eq_maximalInvariant f_prod hφφ hunion).symm ▸
      mem_horseshoeInvariantSet_iff.mpr ⟨ω, hq⟩
  have hsemi : Semiconj split2_1_1.symm f_prod f :=
    fun z ↦ split2_1_1.symm_apply_apply (f (split2_1_1.symm z))
  refine ⟨split2_1_1.symm q, (mem_maximalInvariant_iff f R _).mpr fun m ↦ ?_, fun n ↦ ?_⟩
  · rw [← semiconj_homeomorph_zpow hsemi m q]
    dsimp only [R]; rw [← split2_1_1_symm_image_hypercylinder r]
    exact mem_image_of_mem _ ((mem_maximalInvariant_iff f_prod (hypercylinder I I) q).mp hq_max m)
  · have hmem_v := mem_itineraryFiber_iff.mp hq n
    rw [verticalSlabOfContinuation_eq_range f_prod (hφφ (ω n))] at hmem_v
    obtain ⟨us, hus⟩ := hmem_v
    have hcoord : (f ^ n) (split2_1_1.symm q) 0 = (φ (ω n) us).1 0 := by
      rw [← semiconj_homeomorph_zpow hsemi n q, ← hus, split2_1_1_symm_apply, vec2_zero]
    have hpos := (sqrt_devaney_radicand_bounds ha₀
      (mem_hypercube_iff.mp us.1.2 0) (mem_hypercube_iff.mp us.2.2 0)).1
    rw [hcoord]
    exact ⟨fun h0 ↦ by rw [h0]; simp [φ, hpos], fun h1 ↦ by rw [h1]; simp [φ, hpos]⟩

/-- Exact Devaney–Nitecki topological conjugacy of the classical two-dimensional Hénon map on its
maximal invariant set $\Lambda = \bigcap_{k \in \mathbb{Z}} f_{\mathrm{2D}}^k([-r, r]^2)$ to
the full two-shift whenever $a_0 > 5 + 2\sqrt{5}$ (`Paperfolding.tex:495, 505`). -/
theorem henon2D_conjugate_twoShift {a₀ : ℝ} (ha₀ : devaneyThreshold < a₀) :
    let f := henon2DHomeomorph a₀
    let R := hypercube 2 (devaneyRadius a₀)
    let Λ := ⋂ k : ℤ, ⇑(f ^ k) '' R
    ∃ hmaps : MapsTo f Λ Λ,
      Λ.Nonempty ∧ IsCompact Λ ∧ f '' Λ = Λ ∧
      Dynamics.IsTopologicallyConjugate
        (hmaps.restrict f Λ Λ)
        (SymbolicDynamics.FullShift.shift (A := Fin 2) (1 : ℤ)) := by
  intro f R Λ
  let r := devaneyRadius a₀
  obtain ⟨hmaps, hΛ_comp, hΛ_img, hΛ_mem⟩ := maximalInvariant_props f (isCompact_hypercube 2 r)
  have hΛ_ne : Λ.Nonempty := by
    obtain ⟨p, hp, _⟩ := henon2D_exists_orbit_of_itinerary ha₀ (fun _ ↦ 0)
    exact ⟨p, hp⟩
  let μ := Real.sqrt (a₀ - 2 * r)
  have hgap : 1 < a₀ - 2 * r := sub_two_mul_devaneyRadius_gt_one ha₀
  have hμ_gt : 1 < μ := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hgap)
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ_gt
  have hy_coord (p : EuclideanSpace ℝ (Fin 2)) (n : ℤ) : (f ^ n) p 1 = (f ^ (n - 1)) p 0 := by
    conv_lhs =>
      rw [show n = 1 + (n - 1) by ring, zpow_add, zpow_one, Homeomorph.mul_apply,
        ← vec2_eta ((f ^ (n - 1)) p), coe_henon2DHomeomorph, henon2D_apply, vec2_one]
  have hx_recur (p : EuclideanSpace ℝ (Fin 2)) (n : ℤ) :
      (f ^ (n + 1)) p 0 = a₀ - ((f ^ n) p 0) ^ 2 - (f ^ (n - 1)) p 0 := by
    conv_lhs =>
      rw [show n + 1 = 1 + n by ring, zpow_add, zpow_one, Homeomorph.mul_apply,
        ← vec2_eta ((f ^ n) p), coe_henon2DHomeomorph, henon2D_apply, vec2_zero, hy_coord p n]
  have hμ_le (p : Λ) (n : ℤ) : μ ≤ |(f ^ n) p.1 0| := by
    have h0 := abs_le.mp (mem_hypercube_iff.mp (hΛ_mem p.1 p.2 (n + 1)) 0)
    have h1 := abs_le.mp (mem_hypercube_iff.mp (hΛ_mem p.1 p.2 (n - 1)) 0)
    have hsq : μ ^ 2 ≤ ((f ^ n) p.1 0) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; linarith [hx_recur p.1 n]
    calc μ = Real.sqrt (μ ^ 2) := (Real.sqrt_sq hμ_pos.le).symm
      _ ≤ Real.sqrt (((f ^ n) p.1 0) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = |(f ^ n) p.1 0| := Real.sqrt_sq_eq_abs _
  have hx_ne (p : Λ) (n : ℤ) : (f ^ n) p.1 0 ≠ 0 := fun h0 ↦ by
    have h := hμ_le p n; rw [h0, abs_zero] at h; linarith
  let π : Λ → (ℤ → Fin 2) := fun p n ↦ if 0 < (f ^ n) p.1 0 then 1 else 0
  have hπ_cont : Continuous π := by
    classical
    rw [continuous_pi_iff]; intro n
    refine continuous_iff_isClosed.mpr fun S _ ↦ ?_
    let U : Set Λ := {p : Λ | 0 < (f ^ n) p.1 0}
    have hg : Continuous (fun p : Λ ↦ (f ^ n) p.1 0) :=
      (continuous_coord 0).comp ((f ^ n).continuous.comp continuous_subtype_val)
    have hU_open : IsOpen U := isOpen_Ioi.preimage hg
    have hU_closed : IsClosed U :=
      (show U = {p : Λ | 0 ≤ (f ^ n) p.1 0} from by
        ext p; simp only [U, mem_ofPred_eq]
        exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (Ne.symm (hx_ne p n))⟩) ▸
        isClosed_Ici.preimage hg
    rw [show (fun p : Λ ↦ π p n) ⁻¹' S =
        (if (1 : Fin 2) ∈ S then U else ∅) ∪ (if (0 : Fin 2) ∈ S then Uᶜ else ∅) from by
      ext p; by_cases hp : 0 < (f ^ n) p.1 0 <;> simp [π, U, hp]]
    refine IsClosed.union ?_ ?_ <;> split_ifs <;>
      simp only [hU_closed, hU_open.isClosed_compl, isClosed_empty]
  have hπ_surj : Surjective π := fun ω ↦ by
    obtain ⟨p, hpΛ, hp_sign⟩ := henon2D_exists_orbit_of_itinerary ha₀ ω
    refine ⟨⟨p, hpΛ⟩, funext fun n ↦ ?_⟩
    rcases (by omega : ω n = 0 ∨ ω n = 1) with hω | hω
    · have hneg : (f ^ n) p 0 < 0 := (hp_sign n).1 hω; simp [π, hω, not_lt.mpr hneg.le]
    · have hpos : 0 < (f ^ n) p 0 := (hp_sign n).2 hω; simp [π, hω, hpos]
  have hπ_semi : Semiconj π (hmaps.restrict f Λ Λ)
      (SymbolicDynamics.FullShift.shift (A := Fin 2) (1 : ℤ)) := fun p ↦ funext fun n ↦ by
    simp only [π, SymbolicDynamics.FullShift.shift_apply]
    change (if 0 < (f ^ n) (f p.1) 0 then (1 : Fin 2) else 0) =
      if 0 < (f ^ (1 + n)) p.1 0 then 1 else 0
    rw [show (f ^ n) (f p.1) = (f ^ (1 + n)) p.1 by
      rw [add_comm 1 n, zpow_add, zpow_one, Homeomorph.mul_apply]]
  have hπ_inj : Injective π := by
    intro p q hπ
    let x : ℤ → ℝ := fun n ↦ (f ^ n) p.1 0
    let x' : ℤ → ℝ := fun n ↦ (f ^ n) q.1 0
    let d : ℤ → ℝ := fun n ↦ |x n - x' n|
    have hbdd : BddAbove (Set.range d) := ⟨2 * r, by
      rintro _ ⟨n, rfl⟩
      exact (abs_sub (x n) (x' n)).trans (add_le_add
        (mem_hypercube_iff.mp (hΛ_mem p.1 p.2 n) 0)
        (mem_hypercube_iff.mp (hΛ_mem q.1 q.2 n) 0) |>.trans_eq (two_mul r).symm)⟩
    have hstep_ineq (n : ℤ) : 2 * μ * d n ≤ d (n + 1) + d (n - 1) := by
      have hπn := congr_fun hπ n
      have hsum_ge : 2 * μ ≤ |x n + x' n| := by
        by_cases hxp : 0 < x n
        · have hx'p : 0 < x' n := by by_contra hle; simp [π, x, x', hxp, hle] at hπn
          rw [abs_of_pos (add_pos hxp hx'p)]
          linarith [abs_of_pos hxp ▸ hμ_le p n, abs_of_pos hx'p ▸ hμ_le q n]
        · have hxn : x n < 0 := lt_of_le_of_ne (not_lt.mp hxp) (hx_ne p n)
          have hx'n : x' n < 0 := by
            have hle : ¬ 0 < x' n := fun h ↦ by simp [π, x, x', hxp, h] at hπn
            exact lt_of_le_of_ne (not_lt.mp hle) (hx_ne q n)
          rw [abs_of_neg (add_neg hxn hx'n)]
          linarith [abs_of_neg hxn ▸ hμ_le p n, abs_of_neg hx'n ▸ hμ_le q n]
      have hid : -(x n + x' n) * (x n - x' n) =
          (x (n + 1) - x' (n + 1)) + (x (n - 1) - x' (n - 1)) := by
        have h1 := hx_recur p.1 n; have h2 := hx_recur q.1 n; dsimp only [x, x']; linarith
      calc 2 * μ * d n
          ≤ |x n + x' n| * d n := mul_le_mul_of_nonneg_right hsum_ge (abs_nonneg _)
        _ = |-(x n + x' n) * (x n - x' n)| := by rw [← abs_neg (x n + x' n), ← abs_mul]
        _ = |(x (n + 1) - x' (n + 1)) + (x (n - 1) - x' (n - 1))| := by rw [hid]
        _ ≤ d (n + 1) + d (n - 1) := abs_add_le _ _
    let S := ⨆ n : ℤ, d n
    have hS_nonneg : 0 ≤ S := (abs_nonneg _).trans (le_ciSup hbdd 0)
    have hS_le : S ≤ S / μ := ciSup_le fun n ↦ (le_div_iff₀ hμ_pos).mpr <| by
      linarith [hstep_ineq n, le_ciSup hbdd (n + 1), le_ciSup hbdd (n - 1)]
    have hS_zero : S = 0 := by
      by_contra hne; linarith [div_lt_self (lt_of_le_of_ne hS_nonneg (Ne.symm hne)) hμ_gt]
    have hd_zero (n : ℤ) : x n = x' n := sub_eq_zero.mp <| abs_eq_zero.mp <|
      le_antisymm ((le_ciSup hbdd n).trans_eq hS_zero) (abs_nonneg _)
    refine Subtype.ext (ext_fin2 (by simpa [x, x'] using hd_zero 0) ?_)
    rw [show p.1 1 = (f ^ (0 : ℤ)) p.1 1 from rfl, show q.1 1 = (f ^ (0 : ℤ)) q.1 1 from rfl,
      hy_coord p.1 0, hy_coord q.1 0]
    exact hd_zero (0 - 1)
  have : CompactSpace Λ := isCompact_iff_compactSpace.mp hΛ_comp
  have htop_semi : Dynamics.IsTopologicalSemiconj π (hmaps.restrict f Λ Λ)
      (SymbolicDynamics.FullShift.shift (A := Fin 2) (1 : ℤ)) :=
    Dynamics.isTopologicalSemiconj_iff.mpr ⟨hπ_cont, hπ_surj, hπ_semi⟩
  exact ⟨hmaps, hΛ_ne, hΛ_comp, hΛ_img, htop_semi.isTopologicallyConjugate_of_injective hπ_inj⟩

/-- Exact topological conjugacy of the maximal invariant set $\Lambda = \bigcap_{k \in \mathbb{Z}}
f_{\mathrm{I}}^k([-r, r]^3)$ of $f_{\mathrm{I}}$ to the full two-shift whenever
$a_0 > 5 + 2\sqrt{5}$ and $b > 1$ (`Paperfolding.tex:511`). -/
theorem henonMapI_conjugate_twoShift {a₀ b : ℝ}
    (ha₀ : devaneyThreshold < a₀) (hb : 1 < b) :
    let f := henonMapIHomeomorph a₀ b (by linarith)
    let R := hypercube 3 (devaneyRadius a₀)
    let Λ := ⋂ k : ℤ, ⇑(f ^ k) '' R
    ∃ hmaps : MapsTo f Λ Λ,
      Λ.Nonempty ∧ IsCompact Λ ∧ f '' Λ = Λ ∧
      Dynamics.IsTopologicallyConjugate
        (hmaps.restrict f Λ Λ)
        (SymbolicDynamics.FullShift.shift (A := Fin 2) (1 : ℤ)) := by
  intro f R Λ
  let r := devaneyRadius a₀
  let f₂ := henon2DHomeomorph a₀
  let Λ₂ := ⋂ k : ℤ, ⇑(f₂ ^ k) '' hypercube 2 r
  obtain ⟨hmaps, hΛ_comp, hΛ_img, hΛ_mem⟩ := maximalInvariant_props f (isCompact_hypercube 3 r)
  obtain ⟨hmaps₂, hΛ₂_ne, _, _, hconj₂⟩ := henon2D_conjugate_twoShift ha₀
  have hy_pow (p : EuclideanSpace ℝ (Fin 3)) (k : ℕ) : ((f ^ (k : ℤ)) p) 1 = b ^ k * p 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Homeomorph.mul_apply,
        ← vec3_eta ((f ^ (k : ℤ)) p)]
      simp only [f, coe_henonMapIHomeomorph, henonMapI_apply, vec3_one, ih]; ring
  have hp1_zero : ∀ p ∈ Λ, p 1 = 0 := fun p hp ↦ by
    by_contra hp1
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually_gt_atTop
      (r / |p 1|)).exists
    have hbound : |((f ^ (k : ℤ)) p) 1| ≤ r := mem_hypercube_iff.mp (hΛ_mem p hp k) 1
    rw [hy_pow p k, abs_mul, abs_of_pos (pow_pos (zero_lt_one.trans hb) k)] at hbound
    linarith [(div_lt_iff₀ (abs_pos.mpr hp1)).mp hk]
  let proj : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun p ↦ vec2 (p 0) (p 2)
  let embed : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun q ↦ vec3 (q 0) 0 (q 1)
  have hembed_proj : ∀ p ∈ Λ, embed (proj p) = p := fun p hp ↦
    ext_fin3 (by simp [embed, proj]) (by simp [embed, hp1_zero p hp]) (by simp [embed, proj])
  have hsemi : Semiconj embed f₂ f := fun q ↦ by
    dsimp only [embed, f, f₂]
    rw [coe_henonMapIHomeomorph, henonMapI_apply, coe_henon2DHomeomorph, ← vec2_eta q,
      henon2D_apply]
    simp
  have hembed_mem : ∀ q ∈ Λ₂, embed q ∈ Λ := fun q hq ↦
    (mem_maximalInvariant_iff f R (embed q)).mpr fun k ↦ by
      rw [← semiconj_homeomorph_zpow hsemi k q, mem_hypercube_iff]
      have hk := mem_hypercube_iff.mp ((mem_maximalInvariant_iff f₂ (hypercube 2 r) q).mp hq k)
      intro i; fin_cases i
      · simpa [embed] using hk 0
      · simpa [embed] using (devaneyRadius_pos a₀).le
      · simpa [embed] using hk 1
  have hproj_mem : ∀ p ∈ Λ, proj p ∈ Λ₂ := fun p hp ↦
    (mem_maximalInvariant_iff f₂ (hypercube 2 r) (proj p)).mpr fun k ↦ by
      have hfz := (semiconj_homeomorph_zpow hsemi k (proj p)).trans
        (congr_arg (f ^ k) (hembed_proj p hp))
      rw [mem_hypercube_iff]; intro i; fin_cases i
      · simpa [embed, ← hfz] using mem_hypercube_iff.mp (hΛ_mem p hp k) 0
      · simpa [embed, ← hfz] using mem_hypercube_iff.mp (hΛ_mem p hp k) 2
  have hΛ_ne : Λ.Nonempty := ⟨embed hΛ₂_ne.some, hembed_mem _ hΛ₂_ne.some_mem⟩
  let hΛ : Λ ≃ₜ Λ₂ :=
    { toFun := fun p ↦ ⟨proj p.1, hproj_mem p.1 p.2⟩
      invFun := fun q ↦ ⟨embed q.1, hembed_mem q.1 q.2⟩
      left_inv := fun p ↦ Subtype.ext (hembed_proj p.1 p.2)
      right_inv := fun q ↦ Subtype.ext (ext_fin2 (by simp [embed, proj]) (by simp [embed, proj]))
      continuous_toFun := ((continuous_vec2 (continuous_coord 0) (continuous_coord 2)).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_vec3 (continuous_coord 0) continuous_const
        (continuous_coord 1)).comp continuous_subtype_val).subtype_mk _ }
  have hconj_2D : Dynamics.IsTopologicallyConjugate
      (hmaps.restrict f Λ Λ) (hmaps₂.restrict f₂ Λ₂ Λ₂) :=
    ⟨hΛ, fun p ↦ Subtype.ext <| by
      change proj (f p.1) = f₂ (proj p.1)
      conv_lhs => rw [← hembed_proj p.1 p.2]
      rw [← hsemi.eq (proj p.1)]
      exact ext_fin2 (by simp [embed, proj]) (by simp [embed, proj])⟩
  exact ⟨hmaps, hΛ_ne, hΛ_comp, hΛ_img, hconj_2D.trans hconj₂⟩

end Papers.arxiv_2509_08251
