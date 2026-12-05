module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos M Hernandez-Suarez, "Fast and
   Accurate Reconstruction of Voronoi Generators in Large Tessellations", arXiv:2506.19076,
   https://arxiv.org/abs/2506.19076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19076.AnchorMatrix

/-!
# Anchor-Patch Nullspace Elimination and Single-Pair Radial Kernel

This module formalizes Steps 1–3 of Appendix A of Carlos M Hernandez-Suarez,
*Fast and Accurate Reconstruction of Voronoi Generators in Large Tessellations* (`arXiv:2506.19076`,
`VoronoiFast.tex`):

- **Nullspace elimination (`ker_anchor_neighbor_eq`, `ker_cyclic_substituted_eq`)**: eliminating the
  neighbor perturbations $\Delta\mathbf{g}_j = \mathbf{R}_{0j}\,\Delta\mathbf{g}_0$ from the
  cyclic mirror constraint yields
  $(\mathbf{R}_{0j} - \mathbf{R}_{j,\mathrm{succ}(j)}\mathbf{R}_{0,\mathrm{succ}(j)})\,
  \Delta\mathbf{g}_0 = \mathbf{0}$.
- **Universal $1$D radial kernel for a single cyclic triple**: for any three unit vectors
  $u_1, u_2, u_3 \in \mathbb{R}^2$, the orthogonal product
  $\mathbf{R}(u_1)^{-1}\mathbf{R}(u_2)\mathbf{R}(u_3)$ has determinant $-1$
  (`det_inv_mul_three_ridgeReflectors`), so $\mathbf{R}(u_1) - \mathbf{R}(u_2)\mathbf{R}(u_3)$
  always admits a nonzero kernel vector (`exists_ne_zero_ker_three_ridgeReflectors`). When the
  three perpendicular bisectors meet at a Voronoi vertex $v$, this kernel is the $1$-dimensional
  radial homothety line $\mathbb{R} \cdot (g_0 - v)$ (`ker_single_cyclic_pair_iff_mem_span`).

## Main declarations

- `Papers.arxiv_2506_19076.ker_anchor_neighbor_eq`,
  `Papers.arxiv_2506_19076.ker_cyclic_substituted_eq`,
  `Papers.arxiv_2506_19076.det_inv_mul_three_ridgeReflectors`,
  `Papers.arxiv_2506_19076.exists_ne_zero_ker_three_ridgeReflectors`,
  `Papers.arxiv_2506_19076.sub_ne_zero_of_mem_perpBisector`,
  `Papers.arxiv_2506_19076.ker_single_cyclic_pair_iff_mem_span`:
  nullspace elimination and exact $1$D radial kernel of a single cyclic reflector triple.

## Source correspondence

Corresponds to `VoronoiFast.tex` (`arXiv:2506.19076`):
- Appendix A (`\label{A1}`, lines 510–566, Steps 1–3 of the nullspace analysis):
  `Papers.arxiv_2506_19076.ker_anchor_neighbor_eq`,
  `Papers.arxiv_2506_19076.ker_cyclic_substituted_eq`,
  `Papers.arxiv_2506_19076.det_inv_mul_three_ridgeReflectors`,
  `Papers.arxiv_2506_19076.exists_ne_zero_ker_three_ridgeReflectors`,
  `Papers.arxiv_2506_19076.sub_ne_zero_of_mem_perpBisector`,
  `Papers.arxiv_2506_19076.ker_single_cyclic_pair_iff_mem_span`.

## Formalization Notes

- **Appendix A (`\label{A1}`, Step 3, lines 562–565) — single-pair $1$D radial kernel vs
  multi-vertex uniqueness**: After eliminating the neighbor perturbations in Steps 1–2 to obtain
  $(\mathbf{R}_{0x} - \mathbf{R}_{xy}\mathbf{R}_{0y})\,\Delta\mathbf{g}_0 = \mathbf{0}$ for a
  single adjacent pair $(B_x, B_y)$, Step 3 asserts that non-parallelism of the reflection axes of
  $\mathbf{R}_{0x}$ and $\mathbf{R}_{0y}$ forces $\Delta\mathbf{g}_0 = \mathbf{0}$. Because every
  planar Householder reflector has determinant $-1$,
  $\mathbf{R}_{0x}^{-1}\mathbf{R}_{xy}\mathbf{R}_{0y}$ also has determinant $-1$
  (`det_inv_mul_three_ridgeReflectors`) and admits a nonzero $+1$-eigenvector
  (`exists_ne_zero_ker_three_ridgeReflectors`), equal to the $1$-dimensional radial line
  $\mathbb{R} \cdot (\mathbf{g}_0 - \mathbf{v})$ through the shared Voronoi vertex $\mathbf{v}$
  (`ker_single_cyclic_pair_iff_mem_span`).
-/

public section

open EuclideanGeometry
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2506_19076

/-! ### Nullspace Elimination and Universal Single-Pair $1$D Radial Kernel -/

/-- For any vector $\Delta z$ in the nullspace of `anchorPatchMatrix`, the $j$-th neighbor
perturbation equals the $j$-th anchor reflector applied to the anchor perturbation:
$\Delta g_j = \mathbf{R}_{0j}\,\Delta g_0$. -/
theorem ker_anchor_neighbor_eq {k : ℕ} [NeZero k]
    {p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    {Δz : Fin (2 * (k + 1)) → ℝ}
    (hker : anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ Δz = 0) (j : Fin k) :
    (unstackNeighbors Δz j).ofLp =
      ridgeReflector (ridgeUnitDir (p₀ j) (q₀ j)) *ᵥ (unstackAnchor Δz).ofLp :=
  sub_eq_zero.mp ((anchorPatchMatrix_mulVec_eq_zero_iff.mp hker).1 j)

/-- Eliminating neighbor perturbations from the $j$-th cyclic equation in the nullspace of
`anchorPatchMatrix` yields
$(\mathbf{R}_{0j} - \mathbf{R}_{j,\mathrm{succ}(j)}\mathbf{R}_{0,\mathrm{succ}(j)})\,\Delta g_0 =
\mathbf{0}$. -/
theorem ker_cyclic_substituted_eq {k : ℕ} [NeZero k]
    {p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    {Δz : Fin (2 * (k + 1)) → ℝ}
    (hker : anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ Δz = 0) (j : Fin k) :
    (ridgeReflector (ridgeUnitDir (p₀ j) (q₀ j)) -
      ridgeReflector (ridgeUnitDir (pCyc j) (qCyc j)) *
        ridgeReflector (ridgeUnitDir (p₀ (cyclicSucc j)) (q₀ (cyclicSucc j)))) *ᵥ
      (unstackAnchor Δz).ofLp = 0 := by
  have hj := ker_anchor_neighbor_eq hker j
  have hsucc := ker_anchor_neighbor_eq hker (cyclicSucc j)
  have hcyc := (anchorPatchMatrix_mulVec_eq_zero_iff.mp hker).2 j
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← hsucc, ← hj]
  exact hcyc

/-- For any three unit vectors $u_1, u_2, u_3 \in \mathbb{R}^2$, the matrix product
$\mathbf{R}(u_1)^{-1} \mathbf{R}(u_2) \mathbf{R}(u_3)$ has determinant $-1$. -/
theorem det_inv_mul_three_ridgeReflectors {u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1) :
    ((ridgeReflector u₁)⁻¹ * ridgeReflector u₂ * ridgeReflector u₃).det = -1 := by
  rw [inv_ridgeReflector hu₁, Matrix.det_mul, Matrix.det_mul,
    det_ridgeReflector hu₁, det_ridgeReflector hu₂, det_ridgeReflector hu₃]
  norm_num

private lemma exists_ne_zero_ker_one_sub_of_orth_det_neg_one {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (horth : Q.transpose * Q = 1) (hdet : Q.det = -1) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (1 - Q) *ᵥ v = 0 := by
  have h00 : Q 0 0 * Q 0 0 + Q 1 0 * Q 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun horth 0) 0
  have h11 : Q 0 1 * Q 0 1 + Q 1 1 * Q 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun horth 1) 1
  have hd : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = -1 := by
    rwa [Matrix.det_fin_two] at hdet
  have htr : Q 0 0 + Q 1 1 = 0 := by
    nlinarith [sq_nonneg (Q 0 0 + Q 1 1), sq_nonneg (Q 0 1 - Q 1 0)]
  have hsym : Q 0 1 = Q 1 0 := by
    nlinarith [sq_nonneg (Q 0 0 + Q 1 1), sq_nonneg (Q 0 1 - Q 1 0)]
  have hsq : Q * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero]
    · linear_combination h00 + Q 1 0 * hsym
    · linear_combination Q 0 1 * htr
    · linear_combination Q 1 0 * htr
    · linear_combination h11 - Q 0 1 * hsym
  have hprod : (1 - Q) * (1 + Q) = 0 := by
    rw [mul_add, mul_one, sub_mul, one_mul, sub_add_sub_cancel, hsq, sub_self]
  by_cases hcol0 : 1 + Q 0 0 = 0
  · refine ⟨(1 + Q) *ᵥ ![0, 1], ?_, ?_⟩
    · intro hz
      have h1 := congr_fun hz 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
        Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, mul_zero, Matrix.cons_val_one,
        mul_one, zero_add, Pi.zero_apply] at h1
      linarith
    · rw [Matrix.mulVec_mulVec, hprod, Matrix.zero_mulVec]
  · refine ⟨(1 + Q) *ᵥ ![1, 0], ?_, ?_⟩
    · intro hz
      have h0 := congr_fun hz 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
        Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, mul_one, zero_ne_one, Matrix.cons_val_one,
        mul_zero, add_zero, Pi.zero_apply] at h0
      exact hcol0 h0
    · rw [Matrix.mulVec_mulVec, hprod, Matrix.zero_mulVec]

/-- For every triple of unit vectors $u_1, u_2, u_3 \in \mathbb{R}^2$, the $2 \times 2$ matrix
$\mathbf{R}(u_1) - \mathbf{R}(u_2)\mathbf{R}(u_3)$ has a nonzero kernel vector in
`EuclideanSpace ℝ (Fin 2)`, regardless of whether $u_1$ and $u_3$ are parallel. -/
theorem exists_ne_zero_ker_three_ridgeReflectors {u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1) :
    ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧
      (ridgeReflector u₁ - ridgeReflector u₂ * ridgeReflector u₃) *ᵥ w.ofLp = 0 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    (ridgeReflector u₁)⁻¹ * ridgeReflector u₂ * ridgeReflector u₃
  have hQ_eq : Q = ridgeReflector u₁ * ridgeReflector u₂ * ridgeReflector u₃ := by
    dsimp [Q]
    rw [inv_ridgeReflector hu₁]
  have horth : Q.transpose * Q = 1 := by
    rw [hQ_eq, Matrix.transpose_mul, Matrix.transpose_mul, transpose_ridgeReflector,
      transpose_ridgeReflector, transpose_ridgeReflector]
    calc
      ridgeReflector u₃ * (ridgeReflector u₂ * ridgeReflector u₁) *
          (ridgeReflector u₁ * ridgeReflector u₂ * ridgeReflector u₃)
        = ridgeReflector u₃ *
            (ridgeReflector u₂ * (ridgeReflector u₁ * ridgeReflector u₁) * ridgeReflector u₂) *
            ridgeReflector u₃ := by
          simp only [mul_assoc]
      _ = 1 := by
          rw [ridgeReflector_mul_self hu₁, mul_one, ridgeReflector_mul_self hu₂, mul_one,
            ridgeReflector_mul_self hu₃]
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_ne_zero_ker_one_sub_of_orth_det_neg_one horth
      (det_inv_mul_three_ridgeReflectors hu₁ hu₂ hu₃)
  refine ⟨WithLp.toLp 2 v, ?_, ?_⟩
  · intro hw
    exact hv_ne (congrArg WithLp.ofLp hw)
  · have hfac :
        ridgeReflector u₁ * (1 - Q) =
          ridgeReflector u₁ - ridgeReflector u₂ * ridgeReflector u₃ := by
      rw [mul_sub, mul_one, hQ_eq, ← mul_assoc, ← mul_assoc, ridgeReflector_mul_self hu₁, one_mul]
    rw [WithLp.ofLp_toLp, ← hfac, ← Matrix.mulVec_mulVec, hv_ker, Matrix.mulVec_zero]

/-- No point $v$ on the perpendicular bisector of two distinct points $g_0 \ne g_1$ can coincide
with $g_0$; hence the radial vector $g_0 - v$ is nonzero. -/
theorem sub_ne_zero_of_mem_perpBisector {g₀ g₁ v : EuclideanSpace ℝ (Fin 2)}
    (hg : g₀ ≠ g₁) (hv : v ∈ AffineSubspace.perpBisector g₀ g₁) :
    g₀ - v ≠ 0 := by
  intro hsub
  have hv_eq : v = g₀ := (sub_eq_zero.mp hsub).symm
  have hdist := AffineSubspace.mem_perpBisector_iff_dist_eq.mp hv
  rw [hv_eq, dist_self, eq_comm, dist_eq_zero] at hdist
  exact hg hdist

private lemma mem_perpBisector_symm_ker {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : x ∈ AffineSubspace.perpBisector y z) :
    x ∈ AffineSubspace.perpBisector z y :=
  AffineSubspace.mem_perpBisector_iff_dist_eq.mpr
    (AffineSubspace.mem_perpBisector_iff_dist_eq.mp h).symm

private lemma ridgeReflector_mulVec_sub_of_mem_perpBisector
    {g₁ g₂ p q v : EuclideanSpace ℝ (Fin 2)}
    (hg : g₁ ≠ g₂) (hpq : p ≠ q)
    (hp : p ∈ AffineSubspace.perpBisector g₁ g₂)
    (hq : q ∈ AffineSubspace.perpBisector g₁ g₂)
    (hv : v ∈ AffineSubspace.perpBisector g₁ g₂) :
    ridgeReflector (ridgeUnitDir p q) *ᵥ (g₁ - v).ofLp = (g₂ - v).ofLp := by
  have hline := affineSpan_pair_eq_perpBisector_of_mem_perpBisector hg hpq hp hq
  have hv_line : v ∈ line[ℝ, p, q] := hline.symm ▸ hv
  have : Nonempty line[ℝ, p, q] := ⟨⟨p, left_mem_affineSpan_pair ℝ p q⟩⟩
  have hrefl_v : reflection line[ℝ, p, q] v = v := (reflection_eq_self_iff v).mpr hv_line
  have hcoord_v := ofLp_reflection_line_eq hpq v
  rw [hrefl_v] at hcoord_v
  have hmir := mirror_eq_of_mem_perpBisector hg hpq hp hq
  have hmir_v :
      v.ofLp - ridgeReflector (ridgeUnitDir p q) *ᵥ v.ofLp =
        (1 - ridgeReflector (ridgeUnitDir p q)) *ᵥ (ridgeMidpoint p q).ofLp :=
    sub_eq_of_eq_add' hcoord_v
  have hdiff :
      (g₂ - v).ofLp - ridgeReflector (ridgeUnitDir p q) *ᵥ (g₁ - v).ofLp = 0 := by
    rw [WithLp.ofLp_sub, WithLp.ofLp_sub, Matrix.mulVec_sub]
    calc
      g₂.ofLp - v.ofLp -
          (ridgeReflector (ridgeUnitDir p q) *ᵥ g₁.ofLp -
            ridgeReflector (ridgeUnitDir p q) *ᵥ v.ofLp)
        = (g₂.ofLp - ridgeReflector (ridgeUnitDir p q) *ᵥ g₁.ofLp) -
            (v.ofLp - ridgeReflector (ridgeUnitDir p q) *ᵥ v.ofLp) := by
          abel
      _ = 0 := by
          rw [hmir, hmir_v, sub_self]
  exact (sub_eq_zero.mp hdiff).symm

/-- Exact kernel characterization for a single cyclic triple of perpendicular-bisector ridges
meeting at a shared circumcenter/Voronoi vertex $v$: the kernel of
$\mathbf{R}_{01} - \mathbf{R}_{12}\mathbf{R}_{02}$ is the $1$-dimensional radial line
$\mathbb{R} \cdot (g_0 - v)$. -/
theorem ker_single_cyclic_pair_iff_mem_span
    {g₀ g₁ g₂ p₁ q₁ p₂ q₂ p₁₂ q₁₂ v w : EuclideanSpace ℝ (Fin 2)}
    (hg₁ : g₀ ≠ g₁) (hg₂ : g₀ ≠ g₂) (hg₁₂ : g₂ ≠ g₁)
    (hp₁ : p₁ ≠ q₁) (hp₂ : p₂ ≠ q₂) (hp₁₂ : p₁₂ ≠ q₁₂)
    (hp₁_mem : p₁ ∈ AffineSubspace.perpBisector g₀ g₁)
    (hq₁_mem : q₁ ∈ AffineSubspace.perpBisector g₀ g₁)
    (hp₂_mem : p₂ ∈ AffineSubspace.perpBisector g₀ g₂)
    (hq₂_mem : q₂ ∈ AffineSubspace.perpBisector g₀ g₂)
    (hp₁₂_mem : p₁₂ ∈ AffineSubspace.perpBisector g₁ g₂)
    (hq₁₂_mem : q₁₂ ∈ AffineSubspace.perpBisector g₁ g₂)
    (hv₁ : v ∈ AffineSubspace.perpBisector g₀ g₁)
    (hv₂ : v ∈ AffineSubspace.perpBisector g₀ g₂) :
    (ridgeReflector (ridgeUnitDir p₁ q₁) -
      ridgeReflector (ridgeUnitDir p₁₂ q₁₂) *
        ridgeReflector (ridgeUnitDir p₂ q₂)) *ᵥ w.ofLp = 0 ↔
      w ∈ ℝ ∙ (g₀ - v) := by
  set e : EuclideanSpace ℝ (Fin 2) := g₀ - v
  have he_ne : e ≠ 0 := sub_ne_zero_of_mem_perpBisector hg₁ hv₁
  have hv₁₂ : v ∈ AffineSubspace.perpBisector g₂ g₁ := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq] at hv₁ hv₂ ⊢
    exact hv₂.symm.trans hv₁
  have hR₁ : ridgeReflector (ridgeUnitDir p₁ q₁) *ᵥ e.ofLp = (g₁ - v).ofLp :=
    ridgeReflector_mulVec_sub_of_mem_perpBisector hg₁ hp₁ hp₁_mem hq₁_mem hv₁
  have hR₂ : ridgeReflector (ridgeUnitDir p₂ q₂) *ᵥ e.ofLp = (g₂ - v).ofLp :=
    ridgeReflector_mulVec_sub_of_mem_perpBisector hg₂ hp₂ hp₂_mem hq₂_mem hv₂
  have hR₁₂ : ridgeReflector (ridgeUnitDir p₁₂ q₁₂) *ᵥ (g₂ - v).ofLp = (g₁ - v).ofLp :=
    ridgeReflector_mulVec_sub_of_mem_perpBisector hg₁₂ hp₁₂
      (mem_perpBisector_symm_ker hp₁₂_mem) (mem_perpBisector_symm_ker hq₁₂_mem) hv₁₂
  have he_ker :
      (ridgeReflector (ridgeUnitDir p₁ q₁) -
        ridgeReflector (ridgeUnitDir p₁₂ q₁₂) *
          ridgeReflector (ridgeUnitDir p₂ q₂)) *ᵥ e.ofLp = 0 := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hR₁, hR₂, hR₁₂, sub_self]
  constructor
  · intro hw_ker
    have hu₁ := norm_ridgeUnitDir hp₁
    have hu₂ := norm_ridgeUnitDir hp₂
    have hu₁₂ := norm_ridgeUnitDir hp₁₂
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      (ridgeReflector (ridgeUnitDir p₁ q₁))⁻¹ * ridgeReflector (ridgeUnitDir p₁₂ q₁₂) *
        ridgeReflector (ridgeUnitDir p₂ q₂)
    have hfix : ∀ x : Fin 2 → ℝ,
        (ridgeReflector (ridgeUnitDir p₁ q₁) -
          ridgeReflector (ridgeUnitDir p₁₂ q₁₂) *
            ridgeReflector (ridgeUnitDir p₂ q₂)) *ᵥ x = 0 →
        Q *ᵥ x = x := by
      intro x hx
      rw [Matrix.sub_mulVec, sub_eq_zero] at hx
      have hmul := congrArg ((ridgeReflector (ridgeUnitDir p₁ q₁))⁻¹ *ᵥ ·) hx.symm
      simpa only [Q, inv_ridgeReflector hu₁, Matrix.mulVec_mulVec, ridgeReflector_mul_self hu₁,
        Matrix.one_mulVec, mul_assoc] using hmul
    have hQe : Q *ᵥ e.ofLp = e.ofLp := hfix e.ofLp he_ker
    have hQw : Q *ᵥ w.ofLp = w.ofLp := hfix w.ofLp hw_ker
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if j = 0 then e.ofLp i else w.ofLp i
    have hQP : Q * P = P := by
      ext i j
      fin_cases j
      · simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun hQe i
      · simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun hQw i
    have hdetQ : Q.det = -1 := det_inv_mul_three_ridgeReflectors hu₁ hu₁₂ hu₂
    have hdetP_eq : (-1 : ℝ) * P.det = P.det := by
      rw [← hdetQ, ← Matrix.det_mul, hQP]
    have hdetP : e.ofLp 0 * w.ofLp 1 - w.ofLp 0 * e.ofLp 1 = 0 := by
      have hp0 : P.det = 0 := by linarith
      simpa [P, Matrix.det_fin_two] using hp0
    rw [Submodule.mem_span_singleton]
    by_cases he0 : e.ofLp 0 = 0
    · have he1 : e.ofLp 1 ≠ 0 := by
        intro he1
        apply he_ne
        ext i
        fin_cases i
        · exact he0
        · exact he1
      refine ⟨w.ofLp 1 / e.ofLp 1, ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, he0, mul_zero]
        have hw0 : w.ofLp 0 * e.ofLp 1 = 0 := by
          rw [he0, zero_mul, zero_sub, neg_eq_zero] at hdetP
          exact hdetP
        exact ((mul_eq_zero.mp hw0).resolve_right he1).symm
      · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
        exact div_mul_cancel₀ (w.ofLp 1) he1
    · refine ⟨w.ofLp 0 / e.ofLp 0, ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
        exact div_mul_cancel₀ (w.ofLp 0) he0
      · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, show w.ofLp 0 * e.ofLp 1 = e.ofLp 0 * w.ofLp 1 by linarith,
          mul_div_cancel_left₀ (w.ofLp 1) he0]
  · intro hw_mem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw_mem
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, he_ker, smul_zero]

end Papers.arxiv_2506_19076

end
