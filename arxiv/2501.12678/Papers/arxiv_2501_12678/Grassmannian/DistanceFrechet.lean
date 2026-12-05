module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan A. Robinett, Lorenzo Orecchia,
   Samantha J. Riesenfeld, "Manifold learning and optimization using tangent space proxies",
   arXiv:2501.12678 (v1), https://arxiv.org/abs/2501.12678. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Grassmannian.GeodesicMetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2501_12678.Grassmannian.AdHocCharts

import PaperLib.Analysis.InnerProductSpace.AscendingPrincipalAngle

/-!
# Grassmannian Geodesic Distances, Claim 3 Repairs, Fréchet Means, and GPD Scaling

Formalizes §4.2 (`sec:grass_experiment`, `alg:grass_quasi_euclidean`), Appendix C.1
(`app:grass_atlas_graph`, `clm:when_transition`), Appendix C.3 (`sec:geodesic_power_distribution`),
and Appendix F.2 Claims 4–5 (`clm:grass_dist_0`, `clm:grass_dist_other`) of Robinett, Orecchia,
and Riesenfeld (`arXiv:2501.12678v1`) on canonical `TauCeti.finiteGrassmannian` carriers.

## Main declarations

* `Papers.«arxiv-2501.12678».coordPerturbMatrix`,
  `Papers.«arxiv-2501.12678».grassmannDist_coordPerturb_center₀`,
  `Papers.«arxiv-2501.12678».shiftedEhresmannSpan`,
  `Papers.«arxiv-2501.12678».starProjectionMap_colProjMatrix_shiftedEhresmannSpan`,
  `Papers.«arxiv-2501.12678».grassmannDist_coordPerturb_shifted`: Claims 4–5 Grassmann
  geodesic distance computations on `TauCeti.finiteGrassmannian`.
* `Papers.«arxiv-2501.12678».sq_chordalDist_eq_rank_sub_trace_mul`,
  `Papers.«arxiv-2501.12678».chordalDist_lt_iff_trace_lt`,
  `Papers.«arxiv-2501.12678».coordPerturb_closer_to_center₀_iff`,
  `Papers.«arxiv-2501.12678».closer_to_center₀_of_rank_one_entry_abs_lt_one`,
  `Papers.«arxiv-2501.12678».closer_to_center₀_of_lower_diag_lt_upper_diag`,
  `Papers.«arxiv-2501.12678».chordalDist_lt_permGraph_of_lower_diag_lt_upper_diag`,
  `Papers.«arxiv-2501.12678».closer_to_center₀_of_sum_sq_lt_one`,
  `Papers.«arxiv-2501.12678».chordalDist_lt_permGraph_of_sum_sq_lt_one`,
  `Papers.«arxiv-2501.12678».counterexampleMatrixC1_closer_to_opposite_center`: Frobenius-to-chordal
  bridges, repaired Claim 3 (`clm:when_transition`), and $2 \times 2$ counterexample.
* `Papers.«arxiv-2501.12678».atlasFrechetStep`,
  `Papers.«arxiv-2501.12678».atlasFrechetIter`,
  `Papers.«arxiv-2501.12678».atlasFrechetIter_eq_mean`: Algorithm 1 quasi-Euclidean online
  Fréchet mean updates.
* `Papers.«arxiv-2501.12678».grassmannMaxDist`,
  `Papers.«arxiv-2501.12678».grassmannTrueMaxDist`,
  `Papers.«arxiv-2501.12678».rankOne_grassmannDist_eq_arccos`,
  `Papers.«arxiv-2501.12678».gr31_diameter_strictly_lt_grassmannMaxDist`,
  `Papers.«arxiv-2501.12678».gpdScale`: Repaired Grassmannian diameter (`min` vs `max`) with
  $k \le n$ guards, $\mathbf{Gr}_{3,1}$ counterexample, and geodesic power scaling bounds.

## Formalization notes

* **Claim 3 (`\label{clm:when_transition}`, `ex_supplement.tex` lines 128–133,
  `arXiv:2501.12678v1`)**: Entrywise $|A_{ij}| < 1$ fails when $k \ge 2, n - k \ge 2$;
  refuted in trace (`50/57 < 64/57`), `chordalDist`, and `grassmannDist` by
  `counterexampleMatrixC1_closer_to_opposite_center`, and repaired under Frobenius norm $< 1$ in
  `closer_to_center₀_of_sum_sq_lt_one` / `chordalDist_lt_permGraph_of_sum_sq_lt_one`.
* **Appendix C.3 footnote 7 (`sec:geodesic_power_distribution`, `ex_supplement.tex` line 300,
  `arXiv:2501.12678v1`)**: For $k \le n$, the true diameter on $\mathbf{Gr}_{n,k}$ is
  `grassmannTrueMaxDist n k _` $= \frac{\pi}{2}\sqrt{\min(k, n - k)}$ rather than
  `grassmannMaxDist n k _` $= \frac{\pi}{2}\sqrt{\max(k, n - k)}$; on
  `TauCeti.finiteGrassmannian ℝ 1 3`, `gr31_diameter_strictly_lt_grassmannMaxDist` proves the
  exact diameter is $\pi / 2 < (\pi / 2)\sqrt{2}$.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2501_12678

/-! ### 1. Coordinate Perturbation Distances (Claims 4–5) -/

/-- The elementary coordinate perturbation matrix
$t e_{i_0} e_{j_0}^\top \in \mathbb{R}^{m \times k}$
(Appendix F.2, Claims 4 and 5, `ex_supplement.tex` line 634). -/
def coordPerturbMatrix (k m : ℕ) (i₀ : Fin m) (j₀ : Fin k) (t : ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  Matrix.single i₀ j₀ t

lemma coordPerturbMatrix_def (k m : ℕ) (i₀ : Fin m) (j₀ : Fin k) (t : ℝ) :
    coordPerturbMatrix k m i₀ j₀ t = Matrix.single i₀ j₀ t := by rfl

lemma coordPerturbMatrix_apply (k m : ℕ) (i₀ : Fin m) (j₀ : Fin k) (t : ℝ)
    (i : Fin m) (j : Fin k) :
    coordPerturbMatrix k m i₀ j₀ t i j = if i = i₀ ∧ j = j₀ then t else 0 := by
  by_cases h : i = i₀ ∧ j = j₀
  · rcases h with ⟨rfl, rfl⟩
    simp [coordPerturbMatrix_def, Matrix.single]
  · have h' : ¬(i₀ = i ∧ j₀ = j) := by tauto
    simp [coordPerturbMatrix_def, Matrix.single, h, h']

/-- For $A = t e_{i_0} e_{j_0}^\top$, $A^\top A = t^2 e_{j_0} e_{j_0}^\top$. -/
@[simp]
lemma coordPerturbMatrix_transpose_mul_self (k m : ℕ) (i₀ : Fin m) (j₀ : Fin k) (t : ℝ) :
    (coordPerturbMatrix k m i₀ j₀ t)ᵀ * coordPerturbMatrix k m i₀ j₀ t =
      Matrix.single j₀ j₀ (t ^ 2) := by
  rw [coordPerturbMatrix_def, transpose_single, single_mul_single_same, sq]

/-- Sherman-Morrison-Woodbury inverse formula for a rank-1 diagonal update
(`ex_supplement.tex` line 640):
$(I_k + t^2 e_{j_0} e_{j_0}^\top)^{-1} = I_k - \frac{t^2}{1 + t^2} e_{j_0} e_{j_0}^\top$. -/
lemma inv_one_add_coordPerturbMatrix_sq (k m : ℕ) (i₀ : Fin m) (j₀ : Fin k) (t : ℝ) :
    ((1 : Matrix (Fin k) (Fin k) ℝ) +
      (coordPerturbMatrix k m i₀ j₀ t)ᵀ * coordPerturbMatrix k m i₀ j₀ t)⁻¹ =
      1 - Matrix.single j₀ j₀ (t ^ 2 / (1 + t ^ 2)) := by
  rw [coordPerturbMatrix_transpose_mul_self]
  refine Matrix.inv_eq_right_inv ?_
  have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, single_mul_single_same]
  ext i j
  by_cases h : j₀ = i ∧ j₀ = j
  · rcases h with ⟨rfl, rfl⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq, single_apply_same]
    field_simp; ring
  · simp [Matrix.single, h]

/-- Diagonal entries of $(I_k + A^\top A)^{-1}$ for $A = t e_{i_0} e_{j_0}^\top$:
$(1 + t^2)^{-1}$ at $j = j_0$ and $1$ at $j \ne j_0$ (`ex_supplement.tex` lines 641–645). -/
lemma inv_one_add_coordPerturbMatrix_sq_diag (k m : ℕ) (i₀ : Fin m) (j₀ j : Fin k) (t : ℝ) :
    ((1 : Matrix (Fin k) (Fin k) ℝ) +
      (coordPerturbMatrix k m i₀ j₀ t)ᵀ * coordPerturbMatrix k m i₀ j₀ t)⁻¹ j j =
      if j = j₀ then 1 / (1 + t ^ 2) else 1 := by
  rw [inv_one_add_coordPerturbMatrix_sq]
  have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  by_cases hj : j = j₀
  · subst hj
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, single_apply_same, ↓reduceIte]
    field_simp
    ring
  · simp [Matrix.single, hj, Ne.symm hj]

@[simp]
lemma ehresmannLift_zero_transpose_mul {k m r : ℕ} (Y : Matrix (Fin k ⊕ Fin m) (Fin r) ℝ) :
    (ehresmannLift (0 : Matrix (Fin m) (Fin k) ℝ))ᵀ * Y = upperBlock Y := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

lemma arctan_abs (t : ℝ) : Real.arctan |t| = |Real.arctan t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (Real.arctan_nonneg.mpr ht)]
  · rw [abs_of_nonpos ht, Real.arctan_neg, abs_of_nonpos (Real.arctan_le_zero.mpr ht)]

/-- Trigonometric identity (`ex_supplement.tex` lines 644–646):
$\arccos\left(\sqrt{\frac{1}{1 + t^2}}\right) = |\arctan t|$. -/
lemma arccos_sqrt_one_div_one_add_sq (t : ℝ) :
    Real.arccos (Real.sqrt (1 / (1 + t ^ 2))) = |Real.arctan t| := by
  have hsqrt : Real.sqrt (1 / (1 + t ^ 2)) = Real.cos |Real.arctan t| := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.cos_abs, Real.cos_arctan]
  have hlt : |Real.arctan t| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
  rw [hsqrt, Real.arccos_cos (abs_nonneg _) (by linarith [Real.pi_pos])]

/-- Trigonometric identity (`ex_supplement.tex` lines 688–693):
$\arccos\left(\sqrt{\frac{t^2}{1 + t^2}}\right) = \frac{\pi}{2} - |\arctan t|$. -/
lemma arccos_sqrt_sq_div_one_add_sq (t : ℝ) :
    Real.arccos (Real.sqrt (t ^ 2 / (1 + t ^ 2))) = Real.pi / 2 - |Real.arctan t| := by
  have hsqrt : Real.sqrt (t ^ 2 / (1 + t ^ 2)) = Real.cos (Real.pi / 2 - |Real.arctan t|) := by
    rw [Real.cos_pi_div_two_sub, ← arctan_abs, Real.sin_arctan,
      Real.sqrt_div (sq_nonneg t), Real.sqrt_sq_eq_abs, sq_abs]
  have hlt : |Real.arctan t| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
  rw [hsqrt, Real.arccos_cos (by linarith) (by linarith [abs_nonneg (Real.arctan t), Real.pi_pos])]

private lemma grassmannDist_eq_sqrt_sum_sq_arccos_of_biorthogonal {k N : ℕ}
    {V W : TauCeti.finiteGrassmannian ℝ k N}
    {u v : Fin k → EuclideanSpace ℝ (Fin N)}
    (hu : Orthonormal ℝ u) (hu_mem : ∀ i, u i ∈ V.toEuclidean)
    (hv : Orthonormal ℝ v) (hv_mem : ∀ i, v i ∈ W.toEuclidean)
    {d : Fin k → ℝ} (hd_nonneg : ∀ i, 0 ≤ d i) (hd_anti : Antitone d)
    (hinner : ∀ i j : Fin k, ⟪u i, v j⟫_ℝ = if i = j then d i else 0) :
    TauCeti.finiteGrassmannian.grassmannDist V W =
      Real.sqrt (∑ i : Fin k, Real.arccos (d i) ^ 2) := by
  have hV : Submodule.span ℝ (Set.range u) = V.toEuclidean :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr <| Set.range_subset_iff.mpr hu_mem)
      (by rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin,
        TauCeti.finiteGrassmannian.finrank_toEuclidean])
  have hW : Submodule.span ℝ (Set.range v) = W.toEuclidean :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr <| Set.range_subset_iff.mpr hv_mem)
      (by rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin,
        TauCeti.finiteGrassmannian.finrank_toEuclidean])
  rw [TauCeti.finiteGrassmannian.grassmannDist_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.finiteGrassmannian.ascendingPrincipalAngles_eq_arccos_principalCosines,
    Submodule.principalCosines_eq_of_biorthogonal hu hV hv hW hd_nonneg hd_anti hinner i]

private lemma single_ofLp_apply {n : ℕ} (a : Fin n) (x : ℝ) (r : Fin n) :
    (EuclideanSpace.single a x).ofLp r = if r = a then x else 0 :=
  PiLp.single_apply 2 ℝ a x r

private lemma inner_single_single_real {n : ℕ} (a b : Fin n) :
    ⟪EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)⟫_ℝ =
      if a = b then (1 : ℝ) else 0 := by
  rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, single_ofLp_apply, eq_comm]

private lemma fin_castAdd_ne_natAdd {k m : ℕ} (a : Fin k) (b : Fin m) :
    Fin.castAdd m a ≠ Fin.natAdd k b := by
  simp [Fin.ext_iff]
  omega

private lemma grassmannDist_eq_arccos_of_biorthogonal_last {k N : ℕ} (hk : 0 < k)
    {V W : TauCeti.finiteGrassmannian ℝ k N} {u v : Fin k → EuclideanSpace ℝ (Fin N)}
    (hu : Orthonormal ℝ u) (hu_mem : ∀ i, u i ∈ V.toEuclidean)
    (hv : Orthonormal ℝ v) (hv_mem : ∀ i, v i ∈ W.toEuclidean)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hinner : ∀ i l : Fin k, ⟪u i, v l⟫_ℝ =
      if i = l then (if i = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ then c else 1) else 0) :
    TauCeti.finiteGrassmannian.grassmannDist V W = Real.arccos c := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  let d : Fin k → ℝ := fun i ↦ if i = last then c else 1
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by dsimp [d]; split_ifs <;> linarith
  have hd_anti : Antitone d := fun a b hab ↦ by
    dsimp [d]
    by_cases ha : a = last <;> by_cases hb : b = last
    · simp [ha, hb]
    · exfalso
      have : (a : ℕ) = k - 1 := congrArg Fin.val ha
      have : (b : ℕ) ≠ k - 1 := fun h ↦ hb (Fin.ext h)
      have : (b : ℕ) < k := b.isLt
      have : (a : ℕ) ≤ (b : ℕ) := hab
      omega
    · simp [ha, hb, hc1]
    · simp [ha, hb]
  rw [grassmannDist_eq_sqrt_sum_sq_arccos_of_biorthogonal hu hu_mem hv hv_mem hd_nn hd_anti hinner]
  have hsum : (∑ i : Fin k, Real.arccos (d i) ^ 2) = Real.arccos c ^ 2 := by
    rw [Finset.sum_eq_single last (fun i _ hi ↦ by simp [d, hi])
      (fun h ↦ False.elim (h (Finset.mem_univ last)))]
    simp [d]
  rw [hsum, Real.sqrt_sq (Real.arccos_nonneg c)]

private lemma grassmannDist_eq_sqrt_card_arccos_of_biorthogonal {k N : ℕ}
    {V W : TauCeti.finiteGrassmannian ℝ k N} {u v : Fin k → EuclideanSpace ℝ (Fin N)}
    (hu : Orthonormal ℝ u) (hu_mem : ∀ i, u i ∈ V.toEuclidean)
    (hv : Orthonormal ℝ v) (hv_mem : ∀ i, v i ∈ W.toEuclidean) {c : ℝ} (hc0 : 0 ≤ c)
    (hinner : ∀ i l : Fin k, ⟪u i, v l⟫_ℝ = if i = l then c else 0) :
    TauCeti.finiteGrassmannian.grassmannDist V W = Real.sqrt k * Real.arccos c := by
  rw [grassmannDist_eq_sqrt_sum_sq_arccos_of_biorthogonal hu hu_mem hv hv_mem
    (fun _ ↦ hc0) (fun _ _ _ ↦ le_rfl) hinner]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq (Real.arccos_nonneg c)]

private def coordPerturbLast {k : ℕ} (j₀ : Fin k) : Fin k :=
  ⟨k - 1, Nat.sub_lt (Fin.pos j₀) Nat.one_pos⟩

private noncomputable def coordPerturbFrame {k m : ℕ} (i₀ : Fin m) (j₀ : Fin k) (t : ℝ) :
    Fin k → EuclideanSpace ℝ (Fin (k + m)) := fun i ↦
  if i = coordPerturbLast j₀ then
    (1 / Real.sqrt (1 + t ^ 2)) •
      (EuclideanSpace.single (Fin.castAdd m j₀) (1 : ℝ) +
        t • EuclideanSpace.single (Fin.natAdd k i₀) (1 : ℝ))
  else EuclideanSpace.single (Fin.castAdd m (Equiv.swap j₀ (coordPerturbLast j₀) i)) (1 : ℝ)

private lemma coordPerturbFrame_last {k m : ℕ} (i₀ : Fin m) (j₀ : Fin k) (t : ℝ) :
    coordPerturbFrame i₀ j₀ t (coordPerturbLast j₀) =
      (1 / Real.sqrt (1 + t ^ 2)) •
        (EuclideanSpace.single (Fin.castAdd m j₀) (1 : ℝ) +
          t • EuclideanSpace.single (Fin.natAdd k i₀) (1 : ℝ)) := by
  simp [coordPerturbFrame]

private lemma coordPerturbFrame_of_ne {k m : ℕ} (i₀ : Fin m) (j₀ : Fin k) (t : ℝ)
    {i : Fin k} (hi : i ≠ coordPerturbLast j₀) :
    coordPerturbFrame i₀ j₀ t i =
      EuclideanSpace.single
        (Fin.castAdd m (Equiv.swap j₀ (coordPerturbLast j₀) i)) (1 : ℝ) := by
  simp [coordPerturbFrame, hi]

private lemma coordPerturbFrame_spec {k m : ℕ} (i₀ : Fin m) (j₀ : Fin k) (t : ℝ) :
    Orthonormal ℝ (coordPerturbFrame i₀ j₀ t) ∧
      ∀ i, coordPerturbFrame i₀ j₀ t i ∈
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ)
          (coordPerturbMatrix k m i₀ j₀ t)ᵀ).toEuclidean := by
  let last : Fin k := coordPerturbLast j₀
  let e : Equiv.Perm (Fin k) := Equiv.swap j₀ last
  have he_last : e last = j₀ := Equiv.swap_apply_right j₀ last
  have he_ne_j₀ {i : Fin k} (hi : i ≠ last) : e i ≠ j₀ := fun h ↦
    hi (e.injective (h.trans he_last.symm))
  have hpos : 0 < 1 + t ^ 2 := by positivity
  refine ⟨orthonormal_iff_ite.2 fun i l ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i = last <;> by_cases hl : l = last
    · subst hi; subst hl; rw [ite_eq_left rfl, coordPerturbFrame_last]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_left,
        inner_add_right, inner_single_single_real, fin_castAdd_ne_natAdd,
        (fin_castAdd_ne_natAdd _ _).symm, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
      have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
      field_simp; rw [hsq]
    · have hel : e l ≠ j₀ := he_ne_j₀ hl
      have hil : i ≠ l := by rw [hi]; exact Ne.symm hl
      rw [ite_eq_right hil, hi, coordPerturbFrame_last, coordPerturbFrame_of_ne i₀ j₀ t hl]
      dsimp only [e, last] at hel
      simp only [inner_smul_left, RCLike.conj_to_real, inner_add_left, inner_single_single_real,
        Fin.castAdd_inj, (fin_castAdd_ne_natAdd _ _).symm, hel.symm, ↓reduceIte, mul_zero,
        add_zero]
    · have hei : e i ≠ j₀ := he_ne_j₀ hi
      have hil : i ≠ l := by rw [hl]; exact hi
      rw [ite_eq_right hil, hl, coordPerturbFrame_of_ne i₀ j₀ t hi, coordPerturbFrame_last]
      dsimp only [e, last] at hei
      simp only [inner_smul_right, inner_add_right, inner_single_single_real,
        Fin.castAdd_inj, fin_castAdd_ne_natAdd, hei, ↓reduceIte, mul_zero, add_zero]
    · rw [coordPerturbFrame_of_ne i₀ j₀ t hi, coordPerturbFrame_of_ne i₀ j₀ t hl]
      simp only [inner_single_single_real, Fin.castAdd_inj,
        (Equiv.swap j₀ (coordPerturbLast j₀)).injective.eq_iff]
  · rw [TauCeti.finiteGrassmannian.mem_toEuclidean, TauCeti.finiteGrassmannian.mem_graph_iff]
    ext r
    by_cases hi : i = last
    · rw [hi, coordPerturbFrame_last]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        single_ofLp_apply, fin_castAdd_ne_natAdd, (fin_castAdd_ne_natAdd _ _).symm,
        Fin.natAdd_inj, Fin.castAdd_inj, ↓reduceIte, mul_zero, add_zero, zero_add, Matrix.vecMul,
        dotProduct, Matrix.transpose_apply, coordPerturbMatrix_apply]
      rw [Finset.sum_eq_single j₀]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · intro h; exact False.elim (h (Finset.mem_univ j₀))
    · have hei : e i ≠ j₀ := he_ne_j₀ hi
      rw [coordPerturbFrame_of_ne i₀ j₀ t hi]
      dsimp only [e, last] at hei ⊢
      simp only [single_ofLp_apply, (fin_castAdd_ne_natAdd _ _).symm, Fin.castAdd_inj, ↓reduceIte,
        Matrix.vecMul, dotProduct, Matrix.transpose_apply, coordPerturbMatrix_apply]
      rw [Finset.sum_eq_single (Equiv.swap j₀ (coordPerturbLast j₀) i)]
      · simp [hei]
      · intro j _ hj
        rw [ite_eq_right hj, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))

/-- **Claim 4** (`\label{clm:grass_dist_0}`, `ex_supplement.tex` lines 633–648):
For $U = \binom{I_k}{0}$ and $V_t = \binom{I_k}{t e_{i_0} e_{j_0}^\top}$, the canonical
`TauCeti.finiteGrassmannian.grassmannDist` between `graph 0` and
`graph (coordPerturbMatrix k m i₀ j₀ t)ᵀ` equals $|\arctan t|$. -/
theorem grassmannDist_coordPerturb_center₀ (k m : ℕ) (i₀ : Fin m) (j₀ : Fin k) (t : ℝ) :
    TauCeti.finiteGrassmannian.grassmannDist
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin k) (Fin m) ℝ))
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (coordPerturbMatrix k m i₀ j₀ t)ᵀ) =
      |Real.arctan t| := by
  let last : Fin k := coordPerturbLast j₀
  let e : Equiv.Perm (Fin k) := Equiv.swap j₀ last
  let u : Fin k → EuclideanSpace ℝ (Fin (k + m)) := fun i ↦
    EuclideanSpace.single (Fin.castAdd m (e i)) (1 : ℝ)
  have ⟨hv_orth, hv_mem⟩ := coordPerturbFrame_spec i₀ j₀ t
  have he_last : e last = j₀ := Equiv.swap_apply_right j₀ last
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro i l
    simp only [u, inner_single_single_real, Fin.castAdd_inj, e.injective.eq_iff]
  have hu_mem : ∀ i, u i ∈
      (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin k) (Fin m) ℝ)).toEuclidean := by
    intro i
    rw [TauCeti.finiteGrassmannian.mem_toEuclidean, TauCeti.finiteGrassmannian.mem_graph_iff,
      Matrix.vecMul_zero]
    ext r
    simp only [u, single_ofLp_apply, (fin_castAdd_ne_natAdd _ _).symm, ↓reduceIte, Pi.zero_apply]
  have h1_le : (1 : ℝ) ≤ Real.sqrt (1 + t ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
  have hinner : ∀ i l : Fin k, ⟪u i, coordPerturbFrame i₀ j₀ t l⟫_ℝ =
      if i = l then (if i = last then 1 / Real.sqrt (1 + t ^ 2) else 1) else 0 := by
    intro i l
    by_cases hl : l = last
    · rw [hl, coordPerturbFrame_last]
      have heq : e i = j₀ ↔ i = last := ⟨fun h ↦ e.injective (h.trans he_last.symm),
        fun h ↦ h ▸ he_last⟩
      dsimp only [u]
      simp only [inner_smul_right, inner_add_right, inner_single_single_real, fin_castAdd_ne_natAdd,
        Fin.castAdd_inj, heq, ↓reduceIte, mul_zero, add_zero]
      by_cases hi : i = last <;> simp [hi]
    · rw [coordPerturbFrame_of_ne i₀ j₀ t hl]
      dsimp only [u, e, last] at hl ⊢
      simp only [inner_single_single_real, Fin.castAdd_inj,
        (Equiv.swap j₀ (coordPerturbLast j₀)).injective.eq_iff]
      by_cases hil : i = l <;> simp [hil, hl]
  rw [grassmannDist_eq_arccos_of_biorthogonal_last (Fin.pos j₀) hu_orth hu_mem hv_orth hv_mem
    (by positivity) (div_le_self zero_le_one h1_le) hinner]
  have hsq : 1 / Real.sqrt (1 + t ^ 2) = Real.sqrt (1 / (1 + t ^ 2)) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hsq, arccos_sqrt_one_div_one_add_sq]

/-- The adjacent Ehresmann spanning matrix
$U_\varnothing = P_{\mathrm{swap}(\mathrm{inl}\ j_0, \mathrm{inr}\ i_0)} \binom{I_k}{0}$
obtained by swapping basis index $\mathrm{inl}\ j_0$ with $\mathrm{inr}\ i_0$
(`ex_supplement.tex` lines 651–656). -/
def shiftedEhresmannSpan (k m : ℕ) (i₀ : Fin m) (j₀ : Fin k) :
    Matrix (Fin k ⊕ Fin m) (Fin k) ℝ :=
  (Equiv.swap (Sum.inl j₀) (Sum.inr i₀))⁻¹.permMatrix ℝ *
    ehresmannLift (0 : Matrix (Fin m) (Fin k) ℝ)

lemma shiftedEhresmannSpan_def (k m : ℕ) (i₀ : Fin m) (j₀ : Fin k) :
    shiftedEhresmannSpan k m i₀ j₀ =
      (Equiv.swap (Sum.inl j₀) (Sum.inr i₀))⁻¹.permMatrix ℝ *
        ehresmannLift (0 : Matrix (Fin m) (Fin k) ℝ) := by rfl

private lemma transpose_mul_symm_permMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) :
    (π⁻¹.permMatrix ℝ)ᵀ * π⁻¹.permMatrix ℝ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

@[simp]
lemma shiftedEhresmannSpan_transpose_mul_self (k m : ℕ) (i₀ : Fin m) (j₀ : Fin k) :
    (shiftedEhresmannSpan k m i₀ j₀)ᵀ * shiftedEhresmannSpan k m i₀ j₀ = 1 := by
  rw [shiftedEhresmannSpan_def, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((Equiv.swap _ _)⁻¹.permMatrix ℝ)ᵀ, transpose_mul_symm_permMatrix,
    Matrix.one_mul, ehresmannLift_zero_transpose_mul, upperBlock_ehresmannLift]

lemma shiftedEhresmannSpan_transpose_mul_coordPerturb (k m : ℕ) (i₀ : Fin m) (j₀ : Fin k)
    (t : ℝ) :
    (shiftedEhresmannSpan k m i₀ j₀)ᵀ * ehresmannLift (coordPerturbMatrix k m i₀ j₀ t) =
      Matrix.diagonal fun j ↦ if j = j₀ then t else 1 := by
  have h1 : (shiftedEhresmannSpan k m i₀ j₀)ᵀ * ehresmannLift (coordPerturbMatrix k m i₀ j₀ t) =
      upperBlock (((Equiv.swap (Sum.inl j₀) (Sum.inr i₀))⁻¹.permMatrix ℝ)ᵀ *
        ehresmannLift (coordPerturbMatrix k m i₀ j₀ t)) := by
    rw [shiftedEhresmannSpan_def, transpose_mul, Matrix.mul_assoc, ehresmannLift_zero_transpose_mul]
  rw [h1, Matrix.transpose_permMatrix, inv_inv, Matrix.permMatrix_mul_eq_rowSlice]
  ext i j
  rw [upperBlock_apply, submatrix_apply, id_eq]
  by_cases hi : i = j₀
  · subst hi
    rw [Equiv.swap_apply_left, ehresmannLift_inr, coordPerturbMatrix_apply]
    by_cases hj : j = i
    · subst hj; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hj, Ne.symm hj]
  · have hswap : Equiv.swap (Sum.inl j₀) (Sum.inr i₀) (Sum.inl i) = Sum.inl i := by
      refine Equiv.swap_apply_of_ne_of_ne ?_ (by simp)
      simpa using hi
    rw [hswap, ehresmannLift_inl]
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal, hi]
    · simp [Matrix.diagonal, hij]

private lemma finSumFinEquiv_conj_swap {k m : ℕ} (j₀ : Fin k) (i₀ : Fin m) :
    (finSumFinEquiv.symm.trans (Equiv.swap (Sum.inl j₀) (Sum.inr i₀))).trans finSumFinEquiv =
      Equiv.swap (Fin.castAdd m j₀) (Fin.natAdd k i₀) := by
  ext x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases y with j | i
  · by_cases hj : j = j₀
    · subst hj; simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hj) Sum.inl_ne_inr,
        finSumFinEquiv_apply_left, Equiv.swap_apply_of_ne_of_ne
          ((Fin.castAdd_injective k m).ne hj) (fin_castAdd_ne_natAdd j i₀)]
  · by_cases hi : i = i₀
    · subst hi; simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hi),
        finSumFinEquiv_apply_right, Equiv.swap_apply_of_ne_of_ne
          (fin_castAdd_ne_natAdd j₀ i).symm ((Fin.natAdd_injective m k).ne hi)]

private lemma permCongr_finSumFinEquiv_eq {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m)) :
    finSumFinEquiv.permCongr π = (finSumFinEquiv.symm.trans π).trans finSumFinEquiv := by
  ext x; simp [Equiv.permCongr_apply]

/-- Canonical bridge identifying `Matrix.colProjMatrix (shiftedEhresmannSpan k m i₀ j₀)` with
`TauCeti.finiteGrassmannian.starProjectionMap (permGraph σ₀ 0)` for the swap permutation
`σ₀ = Equiv.swap (Fin.castAdd m j₀) (Fin.natAdd k i₀)`. -/
lemma starProjectionMap_colProjMatrix_shiftedEhresmannSpan (k m : ℕ)
    (i₀ : Fin m) (j₀ : Fin k) :
    let σ₀ : Equiv.Perm (Fin (k + m)) := Equiv.swap (Fin.castAdd m j₀) (Fin.natAdd k i₀)
    Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.colProjMatrix (shiftedEhresmannSpan k m i₀ j₀))) =
      TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ₀
          (0 : Matrix (Fin k) (Fin m) ℝ)) := by
  intro σ₀
  let π₀ : Equiv.Perm (Fin k ⊕ Fin m) := Equiv.swap (Sum.inl j₀) (Sum.inr i₀)
  have hcol : Matrix.colProjMatrix (shiftedEhresmannSpan k m i₀ j₀) =
      ehresmannChartInv π₀ (0 : Matrix (Fin m) (Fin k) ℝ) := by
    rw [shiftedEhresmannSpan_def, ehresmannChartInv_def]
  have hperm : (finSumFinEquiv.symm.trans π₀).trans finSumFinEquiv = σ₀ :=
    finSumFinEquiv_conj_swap j₀ i₀
  have hstar := starProjectionMap_permGraph_transpose π₀ (0 : Matrix (Fin m) (Fin k) ℝ)
  dsimp only at hstar
  rw [hperm, Matrix.transpose_zero] at hstar
  rw [hcol, hstar]

/-- **Claim 5** (`\label{clm:grass_dist_other}`, `ex_supplement.tex` lines 651–695):
For $U_\varnothing$ (represented in `TauCeti.finiteGrassmannian` by `permGraph σ₀ 0`) and
$V_t = \binom{I_k}{t e_{i_0} e_{j_0}^\top}$, the canonical
`TauCeti.finiteGrassmannian.grassmannDist` equals
$\frac{\pi}{2} - |\arctan t| = |\mathrm{arccot}\, t|$. -/
theorem grassmannDist_coordPerturb_shifted (k m : ℕ) (i₀ : Fin m) (j₀ : Fin k) (t : ℝ) :
    let σ₀ : Equiv.Perm (Fin (k + m)) := Equiv.swap (Fin.castAdd m j₀) (Fin.natAdd k i₀)
    TauCeti.finiteGrassmannian.grassmannDist
        (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ₀ 0)
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (coordPerturbMatrix k m i₀ j₀ t)ᵀ) =
      Real.pi / 2 - |Real.arctan t| := by
  intro σ₀
  let last : Fin k := coordPerturbLast j₀
  let e : Equiv.Perm (Fin k) := Equiv.swap j₀ last
  let s : ℝ := if 0 ≤ t then 1 else -1
  let u' : Fin k → EuclideanSpace ℝ (Fin (k + m)) := fun i ↦
    if i = last then s • EuclideanSpace.single (Fin.natAdd k i₀) (1 : ℝ)
    else EuclideanSpace.single (Fin.castAdd m (e i)) (1 : ℝ)
  have ⟨hv_orth, hv_mem⟩ := coordPerturbFrame_spec i₀ j₀ t
  have he_last : e last = j₀ := Equiv.swap_apply_right j₀ last
  have he_ne_j₀ {i : Fin k} (hi : i ≠ last) : e i ≠ j₀ := fun h ↦
    hi (e.injective (h.trans he_last.symm))
  have hs_sq : s * s = 1 := by by_cases ht : 0 ≤ t <;> simp [s, ht]
  have hs_t : s * t = |t| := by
    rcases lt_or_ge t 0 with ht | ht
    · simp [s, not_le.mpr ht, abs_of_neg ht]
    · simp [s, ht, abs_of_nonneg ht]
  have hu'_orth : Orthonormal ℝ u' := by
    rw [orthonormal_iff_ite]; intro i l
    by_cases hi : i = last <;> by_cases hl : l = last
    · subst hi; subst hl; dsimp only [u']; rw [ite_eq_left rfl]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_single_single_real,
        ↓reduceIte, mul_one]; exact hs_sq
    · have hil : i ≠ l := by rw [hi]; exact Ne.symm hl
      dsimp only [u']; rw [ite_eq_left hi, ite_eq_right hl, ite_eq_right hil]
      simp only [inner_smul_left, RCLike.conj_to_real, inner_single_single_real,
        (fin_castAdd_ne_natAdd _ _).symm, ↓reduceIte, mul_zero]
    · have hil : i ≠ l := by rw [hl]; exact hi
      dsimp only [u']; rw [ite_eq_right hi, ite_eq_left hl, ite_eq_right hil]
      simp only [inner_smul_right, inner_single_single_real, fin_castAdd_ne_natAdd,
        ↓reduceIte, mul_zero]
    · dsimp only [u']; rw [ite_eq_right hi, ite_eq_right hl]
      simp only [inner_single_single_real, Fin.castAdd_inj, e.injective.eq_iff]
  have hu'_mem : ∀ i, u' i ∈
      (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ₀
        (0 : Matrix (Fin k) (Fin m) ℝ)).toEuclidean := fun i ↦ by
    rw [TauCeti.finiteGrassmannian.mem_toEuclidean, TauCeti.finiteGrassmannian.mem_permGraph_iff,
      Matrix.vecMul_zero]
    ext r
    by_cases hr : r = i₀
    · subst hr
      have hσ : σ₀ (Fin.natAdd k r) = Fin.castAdd m j₀ := by simp [σ₀]
      rw [hσ]
      by_cases hi : i = last
      · rw [hi]; dsimp only [u']; rw [ite_eq_left rfl]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, single_ofLp_apply,
          fin_castAdd_ne_natAdd, ↓reduceIte, mul_zero, Pi.zero_apply]
      · have hei : e i ≠ j₀ := he_ne_j₀ hi
        dsimp only [u']; rw [ite_eq_right hi]
        simp only [single_ofLp_apply, Fin.castAdd_inj, hei.symm, ↓reduceIte, Pi.zero_apply]
    · have hσ : σ₀ (Fin.natAdd k r) = Fin.natAdd k r :=
        Equiv.swap_apply_of_ne_of_ne (fin_castAdd_ne_natAdd j₀ r).symm
          (by simpa [Fin.natAdd_inj] using hr)
      rw [hσ]
      by_cases hi : i = last
      · rw [hi]; dsimp only [u']; rw [ite_eq_left rfl]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, single_ofLp_apply, Fin.natAdd_inj]
        rw [ite_eq_right (fun h ↦ absurd h hr), mul_zero]; rfl
      · dsimp only [u']; rw [ite_eq_right hi]
        simp only [single_ofLp_apply, (fin_castAdd_ne_natAdd _ _).symm, ↓reduceIte, Pi.zero_apply]
  have ht_le : |t| ≤ Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hle_one : |t| / Real.sqrt (1 + t ^ 2) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr ht_le
  have hinner : ∀ i l : Fin k, ⟪u' i, coordPerturbFrame i₀ j₀ t l⟫_ℝ =
      if i = l then (if i = last then |t| / Real.sqrt (1 + t ^ 2) else 1) else 0 := fun i l ↦ by
    by_cases hi : i = last <;> by_cases hl : l = last
    · subst hi; subst hl; dsimp only [u']
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, coordPerturbFrame_last]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_right,
        inner_single_single_real, (fin_castAdd_ne_natAdd _ _).symm, ↓reduceIte, mul_zero,
        zero_add, mul_one]
      calc 1 / Real.sqrt (1 + t ^ 2) * (t * s) = (s * t) * (1 / Real.sqrt (1 + t ^ 2)) := by ring
        _ = |t| / Real.sqrt (1 + t ^ 2) := by rw [hs_t, mul_one_div]
    · have hil : i ≠ l := by rw [hi]; exact Ne.symm hl
      dsimp only [u']; rw [ite_eq_left hi, ite_eq_right hil, coordPerturbFrame_of_ne i₀ j₀ t hl]
      simp only [inner_smul_left, RCLike.conj_to_real, inner_single_single_real,
        (fin_castAdd_ne_natAdd _ _).symm, ↓reduceIte, mul_zero]
    · have hei : e i ≠ j₀ := he_ne_j₀ hi
      have hil : i ≠ l := by rw [hl]; exact hi
      dsimp only [u']; rw [ite_eq_right hi, ite_eq_right hil, hl, coordPerturbFrame_last]
      simp only [inner_smul_right, inner_add_right, inner_single_single_real, Fin.castAdd_inj,
        hei, fin_castAdd_ne_natAdd, ↓reduceIte, mul_zero, add_zero]
    · dsimp only [u']; rw [ite_eq_right hi, coordPerturbFrame_of_ne i₀ j₀ t hl]
      dsimp only [e, last] at hl ⊢
      simp only [inner_single_single_real, Fin.castAdd_inj,
        (Equiv.swap j₀ (coordPerturbLast j₀)).injective.eq_iff]
      by_cases hil : i = l <;> simp [hil, hl]
  rw [grassmannDist_eq_arccos_of_biorthogonal_last (Fin.pos j₀) hu'_orth hu'_mem hv_orth hv_mem
    (by positivity) hle_one hinner,
    show |t| / Real.sqrt (1 + t ^ 2) = Real.sqrt (t ^ 2 / (1 + t ^ 2)) from by
      rw [Real.sqrt_div (sq_nonneg t), Real.sqrt_sq_eq_abs],
    arccos_sqrt_sq_div_one_add_sq]

/-! ### 2. Claim 3 Repairs and Multi-Entry Counterexample -/

/-- **Claim 3 along a coordinate axis** (`\label{clm:when_transition}`, `ex_supplement.tex`
lines 128–133): $V_t = \binom{I_k}{t e_{i_0} e_{j_0}^\top}$ is strictly closer in canonical
Grassmann geodesic distance (`TauCeti.finiteGrassmannian.grassmannDist`) to the home Ehresmann
chart center `graph 0` than to the adjacent chart center `permGraph σ₀ 0` iff $|t| < 1$. -/
theorem coordPerturb_closer_to_center₀_iff (k m : ℕ) (i₀ : Fin m) (j₀ : Fin k) (t : ℝ) :
    let σ₀ : Equiv.Perm (Fin (k + m)) := Equiv.swap (Fin.castAdd m j₀) (Fin.natAdd k i₀)
    TauCeti.finiteGrassmannian.grassmannDist
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin k) (Fin m) ℝ))
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (coordPerturbMatrix k m i₀ j₀ t)ᵀ) <
      TauCeti.finiteGrassmannian.grassmannDist
        (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ₀ 0)
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (coordPerturbMatrix k m i₀ j₀ t)ᵀ) ↔
      |t| < 1 := by
  intro σ₀
  rw [grassmannDist_coordPerturb_center₀, grassmannDist_coordPerturb_shifted]
  have h1 : |Real.arctan t| < Real.pi / 2 - |Real.arctan t| ↔ |Real.arctan t| < Real.pi / 4 := by
    constructor <;> intro h <;> linarith
  rw [h1, ← arctan_abs, ← Real.arctan_one]
  exact Real.arctan_lt_arctan_iff

/-- Exact Frobenius inner product difference between `ehresmannCenter₀ k m` and a single-swap
adjacent Ehresmann center for any matrix $P$. -/
lemma trace_mul_center₀_sub_trace_mul_swap_center {k m : ℕ}
    (P : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ) (i₀ : Fin m) (j₀ : Fin k) :
    (P * ehresmannCenter₀ k m).trace -
      (P * ehresmannCenter (Equiv.swap (Sum.inl j₀) (Sum.inr i₀))).trace =
      P (Sum.inl j₀) (Sum.inl j₀) - P (Sum.inr i₀) (Sum.inr i₀) := by
  rw [trace_mul_ehresmannCenter₀, trace_mul_ehresmannCenter, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    have hswap : Equiv.swap (Sum.inl j₀) (Sum.inr i₀) (Sum.inl j) = Sum.inl j := by
      refine Equiv.swap_apply_of_ne_of_ne ?_ (by simp)
      simpa using hj
    rw [hswap, sub_self]
  · intro h
    exact False.elim (h (Finset.mem_univ j₀))

private lemma matrix_fin_one_inv_apply (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  by_cases h0 : M 0 0 = 0
  · have hM : M = 0 := by ext i j; fin_cases i; fin_cases j; exact h0
    simp [hM]
  · have hinv : M⁻¹ = (M 0 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, h0]
    simp [hinv]

/-- Frobenius-trace identity for the canonical chordal metric on
`TauCeti.finiteGrassmannian ℝ k (k + m)`: when $V, W$ have orthogonal projection operators
represented by real orthogonal projection matrices $P, E$ of trace $k$,
`chordalDist V W ^ 2 = k - (P * E).trace`. -/
theorem sq_chordalDist_eq_rank_sub_trace_mul {k m : ℕ}
    {V W : TauCeti.finiteGrassmannian ℝ k (k + m)}
    {P E : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ}
    (hP : P.IsOrthProjMatrix) (hE : E.IsOrthProjMatrix)
    (hPtr : P.trace = k) (hEtr : E.trace = k)
    (hV : TauCeti.finiteGrassmannian.starProjectionMap V =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.reindex finSumFinEquiv finSumFinEquiv P))
    (hW : TauCeti.finiteGrassmannian.starProjectionMap W =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.reindex finSumFinEquiv finSumFinEquiv E)) :
    TauCeti.finiteGrassmannian.chordalDist V W ^ 2 = (k : ℝ) - (P * E).trace := by
  let P' : Matrix (Fin (k + m)) (Fin (k + m)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv P
  let E' : Matrix (Fin (k + m)) (Fin (k + m)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv E
  rw [TauCeti.finiteGrassmannian.sq_chordalDist_eq_half_sq_frobenius_starProjectionMap, hV, hW,
    ← map_sub]
  let e := EuclideanSpace.basisFun (Fin (k + m)) ℝ
  have hfrob : TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ (Fin (k + m))) (EuclideanSpace ℝ (Fin (k + m)))
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (P' - E') :
          EuclideanSpace ℝ (Fin (k + m)) →L[ℝ] EuclideanSpace ℝ (Fin (k + m))) :
          EuclideanSpace ℝ (Fin (k + m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + m))) ^ 2 =
      ∑ i : Fin (k + m), ∑ j : Fin (k + m), ((P' - E') i j) ^ 2 := by
    rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq e e,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol : (Matrix.toEuclideanCLM (𝕜 := ℝ) (P' - E')) (e j) =
        WithLp.toLp 2 ((P' - E').col j) := by
      ext r; simp [e, EuclideanSpace.basisFun_apply, Matrix.col_apply]
    have hij : ⟪e i, (Matrix.toEuclideanCLM (𝕜 := ℝ) (P' - E') :
        EuclideanSpace ℝ (Fin (k + m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + m))) (e j)⟫_ℝ =
        (P' - E') i j := by
      change ⟪e i, Matrix.toEuclideanCLM (𝕜 := ℝ) (P' - E') (e j)⟫_ℝ = (P' - E') i j
      rw [hcol]
      simp [e, EuclideanSpace.basisFun_apply, PiLp.inner_apply, PiLp.single_apply,
        Matrix.col_apply]
    rw [hij, Real.norm_eq_abs, sq_abs]
  have hsum_tr : (∑ i : Fin (k + m), ∑ j : Fin (k + m), ((P' - E') i j) ^ 2) =
      ((P' - E')ᵀ * (P' - E')).trace := by
    rw [Finset.sum_comm]
    simp [Matrix.trace, Matrix.mul_apply, sq]
  have hP_orth := Matrix.isOrthProjMatrix_iff.mp hP
  have hE_orth := Matrix.isOrthProjMatrix_iff.mp hE
  have hP'_idem : P' * P' = P' := by simp [P', reindex_apply, submatrix_mul_equiv, hP_orth.1]
  have hE'_idem : E' * E' = E' := by simp [E', reindex_apply, submatrix_mul_equiv, hE_orth.1]
  have hP'_symm : P'ᵀ = P' := by simp [P', hP_orth.2]
  have hE'_symm : E'ᵀ = E' := by simp [E', hE_orth.2]
  have htr_re (X : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ) :
      (Matrix.reindex finSumFinEquiv finSumFinEquiv X).trace = X.trace := by
    simpa [Matrix.trace, Matrix.diag_apply] using finSumFinEquiv.symm.sum_comp fun x ↦ X x x
  have htr_PE' : (P' * E').trace = (P * E).trace := by
    have hmul : P' * E' = Matrix.reindex finSumFinEquiv finSumFinEquiv (P * E) := by
      simp [P', E', reindex_apply, submatrix_mul_equiv]
    rw [hmul, htr_re]
  have htr_diff : ((P' - E')ᵀ * (P' - E')).trace = 2 * (k : ℝ) - 2 * (P * E).trace := by
    rw [transpose_sub, hP'_symm, hE'_symm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hP'_idem, hE'_idem, trace_sub, trace_sub, trace_sub, htr_re P, hPtr, htr_re E, hEtr,
      trace_mul_comm E' P', htr_PE']
    ring
  rw [hfrob, hsum_tr, htr_diff]
  ring

/-- Equivalence between strict `chordalDist` comparison and Frobenius inner product comparison
for subspaces represented by trace-$k$ orthogonal projection matrices $P, E_1, E_2$. -/
theorem chordalDist_lt_iff_trace_lt {k m : ℕ}
    {V W₁ W₂ : TauCeti.finiteGrassmannian ℝ k (k + m)}
    {P E₁ E₂ : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ}
    (hP : P.IsOrthProjMatrix) (hE₁ : E₁.IsOrthProjMatrix) (hE₂ : E₂.IsOrthProjMatrix)
    (hPtr : P.trace = k) (hE₁tr : E₁.trace = k) (hE₂tr : E₂.trace = k)
    (hV : TauCeti.finiteGrassmannian.starProjectionMap V =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.reindex finSumFinEquiv finSumFinEquiv P))
    (hW₁ : TauCeti.finiteGrassmannian.starProjectionMap W₁ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.reindex finSumFinEquiv finSumFinEquiv E₁))
    (hW₂ : TauCeti.finiteGrassmannian.starProjectionMap W₂ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.reindex finSumFinEquiv finSumFinEquiv E₂)) :
    TauCeti.finiteGrassmannian.chordalDist V W₁ <
        TauCeti.finiteGrassmannian.chordalDist V W₂ ↔
      (P * E₂).trace < (P * E₁).trace := by
  rw [← sq_lt_sq₀ (TauCeti.finiteGrassmannian.chordalDist_nonneg V W₁)
      (TauCeti.finiteGrassmannian.chordalDist_nonneg V W₂),
    sq_chordalDist_eq_rank_sub_trace_mul hP hE₁ hPtr hE₁tr hV hW₁,
    sq_chordalDist_eq_rank_sub_trace_mul hP hE₂ hPtr hE₂tr hV hW₂]
  constructor <;> intro h <;> linarith

private lemma sq_chordalDist_graph_center₀ {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    TauCeti.finiteGrassmannian.chordalDist
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin k) (Fin m) ℝ)) ^ 2 =
      (k : ℝ) - (ehresmannChartInv₀ A * ehresmannCenter₀ k m).trace := by
  have hV : TauCeti.finiteGrassmannian.starProjectionMap
      (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (ehresmannChartInv₀ A)) :=
    (starProjectionMap_graph_transpose A).1.symm
  have hW : TauCeti.finiteGrassmannian.starProjectionMap
      (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin k) (Fin m) ℝ)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (ehresmannCenter₀ k m)) := by
    have h0 := (starProjectionMap_graph_transpose (0 : Matrix (Fin m) (Fin k) ℝ)).1
    simpa [ehresmannChartInv₀_zero] using h0.symm
  exact sq_chordalDist_eq_rank_sub_trace_mul
    (isOrthProjMatrix_ehresmannChartInv₀ A) (isOrthProjMatrix_ehresmannCenter₀ k m)
    (isGrassmannProj_ehresmannChartInv₀ A).trace_eq (trace_ehresmannCenter₀ k m) hV hW

private lemma sq_chordalDist_graph_permCenter {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (π : Equiv.Perm (Fin k ⊕ Fin m)) :
    let σ : Equiv.Perm (Fin (k + m)) := (finSumFinEquiv.symm.trans π).trans finSumFinEquiv
    TauCeti.finiteGrassmannian.chordalDist
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ 0) ^ 2 =
      (k : ℝ) - (ehresmannChartInv₀ A * ehresmannCenter π).trace := by
  intro σ
  have hV : TauCeti.finiteGrassmannian.starProjectionMap
      (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (ehresmannChartInv₀ A)) :=
    (starProjectionMap_graph_transpose A).1.symm
  have hW : TauCeti.finiteGrassmannian.starProjectionMap
      (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ (0 : Matrix (Fin k) (Fin m) ℝ)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (ehresmannCenter π)) := by
    have hp := starProjectionMap_permGraph_transpose π (0 : Matrix (Fin m) (Fin k) ℝ)
    simpa [ehresmannChartInv_zero] using hp.symm
  exact sq_chordalDist_eq_rank_sub_trace_mul
    (isOrthProjMatrix_ehresmannChartInv₀ A) (isOrthProjMatrix_ehresmannCenter π)
    (isGrassmannProj_ehresmannChartInv₀ A).trace_eq (trace_ehresmannCenter π) hV hW

/-- Specialization of `chordalDist_lt_iff_trace_lt` comparing `graph Aᵀ` against `graph 0` and
`permGraph σ 0`. -/
lemma chordalDist_graph_lt_permGraph_iff_trace_lt {k m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (π : Equiv.Perm (Fin k ⊕ Fin m)) :
    TauCeti.finiteGrassmannian.chordalDist (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin k) (Fin m) ℝ)) <
      TauCeti.finiteGrassmannian.chordalDist (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) (finSumFinEquiv.permCongr π) 0) ↔
      (ehresmannChartInv₀ A * ehresmannCenter π).trace <
        (ehresmannChartInv₀ A * ehresmannCenter₀ k m).trace := by
  have hperm :
      TauCeti.finiteGrassmannian.chordalDist (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
          (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) (finSumFinEquiv.permCongr π) 0) ^ 2 =
        (k : ℝ) - (ehresmannChartInv₀ A * ehresmannCenter π).trace := by
    rw [permCongr_finSumFinEquiv_eq]
    exact sq_chordalDist_graph_permCenter A π
  rw [← sq_lt_sq₀ (TauCeti.finiteGrassmannian.chordalDist_nonneg _ _)
      (TauCeti.finiteGrassmannian.chordalDist_nonneg _ _),
    sq_chordalDist_graph_center₀ A, hperm]
  constructor <;> intro h <;> linarith

private lemma rankOne_grassmannDist_eq_angle {N : ℕ}
    (V W : TauCeti.finiteGrassmannian ℝ 1 N) :
    TauCeti.finiteGrassmannian.grassmannDist V W =
      TauCeti.finiteGrassmannian.ascendingPrincipalAngles V W 0 := by
  rw [TauCeti.finiteGrassmannian.grassmannDist_def, Fin.sum_univ_one,
    Real.sqrt_sq (TauCeti.finiteGrassmannian.ascendingPrincipalAngles_nonneg V W 0)]

private lemma rankOne_chordalDist_eq_sin_angle {N : ℕ}
    (V W : TauCeti.finiteGrassmannian ℝ 1 N) :
    TauCeti.finiteGrassmannian.chordalDist V W =
      Real.sin (TauCeti.finiteGrassmannian.ascendingPrincipalAngles V W 0) := by
  have hsq : TauCeti.finiteGrassmannian.chordalDist V W ^ 2 =
      Real.sin (TauCeti.finiteGrassmannian.ascendingPrincipalAngles V W 0) ^ 2 := by
    rw [TauCeti.finiteGrassmannian.sq_chordalDist_eq_sum_sq_sin_ascendingPrincipalAngles,
      Fin.sum_univ_one]
  have hnn : 0 ≤ Real.sin (TauCeti.finiteGrassmannian.ascendingPrincipalAngles V W 0) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (TauCeti.finiteGrassmannian.ascendingPrincipalAngles_nonneg V W 0)
      (by linarith [TauCeti.finiteGrassmannian.ascendingPrincipalAngles_le_pi_div_two V W 0,
        Real.pi_pos])
  exact (sq_eq_sq₀ (TauCeti.finiteGrassmannian.chordalDist_nonneg V W) hnn).1 hsq

/-- In rank $1$, strict `grassmannDist` comparison is equivalent to strict `chordalDist`
comparison. -/
lemma grassmannDist_lt_iff_chordalDist_lt_of_rank_one {N : ℕ}
    (V W₁ W₂ : TauCeti.finiteGrassmannian ℝ 1 N) :
    TauCeti.finiteGrassmannian.grassmannDist V W₁ <
        TauCeti.finiteGrassmannian.grassmannDist V W₂ ↔
      TauCeti.finiteGrassmannian.chordalDist V W₁ <
        TauCeti.finiteGrassmannian.chordalDist V W₂ := by
  have hmem (W : TauCeti.finiteGrassmannian ℝ 1 N) :
      TauCeti.finiteGrassmannian.ascendingPrincipalAngles V W 0 ∈
        Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [TauCeti.finiteGrassmannian.ascendingPrincipalAngles_nonneg V W 0, Real.pi_pos],
      TauCeti.finiteGrassmannian.ascendingPrincipalAngles_le_pi_div_two V W 0⟩
  rw [rankOne_grassmannDist_eq_angle V W₁, rankOne_grassmannDist_eq_angle V W₂,
    rankOne_chordalDist_eq_sin_angle V W₁, rankOne_chordalDist_eq_sin_angle V W₂]
  exact (Real.strictMonoOn_sin.lt_iff_lt (hmem W₁) (hmem W₂)).symm

/-- **Claim 3 for $k = 1$** (`\label{clm:when_transition}`, repaired rank-1 theorem):
For $k = 1$ ($\mathbf{Gr}_{1+m, 1} = \mathbb{R}\mathrm{P}^m$) and any
$A \in \mathbb{R}^{m \times 1}$, $\varphi_0^{-1}(A)$ has strictly larger Frobenius inner product
(equivalently strictly smaller `chordalDist` and strictly smaller `grassmannDist`) with
`graph 0` / `ehresmannCenter₀ 1 m` than with the single-swap adjacent center iff $|A_{i_0, 0}| < 1$.
-/
theorem closer_to_center₀_of_rank_one_entry_abs_lt_one {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) ℝ) (i₀ : Fin m) :
    let σ : Equiv.Perm (Fin (1 + m)) := Equiv.swap (Fin.castAdd m 0) (Fin.natAdd 1 i₀)
    ((ehresmannChartInv₀ A * ehresmannCenter (Equiv.swap (Sum.inl 0) (Sum.inr i₀))).trace <
      (ehresmannChartInv₀ A * ehresmannCenter₀ 1 m).trace ↔ |A i₀ 0| < 1) ∧
    (TauCeti.finiteGrassmannian.chordalDist
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin 1) (Fin m) ℝ)) <
      TauCeti.finiteGrassmannian.chordalDist
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ 0) ↔ |A i₀ 0| < 1) ∧
    (TauCeti.finiteGrassmannian.grassmannDist
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin 1) (Fin m) ℝ)) <
      TauCeti.finiteGrassmannian.grassmannDist
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ 0) ↔ |A i₀ 0| < 1) := by
  intro σ
  have htr : (ehresmannChartInv₀ A * ehresmannCenter (Equiv.swap (Sum.inl 0) (Sum.inr i₀))).trace <
      (ehresmannChartInv₀ A * ehresmannCenter₀ 1 m).trace ↔ |A i₀ 0| < 1 := by
    rw [← sub_pos, trace_mul_center₀_sub_trace_mul_swap_center]
    let s : ℝ := ∑ i : Fin m, (A i 0) ^ 2
    have h1A : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A) 0 0 = 1 + s := by
      simp [s, Matrix.mul_apply, sq]
    have hpos : 0 < 1 + s := by
      have : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      linarith
    have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A)⁻¹ 0 0 = (1 + s)⁻¹ := by
      rw [matrix_fin_one_inv_apply, h1A]
    have hinl : ehresmannChartInv₀ A (Sum.inl 0) (Sum.inl 0) = (1 + s)⁻¹ := by
      rw [ehresmannChartInv₀_eq_fromBlocks, fromBlocks_apply₁₁, hinv]
    have hinr : ehresmannChartInv₀ A (Sum.inr i₀) (Sum.inr i₀) =
        (A i₀ 0) ^ 2 * (1 + s)⁻¹ := by
      rw [ehresmannChartInv₀_eq_fromBlocks, fromBlocks_apply₂₂]
      simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_one, Fin.isValue]
      rw [hinv]; ring
    rw [hinl, hinr, show (1 + s)⁻¹ - (A i₀ 0) ^ 2 * (1 + s)⁻¹ = (1 - (A i₀ 0) ^ 2) * (1 + s)⁻¹ by
      ring, mul_pos_iff_of_pos_right (inv_pos.mpr hpos), sub_pos, sq_lt_one_iff_abs_lt_one]
  have hchord : TauCeti.finiteGrassmannian.chordalDist
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin 1) (Fin m) ℝ)) <
      TauCeti.finiteGrassmannian.chordalDist
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ 0) ↔ |A i₀ 0| < 1 := by
    have hch := chordalDist_graph_lt_permGraph_iff_trace_lt A
      (Equiv.swap (Sum.inl 0) (Sum.inr i₀))
    rw [permCongr_finSumFinEquiv_eq, finSumFinEquiv_conj_swap (0 : Fin 1) i₀] at hch
    exact hch.trans htr
  have hgrass : TauCeti.finiteGrassmannian.grassmannDist
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin 1) (Fin m) ℝ)) <
      TauCeti.finiteGrassmannian.grassmannDist
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ 0) ↔ |A i₀ 0| < 1 := by
    rw [grassmannDist_lt_iff_chordalDist_lt_of_rank_one, hchord]
  exact ⟨htr, hchord, hgrass⟩

/-- **Repaired Claim 3 (general diagonal dominance condition)**:
If every lower diagonal entry of $P$ is strictly smaller than every upper diagonal entry of $P$,
then for every permutation $\pi$ moving at least one upper index into the lower block, $P$ has
strictly larger Frobenius inner product with `ehresmannCenter₀ k m` than with `ehresmannCenter π`.
-/
theorem closer_to_center₀_of_lower_diag_lt_upper_diag {k m : ℕ}
    (P : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ)
    (hdiag : ∀ (j : Fin k) (i : Fin m), P (Sum.inr i) (Sum.inr i) < P (Sum.inl j) (Sum.inl j))
    (π : Equiv.Perm (Fin k ⊕ Fin m)) (j₀ : Fin k) (i₀ : Fin m)
    (hπ : π (Sum.inl j₀) = Sum.inr i₀) :
    (P * ehresmannCenter π).trace < (P * ehresmannCenter₀ k m).trace := by
  rw [trace_mul_ehresmannCenter, trace_mul_ehresmannCenter₀]
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun j ↦ (π (Sum.inl j)).isLeft
  let T : Finset (Fin k) := Finset.univ.filter fun j ↦
    ∃ l : Fin k, Sum.inl j = π (Sum.inl l)
  have hS_left : ∀ j ∈ S, (π (Sum.inl j)).isLeft := fun j hj ↦ by simpa [S] using hj
  let f : ∀ j ∈ S, Fin k := fun j hj ↦ (π (Sum.inl j)).getLeft (hS_left j hj)
  have hf_mem : ∀ j (hj : j ∈ S), f j hj ∈ T := fun j hj ↦ by
    simpa [T] using ⟨j, Sum.inl_getLeft (π (Sum.inl j)) (hS_left j hj)⟩
  have hf_inj : ∀ j₁ (hj₁ : j₁ ∈ S) j₂ (hj₂ : j₂ ∈ S), f j₁ hj₁ = f j₂ hj₂ → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Sum.inl_getLeft (π (Sum.inl j₁)) (hS_left j₁ hj₁)
    have h2 := Sum.inl_getLeft (π (Sum.inl j₂)) (hS_left j₂ hj₂)
    exact Sum.inl.inj (π.injective (by dsimp only [f] at heq; rw [← h1, ← h2, heq]))
  have hf_surj : ∀ j ∈ T, ∃ l, ∃ (hl : l ∈ S), f l hl = j := fun j hj ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨l, hl⟩
    exact ⟨l, by simp [S, ← hl], by simp [f, ← hl]⟩
  have hST_sum : (∑ j ∈ S, P (π (Sum.inl j)) (π (Sum.inl j))) =
      ∑ j ∈ T, P (Sum.inl j) (Sum.inl j) :=
    Finset.sum_bij f hf_mem hf_inj hf_surj fun j hj ↦ by
      dsimp only [f]; rw [Sum.inl_getLeft (π (Sum.inl j)) (hS_left j hj)]
  have hcard : S.card = T.card := Finset.card_bij f hf_mem hf_inj hf_surj
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl T, hST_sum]
  refine add_lt_add_of_le_of_lt le_rfl ?_
  have hSc_nonempty : Sᶜ.Nonempty := ⟨j₀, by simp [S, hπ]⟩
  have hcard_compl : Sᶜ.card = Tᶜ.card := by
    have := Finset.card_add_card_compl S; have := Finset.card_add_card_compl T; omega
  have hTc_nonempty : Tᶜ.Nonempty :=
    Finset.card_pos.mp (hcard_compl ▸ Finset.card_pos.mpr hSc_nonempty)
  obtain ⟨uₘ, _, huₘ_min⟩ := Tᶜ.exists_min_image (fun j ↦ P (Sum.inl j) (Sum.inl j)) hTc_nonempty
  calc
    ∑ j ∈ Sᶜ, P (π (Sum.inl j)) (π (Sum.inl j))
      < ∑ _j ∈ Sᶜ, P (Sum.inl uₘ) (Sum.inl uₘ) := by
      refine Finset.sum_lt_sum_of_nonempty hSc_nonempty fun j hj ↦ ?_
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        Sum.not_isLeft] at hj
      obtain ⟨i, hi⟩ := Sum.isRight_iff.mp hj
      rw [hi]; exact hdiag uₘ i
    _ = ∑ _j ∈ Tᶜ, P (Sum.inl uₘ) (Sum.inl uₘ) := by simp [hcard_compl]
    _ ≤ ∑ j ∈ Tᶜ, P (Sum.inl j) (Sum.inl j) := Finset.sum_le_sum fun j hj ↦ huₘ_min j hj

/-- Chordal-metric corollary of `closer_to_center₀_of_lower_diag_lt_upper_diag`: when every lower
diagonal entry of `ehresmannChartInv₀ A` is strictly smaller than every upper diagonal entry,
`graph Aᵀ` is strictly closer in `chordalDist` to `graph 0` than to `permGraph σ 0`. -/
theorem chordalDist_lt_permGraph_of_lower_diag_lt_upper_diag {k m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ)
    (hdiag : ∀ (j : Fin k) (i : Fin m),
      ehresmannChartInv₀ A (Sum.inr i) (Sum.inr i) <
        ehresmannChartInv₀ A (Sum.inl j) (Sum.inl j))
    (π : Equiv.Perm (Fin k ⊕ Fin m)) (j₀ : Fin k) (i₀ : Fin m)
    (hπ : π (Sum.inl j₀) = Sum.inr i₀) :
    TauCeti.finiteGrassmannian.chordalDist (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin k) (Fin m) ℝ)) <
      TauCeti.finiteGrassmannian.chordalDist (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) (finSumFinEquiv.permCongr π) 0) :=
  (chordalDist_graph_lt_permGraph_iff_trace_lt A π).mpr
    (closer_to_center₀_of_lower_diag_lt_upper_diag (ehresmannChartInv₀ A) hdiag π j₀ i₀ hπ)

private lemma inv_one_add_transpose_mul_self_diag_ge {k m : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] (B : Matrix m k ℝ) (j : k) {S : ℝ} (hS : 0 ≤ S)
    (hB : (Bᵀ * B) j j ≤ S) :
    (1 + S)⁻¹ ≤ ((1 : Matrix k k ℝ) + Bᵀ * B)⁻¹ j j := by
  let M : Matrix k k ℝ := (1 : Matrix k k ℝ) + Bᵀ * B
  have hM_pd : M.PosDef := posDef_one_add_transpose_mul_self B
  have hM_unit : IsUnit M.det := isUnit_det_one_add_transpose_mul_self B
  let e : k → ℝ := Pi.single j 1
  let w : k → ℝ := M⁻¹.mulVec e
  let c : ℝ := (1 + S)⁻¹
  have hc_pos : 0 < 1 + S := by linarith
  have hw : M.mulVec w = e := by
    rw [show w = M⁻¹.mulVec e from rfl, Matrix.mulVec_mulVec, mul_nonsing_inv _ hM_unit,
      Matrix.one_mulVec]
  have hpsd := hM_pd.posSemidef.dotProduct_mulVec_nonneg (w - c • e)
  simp only [star_trivial] at hpsd
  have hsym : w ⬝ᵥ (M.mulVec e) = e ⬝ᵥ (M.mulVec w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hMt : Mᵀ = M := by simpa [IsHermitian] using hM_pd.isHermitian
    rw [hMt, dotProduct_comm]
  have hdot_e (x : k → ℝ) : e ⬝ᵥ x = x j := by simp [e, dotProduct, Pi.single_apply]
  have hee : e ⬝ᵥ e = 1 := by rw [hdot_e]; simp [e]
  have hew : e ⬝ᵥ w = M⁻¹ j j := by
    rw [hdot_e]; dsimp only [w, Matrix.mulVec]; rw [dotProduct_comm, hdot_e]
  have heMe : e ⬝ᵥ (M.mulVec e) = 1 + (Bᵀ * B) j j := by
    rw [hdot_e]; dsimp only [Matrix.mulVec]; rw [dotProduct_comm, hdot_e]; simp [M]
  have hquad : (w - c • e) ⬝ᵥ (M.mulVec (w - c • e)) =
      M⁻¹ j j - 2 * c + c ^ 2 * (e ⬝ᵥ (M.mulVec e)) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, hw, hsym, hw, hee, dotProduct_comm w e,
      hew]
    simp [smul_eq_mul]; ring
  rw [hquad, heMe] at hpsd
  have hc2 : c ^ 2 * (1 + (Bᵀ * B) j j) ≤ c ^ 2 * (1 + S) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c)
  have hcalc : 2 * c - c ^ 2 * (1 + S) = c := by dsimp [c]; field_simp; ring
  change (1 + S)⁻¹ ≤ M⁻¹ j j; linarith

/-- **Repaired Claim 3 under Frobenius norm $< 1$**:
If $\sum_{i,j} A_{ij}^2 < 1$, then $\varphi_0^{-1}(A)$ has strictly larger Frobenius inner product
with `ehresmannCenter₀ k m` than with any other Ehresmann chart center `ehresmannCenter π`
moving at least one index ($\pi(\mathrm{inl}\ j_0) = \mathrm{inr}\ i_0$). -/
theorem closer_to_center₀_of_sum_sq_lt_one {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (hFrob : ∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2 < 1)
    (π : Equiv.Perm (Fin k ⊕ Fin m)) (j₀ : Fin k) (i₀ : Fin m)
    (hπ : π (Sum.inl j₀) = Sum.inr i₀) :
    (ehresmannChartInv₀ A * ehresmannCenter π).trace <
      (ehresmannChartInv₀ A * ehresmannCenter₀ k m).trace := by
  let S : ℝ := ∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_pos : 0 < 1 + S := by linarith
  refine closer_to_center₀_of_lower_diag_lt_upper_diag (ehresmannChartInv₀ A) ?_ π j₀ i₀ hπ
  intro j i
  have hupper_le : (Aᵀ * A) j j ≤ S := by
    have hcol : (Aᵀ * A) j j = ∑ r : Fin m, (A r j) ^ 2 := by
      simp [Matrix.mul_apply, sq]
    rw [hcol]
    exact Finset.sum_le_sum fun r _ ↦
      Finset.single_le_sum (fun l _ ↦ sq_nonneg (A r l)) (Finset.mem_univ j)
  have hlower_le : ((Aᵀ)ᵀ * Aᵀ) i i ≤ S := by
    have hrow : ((Aᵀ)ᵀ * Aᵀ) i i = ∑ c : Fin k, (A i c) ^ 2 := by
      simp [Matrix.mul_apply, sq]
    rw [hrow]
    exact Finset.single_le_sum
      (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg (A r c)) (Finset.mem_univ i)
  have h_hi : (1 + S)⁻¹ ≤ ((1 : Matrix (Fin k) (Fin k) ℝ) + Aᵀ * A)⁻¹ j j :=
    inv_one_add_transpose_mul_self_diag_ge A j hS_nn hupper_le
  have h_lo : (1 + S)⁻¹ ≤ ((1 : Matrix (Fin m) (Fin m) ℝ) + A * Aᵀ)⁻¹ i i := by
    have := inv_one_add_transpose_mul_self_diag_ge Aᵀ i hS_nn hlower_le
    simpa [transpose_transpose] using this
  have hinl : ehresmannChartInv₀ A (Sum.inl j) (Sum.inl j) =
      ((1 : Matrix (Fin k) (Fin k) ℝ) + Aᵀ * A)⁻¹ j j := by
    rw [ehresmannChartInv₀_eq_fromBlocks, fromBlocks_apply₁₁]
  have hf5 := congr_fun (congr_fun (mul_inv_one_add_transpose_mul_self_add A) i) i
  simp only [Matrix.add_apply, Matrix.one_apply_eq] at hf5
  have hinr : ehresmannChartInv₀ A (Sum.inr i) (Sum.inr i) =
      1 - ((1 : Matrix (Fin m) (Fin m) ℝ) + A * Aᵀ)⁻¹ i i := by
    rw [ehresmannChartInv₀_eq_fromBlocks, fromBlocks_apply₂₂]
    linarith [hf5]
  rw [hinl, hinr]
  have h_sub : (1 + S)⁻¹ - (1 - (1 + S)⁻¹) = (1 - S) * (1 + S)⁻¹ := by
    field_simp; ring
  have hlt : 1 - (1 + S)⁻¹ < (1 + S)⁻¹ := by
    rw [← sub_pos, h_sub]
    exact mul_pos (sub_pos.mpr hFrob) (inv_pos.mpr hS_pos)
  linarith

/-- Chordal-metric corollary of `closer_to_center₀_of_sum_sq_lt_one`: if $\sum_{i,j} A_{ij}^2 < 1$,
then `graph Aᵀ` is strictly closer in `chordalDist` to `graph 0` than to `permGraph σ 0` for any
permutation moving at least one upper index into the lower block. -/
theorem chordalDist_lt_permGraph_of_sum_sq_lt_one {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (hFrob : ∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2 < 1)
    (π : Equiv.Perm (Fin k ⊕ Fin m)) (j₀ : Fin k) (i₀ : Fin m)
    (hπ : π (Sum.inl j₀) = Sum.inr i₀) :
    TauCeti.finiteGrassmannian.chordalDist (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin k) (Fin m) ℝ)) <
      TauCeti.finiteGrassmannian.chordalDist (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ)
        (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) (finSumFinEquiv.permCongr π) 0) :=
  (chordalDist_graph_lt_permGraph_iff_trace_lt A π).mpr
    (closer_to_center₀_of_sum_sq_lt_one A hFrob π j₀ i₀ hπ)

/-- Concrete $2 \times 2$ matrix
$$A = \begin{pmatrix} 4/5 & 4/5 \\ 4/5 & -4/5 \end{pmatrix}$$
refuting the literal multi-entry Claim 3 (`ex_supplement.tex` line 128). -/
noncomputable def counterexampleMatrixC1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦ if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then -(4 / 5 : ℝ) else (4 / 5 : ℝ)

lemma counterexampleMatrixC1_def :
    counterexampleMatrixC1 =
      Matrix.of fun (i j : Fin 2) ↦
        if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then -(4 / 5 : ℝ) else (4 / 5 : ℝ) := by rfl

/-- Every entry of `counterexampleMatrixC1` has absolute value $4/5 < 1$. -/
theorem counterexampleMatrixC1_entry_abs_lt_one (i j : Fin 2) :
    |counterexampleMatrixC1 i j| < 1 := by
  rw [counterexampleMatrixC1_def]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

lemma counterexampleMatrixC1_transpose_mul_self :
    counterexampleMatrixC1ᵀ * counterexampleMatrixC1 = (32 / 25 : ℝ) • 1 := by
  rw [counterexampleMatrixC1_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma counterexampleMatrixC1_mul_transpose_self :
    counterexampleMatrixC1 * counterexampleMatrixC1ᵀ = (32 / 25 : ℝ) • 1 := by
  rw [counterexampleMatrixC1_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma inv_one_add_counterexampleMatrixC1_sq :
    (1 + counterexampleMatrixC1ᵀ * counterexampleMatrixC1)⁻¹ = (25 / 57 : ℝ) • 1 := by
  rw [counterexampleMatrixC1_transpose_mul_self]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Frobenius inner product of $\varphi_0^{-1}(\mathrm{counterexampleMatrixC1})$ with
`ehresmannCenter₀ 2 2` equals $50 / 57$. -/
lemma trace_counterexampleMatrixC1_center₀ :
    (ehresmannChartInv₀ counterexampleMatrixC1 * ehresmannCenter₀ 2 2).trace = 50 / 57 := by
  rw [trace_mul_ehresmannCenter₀, ehresmannChartInv₀_eq_fromBlocks,
    inv_one_add_counterexampleMatrixC1_sq, Fin.sum_univ_two]
  simp
  norm_num

/-- Frobenius inner product of $\varphi_0^{-1}(\mathrm{counterexampleMatrixC1})$ with the opposite
Ehresmann chart center equals $64 / 57$. -/
lemma trace_counterexampleMatrixC1_opposite_center :
    (ehresmannChartInv₀ counterexampleMatrixC1 *
      ehresmannCenter (Equiv.sumComm (Fin 2) (Fin 2))).trace = 64 / 57 := by
  rw [trace_mul_ehresmannCenter, ehresmannChartInv₀_eq_fromBlocks,
    inv_one_add_counterexampleMatrixC1_sq, Fin.sum_univ_two]
  simp [counterexampleMatrixC1_mul_transpose_self]
  norm_num

/-- **Counterexample to the literal multi-entry Claim 3 for $k = 2, m = 2$**
(`ex_supplement.tex` line 128): every entry of `counterexampleMatrixC1` has $|A_{ij}| = 4/5 < 1$,
yet $\varphi_0^{-1}(A)$ has strictly larger Frobenius inner product ($64/57 > 50/57$), strictly
smaller `chordalDist`, and strictly smaller `grassmannDist` with the opposite Ehresmann chart
center than with `ehresmannCenter₀ 2 2` / `graph 0`. -/
theorem counterexampleMatrixC1_closer_to_opposite_center :
    let σ_opp : Equiv.Perm (Fin (2 + 2)) :=
      (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin 2) (Fin 2))).trans finSumFinEquiv
    (∀ i j : Fin 2, |counterexampleMatrixC1 i j| < 1) ∧
      (ehresmannChartInv₀ counterexampleMatrixC1 * ehresmannCenter₀ 2 2).trace <
        (ehresmannChartInv₀ counterexampleMatrixC1 *
          ehresmannCenter (Equiv.sumComm (Fin 2) (Fin 2))).trace ∧
      TauCeti.finiteGrassmannian.chordalDist
          (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) counterexampleMatrixC1ᵀ)
          (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ_opp 0) <
        TauCeti.finiteGrassmannian.chordalDist
          (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) counterexampleMatrixC1ᵀ)
          (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      TauCeti.finiteGrassmannian.grassmannDist
          (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) counterexampleMatrixC1ᵀ)
          (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ_opp 0) <
        TauCeti.finiteGrassmannian.grassmannDist
          (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) counterexampleMatrixC1ᵀ)
          (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro σ_opp
  have htr :
      (ehresmannChartInv₀ counterexampleMatrixC1 * ehresmannCenter₀ 2 2).trace <
        (ehresmannChartInv₀ counterexampleMatrixC1 *
          ehresmannCenter (Equiv.sumComm (Fin 2) (Fin 2))).trace := by
    rw [trace_counterexampleMatrixC1_center₀, trace_counterexampleMatrixC1_opposite_center]
    norm_num
  have hchord :
      TauCeti.finiteGrassmannian.chordalDist
          (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) counterexampleMatrixC1ᵀ)
          (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ_opp 0) <
        TauCeti.finiteGrassmannian.chordalDist
          (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) counterexampleMatrixC1ᵀ)
          (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [← sq_lt_sq₀ (TauCeti.finiteGrassmannian.chordalDist_nonneg _ _)
        (TauCeti.finiteGrassmannian.chordalDist_nonneg _ _),
      sq_chordalDist_graph_permCenter counterexampleMatrixC1 (Equiv.sumComm (Fin 2) (Fin 2)),
      sq_chordalDist_graph_center₀ counterexampleMatrixC1]
    linarith
  let A := counterexampleMatrixC1
  let V_A := TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ
  let V₀ := TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
  let V_opp := TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ_opp (0 : Matrix (Fin 2) (Fin 2) ℝ)
  let c : ℝ := Real.sqrt (25 / 57)
  let α : ℝ := Real.sqrt (25 / 32)
  have hc_sq : c * c = 25 / 57 := Real.mul_self_sqrt (by norm_num)
  have hα_sq : α * α = 25 / 32 := Real.mul_self_sqrt (by norm_num)
  let v : Fin 2 → EuclideanSpace ℝ (Fin (2 + 2)) := fun i ↦
    c • (EuclideanSpace.single (Fin.castAdd 2 i) (1 : ℝ) +
      ∑ r : Fin 2, A r i • EuclideanSpace.single (Fin.natAdd 2 r) (1 : ℝ))
  let u₀ : Fin 2 → EuclideanSpace ℝ (Fin (2 + 2)) := fun i ↦
    EuclideanSpace.single (Fin.castAdd 2 i) (1 : ℝ)
  let u_opp : Fin 2 → EuclideanSpace ℝ (Fin (2 + 2)) := fun i ↦
    α • ∑ r : Fin 2, A r i • EuclideanSpace.single (Fin.natAdd 2 r) (1 : ℝ)
  have hAA : ∀ i j : Fin 2, ∑ r : Fin 2, A r i * A r j = if i = j then (32 / 25 : ℝ) else 0 := by
    intro i j
    simpa [A, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun counterexampleMatrixC1_transpose_mul_self i) j
  have hcross (a b : Fin 2) : ⟪EuclideanSpace.single (Fin.castAdd 2 a) (1 : ℝ),
      ∑ r : Fin 2, A r b • EuclideanSpace.single (Fin.natAdd 2 r) (1 : ℝ)⟫_ℝ = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [inner_smul_right, inner_single_single_real,
        ite_eq_right (fun h ↦ absurd h (fin_castAdd_ne_natAdd a r)), mul_zero]
  have hcross' (a b : Fin 2) : ⟪∑ r : Fin 2, A r a • EuclideanSpace.single (Fin.natAdd 2 r) (1 : ℝ),
      EuclideanSpace.single (Fin.castAdd 2 b) (1 : ℝ)⟫_ℝ = 0 := by
    rw [real_inner_comm, hcross b a]
  have hsum_rr : ∀ i j : Fin 2,
      ⟪∑ r : Fin 2, A r i • EuclideanSpace.single (Fin.natAdd 2 r) (1 : ℝ),
        ∑ r : Fin 2, A r j • EuclideanSpace.single (Fin.natAdd 2 r) (1 : ℝ)⟫_ℝ =
        if i = j then (32 / 25 : ℝ) else 0 := fun i j ↦ by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_single_single_real, Fin.natAdd_inj]
    rw [← hAA i j]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r
      (fun r' _ hr' ↦ by rw [ite_eq_right (fun h ↦ absurd h hr'), mul_zero])
      (fun h ↦ False.elim (h (Finset.mem_univ r)))]
    simp only [↓reduceIte, one_mul, mul_comm]
  have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.2 fun i j ↦ by
    have hv1 : ⟪EuclideanSpace.single (Fin.castAdd 2 i) (1 : ℝ) +
          ∑ r : Fin 2, A r i • EuclideanSpace.single (Fin.natAdd 2 r) (1 : ℝ),
        EuclideanSpace.single (Fin.castAdd 2 j) (1 : ℝ) +
          ∑ r : Fin 2, A r j • EuclideanSpace.single (Fin.natAdd 2 r) (1 : ℝ)⟫_ℝ =
        if i = j then (57 / 25 : ℝ) else 0 := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_single_single_real,
        hcross i j, hcross' i j, hsum_rr i j]
      simp only [Fin.castAdd_inj]
      split_ifs <;> norm_num
    simp only [v, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hv1]
    rw [← mul_assoc, hc_sq]
    split_ifs <;> norm_num
  have hu₀_orth : Orthonormal ℝ u₀ := orthonormal_iff_ite.2 fun i j ↦ by
    simp only [u₀, inner_single_single_real, Fin.castAdd_inj]
  have hu_opp_orth : Orthonormal ℝ u_opp := orthonormal_iff_ite.2 fun i j ↦ by
    simp only [u_opp, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hsum_rr]
    rw [← mul_assoc, hα_sq]
    split_ifs <;> norm_num
  have hv_mem : ∀ i : Fin 2, v i ∈ V_A.toEuclidean := fun i ↦ by
    rw [TauCeti.finiteGrassmannian.mem_toEuclidean, TauCeti.finiteGrassmannian.mem_graph_iff]
    ext r
    simp only [v, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sum, Pi.smul_apply, Pi.add_apply,
      Finset.sum_apply, smul_eq_mul, single_ofLp_apply, fin_castAdd_ne_natAdd,
      (fin_castAdd_ne_natAdd _ _).symm, ↓reduceIte, Fin.natAdd_inj, Fin.castAdd_inj, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, Matrix.vecMul, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one]
      · intro j _ hj; simp [hj]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    · intro r' _ hr'; simp [Ne.symm hr']
    · intro h; exact False.elim (h (Finset.mem_univ r))
  have hu₀_mem : ∀ i : Fin 2, u₀ i ∈ V₀.toEuclidean := fun i ↦ by
    rw [TauCeti.finiteGrassmannian.mem_toEuclidean, TauCeti.finiteGrassmannian.mem_graph_iff,
      Matrix.vecMul_zero]
    ext r
    simp only [u₀, single_ofLp_apply, (fin_castAdd_ne_natAdd _ _).symm, ↓reduceIte, Pi.zero_apply]
  have hu_opp_mem : ∀ i : Fin 2, u_opp i ∈ V_opp.toEuclidean := fun i ↦ by
    rw [TauCeti.finiteGrassmannian.mem_toEuclidean, TauCeti.finiteGrassmannian.mem_permGraph_iff,
      Matrix.vecMul_zero]
    ext l
    have hσl : σ_opp (Fin.natAdd 2 l) = Fin.castAdd 2 l := by
      rw [← finSumFinEquiv_apply_right]; dsimp only [σ_opp]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      change finSumFinEquiv (Sum.inl l) = Fin.castAdd 2 l; exact finSumFinEquiv_apply_left l
    simp only [u_opp, hσl, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, single_ofLp_apply, fin_castAdd_ne_natAdd, ↓reduceIte, mul_zero,
      Finset.sum_const_zero, Pi.zero_apply]
  have hin0 : ∀ i j : Fin 2, ⟪u₀ i, v j⟫_ℝ = if i = j then c else 0 := fun i j ↦ by
    simp only [u₀, v, inner_smul_right, inner_add_right, inner_single_single_real,
      Fin.castAdd_inj, hcross i j, add_zero]
    split_ifs <;> simp
  have hprod_val : α * c * (32 / 25) = Real.sqrt (32 / 57) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).1 ?_
    rw [Real.sq_sqrt (by norm_num)]
    calc (α * c * (32 / 25)) ^ 2 = (α * α) * (c * c) * (32 / 25) ^ 2 := by ring
      _ = 32 / 57 := by rw [hα_sq, hc_sq]; norm_num
  have hin_opp : ∀ i j : Fin 2, ⟪u_opp i, v j⟫_ℝ =
      if i = j then Real.sqrt (32 / 57) else 0 := fun i j ↦ by
    simp only [u_opp, v, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_right,
      hcross' i j, hsum_rr i j]
    split_ifs with hij
    · subst hij; calc c * (α * 0 + α * (32 / 25)) = α * c * (32 / 25) := by ring
        _ = Real.sqrt (32 / 57) := hprod_val
    · ring
  have hd0_dist :
      TauCeti.finiteGrassmannian.grassmannDist V_A V₀ = Real.sqrt 2 * Real.arccos c := by
    rw [TauCeti.finiteGrassmannian.grassmannDist_comm,
      grassmannDist_eq_sqrt_card_arccos_of_biorthogonal
        hu₀_orth hu₀_mem hv_orth hv_mem (Real.sqrt_nonneg _) hin0, Nat.cast_ofNat]
  have hdopp_dist : TauCeti.finiteGrassmannian.grassmannDist V_A V_opp =
      Real.sqrt 2 * Real.arccos (Real.sqrt (32 / 57)) := by
    rw [TauCeti.finiteGrassmannian.grassmannDist_comm,
      grassmannDist_eq_sqrt_card_arccos_of_biorthogonal
        hu_opp_orth hu_opp_mem hv_orth hv_mem (Real.sqrt_nonneg _) hin_opp, Nat.cast_ofNat]
  have hgrass : TauCeti.finiteGrassmannian.grassmannDist V_A V_opp <
      TauCeti.finiteGrassmannian.grassmannDist V_A V₀ := by
    rw [hd0_dist, hdopp_dist]
    refine mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos.mpr (by norm_num))
    refine Real.strictAntiOn_arccos ?_ ?_ (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    · refine ⟨by linarith [Real.sqrt_nonneg (25 / 57 : ℝ)], ?_⟩
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    · refine ⟨by linarith [Real.sqrt_nonneg (32 / 57 : ℝ)], ?_⟩
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  exact ⟨counterexampleMatrixC1_entry_abs_lt_one, htr, hchord, hgrass⟩

/-! ### 3. Online Fréchet Mean Updates (Algorithm 1) and GPD Scaling (Appendix C.3) -/

/-- Single quasi-Euclidean online Fréchet mean update step in a compressed coordinate chart
(Algorithm 1, `\label{alg:grass_quasi_euclidean}`, `ex_article.tex` line 431):
$A_{n+1} = A_n + \frac{1}{n + 1} (\tilde{A}_{n+1} - A_n)$. -/
noncomputable def atlasFrechetStep {k m : ℕ} (n : ℕ)
    (A A_tilde : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  A + ((1 : ℝ) / (n + 1 : ℝ)) • (A_tilde - A)

lemma atlasFrechetStep_def {k m : ℕ} (n : ℕ)
    (A A_tilde : Matrix (Fin m) (Fin k) ℝ) :
    atlasFrechetStep n A A_tilde = A + ((1 : ℝ) / (n + 1 : ℝ)) • (A_tilde - A) := by rfl

/-- Weighted convex-combination form of `atlasFrechetStep`:
$A + \frac{1}{n + 1}(\tilde{A} - A) = \frac{n}{n + 1} A + \frac{1}{n + 1} \tilde{A}$. -/
lemma atlasFrechetStep_eq_weighted_add {k m : ℕ} (n : ℕ)
    (A A_tilde : Matrix (Fin m) (Fin k) ℝ) :
    atlasFrechetStep n A A_tilde =
      ((n : ℝ) / (n + 1 : ℝ)) • A + ((1 : ℝ) / (n + 1 : ℝ)) • A_tilde := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  ext i j
  simp only [atlasFrechetStep_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul]
  field_simp
  ring

/-- Iterated compressed-chart online Fréchet mean estimator on a stream
$X : \mathbb{N} \to \mathbb{R}^{m \times k}$ initialized at $X_0$ (Algorithm 1, lines 419–431). -/
noncomputable def atlasFrechetIter {k m : ℕ} (X : ℕ → Matrix (Fin m) (Fin k) ℝ) :
    ℕ → Matrix (Fin m) (Fin k) ℝ
  | 0 => X 0
  | n + 1 => atlasFrechetStep (n + 1) (atlasFrechetIter X n) (X (n + 1))

@[simp]
lemma atlasFrechetIter_zero {k m : ℕ} (X : ℕ → Matrix (Fin m) (Fin k) ℝ) :
    atlasFrechetIter X 0 = X 0 := by rfl

@[simp]
lemma atlasFrechetIter_succ {k m : ℕ} (X : ℕ → Matrix (Fin m) (Fin k) ℝ) (n : ℕ) :
    atlasFrechetIter X (n + 1) =
      atlasFrechetStep (n + 1) (atlasFrechetIter X n) (X (n + 1)) := by rfl

/-- Within a fixed coordinate chart, `atlasFrechetIter` computes the exact empirical mean
$\frac{1}{N + 1} \sum_{i=0}^N X_i$ (§4.2, lines 398–401, and Algorithm 1). -/
theorem atlasFrechetIter_eq_mean {k m : ℕ} (X : ℕ → Matrix (Fin m) (Fin k) ℝ) (N : ℕ) :
    atlasFrechetIter X N =
      ((1 : ℝ) / (N + 1 : ℝ)) • ∑ i ∈ Finset.range (N + 1), X i := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [atlasFrechetIter_succ, atlasFrechetStep_eq_weighted_add, ih, smul_smul]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hcoeff : ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) * (1 / ((n : ℝ) + 1)) =
        1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      field_simp
    rw [hcoeff, ← smul_add, ← Finset.sum_range_succ]

/-- Maximum geodesic distance $\delta_{\max} = \frac{\pi}{2} \sqrt{\max(k, n - k)}$ reported in
Appendix C.3, footnote 7 (`\label{sec:geodesic_power_distribution}`, `ex_supplement.tex`
line 300), guarded by $k \le n$. -/
noncomputable def grassmannMaxDist (n k : ℕ) (_hkn : k ≤ n) : ℝ :=
  (Real.pi / 2) * Real.sqrt ((max k (n - k) : ℕ) : ℝ)

lemma grassmannMaxDist_def (n k : ℕ) (hkn : k ≤ n) :
    grassmannMaxDist n k hkn = (Real.pi / 2) * Real.sqrt ((max k (n - k) : ℕ) : ℝ) := by rfl

lemma grassmannMaxDist_nonneg (n k : ℕ) (hkn : k ≤ n) : 0 ≤ grassmannMaxDist n k hkn := by
  rw [grassmannMaxDist_def]
  positivity

lemma grassmannMaxDist_pos {n k : ℕ} (hkn : k ≤ n) (h : 0 < k ∨ 0 < n - k) :
    0 < grassmannMaxDist n k hkn := by
  rw [grassmannMaxDist_def]
  have hmax : (0 : ℝ) < ((max k (n - k) : ℕ) : ℝ) := by
    exact_mod_cast lt_max_iff.mpr h
  positivity

/-- True maximum Grassmann geodesic distance (diameter) on $\mathbf{Gr}_{n,k}$ for $k \le n$:
$\delta_{\max}^{\mathrm{true}} = \frac{\pi}{2} \sqrt{\min(k, n - k)}$
(correcting Appendix C.3, footnote 7, `ex_supplement.tex` line 300). -/
noncomputable def grassmannTrueMaxDist (n k : ℕ) (_hkn : k ≤ n) : ℝ :=
  (Real.pi / 2) * Real.sqrt ((min k (n - k) : ℕ) : ℝ)

lemma grassmannTrueMaxDist_def (n k : ℕ) (hkn : k ≤ n) :
    grassmannTrueMaxDist n k hkn = (Real.pi / 2) * Real.sqrt ((min k (n - k) : ℕ) : ℝ) := by
  rfl

lemma grassmannTrueMaxDist_nonneg (n k : ℕ) (hkn : k ≤ n) :
    0 ≤ grassmannTrueMaxDist n k hkn := by
  rw [grassmannTrueMaxDist_def]
  positivity

lemma grassmannTrueMaxDist_le_grassmannMaxDist (n k : ℕ) (hkn : k ≤ n) :
    grassmannTrueMaxDist n k hkn ≤ grassmannMaxDist n k hkn := by
  rw [grassmannTrueMaxDist_def, grassmannMaxDist_def]
  have hle : ((min k (n - k) : ℕ) : ℝ) ≤ ((max k (n - k) : ℕ) : ℝ) := by
    exact_mod_cast min_le_max
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by positivity)

lemma grassmannTrueMaxDist_lt_grassmannMaxDist {n k : ℕ} (hkn : k ≤ n) (hk : k ≠ n - k) :
    grassmannTrueMaxDist n k hkn < grassmannMaxDist n k hkn := by
  rw [grassmannTrueMaxDist_def, grassmannMaxDist_def]
  have hlt : min k (n - k) < max k (n - k) := by omega
  have hltR : ((min k (n - k) : ℕ) : ℝ) < ((max k (n - k) : ℕ) : ℝ) := by
    exact_mod_cast hlt
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hltR) (by positivity)

/-- For any two unit vectors $u, v \in \mathbb{R}^n$ spanning lines in
$\mathbf{Gr}_{n,1} = \mathbb{R}\mathrm{P}^{n-1}$, the canonical Grassmann geodesic distance
equals $\arccos |\langle u, v\rangle|$. -/
theorem rankOne_grassmannDist_eq_arccos {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    TauCeti.finiteGrassmannian.grassmannDist
        (TauCeti.finiteGrassmannian.ofUnitVec u hu)
        (TauCeti.finiteGrassmannian.ofUnitVec v hv) =
      Real.arccos ‖⟪u, v⟫_ℝ‖ := by
  let V := TauCeti.finiteGrassmannian.ofUnitVec u hu
  let W := TauCeti.finiteGrassmannian.ofUnitVec v hv
  let θ : ℝ := TauCeti.finiteGrassmannian.ascendingPrincipalAngles V W 0
  have hθ_mem : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [TauCeti.finiteGrassmannian.ascendingPrincipalAngles_nonneg V W 0, Real.pi_pos],
      TauCeti.finiteGrassmannian.ascendingPrincipalAngles_le_pi_div_two V W 0⟩
  have harc_mem : Real.arccos ‖⟪u, v⟫_ℝ‖ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.arccos_nonneg ‖⟪u, v⟫_ℝ‖, Real.pi_pos],
      Real.arccos_le_pi_div_two.mpr (norm_nonneg _)⟩
  have hsin_eq : Real.sin θ = Real.sin (Real.arccos ‖⟪u, v⟫_ℝ‖) := by
    rw [← rankOne_chordalDist_eq_sin_angle V W]
    exact TauCeti.finiteGrassmannian.chordalDist_ofUnitVec_eq_sin_arccos hu hv
  rw [rankOne_grassmannDist_eq_angle V W]
  exact Real.strictMonoOn_sin.injOn hθ_mem harc_mem hsin_eq

/-- **Formalization note theorem for Appendix C.3 footnote 7 (`ex_supplement.tex` line 300,
`arXiv:2501.12678v1`)**: on $\mathbf{Gr}_{3,1}$ ($n = 3, k = 1$), every pair of $1$-planes
$V, W : \mathrm{TauCeti.finiteGrassmannian}\ \mathbb{R}\ 1\ 3$ has Grassmann geodesic distance at
most `grassmannTrueMaxDist 3 1 _ = π / 2` (attained at orthogonal lines spanned by $e_0, e_1$),
which is strictly less than the reported formula `grassmannMaxDist 3 1 _ = (π / 2) * √2`
(`max` vs `min`). -/
theorem gr31_diameter_strictly_lt_grassmannMaxDist :
    (∀ V W : TauCeti.finiteGrassmannian ℝ 1 3,
      TauCeti.finiteGrassmannian.grassmannDist V W ≤
        grassmannTrueMaxDist 3 1 (by decide)) ∧
    (∃ V W : TauCeti.finiteGrassmannian ℝ 1 3,
      TauCeti.finiteGrassmannian.grassmannDist V W =
        grassmannTrueMaxDist 3 1 (by decide)) ∧
    grassmannTrueMaxDist 3 1 (by decide) = Real.pi / 2 ∧
    grassmannTrueMaxDist 3 1 (by decide) < grassmannMaxDist 3 1 (by decide) := by
  have hval : grassmannTrueMaxDist 3 1 (by decide) = Real.pi / 2 := by
    rw [grassmannTrueMaxDist_def]; norm_num
  have hle : ∀ V W : TauCeti.finiteGrassmannian ℝ 1 3,
      TauCeti.finiteGrassmannian.grassmannDist V W ≤
        grassmannTrueMaxDist 3 1 (by decide) := fun V W ↦ by
    simpa [hval] using TauCeti.finiteGrassmannian.grassmannDist_le_sqrt_rank_mul_pi_div_two V W
  have hex : ∃ V W : TauCeti.finiteGrassmannian ℝ 1 3,
      TauCeti.finiteGrassmannian.grassmannDist V W =
        grassmannTrueMaxDist 3 1 (by decide) := by
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    refine ⟨TauCeti.finiteGrassmannian.ofUnitVec e₀ he₀,
      TauCeti.finiteGrassmannian.ofUnitVec e₁ he₁, ?_⟩
    rw [rankOne_grassmannDist_eq_arccos he₀ he₁, hval]
    have hinner : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, inner_single_single_real]
    rw [hinner, norm_zero, Real.arccos_zero]
  exact ⟨hle, hex, hval, grassmannTrueMaxDist_lt_grassmannMaxDist (by decide) (by decide)⟩

/-- Geodesic power scaling factor $(\delta / \delta_{\max})^p$ used in sampling from the geodesic
power distribution $\mathbf{GPD}(\mathcal{X}, p)$ (Appendix C.3, `ex_supplement.tex` line 300). -/
noncomputable def gpdScale (δ δ_max p : ℝ) : ℝ :=
  (δ / δ_max) ^ p

lemma gpdScale_def (δ δ_max p : ℝ) : gpdScale δ δ_max p = (δ / δ_max) ^ p := by rfl

lemma gpdScale_nonneg {δ δ_max : ℝ} (hδ : 0 ≤ δ) (hmax : 0 < δ_max) (p : ℝ) :
    0 ≤ gpdScale δ δ_max p :=
  Real.rpow_nonneg (div_nonneg hδ hmax.le) p

lemma gpdScale_le_one {δ δ_max p : ℝ} (hδ : 0 ≤ δ) (hle : δ ≤ δ_max)
    (hmax : 0 < δ_max) (hp : 0 ≤ p) :
    gpdScale δ δ_max p ≤ 1 :=
  Real.rpow_le_one (div_nonneg hδ hmax.le) ((div_le_one hmax).mpr hle) hp

/-- For $p \ge 1$ and $0 \le \delta \le \delta_{\max}$, geodesic power scaling contracts the
normalized geodesic distance: $(\delta / \delta_{\max})^p \le \delta / \delta_{\max}$
(Appendix C.3, lines 300–303). -/
lemma gpdScale_le_ratio {δ δ_max p : ℝ} (hδ : 0 ≤ δ) (hle : δ ≤ δ_max)
    (hmax : 0 < δ_max) (hp : 1 ≤ p) :
    gpdScale δ δ_max p ≤ δ / δ_max := by
  rw [gpdScale_def]
  simpa using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hδ hmax.le)
    ((div_le_one hmax).mpr hle) zero_le_one hp

/-- Increasing the scaling exponent $p$ monotonically concentrates the geodesic power scaling factor
toward $0$ for $0 \le \delta \le \delta_{\max}$ (Appendix C.3, line 303). -/
lemma gpdScale_antitoneOn_exponent {δ δ_max p₁ p₂ : ℝ} (hδ : 0 ≤ δ) (hle : δ ≤ δ_max)
    (hmax : 0 < δ_max) (hp₁ : 0 ≤ p₁) (hpp : p₁ ≤ p₂) :
    gpdScale δ δ_max p₂ ≤ gpdScale δ δ_max p₁ :=
  Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hδ hmax.le) ((div_le_one hmax).mpr hle) hp₁ hpp

end Papers.arxiv_2501_12678
