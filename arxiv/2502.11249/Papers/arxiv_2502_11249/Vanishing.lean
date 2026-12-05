module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Bërdëllima, "Hadamard's lemma in
   separable Hilbert spaces", arXiv:2502.11249, https://arxiv.org/abs/2502.11249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11249.Taylor

/-!
# Vanishing Representations of Smooth Functions in Separable Hilbert Spaces

Formalization of Section 4.2 (`Certain representations of a smooth function`, Theorems
`c:vanishin-on-subspaces`, `c:vanishin-on-axis`, and `th:sum-two-fnct`) of Arian Bërdëllima,
*Hadamard's lemma in separable Hilbert spaces* (`arXiv:2502.11249`).

## Main declarations

* `Papers.arxiv_2502_11249.iteratedFDeriv_zero_eq_zero_of_vanishing`: inductive Gateaux-derivative
  vanishing argument showing that if $f$ vanishes at $0$, on every coordinate axis
  $\mathrm{span}\{u_n\}$ (for $k \ge 1$), and $\nabla^j f$ vanishes on every subspace
  $S_j = \mathrm{span}\{u_{n_1}, \dots, u_{n_j}\}$ for $1 \le j \le k$, then
  $\nabla^j f(0) = 0$ for all $1 \le j \le k$.
* `Papers.arxiv_2502_11249.vanishing_on_subspaces`: repaired Theorem 3 (`c:vanishin-on-subspaces`)
  giving $f(x) = \sum_{i} x_{i_0} \cdots x_{i_k} g_i(x)$ for smooth functions $g_i$.
* `Papers.arxiv_2502_11249.vanishing_on_subspaces_counterexample`: explicit counterexample
  showing why the $j = 0$ condition $f(0) = 0$ (invoked in the source proof) is necessary in
  Theorem `c:vanishin-on-subspaces`.
* `Papers.arxiv_2502_11249.vanishing_on_axis`: Corollary 4 (`c:vanishin-on-axis`) for smooth
  functions vanishing on every coordinate axis $\mathrm{span}\{u_n\}$.
* `Papers.arxiv_2502_11249.householderLinearEquiv`: orthogonal Householder reflection mapping
  one unit vector to another in any real Hilbert space.
* `Papers.arxiv_2502_11249.sum_two_functions_vanishing`: Theorem 5 (`th:sum-two-fnct`),
  representing any smooth function $f$ with $f(y) = f(z) = 0$ ($y \neq z$) as
  $f(x) = \sum_{m=0}^\infty g_m(x) h_m(x)$ with $g_m(y) = h_m(z) = 0$ for all $m \in \mathbb{N}$.

## Source correspondence

* Theorem 3 (`c:vanishin-on-subspaces`, lines 294–340 of
  `Hadamard_Lemma.tex`).
* Corollary 4 (`c:vanishin-on-axis`, lines 343–350 of
  `Hadamard_Lemma.tex`).
* Theorem 5 (`th:sum-two-fnct`, lines 354–374 of
  `Hadamard_Lemma.tex`).

## Formalization Notes

* Theorem `c:vanishin-on-subspaces` (`Hadamard_Lemma.tex`, line 296) states hypotheses only for
  $1 \le j \le k$, omitting the $j = 0$ condition $f(0) = 0$ (and $f = 0$ on
  $\mathrm{span}\{u_n\}$) invoked in the proof at line 317. See
  `vanishing_on_subspaces_counterexample` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2502_11249

open Set Topology Filter
open scoped InnerProductSpace

section VanishingOnSubspaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inductive Gateaux-derivative argument from Theorem `c:vanishin-on-subspaces`: if `f` is
smooth on `H`, vanishes at `0` and on every axis `ℝ ∙ b n` (when `1 ≤ k`),
and `iteratedFDeriv ℝ j f` vanishes on every subspace
`Submodule.span ℝ (Set.range (fun r ↦ b (idx r)))` for `1 ≤ j ≤ k - 1`,
then `iteratedFDeriv ℝ j f 0 = 0` for all `1 ≤ j ≤ k`. -/
theorem iteratedFDeriv_zero_eq_zero_of_vanishing {f : H → ℝ} (b : HilbertBasis ℕ ℝ H)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ)
    (hf0 : f 0 = 0)
    (haxis : 1 ≤ k → ∀ n : ℕ, ∀ t : ℝ, f (t • b n) = 0)
    (hsub : ∀ j ∈ Finset.Icc 1 (k - 1), ∀ idx : Fin j → ℕ,
      ∀ y ∈ Submodule.span ℝ (Set.range (fun r ↦ b (idx r))),
        iteratedFDeriv ℝ j f y = 0) :
    ∀ j ∈ Finset.Icc 1 k, iteratedFDeriv ℝ j f 0 = 0 := by
  suffices hforall : ∀ m ≤ k, iteratedFDeriv ℝ m f 0 = 0 by
    intro j hj
    exact hforall j (Finset.mem_Icc.mp hj).2
  intro m hm
  induction m with
  | zero =>
    ext v
    simp [hf0]
  | succ m _ =>
    have hm1_le : m + 1 ≤ k := hm
    have hk1 : 1 ≤ k := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le m)) hm1_le
    ext v
    rw [← Fin.cons_self_tail v]
    let L : H →L[ℝ] ℝ :=
      (iteratedFDeriv ℝ (m + 1) f 0).toContinuousLinearMap (Fin.cons 0 (Fin.tail v)) 0
    have hL : ∀ w : H, L w = iteratedFDeriv ℝ (m + 1) f 0 (Fin.cons w (Fin.tail v)) := by
      intro w
      simp only [L, ContinuousMultilinearMap.toContinuousLinearMap_apply]
      congr 1
      ext i
      refine Fin.cases ?_ ?_ i <;> simp
    change L (v 0) = 0
    have hsum := hasSum_continuousLinearMap_coord b L (v 0)
    suffices hbasis : ∀ n : ℕ, L (b n) = 0 by
      have hzero : (fun n : ℕ ↦ coord b n (v 0) * L (b n)) = fun _ ↦ 0 := by
        ext n
        simp [hbasis n]
      rw [hzero] at hsum
      exact hsum.unique hasSum_zero
    intro n
    rw [hL]
    have hd1 := hasDerivAt_iteratedFDeriv_apply_line isOpen_univ hf.contDiffOn m 0 (b n)
      (Fin.tail v) (t₀ := 0) (mem_univ _)
    have hconst : (fun t : ℝ ↦ iteratedFDeriv ℝ m f (0 + t • b n) (Fin.tail v)) = fun _ ↦ 0 := by
      ext t
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp only [zero_add, iteratedFDeriv_zero_apply]
        exact haxis hk1 n t
      · have hm_mem : m ∈ Finset.Icc 1 (k - 1) :=
          Finset.mem_Icc.mpr ⟨hm_pos, by omega⟩
        let idx : Fin m → ℕ := fun _ ↦ n
        have hy_span : 0 + t • b n ∈ Submodule.span ℝ (Set.range (fun r ↦ b (idx r))) := by
          rw [zero_add]
          exact Submodule.smul_mem _ t
            (Submodule.subset_span ⟨⟨0, hm_pos⟩, rfl⟩)
        have hzero_map := hsub m hm_mem idx (0 + t • b n) hy_span
        rw [hzero_map]
        simp
    have hd2 : HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ m f (0 + t • b n) (Fin.tail v)) 0 0 := by
      rw [hconst]
      exact hasDerivAt_const 0 0
    simpa only [zero_add, zero_smul] using hd1.unique hd2

/-- **Theorem 3 (`c:vanishin-on-subspaces`, repaired)**: If $f : H \to \mathbb{R}$ is smooth,
vanishes at $0$ and on every coordinate axis $\mathrm{span}\{u_n\}$ (for $k \ge 1$), and
$\nabla^j f$ vanishes on every subspace $S_j = \mathrm{span}\{u_{n_1}, \dots, u_{n_j}\}$
for $1 \le j \le k$, then $f(x)$ is representable as the iterated $(k+1)$-fold coordinate series
$\sum_{i_0} x_{i_0} \cdots \sum_{i_k} x_{i_k} g_{i_0, \dots, i_k}(x)$ for smooth functions
$g_{i_0, \dots, i_k} : H \to \mathbb{R}$. -/
theorem vanishing_on_subspaces {f : H → ℝ} (b : HilbertBasis ℕ ℝ H)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ)
    (hf0 : f 0 = 0)
    (haxis : 1 ≤ k → ∀ n : ℕ, ∀ t : ℝ, f (t • b n) = 0)
    (hsub : ∀ j ∈ Finset.Icc 1 k, ∀ idx : Fin j → ℕ,
      ∀ y ∈ Submodule.span ℝ (Set.range (fun r ↦ b (idx r))),
        iteratedFDeriv ℝ j f y = 0) :
    ∃ g : (Fin (k + 1) → ℕ) → H → ℝ,
      (∀ idx : Fin (k + 1) → ℕ, ContDiff ℝ (⊤ : ℕ∞) (g idx)) ∧
      ∀ x : H,
        IteratedCoordSummable b x (fun idx ↦ g idx x) ∧
        f x = iteratedCoordTSum b x (fun idx ↦ g idx x) := by
  obtain ⟨G, g, _, hg_smooth, hrep⟩ :=
    taylor_expansion b isOpen_univ (starConvex_univ (0 : H)) hf.contDiffOn k
  have hvan := iteratedFDeriv_zero_eq_zero_of_vanishing b hf k hf0 haxis
    (fun j hj ↦ hsub j (Finset.Icc_subset_Icc_right (Nat.sub_le k 1) hj))
  refine ⟨g, fun idx ↦ contDiffOn_univ.mp (hg_smooth idx), fun x ↦ ?_⟩
  obtain ⟨htay, hsumm, htsum⟩ := hrep x (mem_univ x)
  simp only [sub_zero] at htay hsumm htsum
  have hsum_zero :
      (∑ m ∈ Finset.Icc 1 k, (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m f 0 (fun _ ↦ x)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    simp [hvan m hm]
  rw [hf0, hsum_zero, zero_add, zero_add] at htay
  exact ⟨hsumm, htay.trans htsum⟩

/-- **Counterexample to the un-repaired statement of Theorem `c:vanishin-on-subspaces`**:
The nonzero constant function $f(x) = 1$ on $\ell^2(\mathbb{N}, \mathbb{R})$ is $C^\infty$ and
satisfies $\nabla^j f(y) = 0$ for all $j \ge 1$ and all $y \in \ell^2(\mathbb{N}, \mathbb{R})$
(in particular on every subspace $S_j$), yet $f(0) = 1 \neq 0$, so $f$ cannot vanish at $0$ as
any series $\sum_{|\alpha|=k+1} x^\alpha g_\alpha(x)$ would. -/
theorem vanishing_on_subspaces_counterexample (k : ℕ) :
    let H₀ := lp (fun _ : ℕ ↦ ℝ) 2
    let f : H₀ → ℝ := fun _ ↦ 1
    ContDiff ℝ (⊤ : ℕ∞) f ∧
    (∀ j ∈ Finset.Icc 1 k, ∀ idx : Fin j → ℕ,
      ∀ y ∈ Submodule.span ℝ (Set.range (fun r ↦ ell2NatHilbertBasis (idx r))),
        iteratedFDeriv ℝ j f y = 0) ∧
    f 0 ≠ 0 := by
  have hconst_zero :
      iteratedFDeriv ℝ 0 (fun _ : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 : ℝ)) =
        fun _ ↦ (continuousMultilinearCurryFin0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℝ).symm 1 := by
    ext z w
    simp
  have hconst_succ : ∀ d : ℕ,
      iteratedFDeriv ℝ (d + 1) (fun _ : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    intro d
    induction d with
    | zero =>
      ext z w
      rw [iteratedFDeriv_succ_apply_left, hconst_zero]
      simp
    | succ d ih =>
      ext z w
      rw [iteratedFDeriv_succ_apply_left, ih]
      simp
  refine ⟨contDiff_const, fun j hj _ y _ ↦ ?_, one_ne_zero⟩
  have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj_pos)
  rw [hconst_succ m]

/-- **Corollary 4 (`c:vanishin-on-axis`)**: If $f : H \to \mathbb{R}$ is $C^\infty$ and vanishes on
every coordinate axis $S_n = \mathrm{span}\{u_n\}$, then $f(x)$ has the quadratic coordinate
representation $f(x) = \sum_{k=0}^\infty x_k \sum_{j=0}^\infty x_j g_{kj}(x)$ for smooth functions
$g_{kj} : H \to \mathbb{R}$. -/
theorem vanishing_on_axis {f : H → ℝ} (b : HilbertBasis ℕ ℝ H)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (haxis : ∀ n : ℕ, ∀ t : ℝ, f (t • b n) = 0) :
    ∃ g : ℕ → ℕ → H → ℝ,
      (∀ k j : ℕ, ContDiff ℝ (⊤ : ℕ∞) (g k j)) ∧
      ∀ x : H,
        (∀ k : ℕ, Summable (fun j : ℕ ↦ coord b j x * g k j x)) ∧
        Summable (fun k : ℕ ↦ coord b k x * ∑' j : ℕ, coord b j x * g k j x) ∧
        f x = ∑' k : ℕ, coord b k x * ∑' j : ℕ, coord b j x * g k j x := by
  have hf0 : f 0 = 0 := by
    simpa using haxis 0 0
  obtain ⟨G, g2, _, hg2_smooth, hrep2⟩ :=
    taylor_expansion b isOpen_univ (starConvex_univ (0 : H)) hf.contDiffOn 1
  have hvan1 := iteratedFDeriv_zero_eq_zero_of_vanishing b hf 1 hf0 (fun _ ↦ haxis)
    (fun j hj ↦ by
      simp at hj)
  have hgrad0 : iteratedFDeriv ℝ 1 f 0 = 0 := hvan1 1 (Finset.left_mem_Icc.mpr le_rfl)
  refine ⟨fun k j x ↦ g2 ![k, j] x, fun k j ↦ contDiffOn_univ.mp (hg2_smooth ![k, j]), fun x ↦ ?_⟩
  obtain ⟨htay, hsumm, htsum⟩ := hrep2 x (mem_univ x)
  simp only [sub_zero, Finset.Icc_self, Finset.sum_singleton, Nat.factorial_one,
    Nat.cast_one, inv_one, one_mul, hgrad0, zero_apply,
    hf0, zero_add] at htay hsumm htsum
  rcases hsumm with ⟨hsumm_inner, hsumm_outer⟩
  have hcons : ∀ k j : ℕ, (Fin.cons k (Fin.cons j Fin.elim0)) = ![k, j] := by
    intro k j
    ext i
    fin_cases i <;> rfl
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · have hk := (hsumm_inner k).2
    simpa only [iteratedCoordTSum_succ, iteratedCoordTSum_zero, hcons] using hk
  · simpa only [iteratedCoordTSum_succ, iteratedCoordTSum_zero, hcons] using hsumm_outer
  · simpa only [iteratedCoordTSum_succ, iteratedCoordTSum_zero, hcons] using htay.trans htsum

end VanishingOnSubspaces

section TwoPointDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Householder reflection sending a unit vector `u` to a unit vector `e` in a real
Hilbert space. -/
noncomputable def householderMap (u e : H) : H →L[ℝ] H :=
  by
    classical
    exact if u = e then ContinuousLinearMap.id ℝ H
    else ContinuousLinearMap.id ℝ H -
      ((2 / ‖u - e‖ ^ 2) • InnerProductSpace.toDual ℝ H (u - e)).smulRight (u - e)

theorem householderMap_apply_left {u e : H} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) :
    householderMap u e u = e := by
  classical
  simp only [householderMap]
  split_ifs with hue
  · exact hue
  · set w := u - e
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hue
    have hnorm_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
    have hinner : 2 * ⟪u, w⟫_ℝ = ‖w‖ ^ 2 := by
      have hw_sq : ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
      rw [hw_sq]
      simp only [w, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hu, he, one_pow]
      rw [real_inner_comm e u]
      ring
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    have hcoeff : 2 / ‖w‖ ^ 2 * ⟪w, u⟫_ℝ = 1 := by
      rw [real_inner_comm u w, div_mul_eq_mul_div, hinner, div_self hnorm_ne]
    rw [hcoeff, one_smul]
    simp [w]

theorem householderMap_involutive (u e : H) (x : H) :
    householderMap u e (householderMap u e x) = x := by
  classical
  simp only [householderMap]
  split_ifs with hue
  · simp
  · set w := u - e
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hue
    have hnorm_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
    have hww : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_sub_right, inner_smul_right, hww]
    have hscalar :
        2 / ‖w‖ ^ 2 * (⟪w, x⟫_ℝ - 2 / ‖w‖ ^ 2 * ⟪w, x⟫_ℝ * ‖w‖ ^ 2) =
          -(2 / ‖w‖ ^ 2 * ⟪w, x⟫_ℝ) := by
      field_simp [hnorm_ne]
      ring
    rw [hscalar, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Householder reflection packaged as a continuous linear equivalence `H ≃L[ℝ] H`. -/
noncomputable def householderLinearEquiv (u e : H) : H ≃L[ℝ] H where
  toLinearMap := (householderMap u e).toLinearMap
  invFun := householderMap u e
  left_inv := householderMap_involutive u e
  right_inv := householderMap_involutive u e
  continuous_toFun := (householderMap u e).continuous
  continuous_invFun := (householderMap u e).continuous

private noncomputable def scaleLinearEquiv {r : ℝ} (hr : r ≠ 0) : H ≃L[ℝ] H :=
  ContinuousLinearEquiv.equivOfInverse
    (r • ContinuousLinearMap.id ℝ H)
    (r⁻¹ • ContinuousLinearMap.id ℝ H)
    (fun x ↦ by simp [smul_smul, mul_inv_cancel₀ hr])
    (fun x ↦ by simp [smul_smul, inv_mul_cancel₀ hr])

private noncomputable def twoPointLinearEquiv (b : HilbertBasis ℕ ℝ H) {y z : H} (hyz : y ≠ z) :
    H ≃L[ℝ] H :=
  let r : ℝ := ‖y - z‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyz)
  let e : H := r⁻¹ • (y - z)
  (householderLinearEquiv (b 0) e).trans (scaleLinearEquiv hr)

private lemma twoPointLinearEquiv_apply_zero_basis (b : HilbertBasis ℕ ℝ H) {y z : H}
    (hyz : y ≠ z) : twoPointLinearEquiv b hyz (b 0) = y - z := by
  dsimp only [twoPointLinearEquiv]
  let r : ℝ := ‖y - z‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyz)
  have he : ‖r⁻¹ • (y - z)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hr]
  have hb0 : ‖b 0‖ = 1 := b.orthonormal.1 0
  have hhh : householderLinearEquiv (b 0) (r⁻¹ • (y - z)) (b 0) = r⁻¹ • (y - z) :=
    householderMap_apply_left hb0 he
  simp only [ContinuousLinearEquiv.trans_apply, scaleLinearEquiv,
    ContinuousLinearEquiv.equivOfInverse_apply, smul_apply, ContinuousLinearMap.id_apply]
  change r • householderLinearEquiv (b 0) (r⁻¹ • (y - z)) (b 0) = y - z
  rw [hhh, smul_smul, mul_inv_cancel₀ hr, one_smul]

private noncomputable def twoPointG (b : HilbertBasis ℕ ℝ H) (g0 w : H → H)
    (Φ : H ≃L[ℝ] H) (z : H) (m : ℕ) (x : H) : ℝ :=
  let u := Φ.symm (x - z)
  let k := m / 3
  if m % 3 = 0 then coord b k (g0 u) - coord b k (w 0)
  else if m % 3 = 1 then coord b k (w 0) * coord b k u
  else 1 - coord b 0 u

private noncomputable def twoPointH (b : HilbertBasis ℕ ℝ H) (w : H → H)
    (Φ : H ≃L[ℝ] H) (z : H) (m : ℕ) (x : H) : ℝ :=
  let u := Φ.symm (x - z)
  let k := m / 3
  if m % 3 = 0 then coord b k u
  else if m % 3 = 1 then coord b 0 u
  else coord b k (w 0) * coord b k u

private lemma contDiff_coord_pullback (b : HilbertBasis ℕ ℝ H) (Φ : H ≃L[ℝ] H) (z : H) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : H ↦ coord b k (Φ.symm (x - z))) := by
  have haff : ContDiff ℝ (⊤ : ℕ∞) (fun x : H ↦ Φ.symm (x - z)) :=
    Φ.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have heq : (fun x : H ↦ coord b k (Φ.symm (x - z))) =
      fun x : H ↦ InnerProductSpace.toDual ℝ H (b k) (Φ.symm (x - z)) := by
    ext x
    simp only [coord_apply, InnerProductSpace.toDual_apply_apply]
    exact real_inner_comm _ _
  rw [heq]
  exact (InnerProductSpace.toDual ℝ H (b k)).contDiff.comp haff

/-- **Theorem 5 (`th:sum-two-fnct`)**: Any smooth function $f : H \to \mathbb{R}$ vanishing at
two distinct points $y \neq z$ in $H$ admits sequences of smooth functions
$g_m, h_m : H \to \mathbb{R}$ ($m \in \mathbb{N}$) such that $g_m(y) = h_m(z) = 0$ for every $m$
and $f(x) = \sum_{m=0}^\infty g_m(x) h_m(x)$ for all $x \in H$. -/
theorem sum_two_functions_vanishing {f : H → ℝ} (b : HilbertBasis ℕ ℝ H)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {y z : H} (hyz : y ≠ z) (hfy : f y = 0) (hfz : f z = 0) :
    ∃ g h : ℕ → H → ℝ,
      (∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (g m)) ∧
      (∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (h m)) ∧
      (∀ m : ℕ, g m y = 0) ∧
      (∀ m : ℕ, h m z = 0) ∧
      ∀ x : H, HasSum (fun m : ℕ ↦ g m x * h m x) (f x) := by
  let Φ : H ≃L[ℝ] H := twoPointLinearEquiv b hyz
  have hΦ0 : Φ (b 0) = y - z := twoPointLinearEquiv_apply_zero_basis b hyz
  have hΦ_symm_y : Φ.symm (y - z) = b 0 := Φ.symm_apply_eq.mpr hΦ0.symm
  have hΦ_symm_z : Φ.symm (z - z) = 0 := by simp
  let f₀ : H → ℝ := fun u ↦ f (z + Φ u)
  have hf₀_smooth : ContDiff ℝ (⊤ : ℕ∞) f₀ :=
    hf.comp (contDiff_const.add Φ.contDiff)
  have hf₀_zero : f₀ 0 = 0 := by simp [f₀, hfz]
  have hf₀_b0 : f₀ (b 0) = 0 := by
    simp only [f₀, hΦ0, add_sub_cancel, hfy]
  obtain ⟨g₀, hg₀_smooth, _, hrep₀⟩ := hadamard_lemma_zero b hf₀_smooth
  let w : H → H := fun _ ↦ g₀ (b 0)
  have hw0 : coord b 0 (w 0) = 0 := by
    have h1 := (hrep₀ (b 0)).1
    simp only [w, coord_apply, hf₀_b0, hf₀_zero, zero_add, real_inner_comm] at h1 ⊢
    exact h1.symm
  refine ⟨twoPointG b g₀ w Φ z, twoPointH b w Φ z, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : H ↦ twoPointG b g₀ w Φ z m x)
    simp only [twoPointG]
    split_ifs
    · have hg_comp : ContDiff ℝ (⊤ : ℕ∞) (fun x : H ↦ g₀ (Φ.symm (x - z))) :=
        hg₀_smooth.comp (Φ.symm.contDiff.comp (contDiff_id.sub contDiff_const))
      have hcoord_g : ContDiff ℝ (⊤ : ℕ∞) (fun x : H ↦ coord b (m / 3) (g₀ (Φ.symm (x - z)))) := by
        have heq : (fun x : H ↦ coord b (m / 3) (g₀ (Φ.symm (x - z)))) =
            fun x : H ↦ InnerProductSpace.toDual ℝ H (b (m / 3)) (g₀ (Φ.symm (x - z))) := by
          ext x
          simp only [coord_apply, InnerProductSpace.toDual_apply_apply]
          exact real_inner_comm _ _
        rw [heq]
        exact (InnerProductSpace.toDual ℝ H (b (m / 3))).contDiff.comp hg_comp
      exact hcoord_g.sub contDiff_const
    · exact contDiff_const.mul (contDiff_coord_pullback b Φ z (m / 3))
    · exact contDiff_const.sub (contDiff_coord_pullback b Φ z 0)
  · intro m
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : H ↦ twoPointH b w Φ z m x)
    simp only [twoPointH]
    split_ifs
    · exact contDiff_coord_pullback b Φ z (m / 3)
    · exact contDiff_coord_pullback b Φ z 0
    · exact contDiff_const.mul (contDiff_coord_pullback b Φ z (m / 3))
  · intro m
    simp only [twoPointG]
    rw [hΦ_symm_y]
    split_ifs with h0 h1
    · exact sub_self _
    · by_cases hk0 : m / 3 = 0
      · simp only [hk0, hw0, zero_mul]
      · have horth : coord b (m / 3) (b 0) = 0 := by
          simp [coord_apply, orthonormal_iff_ite.mp b.orthonormal 0 (m / 3), Ne.symm hk0]
        simp only [horth, mul_zero]
    · have horth0 : coord b 0 (b 0) = 1 := by
        simp [coord_apply, b.orthonormal.1 0]
      simp only [horth0, sub_self]
  · intro m
    simp only [twoPointH]
    rw [hΦ_symm_z]
    split_ifs <;> simp [coord_apply]
  · intro x
    let u : H := Φ.symm (x - z)
    have hfx : f x = f₀ u := by
      simp [f₀, u]
    rw [hfx]
    have hs_base : HasSum (fun k : ℕ ↦ coord b k u * coord b k (g₀ u)) (f₀ u) := by
      simpa only [hf₀_zero, sub_zero] using (hrep₀ u).2
    have hs0 : Summable (fun k : ℕ ↦
        (coord b k (g₀ u) - coord b k (w 0)) * coord b k u) := by
      have h1 : Summable (fun k : ℕ ↦ coord b k u * coord b k (g₀ u)) := hs_base.summable
      have h2 : Summable (fun k : ℕ ↦ coord b k u * coord b k (w 0)) := by
        have := b.summable_inner_mul_inner u (w 0)
        simpa only [coord_apply, real_inner_comm (w 0)] using this
      convert h1.sub h2 using 1
      ext k
      ring
    have hs1 : Summable (fun k : ℕ ↦
        (coord b k (w 0) * coord b k u) * coord b 0 u) := by
      have h2 : Summable (fun k : ℕ ↦ coord b k u * coord b k (w 0)) := by
        have := b.summable_inner_mul_inner u (w 0)
        simpa only [coord_apply, real_inner_comm (w 0)] using this
      convert h2.mul_left (coord b 0 u) using 1
      ext k
      ring
    have hs2 : Summable (fun k : ℕ ↦
        (1 - coord b 0 u) * (coord b k (w 0) * coord b k u)) := by
      have h2 : Summable (fun k : ℕ ↦ coord b k u * coord b k (w 0)) := by
        have := b.summable_inner_mul_inner u (w 0)
        simpa only [coord_apply, real_inner_comm (w 0)] using this
      convert h2.mul_left (1 - coord b 0 u) using 1
      ext k
      ring
    let e : ℕ × Fin 3 ≃ ℕ :=
      { toFun := fun p ↦ 3 * p.1 + p.2.val
        invFun := fun m ↦ (m / 3, ⟨m % 3, Nat.mod_lt m (by decide)⟩)
        left_inv := fun ⟨k, r⟩ ↦ by
          fin_cases r <;> ext <;> simp <;> omega
        right_inv := fun m ↦ by
          simp
          omega }
    let F : ℕ × Fin 3 → ℝ := fun p ↦
      twoPointG b g₀ w Φ z (e p) x * twoPointH b w Φ z (e p) x
    have hF0 : ∀ k : ℕ, F (k, 0) = (coord b k (g₀ u) - coord b k (w 0)) * coord b k u := by
      intro k
      simp [F, e, twoPointG, twoPointH, u]
    have hF1 : ∀ k : ℕ, F (k, 1) = (coord b k (w 0) * coord b k u) * coord b 0 u := by
      intro k
      simp [F, e, twoPointG, twoPointH, u, Nat.mul_add_div]
    have hF2 : ∀ k : ℕ, F (k, 2) = (1 - coord b 0 u) * (coord b k (w 0) * coord b k u) := by
      intro k
      simp [F, e, twoPointG, twoPointH, u, Nat.mul_add_div]
    have hsum_col : ∀ r : Fin 3, Summable (fun k : ℕ ↦ F (k, r)) := by
      intro r
      fin_cases r
      · exact funext hF0 ▸ hs0
      · exact funext hF1 ▸ hs1
      · exact funext hF2 ▸ hs2
    let term : Fin 3 → ℕ × Fin 3 → ℝ := fun r p ↦ if p.2 = r then F p else 0
    have hterm_hasSum : ∀ r : Fin 3, HasSum (term r) (∑' k : ℕ, F (k, r)) := by
      intro r
      have hinj : Function.Injective (fun k : ℕ ↦ (k, r)) := fun _ _ h ↦ (Prod.mk.inj h).1
      rw [← hinj.hasSum_iff]
      · simpa only [term, Function.comp_def, ↓reduceIte] using (hsum_col r).hasSum
      · intro p hp
        simp only [Set.mem_range, not_exists] at hp
        have hne : p.2 ≠ r := fun hpr ↦ hp p.1 (Prod.ext rfl hpr.symm)
        simp [term, hne]
    have hF_hasSum : HasSum F (∑ r : Fin 3, ∑' k : ℕ, F (k, r)) := by
      have hsum_all := hasSum_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin 3))) ↦ hterm_hasSum r
      refine hsum_all.congr_fun fun p ↦ ?_
      simp [term]
    have htotal : (∑ r : Fin 3, ∑' k : ℕ, F (k, r)) = f₀ u := by
      rw [Fin.sum_univ_three]
      rw [← (hsum_col 0).tsum_add (hsum_col 1),
        ← ((hsum_col 0).add (hsum_col 1)).tsum_add (hsum_col 2)]
      have hblock : (fun k : ℕ ↦ F (k, 0) + F (k, 1) + F (k, 2)) =
          (fun k : ℕ ↦ coord b k u * coord b k (g₀ u)) := by
        ext k
        rw [hF0 k, hF1 k, hF2 k]
        ring
      rw [hblock, hs_base.tsum_eq]
    rw [htotal] at hF_hasSum
    exact e.hasSum_iff.mp hF_hasSum

end TwoPointDecomposition

end Papers.arxiv_2502_11249
