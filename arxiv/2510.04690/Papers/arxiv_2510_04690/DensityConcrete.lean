module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, Ryszard Szwarc,
   "Indeterminate Jacobi operators II", arXiv:2510.04690, https://arxiv.org/abs/2510.04690v2, DOI:
   https://doi.org/10.1007/s43036-026-00537-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04690.ShiftedJacobi

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Density and Optimality of $Q(v_0)$ in $\{e_0\}^\perp$, and Non-Vacuity Witness

This module formalizes Theorem `thm:concrete` (ii) (`besz10v2.tex:221, 465-466`) and
Remark `thm:optimal1` for $Q(v_0)$ and $Q'(v_0)$ (`besz10v2.tex:231-235`), together with the
observation $Q(v_0) \le Q \le \{e_0\}^\perp$ (`besz10v2.tex:183`) and an explicit indeterminate
Jacobi witness proving non-vacuity of the standing assumptions under standard Lean axioms:

1. **Containment in $\{e_0\}^\perp$**: since $q_0 \equiv 0$, every vector in $Q$ and $Q(v_0)$
   vanishes at index $0$, so $Q(v_0) \le Q \le \{e_0\}^\perp \subsetneq \ell^2$
   (`subspaceQ_le_orth_e0`, `subspaceQ_at_le_orth_e0`, `not_dense_subspaceQ`,
   `not_dense_subspaceQ_at`).
2. **Theorem `thm:concrete` (ii)**: via `map_rightShiftOp_subspaceP_at_shift` and density of
   $P^{(1)}(v_0)$ (`dense_subspaceP_at`), the closures of $Q(v_0)$ and $Q$ equal $\{e_0\}^\perp$
   (`topologicalClosure_subspaceQ_at_eq`, `topologicalClosure_subspaceQ_eq`), $Q(v_0)$ is dense
   in $\{e_0\}^\perp$ (`dense_subspaceQ_at_in_orth_e0`), and adjoining $e_0$ yields density in
   $\ell^2$ (`dense_subspaceQ_at_sup_e0`, `dense_subspaceQ_sup_e0`).
3. **Remark `thm:optimal1` for $Q(v_0)$**: pairwise orthogonality of $\mathfrak{q}_u$ on
   $Z(A)_{v_0} \cap \mathbb{R}$, non-density of the dropped subspace $Q'(v_0)$ (`eq:Q'`) inside
   $\{e_0\}^\perp$ (`subspaceQ'_at`, `not_dense_in_orth_subspaceQ'_at`), and the companion
   dropped-family statement (`not_dense_in_orth_subspaceQ_at_drop`).
4. **Non-vacuity witness**: $a_n = 2^n, b_n = 0$ satisfies $|p_n(i)| \le 2(4/5)^n$, so it is
   indeterminate (`isIndeterminate_twoPow`) and inhabits the density and containment results
   (`exists_nonDense_subspaceQ_at`, `exists_dense_subspaceQ_at_in_orth_e0`,
   `exists_dense_subspaceP_at`).

## Main definitions

* `Papers.arxiv_2510_04690.subspaceQ'_at`: the dropped subspace $Q'(v_0)$ from `eq:Q'`
  (`besz10v2.tex:233`).

## Main results

* `Papers.arxiv_2510_04690.subspaceQ_le_orth_e0`,
  `Papers.arxiv_2510_04690.subspaceQ_at_le_orth_e0`,
  `Papers.arxiv_2510_04690.not_dense_subspaceQ`,
  `Papers.arxiv_2510_04690.not_dense_subspaceQ_at`: containment $Q(v_0) \le Q \le \{e_0\}^\perp$
  and immediate corollaries (`besz10v2.tex:183`).
* `Papers.arxiv_2510_04690.topologicalClosure_subspaceQ_at_eq`,
  `Papers.arxiv_2510_04690.dense_subspaceQ_at_in_orth_e0`,
  `Papers.arxiv_2510_04690.topologicalClosure_subspaceQ_eq`,
  `Papers.arxiv_2510_04690.dense_subspaceQ_at_sup_e0`,
  `Papers.arxiv_2510_04690.dense_subspaceQ_sup_e0`: Theorem `thm:concrete` (ii) and corollaries
  (`besz10v2.tex:221, 465-466`).
* `Papers.arxiv_2510_04690.inner_vecQ_vecQ_of_real_ne`,
  `Papers.arxiv_2510_04690.not_dense_in_orth_subspaceQ_at_drop`,
  `Papers.arxiv_2510_04690.subspaceQ'_at_le_orth_e0`,
  `Papers.arxiv_2510_04690.not_dense_in_orth_subspaceQ'_at`: Remark `thm:optimal1` for
  $Q(v_0)$ and $Q'(v_0)$ (`besz10v2.tex:231-235`).
* `Papers.arxiv_2510_04690.isIndeterminate_twoPow`,
  `Papers.arxiv_2510_04690.exists_isIndeterminate`,
  `Papers.arxiv_2510_04690.exists_nonDense_subspaceQ_at`,
  `Papers.arxiv_2510_04690.exists_dense_subspaceQ_at_in_orth_e0`,
  `Papers.arxiv_2510_04690.exists_dense_subspaceP_at`: non-vacuity witnesses.

## Source correspondence

Corresponds to `besz10v2.tex` (`arXiv:2510.04690v2`):
* Section 1 (`besz10v2.tex:183, 221, 231-235`): containment $Q \subseteq e_0^\perp$,
  Theorem `thm:concrete` (ii), and Remark `thm:optimal1` (`eq:Q'`).
* Section 3 (`besz10v2.tex:465-466`): shifted Jacobi matrix $J^{(1)}$ argument for $Q(v_0)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial JacobiOperator Filter
open scoped ENNReal InnerProductSpace LinearPMap Topology

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

private lemma dense_iff_orthogonal_eq_bot' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Submodule ℂ H) :
    Dense (K : Set H) ↔ Kᗮ = ⊥ := by
  have hcl : K.topologicalClosureᗮ = Kᗮ := by
    ext y
    simp only [Submodule.mem_orthogonal]
    refine ⟨fun hy x hx ↦ hy x (K.le_topologicalClosure hx), fun hy x hx ↦ ?_⟩
    change x ∈ _root_.closure (K : Set H) at hx
    obtain ⟨seq, hseq, htend⟩ := mem_closure_iff_seq_limit.mp hx
    have h0 : (fun n : ℕ ↦ ⟪seq n, y⟫_ℂ) = fun _ ↦ (0 : ℂ) := funext fun n ↦ hy _ (hseq n)
    have hlim : Tendsto (fun n : ℕ ↦ ⟪seq n, y⟫_ℂ) atTop (𝓝 ⟪x, y⟫_ℂ) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).tendsto x |>.comp htend
    rw [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have _ : K.topologicalClosure.HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_iff_isClosed.mpr K.isClosed_topologicalClosure
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff, hcl]

/-! ### Containment $Q(v_0) \le Q \le \{e_0\}^\perp$ (`besz10v2.tex:183`) -/

/-- Every vector in `subspaceQ` has vanishing `0`-th coordinate because `secondKindPoly a b 0 = 0`,
formalizing the observation $Q \le \{e_0\}^\perp$ (`besz10v2.tex:183`). -/
theorem subspaceQ_apply_zero_eq_zero {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n}
    {hind : IsIndeterminate a b} {w : ℓ²} (hw : w ∈ subspaceQ a b ha hind) :
    w 0 = 0 := by
  rw [subspaceQ_def] at hw
  refine Submodule.span_induction ?_ rfl
    (fun x y _ _ ihx ihy ↦ by change x 0 + y 0 = 0; rw [ihx, ihy, add_zero])
    (fun c x _ ihx ↦ by change c * x 0 = 0; rw [ihx, mul_zero]) hw
  rintro _ ⟨u, v, _, _, rfl⟩
  change vecQ a b ha hind u 0 - nevC a b ha hind u v * vecQ a b ha hind v 0 = 0
  simp [vecQ_apply, secondKindPoly_zero]

/-- Every vector in `subspaceQ_at` has vanishing `0`-th coordinate (`besz10v2.tex:183`). -/
theorem subspaceQ_at_apply_zero_eq_zero {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n}
    {hind : IsIndeterminate a b} {v₀ : ℝ} {w : ℓ²} (hw : w ∈ subspaceQ_at a b ha hind v₀) :
    w 0 = 0 :=
  subspaceQ_apply_zero_eq_zero (subspaceQ_at_le_subspaceQ a b ha hind v₀ hw)

/-- The subspace $Q$ is contained in $\{e_0\}^\perp$ (`besz10v2.tex:183`). -/
theorem subspaceQ_le_orth_e0 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    subspaceQ a b ha hind ≤
      (Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)})ᗮ := by
  intro w hw
  rw [Submodule.mem_orthogonal]
  intro z hz
  refine Submodule.span_induction ?_ (inner_zero_left _)
    (fun x y _ _ ihx ihy ↦ by rw [inner_add_left, ihx, ihy, add_zero])
    (fun c x _ ihx ↦ by rw [inner_smul_left, ihx, mul_zero]) hz
  rintro _ rfl
  rw [lp.inner_single_left, subspaceQ_apply_zero_eq_zero hw, inner_zero_right]

/-- The subspace $Q(v_0)$ is contained in $\{e_0\}^\perp$ (`besz10v2.tex:183`). -/
theorem subspaceQ_at_le_orth_e0 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) :
    subspaceQ_at a b ha hind v₀ ≤
      (Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)})ᗮ :=
  (subspaceQ_at_le_subspaceQ a b ha hind v₀).trans (subspaceQ_le_orth_e0 a b ha hind)

/-- Immediate corollary of $Q \le \{e_0\}^\perp \subsetneq \ell^2$ (`besz10v2.tex:183`): $Q$ is
not dense in $\ell^2$. -/
theorem not_dense_subspaceQ (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    ¬ Dense (subspaceQ a b ha hind : Set ℓ²) := by
  intro hdense
  let e₀ : ℓ² := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  have hbot : (subspaceQ a b ha hind)ᗮ = ⊥ :=
    (dense_iff_orthogonal_eq_bot' (subspaceQ a b ha hind)).mp hdense
  have he0_orth : e₀ ∈ (subspaceQ a b ha hind)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw0 := subspaceQ_apply_zero_eq_zero hw
    dsimp only [e₀]
    rw [← inner_conj_symm, lp.inner_single_left, hw0, inner_zero_right, map_zero]
  rw [hbot, Submodule.mem_bot] at he0_orth
  have h01 := congrArg (fun x : ℓ² ↦ x 0) he0_orth
  simp [e₀, lp.single_apply] at h01

/-- Immediate corollary of $Q(v_0) \le Q \le \{e_0\}^\perp \subsetneq \ell^2$
(`besz10v2.tex:183`): for every $v_0 \in \mathbb{R}$, $Q(v_0)$ is not dense in $\ell^2$. -/
theorem not_dense_subspaceQ_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) : ¬ Dense (subspaceQ_at a b ha hind v₀ : Set ℓ²) := fun hdense ↦
  not_dense_subspaceQ a b ha hind (hdense.mono (subspaceQ_at_le_subspaceQ a b ha hind v₀))

/-! ### Theorem `thm:concrete` (ii): Density of $Q(v_0)$ in $\{e_0\}^\perp$ (`besz10v2.tex:221`) -/

/-- **Theorem `thm:concrete` (ii)** (`besz10v2.tex:221, 465-466`): the topological closure of
$Q(v_0)$ in $\ell^2$ is $\{e_0\}^\perp$. -/
theorem topologicalClosure_subspaceQ_at_eq (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    (subspaceQ_at a b ha hind v₀).topologicalClosure =
      (Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)})ᗮ := by
  apply le_antisymm
  · exact (subspaceQ_at a b ha hind v₀).topologicalClosure_minimal
      (subspaceQ_at_le_orth_e0 a b ha hind v₀) (Submodule.isClosed_orthogonal _)
  · intro y hy
    rw [← range_rightShiftOp_eq_orthogonal_e0, LinearMap.mem_range] at hy
    obtain ⟨x, rfl⟩ := hy
    have hx_cl : x ∈
        _root_.closure (subspaceP_at (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
          (isIndeterminate_shift ha hind) v₀ : Set ℓ²) :=
      (dense_subspaceP_at (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
        (isIndeterminate_shift ha hind) v₀) x
    have himg : rightShiftOp x ∈
        _root_.closure (rightShiftOp ''
          (subspaceP_at (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
            (isIndeterminate_shift ha hind) v₀ : Set ℓ²)) :=
      image_closure_subset_closure_image rightShiftOp.continuous ⟨x, hx_cl, rfl⟩
    have himg_eq : rightShiftOp ''
        (subspaceP_at (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
          (isIndeterminate_shift ha hind) v₀ : Set ℓ²) =
        (subspaceQ_at a b ha hind v₀ : Set ℓ²) := by
      have hmap := map_rightShiftOp_subspaceP_at_shift a b ha hind v₀
      exact congrArg (fun S : Submodule ℂ ℓ² ↦ (S : Set ℓ²)) hmap
    rw [himg_eq, ← Submodule.topologicalClosure_coe] at himg
    exact himg

/-- **Theorem `thm:concrete` (ii)** (`besz10v2.tex:221, 465-466`): for every $v_0 \in \mathbb{R}$,
$Q(v_0)$ is dense in the Hilbert subspace $\{e_0\}^\perp$. -/
theorem dense_subspaceQ_at_in_orth_e0 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    Dense ({x : (Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)})ᗮ |
      (x : ℓ²) ∈ subspaceQ_at a b ha hind v₀}) := by
  intro x
  have hx_cl : (x : ℓ²) ∈ (subspaceQ_at a b ha hind v₀).topologicalClosure := by
    rw [topologicalClosure_subspaceQ_at_eq]
    exact x.2
  change (x : ℓ²) ∈ _root_.closure (subspaceQ_at a b ha hind v₀ : Set ℓ²) at hx_cl
  obtain ⟨seq, hseq, htend⟩ := mem_closure_iff_seq_limit.mp hx_cl
  refine mem_closure_iff_seq_limit.mpr ⟨fun n ↦
    ⟨seq n, subspaceQ_at_le_orth_e0 a b ha hind v₀ (hseq n)⟩, hseq, ?_⟩
  exact tendsto_subtype_rng.mpr htend

/-- **Theorem `thm:concrete` (ii) for $Q$** (`besz10v2.tex:221, 465-466`): the topological closure
of $Q$ in $\ell^2$ equals $\{e_0\}^\perp$. -/
theorem topologicalClosure_subspaceQ_eq (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) :
    (subspaceQ a b ha hind).topologicalClosure =
      (Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)})ᗮ := by
  apply le_antisymm
  · exact (subspaceQ a b ha hind).topologicalClosure_minimal
      (subspaceQ_le_orth_e0 a b ha hind) (Submodule.isClosed_orthogonal _)
  · rw [← topologicalClosure_subspaceQ_at_eq a b ha hind 0]
    exact Submodule.topologicalClosure_mono (subspaceQ_at_le_subspaceQ a b ha hind 0)

/-- Immediate corollary of Theorem `thm:concrete` (ii): adjoining $e_0$ makes
$Q(v_0) \sqcup \mathbb{C} e_0$ dense in $\ell^2$. -/
theorem dense_subspaceQ_at_sup_e0 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    Dense ((subspaceQ_at a b ha hind v₀ ⊔
      Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)} :
        Submodule ℂ ℓ²) : Set ℓ²) := by
  let e₀ : ℓ² := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  rw [dense_iff_orthogonal_eq_bot', Submodule.eq_bot_iff]
  intro c hc
  rw [Submodule.mem_orthogonal] at hc
  have hcQ : c ∈ (subspaceQ_at a b ha hind v₀)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    exact hc x (Submodule.mem_sup_left hx)
  have hce0 : c ∈ (Submodule.span ℂ {e₀})ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    exact hc x (Submodule.mem_sup_right hx)
  have hc_cl : c ∈ (subspaceQ_at a b ha hind v₀).topologicalClosure := by
    rw [topologicalClosure_subspaceQ_at_eq]
    exact hce0
  change c ∈ _root_.closure (subspaceQ_at a b ha hind v₀ : Set ℓ²) at hc_cl
  obtain ⟨seq, hseq, htend⟩ := mem_closure_iff_seq_limit.mp hc_cl
  have h0 : (fun n : ℕ ↦ ⟪seq n, c⟫_ℂ) = fun _ ↦ (0 : ℂ) := funext fun n ↦ by
    rw [Submodule.mem_orthogonal] at hcQ
    exact hcQ _ (hseq n)
  have hlim : Tendsto (fun n : ℕ ↦ ⟪seq n, c⟫_ℂ) atTop (𝓝 ⟪c, c⟫_ℂ) :=
    (continuous_inner.comp (continuous_id.prodMk continuous_const)).tendsto c |>.comp htend
  rw [h0] at hlim
  have hcc : ⟪c, c⟫_ℂ = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  exact inner_self_eq_zero.mp hcc

/-- Immediate corollary of Theorem `thm:concrete` (ii): adjoining $e_0$ makes
$Q \sqcup \mathbb{C} e_0$ dense in $\ell^2$. -/
theorem dense_subspaceQ_sup_e0 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Dense ((subspaceQ a b ha hind ⊔
      Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)} : Submodule ℂ ℓ²) : Set ℓ²) :=
  (dense_subspaceQ_at_sup_e0 a b ha hind 0).mono
    (sup_le_sup_right (subspaceQ_at_le_subspaceQ a b ha hind 0) _)

/-! ### Remark `thm:optimal1` for $Q(v_0)$ (`besz10v2.tex:231-235`) -/

/-- Inner product formula $\langle \mathfrak{q}_{u_1}, \mathfrak{q}_{u_2} \rangle =
\frac{A(u_1, u_2)}{u_1 - u_2}$ for $u_1 \ne u_2 \in \mathbb{R}$. -/
theorem inner_vecQ_vecQ_of_real_ne (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {u₁ u₂ : ℝ} (hne : u₁ ≠ u₂) :
    ⟪vecQ a b ha hind (u₁ : ℂ), vecQ a b ha hind (u₂ : ℂ)⟫_ℂ =
      nevA a b ha hind (u₁ : ℂ) (u₂ : ℂ) / ((u₁ : ℂ) - (u₂ : ℂ)) := by
  have hsub : (u₁ : ℂ) - (u₂ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hconj : conjVec (vecQ a b ha hind (u₁ : ℂ)) = vecQ a b ha hind (u₁ : ℂ) := by
    rw [conjVec_vecQ, Complex.star_def, Complex.conj_ofReal]
  have hA := nevA_def a b ha hind (u₁ : ℂ) (u₂ : ℂ)
  rw [hconj] at hA
  exact (eq_div_iff_mul_eq hsub).mpr (by rw [mul_comm, ← hA])

/-- Pairwise orthogonality of $\mathfrak{q}_{u_1}, \mathfrak{q}_{u_2}$ when
$A(u_1, v_0) = A(u_2, v_0) = 0$ and $u_1 \ne u_2 \in \mathbb{R}$. -/
theorem inner_vecQ_vecQ_eq_zero_of_nevA_eq_zero {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n}
    {hind : IsIndeterminate a b} {v₀ u₁ u₂ : ℝ}
    (hu₁ : nevA a b ha hind (u₁ : ℂ) (v₀ : ℂ) = 0)
    (hu₂ : nevA a b ha hind (u₂ : ℂ) (v₀ : ℂ) = 0) (hne : u₁ ≠ u₂) :
    ⟪vecQ a b ha hind (u₁ : ℂ), vecQ a b ha hind (u₂ : ℂ)⟫_ℂ = 0 := by
  rw [inner_vecQ_vecQ_of_real_ne a b ha hind hne, nevA_comp a b ha hind (u₁ : ℂ) (v₀ : ℂ) (u₂ : ℂ)]
  have hu₂' : nevA a b ha hind (v₀ : ℂ) (u₂ : ℂ) = 0 := by rw [nevA_swap, hu₂, neg_zero]
  rw [hu₁, hu₂']
  simp

/-- **Remark `thm:optimal1` for $Q(v_0)$** (`besz10v2.tex:231-235`): removing any generator
$u_1 \in \mathbb{R} \setminus \{v_0\}$ with $A(u_1, v_0) = 0$ leaves a subspace $S \le Q(v_0)$
orthogonal to the nonzero vector $\mathfrak{q}_{u_1} \in \{e_0\}^\perp$. Consequently $S$ has
closure strictly inside $\{e_0\}^\perp$, and neither $S$ nor $S \sqcup \mathbb{C} e_0$ is dense in
$\ell^2$, confirming optimality of $Q(v_0)$ as a dense subspace of $\{e_0\}^\perp$. -/
theorem not_dense_in_orth_subspaceQ_at_drop (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) {u₁ : ℝ}
    (hu₁ : nevA a b ha hind (u₁ : ℂ) (v₀ : ℂ) = 0) (hne : u₁ ≠ v₀) :
    let e₀ : ℓ² := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
    let S : Submodule ℂ ℓ² := Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
      nevA a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ u₁ ∧
      w = vecQ a b ha hind (u : ℂ) -
        nevC a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ)}
    vecQ a b ha hind (u₁ : ℂ) ∈ Sᗮ ∧
    vecQ a b ha hind (u₁ : ℂ) ∈ (Submodule.span ℂ {e₀})ᗮ ∧
    vecQ a b ha hind (u₁ : ℂ) ≠ 0 ∧
    S.topologicalClosure < (Submodule.span ℂ {e₀})ᗮ ∧
    ¬ Dense (S : Set ℓ²) ∧
    ¬ Dense ((S ⊔ Submodule.span ℂ {e₀} : Submodule ℂ ℓ²) : Set ℓ²) := by
  intro e₀ S
  have hv₀ : nevA a b ha hind (v₀ : ℂ) (v₀ : ℂ) = 0 := nevA_self a b ha hind (v₀ : ℂ)
  have hS_orth : vecQ a b ha hind (u₁ : ℂ) ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro w hw
    refine Submodule.span_induction ?_ (inner_zero_left _)
      (fun x y _ _ ihx ihy ↦ by rw [inner_add_left, ihx, ihy, add_zero])
      (fun c x _ ihx ↦ by rw [inner_smul_left, ihx, mul_zero]) hw
    rintro _ ⟨u, huA, hu_ne, rfl⟩
    have h1 := inner_vecQ_vecQ_eq_zero_of_nevA_eq_zero huA hu₁ hu_ne
    have h2 := inner_vecQ_vecQ_eq_zero_of_nevA_eq_zero hv₀ hu₁ hne.symm
    rw [inner_sub_left, inner_smul_left, h1, h2, mul_zero, sub_zero]
  have hq_orth_e0 : vecQ a b ha hind (u₁ : ℂ) ∈ (Submodule.span ℂ {e₀})ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    refine Submodule.span_induction ?_ (inner_zero_left _)
      (fun x y _ _ ihx ihy ↦ by rw [inner_add_left, ihx, ihy, add_zero])
      (fun c x _ ihx ↦ by rw [inner_smul_left, ihx, mul_zero]) hz
    rintro _ rfl
    have h0 : vecQ a b ha hind (u₁ : ℂ) 0 = 0 := by simp [vecQ_apply, secondKindPoly_zero]
    rw [lp.inner_single_left, h0, inner_zero_right]
  have hq_ne : vecQ a b ha hind (u₁ : ℂ) ≠ 0 := vecQ_ne_zero a b ha hind (u₁ : ℂ)
  have hS_le_Q : S ≤ subspaceQ_at a b ha hind v₀ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, huA, _, rfl⟩
    by_cases huv : u = v₀
    · subst huv
      simp [nevC_self, sub_self]
    · rw [subspaceQ_at_def]
      exact Submodule.subset_span ⟨u, huA, huv, rfl⟩
  have hS_cl_le : S.topologicalClosure ≤ (Submodule.span ℂ {e₀})ᗮ :=
    S.topologicalClosure_minimal (hS_le_Q.trans (subspaceQ_at_le_orth_e0 a b ha hind v₀))
      (Submodule.isClosed_orthogonal _)
  have hq_notMem_cl : vecQ a b ha hind (u₁ : ℂ) ∉ S.topologicalClosure := by
    intro hmem
    change vecQ a b ha hind (u₁ : ℂ) ∈ _root_.closure (S : Set ℓ²) at hmem
    obtain ⟨seq, hseq, htend⟩ := mem_closure_iff_seq_limit.mp hmem
    have h0 : (fun n : ℕ ↦ ⟪seq n, vecQ a b ha hind (u₁ : ℂ)⟫_ℂ) = fun _ ↦ (0 : ℂ) :=
      funext fun n ↦ by
        rw [Submodule.mem_orthogonal] at hS_orth
        exact hS_orth _ (hseq n)
    have hlim : Tendsto (fun n : ℕ ↦ ⟪seq n, vecQ a b ha hind (u₁ : ℂ)⟫_ℂ) atTop
        (𝓝 ⟪vecQ a b ha hind (u₁ : ℂ), vecQ a b ha hind (u₁ : ℂ)⟫_ℂ) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).tendsto _ |>.comp htend
    rw [h0] at hlim
    have hqq : ⟪vecQ a b ha hind (u₁ : ℂ), vecQ a b ha hind (u₁ : ℂ)⟫_ℂ = 0 :=
      tendsto_nhds_unique hlim tendsto_const_nhds
    exact hq_ne (inner_self_eq_zero.mp hqq)
  have hlt : S.topologicalClosure < (Submodule.span ℂ {e₀})ᗮ :=
    lt_of_le_of_ne hS_cl_le fun heq ↦ hq_notMem_cl (heq ▸ hq_orth_e0)
  have hnot_dense_S : ¬ Dense (S : Set ℓ²) := fun hdense ↦
    not_dense_subspaceQ_at a b ha hind v₀ (hdense.mono hS_le_Q)
  have hnot_dense_sup : ¬ Dense ((S ⊔ Submodule.span ℂ {e₀} : Submodule ℂ ℓ²) : Set ℓ²) := by
    intro hdense
    have hbot : (S ⊔ Submodule.span ℂ {e₀} : Submodule ℂ ℓ²)ᗮ = ⊥ :=
      (dense_iff_orthogonal_eq_bot' _).mp hdense
    have hmem_orth : vecQ a b ha hind (u₁ : ℂ) ∈
        (S ⊔ Submodule.span ℂ {e₀} : Submodule ℂ ℓ²)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
      rw [Submodule.mem_orthogonal] at hS_orth hq_orth_e0
      rw [inner_add_left, hS_orth x hx, hq_orth_e0 y hy, add_zero]
    rw [hbot, Submodule.mem_bot] at hmem_orth
    exact hq_ne hmem_orth
  exact ⟨hS_orth, hq_orth_e0, hq_ne, hlt, hnot_dense_S, hnot_dense_sup⟩

/-- The dropped subspace $Q'(v_0)$ from equation `eq:Q'` (`besz10v2.tex:233`), obtained from
$Q(v_0)$ by omitting the generator corresponding to $u_2 \ne v_0$. -/
def subspaceQ'_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ u₂ : ℝ) : Submodule ℂ ℓ² :=
  Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
    nevA a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ v₀ ∧ u ≠ u₂ ∧
    w = vecQ a b ha hind (u : ℂ) -
      nevC a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ)}

/-- Definitional unfolding of `subspaceQ'_at`. -/
lemma subspaceQ'_at_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ u₂ : ℝ) :
    subspaceQ'_at a b ha hind v₀ u₂ =
      Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
        nevA a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ v₀ ∧ u ≠ u₂ ∧
        w = vecQ a b ha hind (u : ℂ) -
          nevC a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ)} := by
  rfl

/-- `subspaceQ'_at` is contained in `{e₀}ᗮ`. -/
theorem subspaceQ'_at_le_orth_e0 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ u₂ : ℝ) :
    subspaceQ'_at a b ha hind v₀ u₂ ≤
      (Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)})ᗮ := by
  refine le_trans ?_ (subspaceQ_at_le_orth_e0 a b ha hind v₀)
  rw [subspaceQ'_at_def, subspaceQ_at_def]
  refine Submodule.span_mono ?_
  rintro w ⟨u, huA, huv, _, hw⟩
  exact ⟨u, huA, huv, hw⟩

/-- **Remark `thm:optimal1` for $Q'(v_0)$** (`besz10v2.tex:231-235`): for $u_2 \ne v_0$ with
$A(u_2, v_0) = 0$, the closure of $Q'(v_0)$ is strictly contained in $\{e_0\}^\perp$, and
$Q'(v_0)$ is not dense in $\{e_0\}^\perp$. -/
theorem not_dense_in_orth_subspaceQ'_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) {u₂ : ℝ}
    (hu₂ : nevA a b ha hind (u₂ : ℂ) (v₀ : ℂ) = 0) (hne : u₂ ≠ v₀) :
    (subspaceQ'_at a b ha hind v₀ u₂).topologicalClosure <
      (Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)})ᗮ ∧
    ¬ Dense ({x : (Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)})ᗮ |
      (x : ℓ²) ∈ subspaceQ'_at a b ha hind v₀ u₂}) := by
  let e₀ : ℓ² := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  let S : Submodule ℂ ℓ² := Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
    nevA a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ u₂ ∧
    w = vecQ a b ha hind (u : ℂ) -
      nevC a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ)}
  have hle_S : subspaceQ'_at a b ha hind v₀ u₂ ≤ S := by
    rw [subspaceQ'_at_def]
    refine Submodule.span_mono ?_
    rintro w ⟨u, huA, _, hu_ne, hw⟩
    exact ⟨u, huA, hu_ne, hw⟩
  have hS_lt : S.topologicalClosure < (Submodule.span ℂ {e₀})ᗮ :=
    (not_dense_in_orth_subspaceQ_at_drop a b ha hind v₀ hu₂ hne).2.2.2.1
  have hlt : (subspaceQ'_at a b ha hind v₀ u₂).topologicalClosure <
      (Submodule.span ℂ {e₀})ᗮ :=
    lt_of_le_of_lt (Submodule.topologicalClosure_mono hle_S) hS_lt
  refine ⟨hlt, fun hdense ↦ not_le_of_gt hlt ?_⟩
  intro y hy
  let y' : (Submodule.span ℂ {e₀})ᗮ := ⟨y, hy⟩
  obtain ⟨seq, hseq, htend⟩ := mem_closure_iff_seq_limit.mp (hdense y')
  have htend_val : Tendsto (fun n : ℕ ↦ (seq n : ℓ²)) atTop (𝓝 y) :=
    tendsto_subtype_rng.mp htend
  change y ∈ _root_.closure (subspaceQ'_at a b ha hind v₀ u₂ : Set ℓ²)
  exact mem_closure_iff_seq_limit.mpr ⟨fun n ↦ (seq n : ℓ²), hseq, htend_val⟩

/-! ### Non-Vacuity Witness: Explicit Indeterminate Jacobi Operator ($a_n = 2^n, b_n = 0$) -/

private lemma norm_orthoPoly_twoPow_le (n : ℕ) :
    ‖aeval Complex.I (orthoPoly (fun k ↦ (2 : ℝ) ^ k) (fun _ ↦ 0) n)‖ ≤
      2 * ((4 / 5 : ℝ) ^ n) := by
  let a : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
  let b : ℕ → ℝ := fun _ ↦ 0
  have hp1 : aeval Complex.I (orthoPoly a b 1) = Complex.I := by
    rw [orthoPoly_one]
    have ha0 : a 0 = 1 := by simp [a]
    have hb0 : b 0 = 0 := rfl
    simp only [ha0, inv_one, C_1, one_mul, hb0, C_0, sub_zero, aeval_X]
  have hp2 : aeval Complex.I (orthoPoly a b 2) = -1 := by
    rw [orthoPoly_add_two, orthoPoly_zero, map_mul, map_sub, map_mul, map_mul, map_sub, map_one,
      hp1]
    have ha0 : a 0 = 1 := by simp [a]
    have ha1 : a 1 = 2 := by simp [a]
    have hb1 : b 1 = 0 := rfl
    simp only [aeval_X, aeval_C, Complex.coe_algebraMap]
    rw [ha0, ha1, hb1]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    norm_num
  change ‖aeval Complex.I (orthoPoly a b n)‖ ≤ 2 * ((4 / 5 : ℝ) ^ n)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | k
    · simp only [orthoPoly_zero, map_one, norm_one, pow_zero, mul_one]
      norm_num
    · rw [hp1, Complex.norm_I]
      norm_num
    · rw [hp2, norm_neg, norm_one]
      norm_num
    · have hp3 : aeval Complex.I (orthoPoly a b 3) = -(3 / 4 : ℂ) * Complex.I := by
        rw [orthoPoly_add_two, map_mul, map_sub, map_mul, map_mul, map_sub, hp2, hp1]
        have ha1 : a 1 = 2 := by simp [a]
        have ha2 : a 2 = 4 := by dsimp only [a]; norm_num
        have hb2 : b 2 = 0 := rfl
        simp only [aeval_X, aeval_C, Complex.coe_algebraMap]
        rw [ha1, ha2, hb2]
        push_cast
        ring
      rw [hp3, norm_mul, norm_neg, Complex.norm_I, mul_one]
      have hn34 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by
        rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
      rw [hn34]
      norm_num
    · have ih2 : ‖aeval Complex.I (orthoPoly a b (k + 2))‖ ≤ 2 * ((4 / 5 : ℝ) ^ (k + 2)) :=
        ih (k + 2) (by omega)
      have ih3 : ‖aeval Complex.I (orthoPoly a b (k + 3))‖ ≤ 2 * ((4 / 5 : ℝ) ^ (k + 3)) :=
        ih (k + 3) (by omega)
      have hrec : aeval Complex.I (orthoPoly a b (k + 4)) =
          ((a (k + 3) : ℂ)⁻¹) *
            (Complex.I * aeval Complex.I (orthoPoly a b (k + 3)) -
              (a (k + 2) : ℂ) * aeval Complex.I (orthoPoly a b (k + 2))) := by
        rw [show k + 4 = (k + 2) + 2 by omega, orthoPoly_add_two]
        have hb3 : b (k + 3) = 0 := rfl
        simp only [map_mul, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap]
        rw [show k + 2 + 1 = k + 3 by omega, hb3]
        simp only [Complex.ofReal_inv, Complex.ofReal_zero, sub_zero]
      have ha2_pos : (0 : ℝ) ≤ a (k + 2) := by positivity
      have ha3_pos : (0 : ℝ) < a (k + 3) := by positivity
      have htri : ‖aeval Complex.I (orthoPoly a b (k + 4))‖ ≤
          (a (k + 3))⁻¹ *
            (‖aeval Complex.I (orthoPoly a b (k + 3))‖ +
              a (k + 2) * ‖aeval Complex.I (orthoPoly a b (k + 2))‖) := by
        rw [hrec, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha3_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ha3_pos.le)
        calc ‖Complex.I * aeval Complex.I (orthoPoly a b (k + 3)) -
                (a (k + 2) : ℂ) * aeval Complex.I (orthoPoly a b (k + 2))‖
            ≤ ‖Complex.I * aeval Complex.I (orthoPoly a b (k + 3))‖ +
                ‖(a (k + 2) : ℂ) * aeval Complex.I (orthoPoly a b (k + 2))‖ := norm_sub_le _ _
          _ = ‖aeval Complex.I (orthoPoly a b (k + 3))‖ +
                a (k + 2) * ‖aeval Complex.I (orthoPoly a b (k + 2))‖ := by
              rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg ha2_pos]
      have ha3_ge8 : (8 : ℝ) ≤ a (k + 3) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        dsimp only [a]
        rw [show k + 3 = 3 + k by omega, pow_add]
        nlinarith
      have hinv_le : (a (k + 3))⁻¹ ≤ 1 / 8 := by
        simpa only [one_div] using inv_anti₀ (by norm_num) ha3_ge8
      have hratio : (a (k + 3))⁻¹ * a (k + 2) = 1 / 2 := by
        dsimp only [a]
        rw [pow_succ]
        have hk2 : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
        field_simp [hk2]
      have hr45_pow2 : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (k + 2) := by positivity
      calc ‖aeval Complex.I (orthoPoly a b (k + 4))‖
          ≤ (a (k + 3))⁻¹ * ‖aeval Complex.I (orthoPoly a b (k + 3))‖ +
              ((a (k + 3))⁻¹ * a (k + 2)) * ‖aeval Complex.I (orthoPoly a b (k + 2))‖ := by
            linarith [htri]
        _ ≤ (1 / 8) * (2 * ((4 / 5 : ℝ) ^ (k + 3))) +
              (1 / 2) * (2 * ((4 / 5 : ℝ) ^ (k + 2))) := by
            rw [hratio]
            refine add_le_add ?_ ?_
            · exact mul_le_mul hinv_le ih3 (norm_nonneg _) (by norm_num)
            · exact mul_le_mul_of_nonneg_left ih2 (by norm_num)
        _ = (15 / 25 : ℝ) * (2 * ((4 / 5 : ℝ) ^ (k + 2))) := by
            rw [pow_succ]
            ring
        _ ≤ (16 / 25 : ℝ) * (2 * ((4 / 5 : ℝ) ^ (k + 2))) := by
            exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by norm_num) hr45_pow2)
        _ = 2 * ((4 / 5 : ℝ) ^ (k + 4)) := by
            rw [show k + 4 = (k + 2) + 2 by omega, pow_add]
            ring

/-- Concrete indeterminate Jacobi operator witness: $a_n = 2^n > 0$ and $b_n = 0$. -/
theorem isIndeterminate_twoPow :
    IsIndeterminate (fun n ↦ (2 : ℝ) ^ n) (fun _ ↦ 0) := by
  have ha : ∀ n, 0 < (2 : ℝ) ^ n := fun n ↦ by positivity
  have hsum : Summable (fun n : ℕ ↦
      ‖aeval Complex.I (orthoPoly (fun k ↦ (2 : ℝ) ^ k) (fun _ ↦ 0) n)‖ ^ 2) := by
    have hgeom : Summable (fun n : ℕ ↦ (4 : ℝ) * ((16 / 25 : ℝ) ^ n)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hgeom
    calc ‖aeval Complex.I (orthoPoly (fun k ↦ (2 : ℝ) ^ k) (fun _ ↦ 0) n)‖ ^ 2
        ≤ (2 * ((4 / 5 : ℝ) ^ n)) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_orthoPoly_twoPow_le n) 2
      _ = 4 * ((16 / 25 : ℝ) ^ n) := by
          rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
          norm_num
  have hpI : Memℓp (fun n ↦
      aeval Complex.I (orthoPoly (fun k ↦ (2 : ℝ) ^ k) (fun _ ↦ 0) n)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum
  exact isIndeterminate_of_memℓp_orthoPoly_I ha hpI

/-- Non-vacuity witness: indeterminate Jacobi parameters $(a, b)$ exist. -/
theorem exists_isIndeterminate :
    ∃ (a b : ℕ → ℝ), (∀ n, 0 < a n) ∧ IsIndeterminate a b :=
  ⟨fun n ↦ (2 : ℝ) ^ n, fun _ ↦ 0, fun _ ↦ by positivity, isIndeterminate_twoPow⟩

/-- Non-vacuity witness showing the standing hypotheses are inhabited and
$Q(v_0) \le \{e_0\}^\perp \subsetneq \ell^2$ (`besz10v2.tex:183`). -/
theorem exists_nonDense_subspaceQ_at :
    ∃ (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ : ℝ),
      ¬ Dense (subspaceQ_at a b ha hind v₀ : Set ℓ²) :=
  ⟨fun n ↦ (2 : ℝ) ^ n, fun _ ↦ 0, fun _ ↦ by positivity, isIndeterminate_twoPow, 0,
    not_dense_subspaceQ_at _ _ _ isIndeterminate_twoPow 0⟩

/-- Non-vacuity witness for Theorem `thm:concrete` (ii) (`besz10v2.tex:221`): $Q(v_0)$ is dense
in $\{e_0\}^\perp$. -/
theorem exists_dense_subspaceQ_at_in_orth_e0 :
    ∃ (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ : ℝ),
      Dense ({x : (Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)})ᗮ |
        (x : ℓ²) ∈ subspaceQ_at a b ha hind v₀}) :=
  ⟨fun n ↦ (2 : ℝ) ^ n, fun _ ↦ 0, fun _ ↦ by positivity, isIndeterminate_twoPow, 0,
    dense_subspaceQ_at_in_orth_e0 _ _ _ isIndeterminate_twoPow 0⟩

/-- Non-vacuity witness for Theorem `thm:concrete` (i) (`besz10v2.tex:221`): $P(v_0)$ is dense in
$\ell^2$. -/
theorem exists_dense_subspaceP_at :
    ∃ (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ : ℝ),
      Dense (subspaceP_at a b ha hind v₀ : Set ℓ²) :=
  ⟨fun n ↦ (2 : ℝ) ^ n, fun _ ↦ 0, fun _ ↦ by positivity, isIndeterminate_twoPow, 0,
    dense_subspaceP_at _ _ _ isIndeterminate_twoPow 0⟩

end Papers.arxiv_2510_04690

end
