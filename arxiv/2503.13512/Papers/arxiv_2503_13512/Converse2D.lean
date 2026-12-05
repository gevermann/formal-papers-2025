module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Schicho, Ayush Kumar Tewari, Audie
   Warren, "Positivity sets of hinge functions", arXiv:2503.13512 (v1),
   https://arxiv.org/abs/2503.13512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13512.Defs
public import Papers.arxiv_2503_13512.LocalGradient
public import Papers.arxiv_2503_13512.SectorFan
public import Papers.arxiv_2503_13512.Classification

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sufficiency and Full 2D Cone Characterization for Positivity Sets of Hinge Functions

This module proves the sufficiency direction of the two-dimensional cone characterization and
combines it with the necessity direction
(`IsPositivitySet.span_symBoundary_inter_convexHull_eq_empty`) to establish the full
characterization of polytopal cones in $\mathbb{R}^2$ that arise as positivity sets of hinge
functions, formalized under standard Lean axioms.

## Main declarations

* `exists_halfPlane_avoiding_frontier_of_symBoundary_subset_zero`: when the symmetric boundary
  $G_C$ of a polytopal cone $C \subseteq \mathbb{R}^2$ satisfies $G_C \subseteq \{0\}$ and
  $0 \notin \mathrm{conv}(R_C)$, there exists a nonzero normal vector $e$ whose open half-plane
  contains $R_C$ and whose bounding rays $\pm \mathrm{perpLeft}(e)$ avoid $\partial C$.
* `exists_halfPlane_of_span_symBoundary_inter_convexHull_eq_empty`: unified choice of auxiliary
  half-plane normal $e_{\mathrm{aux}}$ and linear skip-connection vector $e_{\mathrm{lin}}$ across
  the three cases $\dim \langle G_C \rangle \in \{2, 1, 0\}$.
* `exists_hinge_positivitySet_eq_of_span_symBoundary_inter_convexHull_eq_empty`: sector
  subdivision, bisection, piecewise-linear interpolation, and symmetric extension constructing a
  hinge function $f(x) = s(x) + \langle e_{\mathrm{lin}}, x \rangle$ with positivity set $C$.
* `isPositivitySet_iff_span_symBoundary_inter_convexHull_eq_empty`: full characterization of
  2D polytopal cones that are positivity sets of hinge functions.
* `isPositivitySet_of_symm_isPolytopalCone`: every centrally symmetric polytopal cone in
  $\mathbb{R}^2$ has empty asymmetric part and is therefore a positivity set.
* `not_forall_abs_inner_eq_neg_inner`: counterexample to the Case 2 sign slip in §5.2.2.

## Source correspondence

Read against `hinges.tex` (`arXiv:2503.13512v1`):

* `\label{eg:n_fan}` (§4, lines 287–288): `isPositivitySet_of_symm_isPolytopalCone`.
* `\label{lem:boundaryGempty}` (§5.4.2, lines 478–486):
  `exists_halfPlane_avoiding_frontier_of_symBoundary_subset_zero`.
* §5.2.1 (lines 324–339): `exists_halfPlane_of_span_symBoundary_inter_convexHull_eq_empty`.
* §5.2.2 (line 349): `not_forall_abs_inner_eq_neg_inner`.
* §5.2.2–§5.5 & Proposition (line 296):
  `exists_hinge_positivitySet_eq_of_span_symBoundary_inter_convexHull_eq_empty`.
* `\label{thm:main}` (§2.1, lines 126–129):
  `isPositivitySet_iff_span_symBoundary_inter_convexHull_eq_empty`.

## Formalization Notes

* In `hinges.tex` (`arXiv:2503.13512v1`, §5.2.2, line 349), Case 2
  writes $s(\boldsymbol{p}) \le |\boldsymbol{e} \cdot \boldsymbol{p}| = -\boldsymbol{e} \cdot
  \boldsymbol{p}$ for points $\boldsymbol{p}$ in the half-plane $\pi$ ($\boldsymbol{e} \cdot
  \boldsymbol{p} \ge 0$). The equality $|\boldsymbol{e} \cdot \boldsymbol{p}| = -\boldsymbol{e}
  \cdot \boldsymbol{p}$ fails whenever $\boldsymbol{e} \cdot \boldsymbol{p} > 0$ (for example
  $e = p = (1, 0)$); the intended inequality is $s(\boldsymbol{p}) \le -|\boldsymbol{e} \cdot
  \boldsymbol{p}| = -\boldsymbol{e} \cdot \boldsymbol{p}$. The counterexample
  `not_forall_abs_inner_eq_neg_inner` is proved below, and the formalization uses the signed
  conditions directly.
-/

public section

open Set
open scoped Topology

namespace Papers.arxiv_2503_13512

section ConeTopology2D

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private theorem zero_mem_frontier_of_isPolytopalCone {C : Set Vec2}
    (hC : IsPolytopalCone C) (hne : C ≠ ∅) (huniv : C ≠ Set.univ) :
    (0 : Vec2) ∈ frontier C := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    let seq : ℕ → Vec2 := fun n => (1 / ((n : ℝ) + 1)) • x
    have hmem : ∀ n : ℕ, seq n ∈ C := fun n => hC.isCone.smul hx (by positivity)
    have htend : Filter.Tendsto seq Filter.atTop (𝓝 (0 : Vec2)) := by
      simpa [seq] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)
  · rw [hC.isOpen.interior_eq]
    exact hC.notMem_zero huniv

private theorem connected_subset_or_disjoint_of_disjoint_frontier {C S : Set Vec2}
    (hC_open : IsOpen C) (hS_conn : IsConnected S) (hdisj : Disjoint S (frontier C)) :
    S ⊆ C ∨ Disjoint S C := by
  have hsub : S ⊆ C ∪ (closure C)ᶜ := by
    intro x hx
    by_cases hxcl : x ∈ closure C
    · by_cases hxC : x ∈ C
      · exact Or.inl hxC
      · exfalso
        have hxfr : x ∈ frontier C := ⟨hxcl, by rwa [hC_open.interior_eq]⟩
        exact Set.disjoint_left.mp hdisj hx hxfr
    · exact Or.inr hxcl
  have hdisj_open : Disjoint C (closure C)ᶜ :=
    Set.disjoint_left.mpr fun _ hxC hxnc => hxnc (subset_closure hxC)
  rcases hS_conn.isPreconnected.subset_or_subset hC_open isClosed_closure.isOpen_compl
    hdisj_open hsub with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (Set.disjoint_left.mpr fun x hxS hxC => h2 hxS (subset_closure hxC))

private theorem perpLeft_perpLeft (e : Vec2) : perpLeft (perpLeft e) = -e := by
  ext i
  fin_cases i <;> simp

private theorem norm_perpLeft (e : Vec2) : ‖perpLeft e‖ = ‖e‖ := by
  have hsq : ‖perpLeft e‖ ^ 2 = ‖e‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, perpLeft_apply_zero, perpLeft_apply_one]
    ring
  nlinarith [norm_nonneg (perpLeft e), norm_nonneg e]

private theorem perpLeft_add (e₁ e₂ : Vec2) :
    perpLeft (e₁ + e₂) = perpLeft e₁ + perpLeft e₂ := by
  ext i
  fin_cases i
  · simp
  · simp; ring

private theorem perpLeft_smul (t : ℝ) (e : Vec2) :
    perpLeft (t • e) = t • perpLeft e := by
  ext i
  fin_cases i <;> simp

private theorem ortho_basis_expand_2d {e v : Vec2} (he : e ≠ 0) (hv : v ≠ 0)
    (hev : inner ℝ e v = 0) (x : Vec2) :
    x = (inner ℝ e x / ‖e‖ ^ 2) • e + (inner ℝ v x / ‖v‖ ^ 2) • v := by
  have he_norm : ‖e‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr he)).ne'
  have hv_norm : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
  have horth : e 0 * v 0 + e 1 * v 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm] using hev
  have he_sq : ‖e‖ ^ 2 = e 0 ^ 2 + e 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] <;>
    field_simp [he_norm, hv_norm] <;>
    rw [he_sq, hv_sq] <;>
    apply eq_of_sub_eq_zero
  · calc
      x 0 * (e 0 ^ 2 + e 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) -
          (e 0 * (x 0 * e 0 + x 1 * e 1) * (v 0 ^ 2 + v 1 ^ 2) +
            (e 0 ^ 2 + e 1 ^ 2) * v 0 * (x 0 * v 0 + x 1 * v 1)) =
        (e 0 * v 0 + e 1 * v 1) *
          (e 1 * v 1 * x 0 - e 0 * v 0 * x 0 - e 1 * v 0 * x 1 - e 0 * v 1 * x 1) := by ring
      _ = 0 := by rw [horth, zero_mul]
  · calc
      x 1 * (e 0 ^ 2 + e 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) -
          (e 1 * (x 0 * e 0 + x 1 * e 1) * (v 0 ^ 2 + v 1 ^ 2) +
            (e 0 ^ 2 + e 1 ^ 2) * v 1 * (x 0 * v 0 + x 1 * v 1)) =
        (e 0 * v 0 + e 1 * v 1) *
          (e 0 * v 0 * x 1 - e 1 * v 1 * x 1 - e 0 * v 1 * x 0 - e 1 * v 0 * x 0) := by ring
      _ = 0 := by rw [horth, zero_mul]

private theorem notMem_closure_neg_of_frontier_of_notMem_symBoundary {C : Set Vec2}
    (hC_open : IsOpen C) {e w : Vec2}
    (hR : asymSet C ⊆ {x | 0 < inner ℝ e x})
    (hw_in : 0 ≤ inner ℝ e w) (hw_fr : w ∈ frontier C) (hw_notG : w ∉ symBoundary C) :
    -w ∉ closure C := by
  intro hnw_cl
  have hw_notC : w ∉ C := by
    have h := hw_fr.2
    rwa [hC_open.interior_eq] at h
  have hnw_notC : -w ∉ C := by
    intro hnw_C
    have hpos : 0 < inner ℝ e (-w) :=
      hR ((mem_asymSet_iff C (-w)).mpr ⟨hnw_C, by simpa using hw_notC⟩)
    rw [inner_neg_right] at hpos
    linarith
  have hnw_fr : -w ∈ frontier C := ⟨hnw_cl, by rwa [hC_open.interior_eq]⟩
  exact hw_notG ((mem_symBoundary_iff C w).mpr ⟨hw_fr, hnw_fr⟩)

end ConeTopology2D

section HalfPlaneSelection

private theorem exists_openHalfPlane_of_nonempty_asymSet {C : Set Vec2}
    (hC : IsPolytopalCone C) (huniv : C ≠ Set.univ)
    (hR_ne : (asymSet C).Nonempty)
    (h0 : (0 : Vec2) ∉ convexHull ℝ (asymSet C)) :
    ∃ e : Vec2, e ≠ 0 ∧ asymSet C ⊆ {x | 0 < inner ℝ e x} := by
  let K : Set Vec2 := convexHull ℝ (asymSet C)
  have hK_conv : Convex ℝ K := convex_convexHull ℝ (asymSet C)
  by_cases hint : (interior K).Nonempty
  · have h0_int : (0 : Vec2) ∉ interior K := fun h => h0 (interior_subset h)
    obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hK_conv.interior isOpen_interior h0_int
    simp only [map_zero] at hf
    have hcl : closure (interior K) = closure K :=
      hK_conv.closure_interior_eq_closure_of_nonempty_interior hint
    have hf_nonneg : ∀ b ∈ K, 0 ≤ f b := by
      intro b hb
      have hb_cl : b ∈ closure (interior K) := hcl ▸ subset_closure hb
      have hclosed : IsClosed {x : Vec2 | 0 ≤ f x} := isClosed_le continuous_const f.continuous
      exact hclosed.closure_subset_iff.mpr (fun y hy => (hf y hy).le) hb_cl
    let e₀ : Vec2 := (InnerProductSpace.toDual ℝ Vec2).symm f
    have he₀_inner : ∀ x : Vec2, inner ℝ e₀ x = f x :=
      fun x => InnerProductSpace.toDual_symm_apply
    have he₀_ne : e₀ ≠ 0 := by
      obtain ⟨z, hz⟩ := hint
      intro hzero
      have hz_pos := hf z hz
      rw [← he₀_inner, hzero, inner_zero_left] at hz_pos
      exact lt_irrefl 0 hz_pos
    by_cases hall_pos : ∀ x ∈ asymSet C, 0 < inner ℝ e₀ x
    · exact ⟨e₀, he₀_ne, hall_pos⟩
    · push Not at hall_pos
      obtain ⟨v, hvR, hv_le⟩ := hall_pos
      have hv0 : inner ℝ e₀ v = 0 :=
        le_antisymm hv_le (by rw [he₀_inner]; exact hf_nonneg v (subset_convexHull ℝ _ hvR))
      have hvC : v ∈ C := ((mem_asymSet_iff C v).mp hvR).1
      have hv_ne : v ≠ 0 := fun hzero => hC.notMem_zero huniv (hzero ▸ hvC)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hC.isOpen v hvC
      have he₀_norm : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀_ne
      have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let M : ℝ := 2 * ‖v‖ ^ 2 / (r * ‖e₀‖) + 1
      have hM_pos : 0 < M := by positivity
      have hbound : ∀ x ∈ asymSet C, 0 < inner ℝ e₀ x → -M * inner ℝ e₀ x ≤ inner ℝ v x := by
        intro x hxR hx_pos
        by_contra hlt
        push Not at hlt
        have hvx_neg : inner ℝ v x < 0 := by nlinarith
        let t : ℝ := ‖v‖ ^ 2 / (-inner ℝ v x)
        have ht_pos : 0 < t := div_pos (sq_pos_of_pos hv_norm) (neg_pos.mpr hvx_neg)
        have htxR : t • x ∈ asymSet C := (hC.isCone.isCone_asymSet).smul hxR ht_pos
        have hv_tx : inner ℝ v (t • x) = -‖v‖ ^ 2 := by
          rw [inner_smul_right]; dsimp [t]
          rw [div_neg, neg_mul, div_mul_cancel₀ _ hvx_neg.ne]
        have he_tx : inner ℝ e₀ (t • x) < ‖v‖ ^ 2 / M := by
          rw [inner_smul_right]; dsimp [t]
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (neg_pos.mpr hvx_neg) hM_pos]
          nlinarith [sq_pos_of_pos hv_norm]
        have hdiff : -(t • x) - v = (-(inner ℝ e₀ (t • x) / ‖e₀‖ ^ 2)) • e₀ := by
          have hexp := ortho_basis_expand_2d he₀_ne hv_ne hv0 (t • x)
          rw [hv_tx, neg_div, div_self (sq_pos_of_pos hv_norm).ne'] at hexp
          calc
            -(t • x) - v = -((inner ℝ e₀ (t • x) / ‖e₀‖ ^ 2) • e₀ + (-1 : ℝ) • v) - v := by
              rw [← hexp]
            _ = (-(inner ℝ e₀ (t • x) / ‖e₀‖ ^ 2)) • e₀ := by
              rw [neg_add, neg_smul, neg_smul, neg_neg, one_smul]; abel
        have hball_mem : -(t • x) ∈ Metric.ball v r := by
          rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_pos (div_pos (by rw [inner_smul_right]; exact mul_pos ht_pos hx_pos)
              (sq_pos_of_pos he₀_norm))]
          have hdiv_eq : inner ℝ e₀ (t • x) / ‖e₀‖ ^ 2 * ‖e₀‖ = inner ℝ e₀ (t • x) / ‖e₀‖ := by
            field_simp [he₀_norm.ne']
          rw [hdiv_eq, div_lt_iff₀ he₀_norm]
          calc
            inner ℝ e₀ (t • x) < ‖v‖ ^ 2 / M := he_tx
            _ < r * ‖e₀‖ := by
              rw [div_lt_iff₀ hM_pos]
              dsimp [M]
              have hdiv_r : 2 * ‖v‖ ^ 2 / (r * ‖e₀‖) * (r * ‖e₀‖) = 2 * ‖v‖ ^ 2 :=
                div_mul_cancel₀ _ (mul_pos hr he₀_norm).ne'
              nlinarith [sq_pos_of_pos hv_norm, mul_pos hr he₀_norm]
        exact ((mem_asymSet_iff C _).mp htxR).2 (hball hball_mem)
      let e : Vec2 := e₀ + (1 / (M + 1)) • v
      have he_ne : e ≠ 0 := by
        intro hzero
        have hv_in : inner ℝ v e = 0 := by rw [hzero, inner_zero_right]
        have hv_e0 : inner ℝ v e₀ = 0 := by rw [real_inner_comm]; exact hv0
        rw [inner_add_right, inner_smul_right, hv_e0, zero_add,
          real_inner_self_eq_norm_sq] at hv_in
        have : 0 < 1 / (M + 1) * ‖v‖ ^ 2 := by positivity
        linarith
      refine ⟨e, he_ne, fun x hxR => show 0 < inner ℝ e x from ?_⟩
      have hx0 : 0 ≤ inner ℝ e₀ x := by
        rw [he₀_inner]; exact hf_nonneg x (subset_convexHull ℝ _ hxR)
      dsimp [e]
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      rcases hx0.eq_or_lt with hxeq0 | hx_pos
      · have hvx_pos : 0 < inner ℝ v x := by
          by_contra hle
          push Not at hle
          have hexp := ortho_basis_expand_2d he₀_ne hv_ne hv0 x
          rw [← hxeq0, zero_div, zero_smul, zero_add] at hexp
          have hxC : x ∈ C := ((mem_asymSet_iff C x).mp hxR).1
          rcases hle.eq_or_lt with hvx0 | hvx_neg
          · rw [hvx0, zero_div, zero_smul] at hexp
            exact hC.notMem_zero huniv (hexp ▸ hxC)
          · let c : ℝ := (-inner ℝ v x) / ‖v‖ ^ 2
            have hc_pos : 0 < c := div_pos (neg_pos.mpr hvx_neg) (sq_pos_of_pos hv_norm)
            have hneg_v : -v = c⁻¹ • x := by
              have h1 : x = (-c) • v := by
                convert hexp using 2; dsimp [c]; ring
              rw [h1, neg_smul, smul_neg, inv_smul_smul₀ hc_pos.ne']
            exact ((mem_asymSet_iff C v).mp hvR).2
              (hneg_v ▸ hC.isCone.smul hxC (inv_pos.mpr hc_pos))
        have : 0 < 1 / (M + 1) * inner ℝ v x := by positivity
        rw [← hxeq0, zero_add]
        exact this
      · have hb := hbound x hxR hx_pos
        have hM1 : 0 < M + 1 := by linarith
        have hinv : 0 < 1 / (M + 1) := div_pos zero_lt_one hM1
        have hmul := mul_le_mul_of_nonneg_left hb hinv.le
        have hid : inner ℝ e₀ x + 1 / (M + 1) * (-M * inner ℝ e₀ x) =
            (1 / (M + 1)) * inner ℝ e₀ x := by
          field_simp [hM1.ne']
          ring
        have hpos : 0 < 1 / (M + 1) * inner ℝ e₀ x := mul_pos hinv hx_pos
        linarith
  · have haff_ne : affineSpan ℝ K ≠ ⊤ :=
      (hK_conv.interior_nonempty_iff_affineSpan_eq_top).not.mp hint
    obtain ⟨v, hvR⟩ := hR_ne
    have hvC : v ∈ C := ((mem_asymSet_iff C v).mp hvR).1
    have hv_ne : v ≠ 0 := fun hzero => hC.notMem_zero huniv (hzero ▸ hvC)
    have hvK : v ∈ K := subset_convexHull ℝ _ hvR
    have h2vK : (2 : ℝ) • v ∈ K :=
      subset_convexHull ℝ _ ((hC.isCone.isCone_asymSet).smul hvR two_pos)
    have h0_aff : (0 : Vec2) ∈ affineSpan ℝ K := by
      have hv_dir : v ∈ (affineSpan ℝ K).direction := by
        simpa [two_smul, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ K h2vK) (subset_affineSpan ℝ K hvK)
      have hneg_dir : (-v) ∈ (affineSpan ℝ K).direction :=
        (affineSpan ℝ K).direction.neg_mem hv_dir
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hneg_dir
        (subset_affineSpan ℝ K hvK)
    have hdir_eq : ∀ x : Vec2, x ∈ (affineSpan ℝ K).direction ↔ x ∈ affineSpan ℝ K := fun x => by
      have h := AffineSubspace.vadd_mem_iff_mem_direction x h0_aff
      simpa using h.symm
    have hfin_lt : Module.finrank ℝ (affineSpan ℝ K).direction < 2 := by
      by_contra hge
      have hle := Submodule.finrank_le (affineSpan ℝ K).direction
      have hdim : Module.finrank ℝ Vec2 = 2 := by simp
      have hle2 : Module.finrank ℝ (affineSpan ℝ K).direction ≤ 2 := hle.trans hdim.le
      have heq2 : Module.finrank ℝ (affineSpan ℝ K).direction = Module.finrank ℝ Vec2 :=
        (le_antisymm hle2 (not_lt.mp hge)).trans hdim.symm
      have hdir_top : (affineSpan ℝ K).direction = ⊤ := Submodule.eq_top_of_finrank_eq heq2
      apply haff_ne
      rw [eq_top_iff]; intro x _
      rw [← hdir_eq, hdir_top]; trivial
    have hv_dir : v ∈ (affineSpan ℝ K).direction :=
      (hdir_eq v).mpr (subset_affineSpan ℝ K hvK)
    have hspan_le : Submodule.span ℝ ({v} : Set Vec2) ≤ (affineSpan ℝ K).direction :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_dir)
    have hspan_fin : Module.finrank ℝ (Submodule.span ℝ ({v} : Set Vec2)) = 1 :=
      finrank_span_singleton hv_ne
    have hdir_fin : Module.finrank ℝ (affineSpan ℝ K).direction = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp hfin_lt) (hspan_fin ▸ Submodule.finrank_mono hspan_le)
    have hspan_eq : Submodule.span ℝ ({v} : Set Vec2) = (affineSpan ℝ K).direction :=
      Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_fin.trans hdir_fin.symm)
    refine ⟨v, hv_ne, fun x hxR => show 0 < inner ℝ v x from ?_⟩
    have hx_span : x ∈ Submodule.span ℝ ({v} : Set Vec2) :=
      hspan_eq ▸ (hdir_eq x).mpr (subset_affineSpan ℝ K (subset_convexHull ℝ _ hxR))
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · exfalso
      have hneg_v : -v = (-t)⁻¹ • (t • v) := by
        have hcoeff : (-t)⁻¹ * t = -1 := by
          rw [inv_neg, neg_mul, inv_mul_cancel₀ ht_neg.ne]
        rw [smul_smul, hcoeff, neg_one_smul]
      exact ((mem_asymSet_iff C v).mp hvR).2
        (hneg_v ▸ hC.isCone.smul ((mem_asymSet_iff C _).mp hxR).1
          (inv_pos.mpr (neg_pos.mpr ht_neg)))
    · exfalso; rw [zero_smul] at hxR
      exact hC.notMem_zero huniv ((mem_asymSet_iff C 0).mp hxR).1
    · rw [inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_pos ht_pos (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))

/-- When the symmetric boundary $G_C$ of a polytopal cone $C \subseteq \mathbb{R}^2$
satisfies $G_C \subseteq \{0\}$ and $0 \notin \mathrm{conv}(R_C)$, there exists a nonzero normal
vector $e$ whose open half-plane $\{x \mid 0 < \langle e, x \rangle\}$ contains $R_C$ and whose
bounding rays $\pm \mathrm{perpLeft}(e)$ avoid $\partial C$. -/
theorem exists_halfPlane_avoiding_frontier_of_symBoundary_subset_zero
    {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsPolytopalCone C)
    (hG : symBoundary C ⊆ {0})
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ convexHull ℝ (asymSet C)) :
    ∃ e : EuclideanSpace ℝ (Fin 2),
      e ≠ 0 ∧ asymSet C ⊆ {x | 0 < inner ℝ e x} ∧
        perpLeft e ∉ frontier C ∧ -perpLeft e ∉ frontier C := by
  by_cases hR_empty : asymSet C = ∅
  · let e : Vec2 := WithLp.toLp 2 ![1, 0]
    have he_ne : e ≠ 0 := by
      intro h; have h1 : e 0 = 1 := rfl; rw [h, PiLp.zero_apply] at h1; exact zero_ne_one h1
    have hC_symm : ∀ x : Vec2, x ∈ C ↔ -x ∈ C := by
      intro x
      constructor
      · intro hx; by_contra hnx
        have : x ∈ asymSet C := (mem_asymSet_iff C x).mpr ⟨hx, hnx⟩
        rw [hR_empty] at this; exact this
      · intro hnx; by_contra hx
        have : -x ∈ asymSet C := (mem_asymSet_iff C (-x)).mpr ⟨hnx, by simpa using hx⟩
        rw [hR_empty] at this; exact this
    have hfr_symm : frontier C ⊆ symBoundary C := by
      intro x hx
      refine (mem_symBoundary_iff C x).mpr ⟨hx, ?_⟩
      have hneg_eq : Neg.neg '' C = C := by
        ext y; simp only [Set.mem_image]
        exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ (hC_symm z).mp hz,
          fun hy => ⟨-y, (hC_symm y).mp hy, neg_neg y⟩⟩
      have hfr_neg : Neg.neg '' frontier C = frontier (Neg.neg '' C) :=
        (Homeomorph.neg Vec2).image_frontier C
      rw [hneg_eq] at hfr_neg
      have hmem : -x ∈ Neg.neg '' frontier C := ⟨x, hx, rfl⟩
      rwa [hfr_neg] at hmem
    refine ⟨e, he_ne, by simp [hR_empty], ?_, ?_⟩
    · intro hfr
      have h0eq : perpLeft e = 0 := hG (hfr_symm hfr)
      exact perpLeft_ne_zero he_ne h0eq
    · intro hfr
      have h0eq : -perpLeft e = 0 := hG (hfr_symm hfr)
      exact neg_ne_zero.mpr (perpLeft_ne_zero he_ne) h0eq
  · have huniv : C ≠ Set.univ := fun h => hR_empty (by simp [h])
    obtain ⟨e₀', he₀', hR₀'⟩ :=
      exists_openHalfPlane_of_nonempty_asymSet hC huniv
        (Set.nonempty_iff_ne_empty.mpr hR_empty) h0
    obtain ⟨e₀, he₀_norm1, he₀_ne, hR₀⟩ :
        ∃ e₀ : Vec2, ‖e₀‖ = 1 ∧ e₀ ≠ 0 ∧ asymSet C ⊆ {x | 0 < inner ℝ e₀ x} := by
      let u₀ : Vec2 := ‖e₀'‖⁻¹ • e₀'
      have hu₀_norm1 : ‖u₀‖ = 1 := by
        dsimp [u₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg e₀')),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀')]
      refine ⟨u₀, hu₀_norm1, norm_ne_zero_iff.mp (by rw [hu₀_norm1]; exact one_ne_zero),
        fun x hx => show 0 < inner ℝ u₀ x from ?_⟩
      dsimp [u₀]; rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr he₀')) (hR₀' hx)
    by_cases hgood : perpLeft e₀ ∉ frontier C ∧ -perpLeft e₀ ∉ frontier C
    · exact ⟨e₀, he₀_ne, hR₀, hgood.1, hgood.2⟩
    · classical
      let b : Vec2 := if perpLeft e₀ ∈ frontier C then perpLeft e₀ else -perpLeft e₀
      have hb_fr : b ∈ frontier C := by
        dsimp [b]; split_ifs with h1
        · exact h1
        · exact not_and_or.mp hgood |>.resolve_left (not_not.mpr h1) |> not_not.mp
      have hb_norm1 : ‖b‖ = 1 := by
        dsimp [b]; split_ifs <;> simp [norm_perpLeft, he₀_norm1]
      have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb_norm1]; exact one_ne_zero)
      have heb0 : inner ℝ e₀ b = 0 := by
        dsimp [b]; split_ifs
        · exact inner_perpLeft_right e₀
        · rw [inner_neg_right, inner_perpLeft_right, neg_zero]
      have hnb_notCl : -b ∉ closure C :=
        notMem_closure_neg_of_frontier_of_notMem_symBoundary hC.isOpen hR₀ (by linarith) hb_fr
          (fun hbG => hb_ne (hG hbG))
      obtain ⟨δ₁, hδ₁, hball_nb⟩ :=
        Metric.isOpen_iff.mp isClosed_closure.isOpen_compl (-b) hnb_notCl
      let δ : ℝ := min δ₁ 1
      have hδ : 0 < δ := lt_min hδ₁ zero_lt_one
      let K_comp : Set Vec2 :=
        (closure (asymSet C) ∩ Metric.sphere 0 1) \ (Metric.ball b δ ∪ Metric.ball (-b) δ)
      have hK_compact : IsCompact K_comp :=
        ((isCompact_sphere (0 : Vec2) 1).inter_left isClosed_closure).diff
          (Metric.isOpen_ball.union Metric.isOpen_ball)
      have hK_pos : ∀ x ∈ K_comp, 0 < inner ℝ e₀ x := by
        intro x hx
        have hx_nonneg : 0 ≤ inner ℝ e₀ x := by
          have hcl : IsClosed {y : Vec2 | 0 ≤ inner ℝ e₀ y} :=
            isClosed_le continuous_const (continuous_const.inner continuous_id)
          exact hcl.closure_subset_iff.mpr
            (fun y hy => show 0 ≤ inner ℝ e₀ y from (hR₀ hy : 0 < inner ℝ e₀ y).le) hx.1.1
        rcases hx_nonneg.eq_or_lt with heq0 | hpos
        · exfalso
          have hx_norm1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx.1.2
          have hexp := ortho_basis_expand_2d he₀_ne hb_ne heb0 x
          rw [← heq0, zero_div, zero_smul, zero_add, hb_norm1, one_pow, div_one] at hexp
          have h1 : ‖inner ℝ b x • b‖ = 1 := by rw [← hexp, hx_norm1]
          rw [norm_smul, hb_norm1, mul_one, Real.norm_eq_abs] at h1
          have hcases : inner ℝ b x = 1 ∨ inner ℝ b x = -1 := (abs_eq zero_le_one).mp h1
          rcases hcases with h1 | hm1
          · rw [h1, one_smul] at hexp
            exact hx.2 (Or.inl (hexp ▸ Metric.mem_ball_self hδ))
          · rw [hm1, neg_one_smul] at hexp
            exact hx.2 (Or.inr (hexp ▸ Metric.mem_ball_self hδ))
        · exact hpos
      have hcont : ContinuousOn (fun y : Vec2 => inner ℝ e₀ y) K_comp :=
        Continuous.continuousOn
          ((continuous_const : Continuous fun _ : Vec2 => e₀).inner continuous_id)
      let m_pos : ℝ :=
        if hKne : K_comp.Nonempty then
          inner ℝ e₀ (Classical.choose (hK_compact.exists_isMinOn hKne hcont))
        else 1
      have hm_pos : 0 < m_pos := by
        dsimp [m_pos]; split_ifs with hKne
        · exact hK_pos _ (Classical.choose_spec (hK_compact.exists_isMinOn hKne hcont)).1
        · exact zero_lt_one
      have hm_le : ∀ x ∈ K_comp, m_pos ≤ inner ℝ e₀ x := by
        intro x hx
        dsimp [m_pos]; split_ifs with hKne
        · exact (Classical.choose_spec (hK_compact.exists_isMinOn hKne hcont)).2 hx
        · exact absurd ⟨x, hx⟩ hKne
      let T_max : ℝ := min (m_pos / 2) (1 / 2)
      have hT_max : 0 < T_max := lt_min (half_pos hm_pos) (by norm_num)
      have ht_halfplane : ∀ t ∈ Set.Ioc (0 : ℝ) T_max,
          asymSet C ⊆ {x | 0 < inner ℝ (e₀ + t • b) x} := by
        intro t ht x hxR
        have hxC : x ∈ C := ((mem_asymSet_iff C x).mp hxR).1
        have hx_ne : x ≠ 0 := fun hzero => hC.notMem_zero huniv (hzero ▸ hxC)
        have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
        let u : Vec2 := ‖x‖⁻¹ • x
        have hu_norm1 : ‖u‖ = 1 := by
          dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_norm.le),
            inv_mul_cancel₀ hx_norm.ne']
        have huR : u ∈ asymSet C := (hC.isCone.isCone_asymSet).smul hxR (inv_pos.mpr hx_norm)
        have huC : u ∈ C := ((mem_asymSet_iff C u).mp huR).1
        have hu_not_nb : u ∉ Metric.ball (-b) δ := by
          intro hub
          have hub1 : u ∈ Metric.ball (-b) δ₁ := Metric.ball_subset_ball (min_le_left _ _) hub
          exact hball_nb hub1 (subset_closure huC)
        have hu_pos : 0 < inner ℝ (e₀ + t • b) u := by
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
          by_cases hub : u ∈ Metric.ball b δ
          · rw [Metric.mem_ball, dist_eq_norm] at hub
            have hdist_lt1 : ‖u - b‖ < 1 := lt_of_lt_of_le hub (min_le_right _ _)
            have hnsq : ‖u - b‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u b + ‖b‖ ^ 2 :=
              norm_sub_sq_real u b
            have hbu_pos : 0 < inner ℝ b u := by
              rw [real_inner_comm]
              nlinarith [norm_nonneg (u - b)]
            have he₀u : 0 < inner ℝ e₀ u := hR₀ huR
            linarith [mul_pos ht.1 hbu_pos]
          · have huK : u ∈ K_comp :=
              ⟨⟨subset_closure huR, by simpa [Metric.mem_sphere] using hu_norm1⟩,
                fun hmem => hmem.elim hub hu_not_nb⟩
            have hbu_abs : |inner ℝ b u| ≤ 1 := by
              have hcs := abs_real_inner_le_norm b u
              rwa [hb_norm1, hu_norm1, mul_one] at hcs
            have hbu_ge : -1 ≤ inner ℝ b u := (abs_le.mp hbu_abs).1
            have ht_le1 : t ≤ m_pos / 2 := le_trans ht.2 (min_le_left _ _)
            have hmu := hm_le u huK
            nlinarith [hmu, ht.1, hbu_ge, ht_le1, hm_pos]
        have hscale : x = ‖x‖ • u := by
          dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hx_norm.ne', one_smul]
        change 0 < inner ℝ (e₀ + t • b) x
        rw [hscale, inner_smul_right]
        exact mul_pos hx_norm hu_pos
      obtain ⟨k, L, hLne, hLcov⟩ := hC.exists_finite_ker_cover_frontier huniv
      let v₁ : Vec2 := perpLeft e₀
      let v₂ : Vec2 := perpLeft b
      have hv₁_ne : v₁ ≠ 0 := perpLeft_ne_zero he₀_ne
      have hv₂_ne : v₂ ≠ 0 := perpLeft_ne_zero hb_ne
      have hperp_neg : ∀ y : Vec2, perpLeft (-y) = -perpLeft y := fun y => by
        rw [← neg_one_smul ℝ y, perpLeft_smul, neg_one_smul]
      have hv₁₂_orth : inner ℝ v₁ v₂ = 0 := by
        dsimp only [v₁, v₂, b]; split_ifs
        · rw [perpLeft_perpLeft, inner_neg_right, inner_perpLeft_left, neg_zero]
        · rw [hperp_neg, perpLeft_perpLeft, neg_neg, inner_perpLeft_left]
      let bad : Finset ℝ := Finset.univ.image fun i : Fin k => -(L i v₁) / (L i v₂)
      obtain ⟨t, ht_ioc, ht_not_bad⟩ :=
        ((Set.Ioc_infinite hT_max).sdiff bad.finite_toSet).nonempty
      let e : Vec2 := e₀ + t • b
      have he_ne : e ≠ 0 := by
        intro hzero
        have he0_in : inner ℝ e₀ e = 0 := by rw [hzero, inner_zero_right]
        change inner ℝ e₀ (e₀ + t • b) = 0 at he0_in
        rw [inner_add_right, inner_smul_right, heb0, mul_zero, add_zero,
          real_inner_self_eq_norm_sq, he₀_norm1] at he0_in
        norm_num at he0_in
      have hperp_eq : perpLeft e = v₁ + t • v₂ := by
        change perpLeft (e₀ + t • b) = perpLeft e₀ + t • perpLeft b
        rw [perpLeft_add, perpLeft_smul]
      have hnot_fr : perpLeft e ∉ frontier C ∧ -perpLeft e ∉ frontier C := by
        suffices hLall : ∀ i : Fin k, L i (perpLeft e) ≠ 0 by
          refine ⟨fun hfr => ?_, fun hfr => ?_⟩
          · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hLcov hfr)
            exact hLall i hi
          · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hLcov hfr)
            have hi0 : L i (-perpLeft e) = 0 := hi
            rw [map_neg, neg_eq_zero] at hi0
            exact hLall i hi0
        intro i hLi0
        rw [hperp_eq, map_add, map_smul, smul_eq_mul] at hLi0
        by_cases hLv₂ : L i v₂ = 0
        · rw [hLv₂, mul_zero, add_zero] at hLi0
          apply hLne i
          ext x
          rw [ortho_basis_expand_2d hv₁_ne hv₂_ne hv₁₂_orth x, map_add, map_smul, map_smul,
            hLi0, hLv₂, smul_zero, smul_zero, add_zero]
          rfl
        · apply ht_not_bad
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨i, Finset.mem_univ i, ?_⟩
          rw [div_eq_iff hLv₂]
          linarith
      exact ⟨e, he_ne, ht_halfplane t ht_ioc, hnot_fr.1, hnot_fr.2⟩

private theorem exists_halfPlane_aux {C : Set Vec2}
    (hC : IsPolytopalCone C)
    (hdisj : (Submodule.span ℝ (symBoundary C) : Set Vec2) ∩ convexHull ℝ (asymSet C) = ∅) :
    ∃ e_aux e_lin : Vec2,
      e_aux ≠ 0 ∧ asymSet C ⊆ {x | 0 < inner ℝ e_aux x} ∧
        (∀ g ∈ symBoundary C, inner ℝ e_lin g = 0) ∧
        ((e_lin = 0 ∧ asymSet C = ∅ ∧
            perpLeft e_aux ∈ frontier C ∧ -perpLeft e_aux ∈ frontier C) ∨
         (e_lin = e_aux ∧ perpLeft e_aux ∈ frontier C ∧ -perpLeft e_aux ∈ frontier C) ∨
         (e_lin = e_aux ∧ perpLeft e_aux ∉ frontier C ∧ -perpLeft e_aux ∉ frontier C)) := by
  let S_G : Submodule ℝ Vec2 := Submodule.span ℝ (symBoundary C)
  have h0_not_conv : (0 : Vec2) ∉ convexHull ℝ (asymSet C) := by
    intro h0c
    have h0_mem : (0 : Vec2) ∈ (S_G : Set Vec2) ∩ convexHull ℝ (asymSet C) :=
      ⟨S_G.zero_mem, h0c⟩
    rw [hdisj] at h0_mem
    exact h0_mem
  have hfin_le : Module.finrank ℝ S_G ≤ 2 := by simpa using Submodule.finrank_le S_G
  rcases Nat.lt_or_eq_of_le hfin_le with hlt2 | heq2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with hlt1 | heq1
    · have hfin0 : Module.finrank ℝ S_G = 0 := Nat.lt_one_iff.mp hlt1
      have hSG_bot : S_G = ⊥ := Submodule.finrank_eq_zero.mp hfin0
      have hG_sub : symBoundary C ⊆ {0} := by
        intro g hg
        have : g ∈ S_G := Submodule.subset_span hg
        rwa [hSG_bot, Submodule.mem_bot] at this
      obtain ⟨e, he_ne, hR_sub, hp1, hp2⟩ :=
        exists_halfPlane_avoiding_frontier_of_symBoundary_subset_zero hC hG_sub
          h0_not_conv
      exact ⟨e, e, he_ne, hR_sub, fun g hg => by rw [hG_sub hg, inner_zero_right],
        Or.inr (Or.inr ⟨rfl, hp1, hp2⟩)⟩
    · have hex_g : ∃ g ∈ symBoundary C, g ≠ 0 := by
        by_contra hall
        push Not at hall
        have hSG_bot : S_G = ⊥ := Submodule.span_eq_bot.mpr hall
        have hfin0 : Module.finrank ℝ S_G = 0 := by rw [hSG_bot]; exact finrank_bot ℝ Vec2
        omega
      obtain ⟨g, hgG, hg_ne⟩ := hex_g
      have hspan_le : Submodule.span ℝ ({g} : Set Vec2) ≤ S_G :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hgG))
      have hspan_fin : Module.finrank ℝ (Submodule.span ℝ ({g} : Set Vec2)) = 1 :=
        finrank_span_singleton hg_ne
      have hspan_eq : Submodule.span ℝ ({g} : Set Vec2) = S_G :=
        Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_fin.trans heq1.symm)
      let e₀ : Vec2 := perpLeft g
      have he₀_ne : e₀ ≠ 0 := perpLeft_ne_zero hg_ne
      have he₀_g : inner ℝ e₀ g = 0 := inner_perpLeft_left g
      have hG_orth : ∀ y ∈ symBoundary C, inner ℝ e₀ y = 0 := by
        intro y hy
        have hy_span : y ∈ Submodule.span ℝ ({g} : Set Vec2) :=
          hspan_eq ▸ Submodule.subset_span hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy_span
        rw [inner_smul_right, he₀_g, mul_zero]
      have hinner0_mem : ∀ x : Vec2, inner ℝ e₀ x = 0 → x ∈ S_G := by
        intro x hx0
        rw [← hspan_eq, Submodule.mem_span_singleton]
        refine ⟨inner ℝ g x / ‖g‖ ^ 2, ?_⟩
        have hexp := ortho_basis_expand_2d he₀_ne hg_ne he₀_g x
        rw [hx0, zero_div, zero_smul, zero_add] at hexp
        exact hexp.symm
      have hR_ne0 : ∀ x ∈ asymSet C, inner ℝ e₀ x ≠ 0 := by
        intro x hxR hx0
        have hmem : x ∈ (S_G : Set Vec2) ∩ convexHull ℝ (asymSet C) :=
          ⟨hinner0_mem x hx0, subset_convexHull ℝ _ hxR⟩
        rw [hdisj] at hmem
        exact hmem
      have hsame_sign : (∀ x ∈ asymSet C, 0 < inner ℝ e₀ x) ∨
          (∀ x ∈ asymSet C, inner ℝ e₀ x < 0) := by
        by_contra hboth
        rw [not_or] at hboth
        obtain ⟨h1, h2⟩ := hboth
        push Not at h1 h2
        obtain ⟨x₁, hx₁R, hx₁_le⟩ := h1
        obtain ⟨x₂, hx₂R, hx₂_ge⟩ := h2
        have hx₁_neg : inner ℝ e₀ x₁ < 0 := lt_of_le_of_ne hx₁_le (hR_ne0 x₁ hx₁R)
        have hx₂_pos : 0 < inner ℝ e₀ x₂ := lt_of_le_of_ne hx₂_ge (hR_ne0 x₂ hx₂R).symm
        let d : ℝ := inner ℝ e₀ x₂ - inner ℝ e₀ x₁
        have hd_pos : 0 < d := by linarith
        have hd_ne : inner ℝ e₀ x₂ - inner ℝ e₀ x₁ ≠ 0 := hd_pos.ne'
        let a : ℝ := inner ℝ e₀ x₂ / d
        let b : ℝ := (-inner ℝ e₀ x₁) / d
        have ha_pos : 0 < a := div_pos hx₂_pos hd_pos
        have hb_pos : 0 < b := div_pos (neg_pos.mpr hx₁_neg) hd_pos
        have hab1 : a + b = 1 := by
          dsimp [a, b, d]
          rw [← add_div, div_eq_one_iff_eq hd_ne]
          ring
        let y : Vec2 := a • x₁ + b • x₂
        have hy_conv : y ∈ convexHull ℝ (asymSet C) :=
          convex_convexHull ℝ (asymSet C) (subset_convexHull ℝ _ hx₁R)
            (subset_convexHull ℝ _ hx₂R) ha_pos.le hb_pos.le hab1
        have hy_inner0 : inner ℝ e₀ y = 0 := by
          dsimp [y, a, b, d]
          rw [inner_add_right, inner_smul_right, inner_smul_right, div_mul_eq_mul_div,
            div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]
          left; ring
        have hmem : y ∈ (S_G : Set Vec2) ∩ convexHull ℝ (asymSet C) :=
          ⟨hinner0_mem y hy_inner0, hy_conv⟩
        rw [hdisj] at hmem
        exact hmem
      have hg_pair := (mem_symBoundary_iff C g).mp hgG
      rcases hsame_sign with hpos | hneg
      · refine ⟨e₀, e₀, he₀_ne, hpos, hG_orth, Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)⟩
        · dsimp [e₀]; rw [perpLeft_perpLeft]; exact hg_pair.2
        · dsimp [e₀]; rw [perpLeft_perpLeft, neg_neg]; exact hg_pair.1
      · refine ⟨-e₀, -e₀, neg_ne_zero.mpr he₀_ne,
          fun x hx => show 0 < inner ℝ (-e₀) x from by
            rw [inner_neg_left]; exact neg_pos.mpr (hneg x hx),
          fun y hy => by rw [inner_neg_left, hG_orth y hy, neg_zero],
          Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)⟩
        · have : -e₀ = (-1 : ℝ) • perpLeft g := by simp [e₀]
          rw [this, perpLeft_smul, perpLeft_perpLeft]; simpa using hg_pair.1
        · have : -e₀ = (-1 : ℝ) • perpLeft g := by simp [e₀]
          rw [this, perpLeft_smul, perpLeft_perpLeft]; simpa using hg_pair.2
  · have hSG_top : S_G = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using heq2)
    have hR_empty : asymSet C = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hxR
      have hmem : x ∈ (S_G : Set Vec2) ∩ convexHull ℝ (asymSet C) :=
        ⟨by rw [hSG_top]; trivial, subset_convexHull ℝ _ hxR⟩
      rw [hdisj] at hmem
      exact hmem
    have hex_g : ∃ g ∈ symBoundary C, g ≠ 0 := by
      by_contra hall
      push Not at hall
      have hSG_bot : S_G = ⊥ := Submodule.span_eq_bot.mpr hall
      have hfin0 : Module.finrank ℝ S_G = 0 := by rw [hSG_bot]; exact finrank_bot ℝ Vec2
      omega
    obtain ⟨g, hgG, hg_ne⟩ := hex_g
    have hg_pair := (mem_symBoundary_iff C g).mp hgG
    let e₀ : Vec2 := perpLeft g
    refine ⟨e₀, 0, perpLeft_ne_zero hg_ne, by simp [hR_empty], fun _ _ => inner_zero_left _,
      Or.inl ⟨rfl, hR_empty, ?_, ?_⟩⟩
    · dsimp [e₀]; rw [perpLeft_perpLeft]; exact hg_pair.2
    · dsimp [e₀]; rw [perpLeft_perpLeft, neg_neg]; exact hg_pair.1

/-- Half-plane selection for a polytopal cone $C \subseteq \mathbb{R}^2$
satisfying $\langle G_C \rangle \cap \mathrm{conv}(R_C) = \emptyset$: chooses an auxiliary
normal $e_{\mathrm{aux}} \neq 0$ with
$R_C \subseteq \{x \mid 0 < \langle e_{\mathrm{aux}}, x \rangle\}$
and a skip-connection normal $e_{\mathrm{lin}} \in \{0, e_{\mathrm{aux}}\}$ adapted to
$\dim \langle G_C \rangle \in \{2, 1, 0\}$. -/
theorem exists_halfPlane_of_span_symBoundary_inter_convexHull_eq_empty
    {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsPolytopalCone C)
    (hdisj : (Submodule.span ℝ (symBoundary C) : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (asymSet C) = ∅) :
    ∃ e_aux e_lin : EuclideanSpace ℝ (Fin 2),
      e_aux ≠ 0 ∧ asymSet C ⊆ {x | 0 < inner ℝ e_aux x} ∧
        ((e_lin = 0 ∧ perpLeft e_aux ∈ frontier C ∧ -perpLeft e_aux ∈ frontier C) ∨
         (e_lin = e_aux ∧ perpLeft e_aux ∈ frontier C ∧ -perpLeft e_aux ∈ frontier C) ∨
         (e_lin = e_aux ∧ perpLeft e_aux ∉ frontier C ∧ -perpLeft e_aux ∉ frontier C)) := by
  obtain ⟨e_aux, e_lin, he_ne, hR, _, hcases⟩ := exists_halfPlane_aux hC hdisj
  rcases hcases with ⟨rfl, _, hf1, hf2⟩ | hrest
  · exact ⟨e_aux, 0, he_ne, hR, Or.inl ⟨rfl, hf1, hf2⟩⟩
  · exact ⟨e_aux, e_lin, he_ne, hR, Or.inr hrest⟩

end HalfPlaneSelection

section SectorSubdivisionAndConstruction

private noncomputable def rayVal (C : Set Vec2) (e_aux e_lin v : Vec2) : ℝ := by
  classical
  exact if inner ℝ e_aux v = 0 then
    if v ∈ frontier C then 0
    else if v ∈ C then 1
    else -1
  else
    if v ∈ frontier C then -inner ℝ e_lin v
    else if -v ∈ frontier C then inner ℝ e_lin v
    else if v ∈ C ∧ -v ∈ C then inner ℝ e_aux v + inner ℝ e_lin v
    else if v ∉ C ∧ -v ∉ C then -inner ℝ e_aux v - inner ℝ e_lin v
    else 0

private theorem rayVal_boundary_props {C : Set Vec2} (hC_open : IsOpen C) (e_aux e_lin : Vec2)
    (hR : asymSet C ⊆ {x | 0 < inner ℝ e_aux x})
    (hcases : (e_lin = 0 ∧ asymSet C = ∅ ∧
        perpLeft e_aux ∈ frontier C ∧ -perpLeft e_aux ∈ frontier C) ∨
      (e_lin = e_aux ∧ perpLeft e_aux ∈ frontier C ∧ -perpLeft e_aux ∈ frontier C) ∨
      (e_lin = e_aux ∧ perpLeft e_aux ∉ frontier C ∧ -perpLeft e_aux ∉ frontier C)) :
    rayVal C e_aux e_lin (perpLeft e_aux) = rayVal C e_aux e_lin (-perpLeft e_aux) ∧
      ∀ b ∈ ({perpLeft e_aux, -perpLeft e_aux} : Set Vec2),
        (b ∈ C ↔ 0 < rayVal C e_aux e_lin b + inner ℝ e_lin b) ∧
        (-b ∈ C ↔ 0 < rayVal C e_aux e_lin b - inner ℝ e_lin b) ∧
        (b ∈ closure C → 0 ≤ rayVal C e_aux e_lin b + inner ℝ e_lin b) ∧
        (-b ∈ closure C → 0 ≤ rayVal C e_aux e_lin b - inner ℝ e_lin b) ∧
        (b ∉ C → rayVal C e_aux e_lin b + inner ℝ e_lin b ≤ 0) ∧
        (-b ∉ C → rayVal C e_aux e_lin b - inner ℝ e_lin b ≤ 0) := by
  classical
  have h1 : inner ℝ e_aux (perpLeft e_aux) = 0 := inner_perpLeft_right e_aux
  have h2 : inner ℝ e_aux (-perpLeft e_aux) = 0 := by rw [inner_neg_right, h1, neg_zero]
  have hel1 : inner ℝ e_lin (perpLeft e_aux) = 0 := by
    rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [h1]
  have hel2 : inner ℝ e_lin (-perpLeft e_aux) = 0 := by
    rw [inner_neg_right, hel1, neg_zero]
  have hsymm_C : perpLeft e_aux ∈ C ↔ -perpLeft e_aux ∈ C := by
    constructor
    · intro hp; by_contra hnp
      have hpos : 0 < inner ℝ e_aux (perpLeft e_aux) :=
        hR ((mem_asymSet_iff C _).mpr ⟨hp, hnp⟩)
      linarith
    · intro hnp; by_contra hp
      have hpos : 0 < inner ℝ e_aux (-perpLeft e_aux) :=
        hR ((mem_asymSet_iff C _).mpr ⟨hnp, by simpa using hp⟩)
      linarith
  have hnotC_of_fr : ∀ y : Vec2, y ∈ frontier C → y ∉ C := fun y hy hyC => by
    have h := hy.2; rw [hC_open.interior_eq] at h; exact h hyC
  rcases hcases with ⟨_, _, hf1, hf2⟩ | ⟨_, hf1, hf2⟩ | ⟨_, hf1, hf2⟩
  · have hv1 : rayVal C e_aux e_lin (perpLeft e_aux) = 0 := by simp [rayVal, h1, hf1]
    have hv2 : rayVal C e_aux e_lin (-perpLeft e_aux) = 0 := by simp [rayVal, h2, hf2]
    refine ⟨hv1.trans hv2.symm, fun b hb => ?_⟩
    rcases hb with rfl | rfl
    · simp [hv1, hel1, hnotC_of_fr _ hf1, hnotC_of_fr _ hf2]
    · simp [hv2, hel2, hnotC_of_fr _ hf2, hnotC_of_fr _ hf1]
  · have hv1 : rayVal C e_aux e_lin (perpLeft e_aux) = 0 := by simp [rayVal, h1, hf1]
    have hv2 : rayVal C e_aux e_lin (-perpLeft e_aux) = 0 := by simp [rayVal, h2, hf2]
    refine ⟨hv1.trans hv2.symm, fun b hb => ?_⟩
    rcases hb with rfl | rfl
    · simp [hv1, hel1, hnotC_of_fr _ hf1, hnotC_of_fr _ hf2]
    · simp [hv2, hel2, hnotC_of_fr _ hf2, hnotC_of_fr _ hf1]
  · by_cases hpC : perpLeft e_aux ∈ C
    · have hnpC : -perpLeft e_aux ∈ C := hsymm_C.mp hpC
      have hv1 : rayVal C e_aux e_lin (perpLeft e_aux) = 1 := by simp [rayVal, h1, hf1, hpC]
      have hv2 : rayVal C e_aux e_lin (-perpLeft e_aux) = 1 := by simp [rayVal, h2, hf2, hnpC]
      refine ⟨hv1.trans hv2.symm, fun b hb => ?_⟩
      rcases hb with rfl | rfl
      · simp [hv1, hel1, hpC, hnpC]
      · simp [hv2, hel2, hpC, hnpC]
    · have hnpC : -perpLeft e_aux ∉ C := fun h => hpC (hsymm_C.mpr h)
      have hp_notCl : perpLeft e_aux ∉ closure C := fun hcl =>
        hf1 ⟨hcl, by rwa [hC_open.interior_eq]⟩
      have hnp_notCl : -perpLeft e_aux ∉ closure C := fun hcl =>
        hf2 ⟨hcl, by rwa [hC_open.interior_eq]⟩
      have hv1 : rayVal C e_aux e_lin (perpLeft e_aux) = -1 := by simp [rayVal, h1, hf1, hpC]
      have hv2 : rayVal C e_aux e_lin (-perpLeft e_aux) = -1 := by simp [rayVal, h2, hf2, hnpC]
      refine ⟨hv1.trans hv2.symm, fun b hb => ?_⟩
      rcases hb with rfl | rfl
      · simp [hv1, hel1, hpC, hnpC, hp_notCl, hnp_notCl]
      · simp [hv2, hel2, hpC, hnpC, hp_notCl, hnp_notCl]

private theorem rayVal_interior_props {C : Set Vec2} (hC_open : IsOpen C)
    {e_aux e_lin v : Vec2} (hv_in : 0 < inner ℝ e_aux v)
    (hR : asymSet C ⊆ {x | 0 < inner ℝ e_aux x})
    (hG_orth : ∀ g ∈ symBoundary C, inner ℝ e_lin g = 0)
    (hcases : (e_lin = 0 ∧ asymSet C = ∅ ∧
        perpLeft e_aux ∈ frontier C ∧ -perpLeft e_aux ∈ frontier C) ∨
      (e_lin = e_aux ∧ perpLeft e_aux ∈ frontier C ∧ -perpLeft e_aux ∈ frontier C) ∨
      (e_lin = e_aux ∧ perpLeft e_aux ∉ frontier C ∧ -perpLeft e_aux ∉ frontier C)) :
    (v ∈ C ↔ 0 < rayVal C e_aux e_lin v + inner ℝ e_lin v) ∧
    (-v ∈ C ↔ 0 < rayVal C e_aux e_lin v - inner ℝ e_lin v) ∧
    (v ∈ closure C → 0 ≤ rayVal C e_aux e_lin v + inner ℝ e_lin v) ∧
    (-v ∈ closure C → 0 ≤ rayVal C e_aux e_lin v - inner ℝ e_lin v) ∧
    (v ∉ C → rayVal C e_aux e_lin v + inner ℝ e_lin v ≤ 0) ∧
    (-v ∉ C → rayVal C e_aux e_lin v - inner ℝ e_lin v ≤ 0) := by
  classical
  have hv_ne0 : inner ℝ e_aux v ≠ 0 := hv_in.ne'
  have hel_nonneg : 0 ≤ inner ℝ e_lin v := by
    rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [hv_in.le]
  have hel_pos_of_asym : asymSet C ≠ ∅ → 0 < inner ℝ e_lin v := by
    intro hne
    rcases hcases with ⟨_, hR_empty, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact absurd hR_empty hne
    · exact hv_in
    · exact hv_in
  have hnotC_of_fr : ∀ y : Vec2, y ∈ frontier C → y ∉ C := fun y hy hyC => by
    have h := hy.2; rw [hC_open.interior_eq] at h; exact h hyC
  have himp_nvC : -v ∈ C → v ∈ C := by
    intro hnvC; by_contra hvC
    have hpos : 0 < inner ℝ e_aux (-v) :=
      hR ((mem_asymSet_iff C _).mpr ⟨hnvC, by simpa using hvC⟩)
    rw [inner_neg_right] at hpos; linarith
  have himp_nvfr : v ∉ closure C → -v ∉ frontier C := by
    intro hv_out hnvfr
    have hopen_neg : IsOpen {x : Vec2 | inner ℝ e_aux x < 0} :=
      isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hopen_out : IsOpen (Neg.neg ⁻¹' (closure C)ᶜ) :=
      isClosed_closure.isOpen_compl.preimage continuous_neg
    have hnv_neg : inner ℝ e_aux (-v) < 0 := by rw [inner_neg_right]; linarith
    have hnv_out : -v ∈ Neg.neg ⁻¹' (closure C)ᶜ := by simpa using hv_out
    obtain ⟨z, ⟨hz_out, hz_neg⟩, hzC⟩ := mem_closure_iff.mp hnvfr.1
      ((Neg.neg ⁻¹' (closure C)ᶜ) ∩ {x : Vec2 | inner ℝ e_aux x < 0})
      (hopen_out.inter hopen_neg) ⟨hnv_out, hnv_neg⟩
    have hnz_notC : -z ∉ C := fun h => hz_out (subset_closure h)
    have hz_lt : inner ℝ e_aux z < 0 := hz_neg
    have hpos : 0 < inner ℝ e_aux z := hR ((mem_asymSet_iff C z).mpr ⟨hzC, hnz_notC⟩)
    linarith
  by_cases hv_fr : v ∈ frontier C
  · have hval : rayVal C e_aux e_lin v = -inner ℝ e_lin v := by simp [rayVal, hv_ne0, hv_fr]
    have hv_notC : v ∉ C := hnotC_of_fr v hv_fr
    have hnv_notC : -v ∉ C := fun h => hv_notC (himp_nvC h)
    have hnv_cl_imp : -v ∈ closure C → inner ℝ e_lin v = 0 := by
      intro hnv_cl
      have hnv_fr : -v ∈ frontier C := ⟨hnv_cl, by rwa [hC_open.interior_eq]⟩
      exact hG_orth v ((mem_symBoundary_iff C v).mpr ⟨hv_fr, hnv_fr⟩)
    rw [hval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hv_notC]
    · simp only [hnv_notC, false_iff, not_lt]; linarith
    · intro _; linarith
    · intro hnv_cl; rw [hnv_cl_imp hnv_cl]; ring_nf; exact le_rfl
    · intro _; linarith
    · intro _; linarith
  · by_cases hnv_fr : -v ∈ frontier C
    · have hv_cl : v ∈ closure C := by
        by_contra hv_out; exact himp_nvfr hv_out hnv_fr
      have hvC : v ∈ C := by
        by_contra hv_notC; exact hv_fr ⟨hv_cl, by rwa [hC_open.interior_eq]⟩
      have hnv_notC : -v ∉ C := hnotC_of_fr (-v) hnv_fr
      have hasym : asymSet C ≠ ∅ := fun hemp => by
        have : v ∈ asymSet C := (mem_asymSet_iff C v).mpr ⟨hvC, hnv_notC⟩
        rw [hemp] at this; exact this
      have hel_pos : 0 < inner ℝ e_lin v := hel_pos_of_asym hasym
      have hval : rayVal C e_aux e_lin v = inner ℝ e_lin v := by
        simp [rayVal, hv_ne0, hv_fr, hnv_fr]
      rw [hval]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hvC, true_iff]; linarith
      · simp [hnv_notC]
      · intro _; linarith
      · intro _; linarith
      · intro h; exact absurd hvC h
      · intro _; linarith
    · by_cases hvC : v ∈ C
      · by_cases hnvC : -v ∈ C
        · have hval : rayVal C e_aux e_lin v = inner ℝ e_aux v + inner ℝ e_lin v := by
            simp [rayVal, hv_ne0, hv_fr, hnv_fr, hvC, hnvC]
          rw [hval]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [hvC, true_iff]; linarith
          · simp only [hnvC, true_iff]; linarith
          · intro _; linarith
          · intro _; linarith
          · intro h; exact absurd hvC h
          · intro h; exact absurd hnvC h
        · have hasym : asymSet C ≠ ∅ := fun hemp => by
            have : v ∈ asymSet C := (mem_asymSet_iff C v).mpr ⟨hvC, hnvC⟩
            rw [hemp] at this; exact this
          have hel_pos : 0 < inner ℝ e_lin v := hel_pos_of_asym hasym
          have hval : rayVal C e_aux e_lin v = 0 := by
            simp [rayVal, hv_ne0, hv_fr, hnv_fr, hvC, hnvC]
          rw [hval]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [hvC, true_iff]; linarith
          · simp only [hnvC, false_iff, not_lt]; linarith
          · intro _; linarith
          · intro hnv_cl
            exfalso
            exact hnv_fr ⟨hnv_cl, by rwa [hC_open.interior_eq]⟩
          · intro h; exact absurd hvC h
          · intro _; linarith
      · have hnvC : -v ∉ C := fun h => hvC (himp_nvC h)
        have hval : rayVal C e_aux e_lin v = -inner ℝ e_aux v - inner ℝ e_lin v := by
          simp [rayVal, hv_ne0, hv_fr, hnv_fr, hvC, hnvC]
        rw [hval]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hvC, false_iff, not_lt]; linarith
        · simp only [hnvC, false_iff, not_lt]; linarith
        · intro hv_cl
          exfalso
          exact hv_fr ⟨hv_cl, by rwa [hC_open.interior_eq]⟩
        · intro hnv_cl
          exfalso
          exact hnv_fr ⟨hnv_cl, by rwa [hC_open.interior_eq]⟩
        · intro _; linarith
        · intro _; linarith

private theorem exists_hinge_positivitySet_eq_of_ne_univ
    {C : Set Vec2}
    (hC : IsPolytopalCone C) (huniv : C ≠ Set.univ)
    (hdisj : (Submodule.span ℝ (symBoundary C) : Set Vec2) ∩ convexHull ℝ (asymSet C) = ∅) :
    IsPositivitySet C := by
  classical
  obtain ⟨e_aux, e_lin, he_aux, hR_sub, hG_orth, hcases⟩ :=
    exists_halfPlane_aux hC hdisj
  obtain ⟨k, L_fr, hL_ne, hL_cov⟩ := hC.exists_finite_ker_cover_frontier huniv
  have hL_coord : ∀ (L : Vec2 →L[ℝ] ℝ) (x : Vec2),
      L x = L (EuclideanSpace.single 0 1) * x 0 + L (EuclideanSpace.single 1 1) * x 1 := by
    intro L x
    have hx :
        x = x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  let w_fam : Fin k → Vec2 := fun a =>
    WithLp.toLp 2 ![-(L_fr a (EuclideanSpace.single 1 1)), L_fr a (EuclideanSpace.single 0 1)]
  have hw_ker : ∀ a : Fin k, L_fr a (w_fam a) = 0 := fun a => by
    rw [hL_coord]; simp [w_fam]; ring
  have hw_ne : ∀ a : Fin k, w_fam a ≠ 0 := by
    intro a hzero
    apply hL_ne a
    ext x
    rw [hL_coord]
    have h0 : w_fam a 0 = 0 := by rw [hzero, PiLp.zero_apply]
    have h1 : w_fam a 1 = 0 := by rw [hzero, PiLp.zero_apply]
    simp only [w_fam, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hc1 : L_fr a (EuclideanSpace.single 1 1) = 0 := by linarith
    simp [h1, hc1]
  let vs : Fin k → Vec2 := fun a =>
    if 0 < inner ℝ e_aux (w_fam a) then w_fam a
    else if inner ℝ e_aux (w_fam a) < 0 then -w_fam a
    else e_aux
  have hvs : ∀ a : Fin k, 0 < inner ℝ e_aux (vs a) := fun a => by
    dsimp [vs]; split_ifs with h1 h2
    · exact h1
    · rw [inner_neg_right]; exact neg_pos.mpr h2
    · rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr he_aux)
  have hvs_van : ∀ a : Fin k, L_fr a (vs a) = 0 ∨ L_fr a (perpLeft e_aux) = 0 := fun a => by
    dsimp [vs]; split_ifs with h1 h2
    · exact Or.inl (hw_ker a)
    · exact Or.inl (by rw [map_neg, hw_ker a, neg_zero])
    · right
      have horth : inner ℝ e_aux (w_fam a) = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      have hexp := ortho_basis_expand_2d he_aux (perpLeft_ne_zero he_aux)
        (inner_perpLeft_right e_aux) (w_fam a)
      rw [horth, zero_div, zero_smul, zero_add] at hexp
      have hcoeff_ne : inner ℝ (perpLeft e_aux) (w_fam a) / ‖perpLeft e_aux‖ ^ 2 ≠ 0 := by
        intro hc0; apply hw_ne a; rw [hexp, hc0, zero_smul]
      have h0w := hw_ker a
      rw [hexp, map_smul, smul_eq_mul] at h0w
      exact (mul_eq_zero.mp h0w).resolve_left hcoeff_ne
  obtain ⟨m, hm, u, hu0, hum, hu_inner, hu_det, hu_cov, _, hconst_sign⟩ :=
    exists_halfPlane_sector_decomposition he_aux vs hvs
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    subst hm1
    have h0 := hu_det 0
    have h0' : u (0 : Fin 1).castSucc = u 0 := rfl
    have h1' : u (0 : Fin 1).succ = u (Fin.last 1) := rfl
    rw [h0', h1', hu0, hum, det2_neg_right, det2_self, neg_zero] at h0
    exact lt_irrefl 0 h0
  let w : Fin (2 * m + 1) → Vec2 := fun r =>
    if hmod : r.1 % 2 = 0 then
      u ⟨r.1 / 2, by omega⟩
    else
      u ⟨r.1 / 2, by omega⟩ + u ⟨r.1 / 2 + 1, by omega⟩
  have hw_even : ∀ (r : Fin (2 * m + 1)), r.1 % 2 = 0 →
      w r = u ⟨r.1 / 2, by omega⟩ := by
    intro r hr; dsimp only [w]; split_ifs; rfl
  have hw_odd : ∀ (r : Fin (2 * m + 1)) (hr : r.1 % 2 ≠ 0),
      w r = u ⟨r.1 / 2, by omega⟩ + u ⟨r.1 / 2 + 1, by omega⟩ := by
    intro r hr; dsimp only [w]; split_ifs with hmod
    · exact absurd hmod hr
    · rfl
  have hw0 : w 0 = perpLeft e_aux := by
    rw [hw_even 0 (by simp)]
    exact (congrArg u (Fin.ext (by simp))).trans hu0
  have hwm : w (Fin.last (2 * m)) = -perpLeft e_aux := by
    rw [hw_even (Fin.last (2 * m)) (by simp)]
    have heq : (⟨(Fin.last (2 * m)).1 / 2, by simp⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (by simp)
    rw [heq, hum]
  have hw_inner : ∀ r : Fin (2 * m + 1), 0 < r.1 → r.1 < 2 * m → 0 < inner ℝ e_aux (w r) := by
    intro r hr1 hr2
    dsimp [w]
    split_ifs with hmod
    · exact hu_inner ⟨r.1 / 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · rw [inner_add_right]
      have hge1 : 0 ≤ inner ℝ e_aux (u ⟨r.1 / 2, by omega⟩) := by
        by_cases hz : r.1 / 2 = 0
        · have heq : (⟨r.1 / 2, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext hz
          rw [heq, hu0, inner_perpLeft_right]
        · exact (hu_inner ⟨r.1 / 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)).le
      have hge2 : 0 ≤ inner ℝ e_aux (u ⟨r.1 / 2 + 1, by omega⟩) := by
        by_cases hlast : r.1 / 2 + 1 = m
        · have heq : (⟨r.1 / 2 + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hlast
          rw [heq, hum, inner_neg_right, inner_perpLeft_right, neg_zero]
        · exact (hu_inner ⟨r.1 / 2 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).le
      by_cases hz : r.1 / 2 = 0
      · have hpos2 : 0 < inner ℝ e_aux (u ⟨r.1 / 2 + 1, by omega⟩) :=
          hu_inner ⟨r.1 / 2 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        linarith
      · have hpos1 : 0 < inner ℝ e_aux (u ⟨r.1 / 2, by omega⟩) :=
          hu_inner ⟨r.1 / 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        linarith
  have hw_det : ∀ j : Fin (2 * m), 0 < det2 (w j.castSucc) (w j.succ) := by
    intro j
    let i : Fin m := ⟨j.1 / 2, by omega⟩
    by_cases hmod : j.1 % 2 = 0
    · have hw1 : w j.castSucc = u i.castSucc := by
        rw [hw_even _ (by simpa using hmod)]
        exact congrArg u (Fin.ext rfl)
      have hw2 : w j.succ = u i.castSucc + u i.succ := by
        rw [hw_odd _ (by simp; omega)]
        refine congrArg₂ (· + ·)
          (congrArg u (Fin.ext (by dsimp [i]; omega)))
          (congrArg u (Fin.ext (by dsimp [i]; omega)))
      rw [hw1, hw2, det2_add_right, det2_self, zero_add]
      exact hu_det i
    · have hw1 : w j.castSucc = u i.castSucc + u i.succ := by
        rw [hw_odd _ (by simpa using hmod)]
        refine congrArg₂ (· + ·)
          (congrArg u (Fin.ext rfl))
          (congrArg u (Fin.ext rfl))
      have hw2 : w j.succ = u i.succ := by
        rw [hw_even _ (by simp; omega)]
        exact congrArg u (Fin.ext (by dsimp [i]; omega))
      rw [hw1, hw2, det2_add_left, det2_self, add_zero]
      exact hu_det i
  let valFn : Fin (2 * m + 1) → ℝ := fun r => rayVal C e_aux e_lin (w r)
  let ℓ : Fin (2 * m) → Vec2 →L[ℝ] ℝ := fun j =>
    sectorLinear (w j.castSucc) (w j.succ) (valFn j.castSucc) (valFn j.succ)
  have hadj : ∀ (j : Fin (2 * m)) (hj : j.1 + 1 < 2 * m),
      ℓ j (w j.succ) = ℓ ⟨j.1 + 1, hj⟩ (w j.succ) := by
    intro j hj
    have hL : ℓ j (w j.succ) = valFn j.succ := by
      dsimp only [ℓ]; exact sectorLinear_apply_right (hw_det j).ne' _ _
    have hR : ℓ ⟨j.1 + 1, hj⟩ (w j.succ) = valFn j.succ := by
      have hcast : (⟨j.1 + 1, hj⟩ : Fin (2 * m)).castSucc = j.succ := Fin.ext rfl
      rw [← hcast]
      dsimp only [ℓ]
      exact sectorLinear_apply_left (hw_det ⟨j.1 + 1, hj⟩).ne' _ _
    exact hL.trans hR.symm
  obtain ⟨hbnd_eq, hbnd_props⟩ := rayVal_boundary_props hC.isOpen e_aux e_lin hR_sub hcases
  have hantipodal : ℓ ⟨0, by omega⟩ (w 0) =
      ℓ ⟨2 * m - 1, by omega⟩ (w (Fin.last (2 * m))) := by
    have h0_cast : (⟨0, by omega⟩ : Fin (2 * m)).castSucc = 0 := Fin.ext rfl
    have hlast_succ : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)).succ = Fin.last (2 * m) :=
      Fin.ext (by simp; omega)
    have hL : ℓ ⟨0, by omega⟩ (w 0) = valFn 0 := by
      rw [← h0_cast]; dsimp only [ℓ]
      exact sectorLinear_apply_left (hw_det _).ne' _ _
    have hR : ℓ ⟨2 * m - 1, by omega⟩ (w (Fin.last (2 * m))) = valFn (Fin.last (2 * m)) := by
      rw [← hlast_succ]; dsimp only [ℓ]
      exact sectorLinear_apply_right (hw_det _).ne' _ _
    rw [hL, hR]
    dsimp [valFn]
    rw [hw0, hwm, hbnd_eq]
  obtain ⟨s, hs_pos, hs_neg, hs_pw, hs_symm, hs_hom⟩ :=
    exists_centSymm_posHomog_piecewiseAffine_of_sectors he_aux (by omega : 1 ≤ 2 * m) w
      hw0 hwm hw_inner hw_det ℓ hadj hantipodal
  let L_lin : Vec2 →ᴬ[ℝ] ℝ := (innerSL ℝ e_lin).toContinuousAffineMap
  let f : Vec2 → ℝ := fun x => s x + inner ℝ e_lin x
  have hf_hinge : IsHingeFunction f := by
    have hfeq : f = s + fun x => L_lin x := by ext x; simp [f, L_lin, innerSL_apply_apply]
    rw [hfeq]
    exact (IsHingeFunction.of_centSymm_posHomog_piecewiseAffine hs_pw hs_symm hs_hom).add
      (isHingeFunction_continuousAffineMap L_lin)
  have hw_props : ∀ r : Fin (2 * m + 1),
      (w r ∈ C ↔ 0 < valFn r + inner ℝ e_lin (w r)) ∧
      (-w r ∈ C ↔ 0 < valFn r - inner ℝ e_lin (w r)) ∧
      (w r ∈ closure C → 0 ≤ valFn r + inner ℝ e_lin (w r)) ∧
      (-w r ∈ closure C → 0 ≤ valFn r - inner ℝ e_lin (w r)) ∧
      (w r ∉ C → valFn r + inner ℝ e_lin (w r) ≤ 0) ∧
      (-w r ∉ C → valFn r - inner ℝ e_lin (w r) ≤ 0) := by
    intro r
    by_cases hr0 : r = 0
    · subst hr0; dsimp [valFn]; rw [hw0]
      exact hbnd_props (perpLeft e_aux) (Or.inl rfl)
    · by_cases hrlast : r = Fin.last (2 * m)
      · subst hrlast; dsimp [valFn]; rw [hwm]
        exact hbnd_props (-perpLeft e_aux) (Or.inr rfl)
      · have hr1 : 0 < r.1 := Nat.pos_of_ne_zero (fun h => hr0 (Fin.ext h))
        have hr2 : r.1 < 2 * m := lt_of_le_of_ne (Fin.is_le r) (fun h => hrlast (Fin.ext h))
        exact rayVal_interior_props hC.isOpen (hw_inner r hr1 hr2) hR_sub hG_orth hcases
  have hsector_equiv : ∀ (j : Fin (2 * m)) (x : Vec2),
      x ∈ closedSector (w j.castSucc) (w j.succ) →
      (x ∈ C ↔ 0 < f x) ∧ (-x ∈ C ↔ 0 < f (-x)) := by
    intro j x hxj
    let i : Fin m := ⟨j.1 / 2, by omega⟩
    let S_open : Set Vec2 := openSector (u i.castSucc) (u i.succ)
    have hS_disj_fr : Disjoint S_open (frontier C) := by
      rw [Set.disjoint_left]
      intro y hyS hyfr
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hL_cov hyfr)
      have ha0 : L_fr a y = 0 := ha
      have hvan : (∃ b, L_fr a (vs b) = 0) ∨ L_fr a (perpLeft e_aux) = 0 :=
        (hvs_van a).elim (fun h => Or.inl ⟨a, h⟩) Or.inr
      rcases hconst_sign (L_fr a) (hL_ne a) hvan i with hpos | hneg
      · have := hpos y hyS; linarith
      · have := hneg y hyS; linarith
    have hnS_disj_fr : Disjoint (Neg.neg '' S_open) (frontier C) := by
      rw [Set.disjoint_left]
      rintro _ ⟨y, hyS, rfl⟩ hyfr
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hL_cov hyfr)
      have ha0 : L_fr a (-y) = 0 := ha
      rw [map_neg, neg_eq_zero] at ha0
      have hvan : (∃ b, L_fr a (vs b) = 0) ∨ L_fr a (perpLeft e_aux) = 0 :=
        (hvs_van a).elim (fun h => Or.inl ⟨a, h⟩) Or.inr
      rcases hconst_sign (L_fr a) (hL_ne a) hvan i with hpos | hneg
      · have := hpos y hyS; linarith
      · have := hneg y hyS; linarith
    have hS_dich : S_open ⊆ C ∨ Disjoint S_open C :=
      connected_subset_or_disjoint_of_disjoint_frontier hC.isOpen
        ((convex_openSector _ _).isConnected (nonempty_openSector (hu_det i))) hS_disj_fr
    have hnS_dich : (Neg.neg '' S_open) ⊆ C ∨ Disjoint (Neg.neg '' S_open) C :=
      connected_subset_or_disjoint_of_disjoint_frontier hC.isOpen
        (by
          have heq : Neg.neg '' S_open = openSector (-u i.castSucc) (-u i.succ) := by
            ext y; simp only [Set.mem_image, S_open, mem_openSector_iff]
            refine ⟨?_, fun hy => ⟨-y, ?_, neg_neg y⟩⟩
            · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
              rw [det2_neg_left, det2_neg_right, neg_neg, det2_neg_left, det2_neg_right,
                neg_neg]
              exact ⟨hz1, hz2⟩
            · rcases hy with ⟨hy1, hy2⟩
              rw [det2_neg_left] at hy1
              rw [det2_neg_right] at hy2
              rw [det2_neg_right, det2_neg_left]
              exact ⟨hy1, hy2⟩
          rw [heq]
          refine (convex_openSector _ _).isConnected ⟨-u i.castSucc + -u i.succ, ?_⟩
          have hadd := add_mem_openSector (hu_det i)
          rw [show -u i.castSucc + -u i.succ = -(u i.castSucc + u i.succ) from
            (neg_add _ _).symm]
          simp only [mem_openSector_iff, det2_neg_left, det2_neg_right, neg_neg]
          exact hadd)
        hnS_disj_fr
    obtain ⟨a, b, ha, hb, hx_eq⟩ :=
      (mem_closedSector_iff_exists_nonneg_smul (hw_det j) x).mp hxj
    have hsx_val : s x = a * valFn j.castSucc + b * valFn j.succ := by
      rw [hs_pos j x hxj]
      dsimp [ℓ]
      rw [hx_eq, sectorLinear_apply_smul_add_smul (hw_det j).ne']
    have hfx_eq : f x = a * (valFn j.castSucc + inner ℝ e_lin (w j.castSucc)) +
        b * (valFn j.succ + inner ℝ e_lin (w j.succ)) := by
      dsimp [f]
      rw [hsx_val, hx_eq, inner_add_right, inner_smul_right, inner_smul_right]
      ring
    have hfnx_eq : f (-x) = a * (valFn j.castSucc - inner ℝ e_lin (w j.castSucc)) +
        b * (valFn j.succ - inner ℝ e_lin (w j.succ)) := by
      dsimp [f]
      rw [hs_symm.eq x, hsx_val, inner_neg_right, hx_eq, inner_add_right, inner_smul_right,
        inner_smul_right]
      ring
    have hmid_mem : u i.castSucc + u i.succ ∈ S_open := add_mem_openSector (hu_det i)
    have hcl_S : closure S_open = closedSector (u i.castSucc) (u i.succ) :=
      closure_openSector (hu_det i)
    have hleft_cl : u i.castSucc ∈ closure S_open :=
      hcl_S ▸ left_mem_closedSector (hu_det i).le
    have hright_cl : u i.succ ∈ closure S_open :=
      hcl_S ▸ right_mem_closedSector (hu_det i).le
    have h_open_combo : ∀ (r_end r_mid : Fin (2 * m + 1)) (c_end c_mid : ℝ),
        0 ≤ c_end → 0 < c_mid →
        w r_end ∈ closure S_open → w r_mid ∈ S_open →
        c_end • w r_end + c_mid • w r_mid ∈ S_open →
        ((c_end • w r_end + c_mid • w r_mid) ∈ C ↔
          0 < c_end * (valFn r_end + inner ℝ e_lin (w r_end)) +
              c_mid * (valFn r_mid + inner ℝ e_lin (w r_mid))) ∧
        (-(c_end • w r_end + c_mid • w r_mid) ∈ C ↔
          0 < c_end * (valFn r_end - inner ℝ e_lin (w r_end)) +
              c_mid * (valFn r_mid - inner ℝ e_lin (w r_mid))) := by
      intro r_end r_mid c_end c_mid hc_end hc_mid hcl_end hmem_mid hmem_y
      let y := c_end • w r_end + c_mid • w r_mid
      refine ⟨?_, ?_⟩
      · constructor
        · intro hyC
          have hS_sub : S_open ⊆ C := hS_dich.resolve_right
            (fun hdis => Set.disjoint_left.mp hdis hmem_y hyC)
          have hmid_C : w r_mid ∈ C := hS_sub hmem_mid
          have hend_cl : w r_end ∈ closure C := closure_mono hS_sub hcl_end
          have h1 := (hw_props r_mid).1.mp hmid_C
          have h2 := (hw_props r_end).2.2.1 hend_cl
          nlinarith
        · intro hpos
          by_contra hy_notC
          have hS_dis : Disjoint S_open C := hS_dich.resolve_left
            (fun hsub => hy_notC (hsub hmem_y))
          have hmid_notC : w r_mid ∉ C := fun h => Set.disjoint_left.mp hS_dis hmem_mid h
          have hend_notC : w r_end ∉ C := by
            intro hendC
            obtain ⟨z, hzC, hz_open⟩ := mem_closure_iff.mp hcl_end C hC.isOpen hendC
            exact Set.disjoint_left.mp hS_dis hz_open hzC
          have h1 := (hw_props r_mid).2.2.2.2.1 hmid_notC
          have h2 := (hw_props r_end).2.2.2.2.1 hend_notC
          nlinarith
      · constructor
        · intro hnyC
          have hnS_sub : (Neg.neg '' S_open) ⊆ C := hnS_dich.resolve_right
            (fun hdis => Set.disjoint_left.mp hdis ⟨y, hmem_y, rfl⟩ hnyC)
          have hmid_nC : -w r_mid ∈ C := hnS_sub ⟨w r_mid, hmem_mid, rfl⟩
          have hend_ncl : -w r_end ∈ closure C := by
            have hmem_im : -w r_end ∈ closure (Neg.neg '' S_open) := by
              rw [show Neg.neg '' S_open = (Homeomorph.neg Vec2) '' S_open from rfl,
                ← (Homeomorph.neg Vec2).image_closure]
              exact ⟨w r_end, hcl_end, rfl⟩
            exact closure_mono hnS_sub hmem_im
          have h1 := (hw_props r_mid).2.1.mp hmid_nC
          have h2 := (hw_props r_end).2.2.2.1 hend_ncl
          nlinarith
        · intro hpos
          by_contra hny_notC
          have hnS_dis : Disjoint (Neg.neg '' S_open) C := hnS_dich.resolve_left
            (fun hsub => hny_notC (hsub ⟨y, hmem_y, rfl⟩))
          have hmid_notnC : -w r_mid ∉ C :=
            fun h => Set.disjoint_left.mp hnS_dis ⟨w r_mid, hmem_mid, rfl⟩ h
          have hend_notnC : -w r_end ∉ C := by
            intro hend_nC
            have hmem_im : -w r_end ∈ closure (Neg.neg '' S_open) := by
              rw [show Neg.neg '' S_open = (Homeomorph.neg Vec2) '' S_open from rfl,
                ← (Homeomorph.neg Vec2).image_closure]
              exact ⟨w r_end, hcl_end, rfl⟩
            obtain ⟨z, hzC, hz_open⟩ := mem_closure_iff.mp hmem_im C hC.isOpen hend_nC
            exact Set.disjoint_left.mp hnS_dis hz_open hzC
          have h1 := (hw_props r_mid).2.2.2.2.2 hmid_notnC
          have h2 := (hw_props r_end).2.2.2.2.2 hend_notnC
          nlinarith
    have h_ray_combo : ∀ (r : Fin (2 * m + 1)) (c : ℝ), 0 ≤ c →
        (c • w r ∈ C ↔ 0 < c * (valFn r + inner ℝ e_lin (w r))) ∧
        (-(c • w r) ∈ C ↔ 0 < c * (valFn r - inner ℝ e_lin (w r))) := by
      intro r c hc
      rcases hc.eq_or_lt with rfl | hc_pos
      · simp [hC.notMem_zero huniv]
      · have h1 : c • w r ∈ C ↔ w r ∈ C :=
          ⟨fun h => by
              simpa [inv_smul_smul₀ hc_pos.ne'] using hC.isCone.smul h (inv_pos.mpr hc_pos),
           fun h => hC.isCone.smul h hc_pos⟩
        have h2 : -(c • w r) ∈ C ↔ -w r ∈ C := by
          rw [← smul_neg]
          exact ⟨fun h => by
              simpa [inv_smul_smul₀ hc_pos.ne'] using hC.isCone.smul h (inv_pos.mpr hc_pos),
            fun h => hC.isCone.smul h hc_pos⟩
        rw [h1, h2, (hw_props r).1, (hw_props r).2.1, mul_pos_iff_of_pos_left hc_pos,
          mul_pos_iff_of_pos_left hc_pos]
        exact ⟨Iff.rfl, Iff.rfl⟩
    by_cases hmod : j.1 % 2 = 0
    · have hw_left : w j.castSucc = u i.castSucc := by
        rw [hw_even _ (by simpa using hmod)]
        exact congrArg u (Fin.ext rfl)
      have hw_right : w j.succ = u i.castSucc + u i.succ := by
        rw [hw_odd _ (by simp; omega)]
        refine congrArg₂ (· + ·)
          (congrArg u (Fin.ext (by dsimp [i]; omega)))
          (congrArg u (Fin.ext (by dsimp [i]; omega)))
      rcases hb.eq_or_lt with rfl | hb_pos
      · rw [hx_eq, zero_smul, add_zero] at hfx_eq hfnx_eq ⊢
        rw [hfx_eq, hfnx_eq, zero_mul, add_zero, zero_mul, add_zero]
        exact h_ray_combo j.castSucc a ha
      · have hx_in_S : x ∈ S_open := by
          rw [hx_eq, hw_left, hw_right]
          have heq : a • u i.castSucc + b • (u i.castSucc + u i.succ) =
              (a + b) • u i.castSucc + b • u i.succ := by module
          rw [heq]
          exact (mem_openSector_iff_exists_pos_smul (hu_det i) _).mpr
            ⟨a + b, b, by linarith, hb_pos, rfl⟩
        have hres := h_open_combo j.castSucc j.succ a b ha hb_pos
          (hw_left ▸ hleft_cl) (hw_right ▸ hmid_mem) (hx_eq ▸ hx_in_S)
        rw [← hx_eq, ← hfx_eq, ← hfnx_eq] at hres
        exact hres
    · have hw_left : w j.castSucc = u i.castSucc + u i.succ := by
        rw [hw_odd _ (by simpa using hmod)]
        refine congrArg₂ (· + ·)
          (congrArg u (Fin.ext rfl))
          (congrArg u (Fin.ext rfl))
      have hw_right : w j.succ = u i.succ := by
        rw [hw_even _ (by simp; omega)]
        exact congrArg u (Fin.ext (by dsimp [i]; omega))
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [hx_eq, zero_smul, zero_add] at hfx_eq hfnx_eq ⊢
        rw [hfx_eq, hfnx_eq, zero_mul, zero_add, zero_mul, zero_add]
        exact h_ray_combo j.succ b hb
      · have hx_in_S : x ∈ S_open := by
          rw [hx_eq, hw_left, hw_right]
          have heq : a • (u i.castSucc + u i.succ) + b • u i.succ =
              a • u i.castSucc + (a + b) • u i.succ := by module
          rw [heq]
          exact (mem_openSector_iff_exists_pos_smul (hu_det i) _).mpr
            ⟨a, a + b, ha_pos, by linarith, rfl⟩
        have hres := h_open_combo j.succ j.castSucc b a hb ha_pos
          (hw_right ▸ hright_cl) (hw_left ▸ hmid_mem)
          (by rw [add_comm] at hx_eq; exact hx_eq ▸ hx_in_S)
        rw [add_comm (b • w j.succ), ← hx_eq, add_comm (b * _), ← hfx_eq,
          add_comm (b * _), ← hfnx_eq] at hres
        exact hres
  have hw_cov : (⋃ j : Fin (2 * m), closedSector (w j.castSucc) (w j.succ)) =
      {x | 0 ≤ inner ℝ e_aux x} :=
    iUnion_closedSector_eq_halfPlane (by omega : 1 ≤ 2 * m) w hw0 hwm hw_inner hw_det
  refine (isPositivitySet_iff C).mpr ⟨f, hf_hinge, ?_⟩
  ext x
  rw [mem_positivitySet_iff]
  by_cases hx : 0 ≤ inner ℝ e_aux x
  · have hx_mem : x ∈ ⋃ j : Fin (2 * m), closedSector (w j.castSucc) (w j.succ) := by
      rw [hw_cov]; exact hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx_mem
    exact (hsector_equiv j x hxj).1.symm
  · have hnx : 0 ≤ inner ℝ e_aux (-x) := by rw [inner_neg_right]; linarith
    have hnx_mem : -x ∈ ⋃ j : Fin (2 * m), closedSector (w j.castSucc) (w j.succ) := by
      rw [hw_cov]; exact hnx
    obtain ⟨j, hnxj⟩ := Set.mem_iUnion.mp hnx_mem
    have hres := (hsector_equiv j (-x) hnxj).2.symm
    rwa [neg_neg] at hres

/-- Sufficiency direction of the 2D cone characterization: if a polytopal cone
$C \subseteq \mathbb{R}^2$ satisfies $\langle G_C \rangle \cap \mathrm{conv}(R_C) = \emptyset$,
then $C$ is the positivity set of a hinge function. -/
theorem exists_hinge_positivitySet_eq_of_span_symBoundary_inter_convexHull_eq_empty
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPolytopalCone C)
    (hdisj : (Submodule.span ℝ (symBoundary C) : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (asymSet C) = ∅) :
    IsPositivitySet C := by
  by_cases hemp : C = ∅
  · subst hemp
    exact (isPositivitySet_iff ∅).mpr ⟨0, isHingeFunction_zero, by ext x; simp⟩
  · by_cases huniv : C = Set.univ
    · subst huniv
      exact (isPositivitySet_iff Set.univ).mpr
        ⟨fun _ => 1, isHingeFunction_const 1, by ext x; simp⟩
    · exact exists_hinge_positivitySet_eq_of_ne_univ hC huniv hdisj

end SectorSubdivisionAndConstruction

section MainCharacterization2D

/-- **Main Theorem (2D Cone Characterization)**: a polytopal cone $C \subseteq \mathbb{R}^2$
is the positivity set of a hinge function if and only if
$\langle G_C \rangle \cap \mathrm{conv}(R_C) = \emptyset$. -/
theorem isPositivitySet_iff_span_symBoundary_inter_convexHull_eq_empty
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPolytopalCone C) :
    IsPositivitySet C ↔
      (Submodule.span ℝ (symBoundary C) : Set (EuclideanSpace ℝ (Fin 2))) ∩
        convexHull ℝ (asymSet C) = ∅ :=
  ⟨fun hpos => hpos.span_symBoundary_inter_convexHull_eq_empty hC,
    exists_hinge_positivitySet_eq_of_span_symBoundary_inter_convexHull_eq_empty hC⟩

/-- **Symmetric Cone Corollary** (abstract principle of `Example \ref{eg:n_fan}`): any centrally
symmetric (`∀ x, x ∈ C ↔ -x ∈ C`) polytopal cone $C \subseteq \mathbb{R}^2$ has empty asymmetric
part $R_C = \emptyset$ and is therefore the positivity set of a hinge function. -/
theorem isPositivitySet_of_symm_isPolytopalCone
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPolytopalCone C)
    (hsymm : ∀ x, x ∈ C ↔ -x ∈ C) :
    IsPositivitySet C := by
  have hR : asymSet C = ∅ := by
    ext x
    simp only [mem_asymSet_iff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    exact (hsymm x).mp
  refine exists_hinge_positivitySet_eq_of_span_symBoundary_inter_convexHull_eq_empty hC ?_
  simp [hR]

/-- Counterexample showing that `|inner ℝ e p| = -inner ℝ e p` fails under `0 ≤ inner ℝ e p`
(whenever `0 < inner ℝ e p`, e.g. `e = p = EuclideanSpace.single 0 1`); the intended identity
for Case 2 in §5.2.2 is `-|inner ℝ e p| = -inner ℝ e p`. -/
theorem not_forall_abs_inner_eq_neg_inner :
    ¬ ∀ (e p : EuclideanSpace ℝ (Fin 2)),
      0 ≤ inner ℝ e p → |inner ℝ e p| = -inner ℝ e p := by
  intro h
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hv_in : inner ℝ v v = 1 := by simp [v]
  have hcontra := h v v (by linarith)
  rw [hv_in] at hcontra
  norm_num at hcontra

end MainCharacterization2D

end Papers.arxiv_2503_13512
