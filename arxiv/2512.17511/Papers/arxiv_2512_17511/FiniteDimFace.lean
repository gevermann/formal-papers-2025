module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Dufour, Tomas Prieto-Rumeau,
   "Absorbing Markov Decision Processes: Geometric Properties and Sufficiency of Finite Mixtures
   of Deterministic Policies", arXiv:2512.17511, https://arxiv.org/abs/2512.17511. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17511.ConvexFace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Tactic.Module

/-!
# Finite-Dimensional Extreme-Point Representation and Dubins's Theorem

This module proves the finite-dimensional extreme-point representation results used in Section 4
of `arXiv:2512.17511`:
- compactness of any linearly closed, linearly bounded convex subset of a finite-dimensional
  normed space (`isCompact_of_convex_linearlyClosed_linearlyBounded`);
- Minkowski–Carathéodory representation: every point of a compact convex subset `K` of a
  finite-dimensional normed space lies in `convexHull ℝ (extremePoints ℝ K)`;
- `exists_convexHull_extremePoints_le_of_finrank` (Klee 1963, result (3), together with
  Carathéodory's theorem): every point `y` of a linearly closed, linearly bounded convex set `F`
  whose affine span has direction of `finrank ≤ p` is a convex combination of at most `p + 1`
  extreme points of `F`;
- `dubins_extremePoint_inter_linear` (Dubins 1962): every extreme point of the intersection of a
  linearly closed, linearly bounded convex set `C` with `d` linear hyperplanes is a convex
  combination of at most `d + 1` extreme points of `C`.

## Main declarations

- `Papers.arxiv_2512_17511.exists_convexHull_extremePoints_le_of_finrank`: Klee–Carathéodory
  representation in dimension `≤ p`.
- `Papers.arxiv_2512_17511.dubins_extremePoint_inter_linear`: Dubins's theorem on extreme
  points of intersections with `d` hyperplanes.

## Source correspondence

- Section 4: Klee (1963, result (3))
  and Dubins (1962) extreme-point representations.

## Formalization Notes

None.
-/

@[expose] public section

open AffineSubspace Set

namespace Papers.arxiv_2512_17511

section FiniteDimExtreme

/-- A closed convex subset of a proper normed space with nonempty interior and linear boundedness
is compact. -/
private lemma isCompact_of_convex_nonempty_interior_linearlyClosed_linearlyBounded
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {K : Set V} (hKconv : Convex ℝ K) (hKint : (interior K).Nonempty)
    (hKclosed : IsLinearlyClosed K) (hKbdd : IsLinearlyBounded K) : IsCompact K := by
  obtain ⟨c, hc⟩ := hKint
  have hKcl : IsClosed K := by
    rw [← closure_eq_iff_isClosed]
    refine Subset.antisymm (fun x hx ↦ ?_) subset_closure
    have hray : ∀ t ∈ Ico (0 : ℝ) 1, c + t • (x - c) ∈ K := by
      intro t ht
      have hcomb : (1 - t) • c + t • x = c + t • (x - c) := by module
      rw [← hcomb]
      exact interior_subset
        (hKconv.combo_interior_closure_mem_interior hc hx (sub_pos.mpr ht.2) ht.1
          (sub_add_cancel 1 t))
    have hmem1 : (1 : ℝ) ∈ closure {t : ℝ | c + t • (x - c) ∈ K} := by
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      set t : ℝ := max 0 (1 - ε / 2)
      refine ⟨t, hball ?_, hray t ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · have : 1 - ε / 2 ≤ t := le_max_right _ _; linarith
      · have : t < 1 := max_lt zero_lt_one (by linarith); linarith
    have h1 := (hKclosed c (x - c)).closure_subset_iff.mpr (Subset.refl _) hmem1
    simpa using h1
  refine Metric.isCompact_of_isClosed_isBounded hKcl ?_
  by_contra hunbdd
  rw [Metric.isBounded_iff_subset_closedBall c] at hunbdd
  push Not at hunbdd
  have hseq : ∀ n : ℕ, ∃ x ∈ K, (n : ℝ) + 1 < dist x c := by
    intro n
    have hnot := hunbdd ((n : ℝ) + 1)
    rw [Set.not_subset] at hnot
    obtain ⟨x, hxK, hxball⟩ := hnot
    exact ⟨x, hxK, not_le.mp (fun hle ↦ hxball (Metric.mem_closedBall.mpr hle))⟩
  choose x hxK hxdist using hseq
  obtain ⟨δ', hδ', hball'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  set δ : ℝ := min δ' 1
  have hδ : 0 < δ := lt_min hδ' zero_lt_one
  have hball : Metric.ball c δ ⊆ K := (Metric.ball_subset_ball (min_le_left _ _)).trans hball'
  have hδ2 : 0 < δ / 2 := half_pos hδ
  let y : ℕ → V := fun n ↦ c + ((δ / 2) / ‖x n - c‖) • (x n - c)
  have hy_sphere : ∀ n : ℕ, y n ∈ Metric.sphere c (δ / 2) := by
    intro n
    have hnorm_pos : 0 < ‖x n - c‖ := by
      have := hxdist n; rw [dist_eq_norm] at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [mem_sphere_iff_norm]
    dsimp [y]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hδ2.le hnorm_pos.le),
      div_mul_cancel₀ _ hnorm_pos.ne']
  obtain ⟨y₀, hy₀_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_sphere c (δ / 2)).tendsto_subseq hy_sphere
  have hy₀_ne : y₀ - c ≠ 0 := by
    rw [mem_sphere_iff_norm] at hy₀_mem
    exact norm_ne_zero_iff.mp (hy₀_mem ▸ hδ2.ne')
  have hray_all : ∀ s : ℝ, 0 ≤ s → c + s • (y₀ - c) ∈ K := by
    intro s hs
    have hlim : Filter.Tendsto (fun k ↦ c + s • (y (φ k) - c)) Filter.atTop
        (nhds (c + s • (y₀ - c))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.smul (hφ_tendsto.sub tendsto_const_nhds))
    refine hKcl.mem_of_tendsto hlim (Filter.eventually_atTop.mpr ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt s
    refine ⟨N, fun k hk ↦ ?_⟩
    have hnorm_gt : (φ k : ℝ) + 1 < ‖x (φ k) - c‖ := by
      simpa [dist_eq_norm] using hxdist (φ k)
    have hφ_ge : (N : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hk.trans (hφ_mono.id_le k))
    have hnorm_pos : 0 < ‖x (φ k) - c‖ := by linarith [Nat.cast_nonneg (α := ℝ) N]
    set t : ℝ := (s * (δ / 2)) / ‖x (φ k) - c‖
    have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hs hδ2.le) hnorm_pos.le
    have ht1 : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one hnorm_pos]
      have h1 : s * (δ / 2) < (N : ℝ) * (δ / 2) := mul_lt_mul_of_pos_right hN hδ2
      have h2 : (N : ℝ) * (δ / 2) ≤ (N : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [min_le_right δ' 1]) (Nat.cast_nonneg N)
      linarith
    have heq_pt : c + s • (y (φ k) - c) = (1 - t) • c + t • x (φ k) := by
      dsimp [y, t]
      have hsc : s * ((δ / 2) / ‖x (φ k) - c‖) = (s * (δ / 2)) / ‖x (φ k) - c‖ := by ring
      rw [add_sub_cancel_left, smul_smul, hsc]; module
    rw [heq_pt]
    exact hKconv (hball (Metric.mem_ball_self hδ)) (hxK (φ k)) (sub_nonneg.mpr ht1) ht0 (by ring)
  obtain ⟨R, hR⟩ := (hKbdd c (y₀ - c) hy₀_ne).subset_closedBall 0
  have h1 : (max (|R| + 1) 0 : ℝ) ∈ {t : ℝ | c + t • (y₀ - c) ∈ K} :=
    hray_all _ (le_max_right _ _)
  have h2 := Metric.mem_closedBall.mp (hR h1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)] at h2
  have h3 : |R| + 1 ≤ R := (le_max_left _ _).trans h2
  linarith [le_abs_self R]

/-- A convex subset of a finite-dimensional normed space that is linearly closed and linearly
bounded is compact (Klee 1963). -/
private lemma isCompact_of_convex_linearlyClosed_linearlyBounded :
    ∀ {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      {K : Set V},
      Module.finrank ℝ V ≤ m →
      Convex ℝ K → IsLinearlyClosed K → IsLinearlyBounded K → IsCompact K
  | 0, V, _, _, _, K, hm, _, _, _ => by
    have hfin0 : Module.finrank ℝ V = 0 := Nat.le_zero.mp hm
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hfin0
    exact Set.toFinite K |>.isCompact
  | m + 1, V, _, _, _, K, hm, hKconv, hKclosed, hKbdd => by
    rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact isCompact_empty
    let K₀ : Set V := (fun v ↦ -x₀ + v) '' K
    have h0K₀ : (0 : V) ∈ K₀ := ⟨x₀, hx₀, neg_add_cancel x₀⟩
    have hK₀conv : Convex ℝ K₀ := hKconv.translate (-x₀)
    have hK₀closed : IsLinearlyClosed K₀ := by
      intro y v
      convert hKclosed (y + x₀) v using 1
      ext t
      change (∃ z ∈ K, -x₀ + z = y + t • v) ↔ y + x₀ + t • v ∈ K
      refine ⟨fun ⟨z, hzK, hzeq⟩ ↦ ?_, fun hmem ↦ ⟨y + x₀ + t • v, hmem, by module⟩⟩
      have hzeq' : z = y + x₀ + t • v := by
        calc
          z = x₀ + (-x₀ + z) := (add_neg_cancel_left x₀ z).symm
          _ = x₀ + (y + t • v) := by rw [hzeq]
          _ = y + x₀ + t • v := by module
      rwa [← hzeq']
    have hK₀bdd : IsLinearlyBounded K₀ := by
      intro y v hv
      convert hKbdd (y + x₀) v hv using 1
      ext t
      change (∃ z ∈ K, -x₀ + z = y + t • v) ↔ y + x₀ + t • v ∈ K
      refine ⟨fun ⟨z, hzK, hzeq⟩ ↦ ?_, fun hmem ↦ ⟨y + x₀ + t • v, hmem, by module⟩⟩
      have hzeq' : z = y + x₀ + t • v := by
        calc
          z = x₀ + (-x₀ + z) := (add_neg_cancel_left x₀ z).symm
          _ = x₀ + (y + t • v) := by rw [hzeq]
          _ = y + x₀ + t • v := by module
      rwa [← hzeq']
    suffices hcomp₀ : IsCompact K₀ by
      have hK_eq : K = (fun v ↦ x₀ + v) '' K₀ := by
        ext z
        simp only [K₀, mem_image]
        exact ⟨fun hz ↦ ⟨-x₀ + z, ⟨z, hz, rfl⟩, add_neg_cancel_left x₀ z⟩,
          fun ⟨_, ⟨w, hw, rfl⟩, hzw⟩ ↦ by
            have : w = z := by
              calc
                w = x₀ + (-x₀ + w) := (add_neg_cancel_left x₀ w).symm
                _ = z := hzw
            rwa [← this]⟩
      rw [hK_eq]
      exact hcomp₀.image (continuous_const.add continuous_id)
    set W : Submodule ℝ V := Submodule.span ℝ K₀
    by_cases hWtop : W = ⊤
    · obtain ⟨s, hsK, hb_span, hb_lin⟩ := exists_linearIndependent ℝ K₀
      dsimp only [W] at hWtop
      rw [hWtop] at hb_span
      have hb_top : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : s → V)) := by
        rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
        exact le_of_eq hb_span.symm
      let b : Module.Basis s ℝ V := Module.Basis.mk hb_lin hb_top
      have hfin_s : Finite s := hb_lin.finite
      let _ : Fintype s := Fintype.ofFinite s
      let N : ℝ := (Fintype.card s : ℝ) + 1
      have hN : 0 < N := by positivity
      let c : V := (1 / N) • ∑ i : s, b i
      have hc_int : c ∈ interior K₀ := by
        let U : Set V := ⋂ i : s, {v | |b.repr (v - c) i| < 1 / (N * N)}
        have hUopen : IsOpen U := isOpen_iInter_of_finite fun i ↦ by
          let coord : V →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp b.repr.toLinearMap
          exact isOpen_lt
            (continuous_abs.comp (coord.continuous_of_finiteDimensional.comp
              (continuous_sub_right c)))
            continuous_const
        have hcU : c ∈ U := by
          simp only [U, mem_iInter, mem_ofPred_eq, sub_self, map_zero, Finsupp.coe_zero,
            Pi.zero_apply, abs_zero]
          intro _; exact one_div_pos.mpr (mul_pos hN hN)
        refine mem_interior.mpr ⟨U, fun v hv ↦ ?_, hUopen, hcU⟩
        rw [mem_iInter] at hv
        have hvi : ∀ i : s, |b.repr (v - c) i| < 1 / (N * N) := fun i ↦ hv i
        let w : s → ℝ := fun i ↦ 1 / N + b.repr (v - c) i
        have hw_nn : ∀ i : s, 0 ≤ w i := fun i ↦ by
          have hlt := (abs_lt.mp (hvi i)).1
          have hle : 1 / (N * N) ≤ 1 / N :=
            one_div_le_one_div_of_le hN (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card s)])
          dsimp [w]; linarith
        have hw_sum_le : ∑ i : s, w i ≤ 1 := by
          have hsum_abs : ∑ i : s, b.repr (v - c) i ≤
              (Fintype.card s : ℝ) * (1 / (N * N)) := by
            calc
              ∑ i : s, b.repr (v - c) i ≤ ∑ i : s, |b.repr (v - c) i| :=
                Finset.sum_le_sum fun i _ ↦ le_abs_self _
              _ ≤ ∑ _i : s, (1 / (N * N)) :=
                Finset.sum_le_sum fun i _ ↦ (hvi i).le
              _ = (Fintype.card s : ℝ) * (1 / (N * N)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          calc
            ∑ i : s, w i = ∑ i : s, (1 / N) + ∑ i : s, b.repr (v - c) i := by
              simp [w, Finset.sum_add_distrib]
            _ ≤ (Fintype.card s : ℝ) * (1 / N) + (Fintype.card s : ℝ) * (1 / (N * N)) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              linarith
            _ ≤ 1 := by
              have hcard : (Fintype.card s : ℝ) = N - 1 := by dsimp [N]; ring
              rw [hcard]
              have hid : (N - 1) * (1 / N) + (N - 1) * (1 / (N * N)) =
                  (N * N - 1) / (N * N) := by field_simp [hN.ne']; ring
              rw [hid, div_le_one (mul_pos hN hN)]
              linarith
        let w₀ : ℝ := 1 - ∑ i : s, w i
        let wOpt : Option s → ℝ
          | none => w₀
          | some i => w i
        let ptsOpt : Option s → V
          | none => 0
          | some i => b i
        have hv_comb : ∑ o : Option s, wOpt o • ptsOpt o = v := by
          rw [Fintype.sum_option]
          dsimp [wOpt, ptsOpt]
          rw [smul_zero, zero_add]
          have hvc : v = c + (v - c) := (add_sub_cancel c v).symm
          have hrepr : v - c = ∑ i : s, b.repr (v - c) i • b i := (b.sum_repr (v - c)).symm
          calc
            ∑ i : s, w i • b i = ∑ i : s, (1 / N) • b i + ∑ i : s, b.repr (v - c) i • b i := by
              simp only [w, add_smul, Finset.sum_add_distrib]
            _ = (1 / N) • ∑ i : s, b i + (v - c) := by rw [← Finset.smul_sum, ← hrepr]
            _ = v := by dsimp [c]; abel
        rw [← hv_comb]
        refine hK₀conv.sum_mem
          (fun o _ ↦ by
            cases o with
            | none => exact sub_nonneg.mpr hw_sum_le
            | some i => exact hw_nn i)
          (by rw [Fintype.sum_option]; dsimp [wOpt, w₀]; ring)
          (fun o _ ↦ by
            cases o with
            | none => exact h0K₀
            | some i =>
              dsimp [ptsOpt, b]
              rw [Module.Basis.mk_apply]
              exact hsK i.2)
      exact isCompact_of_convex_nonempty_interior_linearlyClosed_linearlyBounded
        hK₀conv ⟨c, hc_int⟩ hK₀closed hK₀bdd
    · have hWlt : Module.finrank ℝ W < Module.finrank ℝ V := Submodule.finrank_lt hWtop
      have hWm : Module.finrank ℝ W ≤ m := Nat.lt_succ_iff.mp (hWlt.trans_le hm)
      let K_W : Set W := Subtype.val ⁻¹' K₀
      have hKWconv : Convex ℝ K_W := hK₀conv.linear_preimage W.subtype
      have hKWclosed : IsLinearlyClosed K_W := fun y v ↦ hK₀closed y v
      have hKWbdd : IsLinearlyBounded K_W := fun y v hv ↦
        hK₀bdd y v (fun h : (v : V) = 0 ↦ hv (Subtype.ext h))
      have hcompW : IsCompact K_W :=
        isCompact_of_convex_linearlyClosed_linearlyBounded hWm hKWconv hKWclosed hKWbdd
      have hK₀_img : K₀ = Subtype.val '' K_W := by
        ext z
        simp only [K_W, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun hz ↦ ⟨Submodule.subset_span hz, hz⟩, fun ⟨_, hz⟩ ↦ hz⟩
      rw [hK₀_img]
      exact hcompW.image continuous_subtype_val

/-- Minkowski–Carathéodory theorem in a finite-dimensional real vector space: every point of a
compact convex set `K` lies in `convexHull ℝ (extremePoints ℝ K)`. -/
private lemma mem_convexHull_extremePoints_of_isCompact :
    ∀ {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      {K : Set V},
      Module.finrank ℝ V ≤ m → IsCompact K → Convex ℝ K →
      ∀ x ∈ K, x ∈ convexHull ℝ (extremePoints ℝ K)
  | 0, V, _, _, _, K, hm, _, _, x, hx => by
    have hfin0 : Module.finrank ℝ V = 0 := Nat.le_zero.mp hm
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hfin0
    have hxext : x ∈ extremePoints ℝ K := ⟨hx, fun y₁ _ y₂ _ _ ↦ Subsingleton.elim _ _⟩
    exact subset_convexHull ℝ (extremePoints ℝ K) hxext
  | m + 1, V, _, _, _, K, hm, hKcomp, hKconv, x, hx => by
    by_cases hxext : x ∈ extremePoints ℝ K
    · exact subset_convexHull ℝ (extremePoints ℝ K) hxext
    rw [mem_extremePoints_iff_left] at hxext
    push Not at hxext
    obtain ⟨y₁, hy₁, y₂, hy₂, hseg, hyne⟩ := hxext hx
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    set v : V := y₁ - y₂
    have hv : v ≠ 0 := by
      intro hv0
      have hy12 : y₁ = y₂ := sub_eq_zero.mp hv0
      apply hyne
      rw [hy12, ← add_smul, hab, one_smul]
    set x₀ : V := a • y₁ + b • y₂
    have hx₀ : x₀ ∈ K := hKconv hy₁ hy₂ ha.le hb.le hab
    let L : Set ℝ := {t : ℝ | x₀ + t • v ∈ K}
    have hLclosed : IsClosed L :=
      hKcomp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hLbdd : Bornology.IsBounded L := by
      obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall x₀
      refine Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mpr ⟨|R| / ‖v‖ + 1, fun t ht ↦ ?_⟩
      have hball := Metric.mem_closedBall.mp (hR ht)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hball
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have h1 : |t| ≤ R / ‖v‖ := (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr hball
      have h2 : R / ‖v‖ ≤ |R| / ‖v‖ :=
        div_le_div_of_nonneg_right (le_abs_self R) (norm_nonneg v)
      linarith
    have hLcomp : IsCompact L := Metric.isCompact_of_isClosed_isBounded hLclosed hLbdd
    have hbL : b ∈ L := by
      rw [mem_ofPred_eq]
      have ha' : a = 1 - b := by linarith
      have : x₀ + b • v = y₁ := by
        dsimp [x₀, v]; rw [ha']; module
      rwa [this]
    have hnaL : -a ∈ L := by
      rw [mem_ofPred_eq]
      have hb' : b = 1 - a := by linarith
      have : x₀ + (-a) • v = y₂ := by
        dsimp [x₀, v]; rw [hb']; module
      rwa [this]
    have hLne : L.Nonempty := ⟨b, hbL⟩
    set tmax : ℝ := sSup L
    set tmin : ℝ := sInf L
    have htmax_mem : tmax ∈ L := hLcomp.sSup_mem hLne
    have htmin_mem : tmin ∈ L := hLcomp.sInf_mem hLne
    have htmax_pos : 0 < tmax := lt_of_lt_of_le hb (le_csSup hLbdd.bddAbove hbL)
    have htmin_neg : tmin < 0 := lt_of_le_of_lt (csInf_le hLbdd.bddBelow hnaL) (by linarith)
    set z₁ : V := x₀ + tmax • v
    set z₂ : V := x₀ + tmin • v
    have hz₁ : z₁ ∈ K := htmax_mem
    have hz₂ : z₂ ∈ K := htmin_mem
    have hv_not_mem₁ : v ∉ parallelSubspace K z₁ := by
      rw [mem_parallelSubspace_iff hKconv hz₁]
      rintro ⟨ε, hε, hp, _⟩
      have hmemL : tmax + ε ∈ L := by
        rw [mem_ofPred_eq]
        have : x₀ + (tmax + ε) • v = z₁ + ε • v := by dsimp [z₁]; module
        rwa [this]
      have hle := le_csSup hLbdd.bddAbove hmemL
      linarith
    have hv_not_mem₂ : v ∉ parallelSubspace K z₂ := by
      rw [mem_parallelSubspace_iff hKconv hz₂]
      rintro ⟨ε, hε, _, hm⟩
      have hmemL : tmin - ε ∈ L := by
        rw [mem_ofPred_eq]
        have : x₀ + (tmin - ε) • v = z₂ - ε • v := by dsimp [z₂]; module
        rwa [this]
      have hle := csInf_le hLbdd.bddBelow hmemL
      linarith
    have hrep_face : ∀ {z : V} (hz : z ∈ K), v ∉ parallelSubspace K z →
        z ∈ convexHull ℝ (extremePoints ℝ K) := by
      intro z hz hv_not
      let W := parallelSubspace K z
      have hWne : W ≠ ⊤ := fun htop ↦
        hv_not (by have : v ∈ W := htop ▸ Submodule.mem_top; exact this)
      have hWm : Module.finrank ℝ W ≤ m :=
        Nat.lt_succ_iff.mp ((Submodule.finrank_lt hWne).trans_le hm)
      let F_W : Set W := {u : W | z + (u : V) ∈ generatedFace K z}
      have hFWconv : Convex ℝ F_W := by
        rintro u₁ hu₁ u₂ hu₂ α β hα hβ hαβ
        change z + (u₁ : V) ∈ generatedFace K z at hu₁
        change z + (u₂ : V) ∈ generatedFace K z at hu₂
        change z + ((α • u₁ + β • u₂ : W) : V) ∈ generatedFace K z
        have hcomb : z + ((α • u₁ + β • u₂ : W) : V) =
            α • (z + (u₁ : V)) + β • (z + (u₂ : V)) := by
          simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
          calc
            z + (α • (u₁ : V) + β • (u₂ : V))
              = (α + β) • z + α • (u₁ : V) + β • (u₂ : V) := by rw [hαβ]; module
            _ = α • (z + (u₁ : V)) + β • (z + (u₂ : V)) := by module
        rw [hcomb]
        exact convex_generatedFace hKconv z hu₁ hu₂ hα hβ hαβ
      have hK_lin_closed : IsLinearlyClosed K := fun p q ↦
        hKcomp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have hK_lin_bdd : IsLinearlyBounded K := fun p q hq ↦ by
        obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall p
        refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨|R| / ‖q‖ + 1, fun t ht ↦ ?_⟩
        have hb := Metric.mem_closedBall.mp (hR ht)
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hb
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        have h1 : |t| ≤ R / ‖q‖ := (le_div_iff₀ (norm_pos_iff.mpr hq)).mpr hb
        have h2 : R / ‖q‖ ≤ |R| / ‖q‖ :=
          div_le_div_of_nonneg_right (le_abs_self R) (norm_nonneg q)
        linarith
      have hFWclosed : IsLinearlyClosed F_W := by
        intro u w
        convert isLinearlyClosed_generatedFace hKconv hK_lin_closed hz (z + (u : V)) (w : V)
          using 1
        ext t
        change z + ((u + t • w : W) : V) ∈ generatedFace K z ↔
          z + (u : V) + t • (w : V) ∈ generatedFace K z
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, add_assoc]
      have hFWbdd : IsLinearlyBounded F_W := by
        intro u w hw
        convert isLinearlyBounded_generatedFace hK_lin_bdd z (z + (u : V)) (w : V)
          (fun h : (w : V) = 0 ↦ hw (Subtype.ext h)) using 1
        ext t
        change z + ((u + t • w : W) : V) ∈ generatedFace K z ↔
          z + (u : V) + t • (w : V) ∈ generatedFace K z
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, add_assoc]
      have hFWcomp : IsCompact F_W :=
        isCompact_of_convex_linearlyClosed_linearlyBounded hWm hFWconv hFWclosed hFWbdd
      have h0FW : (0 : W) ∈ F_W := by simpa [F_W] using mem_generatedFace_self hz
      have h0conv := mem_convexHull_extremePoints_of_isCompact hWm hFWcomp hFWconv 0 h0FW
      let ψ : W →ᵃ[ℝ] V :=
        { toFun := fun u ↦ z + (u : V)
          linear := W.subtype
          map_vadd' := fun w u ↦ by
            simp only [vadd_eq_add, Submodule.coe_subtype, Submodule.coe_add]
            module }
      have hψ_ext : ∀ u ∈ extremePoints ℝ F_W, ψ u ∈ extremePoints ℝ K := by
        intro u hu
        have hu_face : ψ u ∈ extremePoints ℝ (generatedFace K z) := by
          refine ⟨hu.1, fun w₁ hw₁ w₂ hw₂ hseg ↦ ?_⟩
          have hw₁W : w₁ - z ∈ W :=
            AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hw₁)
              (subset_affineSpan ℝ _ (mem_generatedFace_self hz))
          have hw₂W : w₂ - z ∈ W :=
            AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hw₂)
              (subset_affineSpan ℝ _ (mem_generatedFace_self hz))
          have hw₁F : (⟨w₁ - z, hw₁W⟩ : W) ∈ F_W := by
            change z + (w₁ - z) ∈ generatedFace K z
            rwa [add_sub_cancel]
          have hw₂F : (⟨w₂ - z, hw₂W⟩ : W) ∈ F_W := by
            change z + (w₂ - z) ∈ generatedFace K z
            rwa [add_sub_cancel]
          have heq := hu.2 hw₁F hw₂F (by
            obtain ⟨α, β, hα, hβ, hαβ, hmix⟩ := hseg
            refine ⟨α, β, hα, hβ, hαβ, Subtype.ext ?_⟩
            dsimp [ψ] at hmix
            simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
            have h1 : α • (w₁ - z) + β • (w₂ - z) = (α • w₁ + β • w₂) - (α + β) • z := by
              module
            rw [h1, hαβ, one_smul, hmix, add_sub_cancel_left])
          have hψeq := congrArg (fun q : W ↦ z + (q : V)) heq
          dsimp only at hψeq
          rwa [add_sub_cancel] at hψeq
        exact (isExtreme_generatedFace hKconv hz).extremePoints_subset_extremePoints hu_face
      have hmem_img : ψ 0 ∈ convexHull ℝ (ψ '' extremePoints ℝ F_W) := by
        rw [← ψ.image_convexHull]
        exact mem_image_of_mem ψ h0conv
      have hsub_hull : convexHull ℝ (ψ '' extremePoints ℝ F_W) ⊆
          convexHull ℝ (extremePoints ℝ K) :=
        convexHull_mono (image_subset_iff.mpr hψ_ext)
      simpa [ψ] using hsub_hull hmem_img
    have hz₁_hull := hrep_face hz₁ hv_not_mem₁
    have hz₂_hull := hrep_face hz₂ hv_not_mem₂
    have hdenom : 0 < tmax - tmin := by linarith
    have hx₀_comb : (-tmin / (tmax - tmin)) • z₁ + (tmax / (tmax - tmin)) • z₂ = x₀ := by
      have hc1 : -tmin / (tmax - tmin) + tmax / (tmax - tmin) = 1 := by
        field_simp [hdenom.ne']; ring
      have hc2 : (-tmin / (tmax - tmin)) * tmax + (tmax / (tmax - tmin)) * tmin = 0 := by
        field_simp [hdenom.ne']; ring
      calc
        (-tmin / (tmax - tmin)) • z₁ + (tmax / (tmax - tmin)) • z₂
          = (-tmin / (tmax - tmin) + tmax / (tmax - tmin)) • x₀ +
              ((-tmin / (tmax - tmin)) * tmax + (tmax / (tmax - tmin)) * tmin) • v := by
            dsimp [z₁, z₂]; module
        _ = x₀ := by rw [hc1, hc2]; module
    rw [← hx₀_comb]
    exact (convex_convexHull ℝ (extremePoints ℝ K)) hz₁_hull hz₂_hull
      (div_nonneg (by linarith) hdenom.le) (div_nonneg htmax_pos.le hdenom.le)
      (by field_simp [hdenom.ne']; ring)

section GeneralSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Klee's finite-dimensional Krein–Milman + Carathéodory representation: every point `y` of a
linearly closed, linearly bounded convex set `F` whose affine span has direction of
`finrank ≤ p` is a convex combination of at most `p + 1` extreme points of `F`
(Klee 1963, result (3)). -/
theorem exists_convexHull_extremePoints_le_of_finrank {F : Set E} (hFconv : Convex ℝ F)
    (hFclosed : IsLinearlyClosed F) (hFbdd : IsLinearlyBounded F)
    [Module.Finite ℝ (affineSpan ℝ F).direction] {p : ℕ}
    (hdim : Module.finrank ℝ (affineSpan ℝ F).direction ≤ p) {y : E} (hy : y ∈ F) :
    ∃ (n : ℕ) (_hn : n ≤ p + 1) (w : Fin n → ℝ) (e : Fin n → E),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, e i ∈ extremePoints ℝ F) ∧ ∑ i, w i • e i = y := by
  let V := (affineSpan ℝ F).direction
  let k : ℕ := Module.finrank ℝ V
  have hk : k ≤ p := hdim
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hk0
    have hy_ext : y ∈ extremePoints ℝ F := by
      refine ⟨hy, fun f₁ hf₁ _ _ _ ↦ ?_⟩
      have hf₁V : f₁ - y ∈ V :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hf₁) (subset_affineSpan ℝ _ hy)
      exact sub_eq_zero.mp (congrArg Subtype.val (@Subsingleton.elim V hsub ⟨f₁ - y, hf₁V⟩ 0))
    exact ⟨1, Nat.le_add_left 1 p, fun _ ↦ 1, fun _ ↦ y,
      fun _ ↦ zero_le_one, by simp, fun _ ↦ hy_ext, by simp⟩
  have hfin_pi : Module.finrank ℝ (Fin k → ℝ) = k :=
    (Module.finrank_pi (R := ℝ)).trans (Fintype.card_fin k)
  let φ : V ≃ₗ[ℝ] (Fin k → ℝ) :=
    LinearEquiv.ofFinrankEq V (Fin k → ℝ) hfin_pi.symm
  let K : Set (Fin k → ℝ) := {u | y + (φ.symm u : E) ∈ F}
  have h0K : (0 : Fin k → ℝ) ∈ K := by simpa [K] using hy
  have hKconv : Convex ℝ K := by
    rintro u₁ hu₁ u₂ hu₂ a b ha hb hab
    change y + (φ.symm u₁ : E) ∈ F at hu₁
    change y + (φ.symm u₂ : E) ∈ F at hu₂
    change y + (φ.symm (a • u₁ + b • u₂) : E) ∈ F
    have hcomb : y + (φ.symm (a • u₁ + b • u₂) : E) =
        a • (y + (φ.symm u₁ : E)) + b • (y + (φ.symm u₂ : E)) := by
      simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower]
      calc
        y + (a • (φ.symm u₁ : E) + b • (φ.symm u₂ : E))
          = (a + b) • y + a • (φ.symm u₁ : E) + b • (φ.symm u₂ : E) := by rw [hab]; module
        _ = a • (y + (φ.symm u₁ : E)) + b • (y + (φ.symm u₂ : E)) := by module
    rw [hcomb]
    exact hFconv hu₁ hu₂ ha hb hab
  have hKclosed : IsLinearlyClosed K := by
    intro u v
    convert hFclosed (y + (φ.symm u : E)) (φ.symm v : E) using 1
    ext t
    change y + (φ.symm (u + t • v) : E) ∈ F ↔ y + (φ.symm u : E) + t • (φ.symm v : E) ∈ F
    simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower, add_assoc]
  have hKbdd : IsLinearlyBounded K := by
    intro u v hv
    have hv' : (φ.symm v : E) ≠ 0 :=
      fun h ↦ hv (φ.symm.map_eq_zero_iff.mp (Subtype.ext h))
    convert hFbdd (y + (φ.symm u : E)) (φ.symm v : E) hv' using 1
    ext t
    change y + (φ.symm (u + t • v) : E) ∈ F ↔ y + (φ.symm u : E) + t • (φ.symm v : E) ∈ F
    simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower, add_assoc]
  have hKcomp : IsCompact K :=
    isCompact_of_convex_linearlyClosed_linearlyBounded
      (le_of_eq hfin_pi) hKconv hKclosed hKbdd
  have h0hull : (0 : Fin k → ℝ) ∈ convexHull ℝ (extremePoints ℝ K) :=
    mem_convexHull_extremePoints_of_isCompact
      (le_of_eq hfin_pi) hKcomp hKconv 0 h0K
  obtain ⟨ι, hfin, z, w, hz_ext, haff, hw_pos, hw_sum, hz_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0hull
  have hcard : Fintype.card ι ≤ k + 1 := by
    have hle := AffineIndependent.card_le_finrank_succ haff
    exact hle.trans (Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq hfin_pi) 1)
  let equiv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ψ : (Fin k → ℝ) →ᵃ[ℝ] E :=
    { toFun := fun u ↦ y + (φ.symm u : E)
      linear := V.subtype.comp φ.symm.toLinearMap
      map_vadd' := fun w u ↦ by
        simp only [vadd_eq_add, LinearMap.coe_comp, Submodule.coe_subtype,
          LinearEquiv.coe_coe, Function.comp_apply, map_add, Submodule.coe_add]
        module }
  have hψ_ext : ∀ u ∈ extremePoints ℝ K, ψ u ∈ extremePoints ℝ F := by
    intro u hu
    refine ⟨hu.1, fun f₁ hf₁ f₂ hf₂ hseg ↦ ?_⟩
    have hf₁V : f₁ - y ∈ V :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hf₁) (subset_affineSpan ℝ _ hy)
    have hf₂V : f₂ - y ∈ V :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hf₂) (subset_affineSpan ℝ _ hy)
    have hf₁K : φ ⟨f₁ - y, hf₁V⟩ ∈ K := by
      change y + (φ.symm (φ ⟨f₁ - y, hf₁V⟩) : E) ∈ F
      rw [LinearEquiv.symm_apply_apply]
      dsimp only
      rwa [add_sub_cancel]
    have hf₂K : φ ⟨f₂ - y, hf₂V⟩ ∈ K := by
      change y + (φ.symm (φ ⟨f₂ - y, hf₂V⟩) : E) ∈ F
      rw [LinearEquiv.symm_apply_apply]
      dsimp only
      rwa [add_sub_cancel]
    have heq := hu.2 hf₁K hf₂K (by
      obtain ⟨a, b, ha, hb, hab, hmix⟩ := hseg
      refine ⟨a, b, ha, hb, hab, ?_⟩
      apply φ.symm.injective
      apply Subtype.ext
      simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
        LinearEquiv.symm_apply_apply]
      dsimp [ψ] at hmix
      have h1 : a • (f₁ - y) + b • (f₂ - y) = (a • f₁ + b • f₂) - (a + b) • y := by module
      rw [h1, hab, one_smul, hmix, add_sub_cancel_left])
    have hψeq := congrArg ψ heq
    simpa [ψ] using hψeq
  refine ⟨Fintype.card ι, hcard.trans (Nat.add_le_add_right hk 1),
    fun i ↦ w (equiv i), fun i ↦ ψ (z (equiv i)),
    fun i ↦ (hw_pos (equiv i)).le, ?_,
    fun i ↦ hψ_ext _ (hz_ext (mem_range_self (equiv i))), ?_⟩
  · simpa [equiv] using (Equiv.sum_comp equiv w).trans hw_sum
  · have hsum_eq : ∑ i : Fin (Fintype.card ι), w (equiv i) • ψ (z (equiv i)) =
        ∑ i : ι, w i • ψ (z i) := Equiv.sum_comp equiv (fun i ↦ w i • ψ (z i))
    rw [hsum_eq]
    calc
      ∑ i : ι, w i • ψ (z i) = ∑ i : ι, (w i • y + w i • (φ.symm (z i) : E)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [ψ]; rw [smul_add]
      _ = (∑ i : ι, w i) • y + (φ.symm (∑ i : ι, w i • z i) : E) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_smul, map_sum, Submodule.coe_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, Submodule.coe_smul_of_tower]
      _ = y := by rw [hw_sum, one_smul, hz_comb, map_zero, Submodule.coe_zero, add_zero]

/-- Dubins's theorem (1962) on extreme points of linear sections: if `x` is an extreme point of
`C ∩ {z | L z = α}` for a linear map `L : E →ₗ[ℝ] (Fin d → ℝ)` and `generatedFace C x` is
linearly closed and linearly bounded, then `x` is a convex combination of at most `d + 1`
extreme points of `C`. -/
theorem dubins_extremePoint_inter_linear {d : ℕ} {C : Set E} (hC : Convex ℝ C)
    (hclosed : IsLinearlyClosed C) (hbdd : IsLinearlyBounded C)
    (L : E →ₗ[ℝ] (Fin d → ℝ)) (α : Fin d → ℝ)
    {x : E} (hx : x ∈ extremePoints ℝ (C ∩ {z | L z = α})) :
    ∃ (n : ℕ) (_hn : n ≤ d + 1) (w : Fin n → ℝ) (e : Fin n → E),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, e i ∈ extremePoints ℝ C) ∧ ∑ i, w i • e i = x := by
  obtain ⟨⟨hxC, hxL⟩, hxext⟩ := hx
  have hdisj : Disjoint (parallelSubspace C x) (LinearMap.ker L) := by
    rw [Submodule.disjoint_def]
    intro v hvV hvK
    obtain ⟨ε, hε, hp, hm⟩ := (mem_parallelSubspace_iff hC hxC).mp hvV
    rw [LinearMap.mem_ker] at hvK
    have hpH : x + ε • v ∈ C ∩ {z | L z = α} :=
      ⟨hp, by rw [mem_ofPred_eq, map_add, map_smul, hxL, hvK, smul_zero, add_zero]⟩
    have hmH : x - ε • v ∈ C ∩ {z | L z = α} :=
      ⟨hm, by rw [mem_ofPred_eq, map_sub, map_smul, hxL, hvK, smul_zero, sub_zero]⟩
    have hseg : x ∈ openSegment ℝ (x + ε • v) (x - ε • v) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      module
    have heq := hxext hpH hmH hseg
    have hzero : ε • v = 0 := add_eq_left.mp heq
    rcases smul_eq_zero.mp hzero with hε0 | hv0
    · exact absurd hε0 hε.ne'
    · exact hv0
  have hinj : Function.Injective (L.comp (parallelSubspace C x).subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hvV⟩ hker
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply] at hker
    have hv0 : v = 0 := Submodule.disjoint_def.mp hdisj v hvV hker
    exact Subtype.ext hv0
  have : Module.Finite ℝ (affineSpan ℝ (generatedFace C x)).direction :=
    Module.Finite.of_injective (L.comp (parallelSubspace C x).subtype) hinj
  have hdim : Module.finrank ℝ (affineSpan ℝ (generatedFace C x)).direction ≤ d := by
    change Module.finrank ℝ (parallelSubspace C x) ≤ d
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_pi] using hle
  obtain ⟨n, hn, w, e, hw0, hw1, he_face, hcomb⟩ :=
    exists_convexHull_extremePoints_le_of_finrank (convex_generatedFace hC x)
      (isLinearlyClosed_generatedFace hC hclosed hxC)
      (isLinearlyBounded_generatedFace hbdd x) hdim (mem_generatedFace_self hxC)
  refine ⟨n, hn, w, e, hw0, hw1, fun i ↦ ?_, hcomb⟩
  exact (isExtreme_generatedFace hC hxC).extremePoints_subset_extremePoints (he_face i)

end GeneralSpace

end FiniteDimExtreme

end Papers.arxiv_2512_17511
