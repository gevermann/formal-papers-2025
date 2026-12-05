module

public import PaperLib.Combinatorics.Graphing.BalancedOrientation
public import PaperLib.Combinatorics.Graphing.EdgeColoring
public import PaperLib.Combinatorics.Graphing.Schreier
public import Papers.arxiv_2512_17071.EdgeCondExp
public import Papers.arxiv_2512_17071.Elimination
public import Papers.arxiv_2512_17071.GraphEdgeSwap
public import Papers.arxiv_2512_17071.SurgeryColorComb

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.MetricSpace.Contracting

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Inverse-Limit Stabilization and Gram-Boundedness Bridges

Provides reusable bridge theorems connecting finite-level structures along a `d`-proper inverse
tower to the inverse-limit graphing `invLimGraphing_of_summable_nonLocalIso`:

1. **Gram-matrix `GramBounded` criteria**: almost-orthonormal perturbations
   (`gramBounded_of_almost_ortho`), positive scalar multiples of the identity
   (`gramBounded_const_mul_one`), and the `(d - 1) × (d - 1)` bipartite edge-coloring Gram matrix
   (`gramBounded_color_gram`).
2. **Inner-product convergence**: convergence of `finiteEdgeInner` to the `L^2(η)` inner product of
   stabilized edge limits (`tendsto_finiteEdgeInner_stabilizedEdgeLimit`).
3. **Stabilized balanced orientations and Schreier decorations**: lifting finite balanced
   orientations (`isBalancedOrientation_stabilizedEdgeLimit`) and finite Schreier decorations
   (`isSchreierDecoration_stabilizedEdgeLimit`) to the inverse-limit graphing.
4. **Stabilized bipartitions and proper edge colorings**: inverse-limit bipartition
   (`invLimBicolPart`, `isBipartite_invLimGraphing_of_bicol`), Borel-measurable stabilized proper
   edge coloring (`stabilizedEdgeColor`, `isProperEdgeColoring_stabilizedEdgeColor`), and a.e.
   coincidence with stabilized bipartite color circulations
   (`bipartiteMatchingCirc_matchingOfColor_ae_eq_stabilizedEdgeLimit`).

Proven under standard Lean axioms.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology Papers.arxiv_2512_17071

namespace Papers.arxiv_2512_17071

section GramBoundedCriteria

/-- A `k × k` real matrix within entrywise distance `1 / (2k)` of the identity matrix satisfies
`GramBounded` with constant `2k` via Banach fixed-point contraction in `ℓ^∞`. -/
theorem gramBounded_of_almost_ortho {k : ℕ} (hk : 1 ≤ k) (G_mat : Matrix (Fin k) (Fin k) ℝ)
    (hdiag : ∀ i : Fin k, |G_mat i i - 1| ≤ 1 / (2 * (k : ℝ)))
    (hoff : ∀ i j : Fin k, i ≠ j → |G_mat i j| ≤ 1 / (2 * (k : ℝ))) :
    GramBounded G_mat (2 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let A₀ : Matrix (Fin k) (Fin k) ℝ := G_mat - 1
  have hA₀ : ∀ i j : Fin k, |A₀ i j| ≤ 1 / (2 * (k : ℝ)) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa [A₀, Matrix.one_apply_eq] using hdiag i
    · simpa [A₀, Matrix.one_apply_ne hij] using hoff i j hij
  have hA₀_row : ∀ (v : Fin k → ℝ) (i : Fin k), |∑ j : Fin k, A₀ i j * v j| ≤ (1 / 2) * ‖v‖ := by
    intro v i
    calc |∑ j : Fin k, A₀ i j * v j|
        ≤ ∑ j : Fin k, |A₀ i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, (1 / (2 * (k : ℝ))) * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hA₀ i j) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
            (abs_nonneg _) (by positivity)
      _ = (k : ℝ) * ((1 / (2 * (k : ℝ))) * ‖v‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (1 / 2) * ‖v‖ := by field_simp [hk_ne]
  rw [mul_comm (2 : ℝ) (k : ℝ)]
  refine gramBounded_of_entry_bound G_mat 2 fun δ hδ b hb ↦ ?_
  let T : (Fin k → ℝ) → (Fin k → ℝ) := fun x i ↦ b i - ∑ j : Fin k, A₀ i j * x j
  have hT_lip : LipschitzWith (1 / 2 : ℝ≥0) T := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    have hdiff : (T x - T y) i = ∑ j : Fin k, A₀ i j * (y - x) j := by
      simp only [T, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
    rw [Real.norm_eq_abs, hdiff]
    simpa [norm_sub_rev] using hA₀_row (y - x) i
  have hT_con : ContractingWith (1 / 2 : ℝ≥0) T := ⟨by norm_num, hT_lip⟩
  let x : Fin k → ℝ := hT_con.fixedPoint T
  have hx_fix : T x = x := hT_con.fixedPoint_isFixedPt
  refine ⟨x, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hxi : b i - ∑ j : Fin k, A₀ i j * x j = x i := congrFun hx_fix i
    have hG : ∀ j : Fin k, G_mat i j * x j =
        (1 : Matrix (Fin k) (Fin k) ℝ) i j * x j + A₀ i j * x j := fun j ↦ by
      simp only [A₀, Matrix.sub_apply]; ring
    simp_rw [hG, Finset.sum_add_distrib]
    have hone : ∑ j : Fin k, (1 : Matrix (Fin k) (Fin k) ℝ) i j * x j = x i := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp [Matrix.one_apply_eq]
    rw [hone]; linarith
  · have hx_norm : ‖x‖ ≤ δ + (1 / 2) * ‖x‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      have hxi : x i = b i - ∑ j : Fin k, A₀ i j * x j := (congrFun hx_fix i).symm
      rw [Real.norm_eq_abs, hxi]
      exact (abs_sub _ _).trans (add_le_add (hb i) (hA₀_row x i))
    have hx_le : ‖x‖ ≤ 2 * δ := by linarith
    exact (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j : |x j| ≤ ‖x‖).trans hx_le

/-- A positive scalar multiple `c • 1` of the `r × r` identity matrix satisfies `GramBounded` with
constant `r / c`. -/
theorem gramBounded_const_mul_one {r : ℕ} {c : ℝ} (hc : 0 < c) :
    GramBounded (c • (1 : Matrix (Fin r) (Fin r) ℝ)) ((r : ℝ) / c) := by
  have hc_ne : c ≠ 0 := hc.ne'
  rw [div_eq_mul_one_div]
  refine gramBounded_of_entry_bound _ (1 / c) fun δ _ b hb ↦ ?_
  refine ⟨fun j ↦ b j / c, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hji)])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact mul_div_cancel₀ (b i) hc_ne
  · rw [abs_div, abs_of_pos hc, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (hb j) hc.le

/-- The `(d - 1) × (d - 1)` Gram matrix of `d - 1` bipartite edge-coloring circulations (diagonal
`1 / (d - 1)` and off-diagonal `-1 / (d - 1)^2`) satisfies `GramBounded` with constant
`(d - 1)^3`. -/
theorem gramBounded_color_gram {d : ℕ} (hd : 3 ≤ d)
    (G_mat : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (hdiag : ∀ i : Fin (d - 1), G_mat i i = 1 / ((d - 1 : ℕ) : ℝ))
    (hoff : ∀ i j : Fin (d - 1), i ≠ j → G_mat i j = -(1 / (((d - 1 : ℕ) : ℝ) ^ 2))) :
    GramBounded G_mat (((d - 1 : ℕ) : ℝ) ^ 3) := by
  set m : ℝ := ((d - 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hd_eq : (d : ℝ) = m + 1 := by
    simp only [m]
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  rw [show m ^ 3 = m * m ^ 2 by ring]
  refine gramBounded_of_entry_bound G_mat (m ^ 2) fun δ hδ b hb ↦ ?_
  let S : ℝ := ∑ j : Fin (d - 1), b j
  let x : Fin (d - 1) → ℝ := fun j ↦ (m ^ 2 / (d : ℝ)) * (b j + S)
  have hsum_x : ∑ j : Fin (d - 1), x j = m ^ 2 * S := by
    have hsum_add : ∑ j : Fin (d - 1), (b j + S) = (d : ℝ) * S := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hd_eq]
      ring
    simp only [x, ← Finset.mul_sum, hsum_add]
    field_simp [hd_ne]
  refine ⟨x, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hsplit : ∀ j : Fin (d - 1), G_mat i j * x j =
        (if j = i then ((d : ℝ) / m ^ 2) * x i else 0) - (1 / m ^ 2) * x j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl, hdiag j, hd_eq]; field_simp [hm_ne]; ring
      · rw [ite_eq_right hji, hoff i j (Ne.symm hji)]; ring
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, hsum_x]
    simp only [x]
    field_simp [hm_ne, hd_ne]
    ring
  · have hS_le : |S| ≤ m * δ := by
      calc |S| ≤ ∑ k : Fin (d - 1), |b k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin (d - 1), δ := Finset.sum_le_sum fun k _ ↦ hb k
        _ = m * δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hadd_le : |b j + S| ≤ (d : ℝ) * δ := by
      calc |b j + S| ≤ |b j| + |S| := abs_add_le _ _
        _ ≤ δ + m * δ := add_le_add (hb j) hS_le
        _ = (d : ℝ) * δ := by rw [hd_eq]; ring
    simp only [x, abs_mul, abs_of_pos (div_pos (sq_pos_of_pos hm_pos) hd_pos)]
    calc (m ^ 2 / (d : ℝ)) * |b j + S|
        ≤ (m ^ 2 / (d : ℝ)) * ((d : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hadd_le (by positivity)
      _ = m ^ 2 * δ := by field_simp [hd_ne]

end GramBoundedCriteria

section InnerProductConvergence

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
  [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]

/-- Finite-level inner products `finiteEdgeInner (G n) (α₁ n) (α₂ n)` of uniformly bounded,
stabilizing edge-function sequences converge to the `L^2(η)` inner product of their stabilized
limits on the inverse-limit graphing. -/
theorem tendsto_finiteEdgeInner_stabilizedEdgeLimit {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (α₁ α₂ : ∀ n, V n × V n → ℝ) (U₁ U₂ : ∀ n, Set (V (n + 1)))
    (hsumm₁ : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U₁ n)).toReal))
    (hsumm₂ : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U₂ n)).toReal))
    (hstab₁ : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U₁ n → v ∉ U₁ n →
      α₁ (n + 1) (u, v) = α₁ n (f n u, f n v))
    (hstab₂ : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U₂ n → v ∉ U₂ n →
      α₂ (n + 1) (u, v) = α₂ n (f n u, f n v))
    {M₁ M₂ : ℝ}
    (hbound₁ : ∀ n u v, (G n).Adj u v → |α₁ n (u, v)| ≤ M₁)
    (hbound₂ : ∀ n u v, (G n).Adj u v → |α₂ n (u, v)| ≤ M₂)
    (α₁_lim α₂_lim :
      Lp ℝ 2 (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure)
    (h₁_ae : (α₁_lim : InvLimVert V f × InvLimVert V f → ℝ)
      =ᵐ[(invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure]
      stabilizedEdgeLimit f α₁)
    (h₂_ae : (α₂_lim : InvLimVert V f × InvLimVert V f → ℝ)
      =ᵐ[(invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).edgeMeasure]
      stabilizedEdgeLimit f α₂) :
    Tendsto (fun n ↦ finiteEdgeInner (G n) (α₁ n) (α₂ n)) atTop
      (𝓝 (@inner ℝ _ _ α₁_lim α₂_lim)) := by
  let 𝒢 := invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij
  have hedge : 𝒢.edgeMeasure = invLimEdgeMeasure G f hprop :=
    invLimGraphing_edgeMeasure_eq hprop hd hsumm_bij
  have ht₁ := tendsto_Lp_stabilizedEdgeLimit hprop α₁ U₁ hsumm₁ hstab₁ hbound₁
  have ht₂ := tendsto_Lp_stabilizedEdgeLimit hprop α₂ U₂ hsumm₂ hstab₂ hbound₂
  have hinner := ht₁.inner (𝕜 := ℝ) ht₂
  have hfun_eq : (fun n ↦ @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _
      ((memLp_liftEdgeFun G f hprop n (α₁ n) 2).toLp (liftEdgeFun f n (α₁ n)))
      ((memLp_liftEdgeFun G f hprop n (α₂ n) 2).toLp (liftEdgeFun f n (α₂ n)))) =
      fun n ↦ finiteEdgeInner (G n) (α₁ n) (α₂ n) :=
    funext fun n ↦ inner_toLp_liftEdgeFun_eq_finiteEdgeInner G f hprop n (α₁ n) (α₂ n)
  have hlim_eq : @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _
      ((memLp_stabilizedEdgeLimit_of_bound G f hprop α₁ hbound₁ 2).toLp (stabilizedEdgeLimit f α₁))
      ((memLp_stabilizedEdgeLimit_of_bound G f hprop α₂ hbound₂ 2).toLp
        (stabilizedEdgeLimit f α₂)) =
      @inner ℝ _ _ α₁_lim α₂_lim := by
    have hL : @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _
        ((memLp_stabilizedEdgeLimit_of_bound G f hprop α₁ hbound₁ 2).toLp
          (stabilizedEdgeLimit f α₁))
        ((memLp_stabilizedEdgeLimit_of_bound G f hprop α₂ hbound₂ 2).toLp
          (stabilizedEdgeLimit f α₂)) =
        ∫ p, @inner ℝ ℝ _ (stabilizedEdgeLimit f α₁ p) (stabilizedEdgeLimit f α₂ p)
          ∂(invLimEdgeMeasure G f hprop) := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_stabilizedEdgeLimit_of_bound G f hprop α₁ hbound₁ 2).coeFn_toLp,
        (memLp_stabilizedEdgeLimit_of_bound G f hprop α₂ hbound₂ 2).coeFn_toLp] with p hp₁ hp₂
      rw [hp₁, hp₂]
    have hR : @inner ℝ _ _ α₁_lim α₂_lim =
        ∫ p, @inner ℝ ℝ _ (stabilizedEdgeLimit f α₁ p) (stabilizedEdgeLimit f α₂ p)
          ∂𝒢.edgeMeasure := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h₁_ae, h₂_ae] with p hq₁ hq₂
      rw [hq₁, hq₂]
    rw [hL, hR, hedge]
  rwa [hfun_eq, hlim_eq] at hinner

end InnerProductConvergence

section StabilizedStructures

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
  [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]

private lemma ae_mem_adjSet_invLimEdge (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n)
    {d : ℕ} (hprop : IsDProperSeq G f d) :
    ∀ᵐ p ∂invLimEdgeMeasure G f hprop, p ∈ (invLimGraph G f).adjSet :=
  ae_iff.mpr (invLimEdgeMeasure_compl_adjSet G f hprop)

private lemma ae_goodTail_and_ball_compl {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (U : ∀ n, Set (V (n + 1)))
    (hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal)) :
    ∀ᵐ x ∂invLimVertexMeasure G f hprop, ∃ m : ℕ, x ∈ goodTail G f m ∧
      ∀ n : ℕ, m ≤ n → ∀ y : InvLimVert V f, (invLimGraph G f).Adj x y →
        x.1 (n + 1) ∉ U n ∧ y.1 (n + 1) ∉ U n := by
  classical
  let U' : ∀ n, Set (V (n + 1)) := fun n ↦
    U n ∪ {u : V (n + 1) | ∃ v : V (n + 1), (G (n + 1)).Adj u v ∧ v ∈ U n}
  have hsumU : (∑' n : ℕ, vertexLevelMeasure V (n + 1) (U n)) ≠ ∞ := by
    refine tsum_ennreal_ne_top_of_toReal_summable (fun n ↦ ?_) hsumm_U
    rw [vertexLevelMeasure_apply]
    exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hle_U' : ∀ n, vertexLevelMeasure V (n + 1) (U' n) ≤
      (1 + d : ℝ≥0∞) * vertexLevelMeasure V (n + 1) (U n) := fun n ↦ by
    let B : Set (V (n + 1)) := {u | ∃ v, (G (n + 1)).Adj u v ∧ v ∈ U n}
    have hBcard : B.ncard ≤ d * (U n).ncard := by
      calc B.ncard ≤ (⋃ v ∈ (U n).toFinset, (G (n + 1)).neighborSet v).ncard :=
            Set.ncard_le_ncard (fun _ ⟨_, huv, hvU⟩ ↦
              Set.mem_biUnion (Set.mem_toFinset.mpr hvU) huv.symm) (Set.toFinite _)
        _ = ((U n).toFinset.biUnion fun v ↦ ((G (n + 1)).neighborSet v).toFinset).card := by
            rw [← Set.ncard_coe_finset]; congr 1; ext u; simp
        _ ≤ ∑ v ∈ (U n).toFinset, (((G (n + 1)).neighborSet v).toFinset).card :=
            Finset.card_biUnion_le
        _ = d * (U n).ncard := by
            simp_rw [fun v ↦ show (((G (n + 1)).neighborSet v).toFinset).card = d from by
              rw [← Set.ncard_coe_finset, Set.coe_toFinset]
              exact isDProperSeq_reg hprop (n + 1) v]
            rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_coe_finset, Set.coe_toFinset]
    calc vertexLevelMeasure V (n + 1) (U' n)
        ≤ vertexLevelMeasure V (n + 1) (U n) + vertexLevelMeasure V (n + 1) B :=
          measure_union_le _ _
      _ ≤ vertexLevelMeasure V (n + 1) (U n) + (d : ℝ≥0∞) * vertexLevelMeasure V (n + 1) (U n) := by
          gcongr; rw [vertexLevelMeasure_apply, vertexLevelMeasure_apply, mul_div_assoc',
            ← Nat.cast_mul]; gcongr
      _ = (1 + d : ℝ≥0∞) * vertexLevelMeasure V (n + 1) (U n) := by ring
  have hsumS' : (∑' n : ℕ, invLimVertexMeasure G f hprop
      (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) (n + 1) ⁻¹' U' n)) ≠ ∞ := by
    simp_rw [fun n ↦ (measurePreserving_proj_vertex hprop (n + 1)).measure_preimage
      MeasurableSet.of_discrete.nullMeasurableSet]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.natCast_ne_top d⟩) hsumU) ?_
    rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hle_U'
  filter_upwards [ae_eventually_mem_goodTail hprop hsumm_bij,
    MeasureTheory.ae_eventually_notMem hsumS'] with x ⟨m₁, hm₁⟩ hxU'
  obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp hxU'
  refine ⟨max m₁ m₂, goodTail_mono (le_max_left m₁ m₂) hm₁, fun n hn y hxy ↦ ?_⟩
  have hxnot : x.1 (n + 1) ∉ U' n := hm₂ n ((le_max_right m₁ m₂).trans hn)
  exact ⟨fun h ↦ hxnot (Or.inl h),
    fun h ↦ hxnot (Or.inr ⟨y.1 (n + 1), (invLimGraph_adj G f).mp hxy (n + 1), h⟩)⟩

omit [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)] [∀ n, MeasurableSpace (V n)]
  [∀ n, MeasurableSingletonClass (V n)] in
private lemma stabilizedEdgeLimit_eq_level_of_not_mem {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1)))
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    {x y : InvLimVert V f} (hxy : (invLimGraph G f).Adj x y) {m : ℕ}
    (hm : ∀ n : ℕ, m ≤ n → x.1 (n + 1) ∉ U n ∧ y.1 (n + 1) ∉ U n) :
    stabilizedEdgeLimit f α (x, y) = α m (x.1 m, y.1 m) := by
  refine (stabilizedEdgeLimit_eq_of_eventually_const f α (N := m) fun n hn ↦ ?_).trans
    (liftEdgeFun_apply ..)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => rfl
  | succ k ih =>
    have hnot := hm (m + k) (Nat.le_add_right m k)
    have hadj : (G (m + k + 1)).Adj (x.1 (m + k + 1)) (y.1 (m + k + 1)) :=
      (invLimGraph_adj G f).mp hxy (m + k + 1)
    have hb1 : f (m + k) (x.1 (m + k + 1)) = x.1 (m + k) := by
      rw [← bondSeq_succ_self f (m + k)]; exact x.bond (Nat.le_succ (m + k))
    have hb2 : f (m + k) (y.1 (m + k + 1)) = y.1 (m + k) := by
      rw [← bondSeq_succ_self f (m + k)]; exact y.bond (Nat.le_succ (m + k))
    rw [← Nat.add_assoc, liftEdgeFun_apply, hstab (m + k) _ _ hadj hnot.1 hnot.2, hb1, hb2]
    exact (liftEdgeFun_apply f (m + k) (α (m + k)) (x, y)).symm.trans (ih (Nat.le_add_right m k))

/-- A sequence of finite balanced orientations stabilizing outside summable bad vertex sets lifts to
a balanced orientation on the inverse-limit graphing. -/
theorem isBalancedOrientation_stabilizedEdgeLimit {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (o : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1)))
    (hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      o (n + 1) (u, v) = o n (f n u, f n v))
    (ho : ∀ n, (G n).IsBalancedOrientation (o n)) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).IsBalancedOrientation
      (stabilizedEdgeLimit f o) := by
  classical
  have hbound : ∀ n u v, (G n).Adj u v → |o n (u, v)| ≤ 1 := fun n u v huv ↦ by
    rcases (ho n).2.1 u v huv with h | h <;> norm_num [h]
  have hcirc : ∀ n, IsFiniteCirculation (G n) (o n) := fun n ↦ by
    refine isFiniteCirculation_iff.mpr ⟨fun u v _ ↦ (ho n).1 u v, fun u ↦ ?_⟩
    obtain ⟨hfin, hsum⟩ := (ho n).2.2 u
    rw [finiteVertexSum_eq_sum_neighborFinset]
    rwa [show hfin.toFinset = (G n).neighborFinset u by ext v; simp] at hsum
  refine SimpleGraph.Graphing.isBalancedOrientation_iff.mpr
    ⟨isCirculation_stabilizedEdgeLimit hprop hd hsumm_bij o U hsumm_U hstab hbound hcirc, ?_⟩
  rw [invLimGraphing_edgeMeasure_eq hprop hd hsumm_bij]
  filter_upwards [ae_eventually_eq_stabilizedEdgeLimit hprop o U hsumm_U hstab,
    ae_mem_adjSet_invLimEdge G f hprop] with p hp hpadj
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hp
  rw [← hN N le_rfl, liftEdgeFun_apply]
  exact (ho N).2.1 (p.1.1 N) (p.2.1 N) ((invLimGraph_adj G f).mp hpadj N)

/-- A sequence of finite `d`-label Schreier decorations stabilizing outside summable bad vertex
sets lifts to a `d`-label Schreier decoration on the inverse-limit graphing. -/
theorem isSchreierDecoration_stabilizedEdgeLimit {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f (2 * d)) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (α : Fin d → ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1)))
    (hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hstab : ∀ c n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α c (n + 1) (u, v) = α c n (f n u, f n v))
    (hsch : ∀ n, IsFiniteSchreierDecoration (G n) d (fun c ↦ α c n)) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop (by omega) hsumm_bij).IsSchreierDecoration
      d (fun c ↦ stabilizedEdgeLimit f (α c)) := by
  have : StandardBorelSpace (InvLimVert V f) := standardBorelSpace_invLimVert f
  let 𝒢 := invLimGraphing_of_summable_nonLocalIso G f hprop (by omega) hsumm_bij
  have hedge : 𝒢.edgeMeasure = invLimEdgeMeasure G f hprop :=
    invLimGraphing_edgeMeasure_eq hprop (by omega) hsumm_bij
  refine SimpleGraph.Graphing.IsSchreierDecoration.of_aestronglyMeasurable 𝒢
    (fun c ↦ (measurable_stabilizedEdgeLimit f (α c)).aestronglyMeasurable)
    (fun c ↦ ?_) (fun c ↦ ?_) (fun c₁ c₂ hne ↦ ?_) ?_ ?_
  · rw [hedge]
    exact stabilizedEdgeLimit_ae_swap hprop (α c) U hsumm_U (hstab c)
      fun n u v _ ↦ (hsch n).1 c u v
  · rw [hedge]
    filter_upwards [ae_eventually_eq_stabilizedEdgeLimit hprop (α c) U hsumm_U (hstab c)]
      with p hp
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hp
    rw [← hN N le_rfl, liftEdgeFun_apply]
    have hmem := (hsch N).2.2.1 c (p.1.1 N) (p.2.1 N)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;> simp [h]
  · rw [hedge]
    filter_upwards [ae_eventually_eq_stabilizedEdgeLimit hprop (α c₁) U hsumm_U (hstab c₁),
      ae_eventually_eq_stabilizedEdgeLimit hprop (α c₂) U hsumm_U (hstab c₂),
      ae_mem_adjSet_invLimEdge G f hprop] with p hp₁ hp₂ hpadj
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hp₁
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hp₂
    let N := max N₁ N₂
    rw [← hN₁ N (le_max_left N₁ N₂), ← hN₂ N (le_max_right N₁ N₂),
      liftEdgeFun_apply, liftEdgeFun_apply]
    obtain ⟨_, _, huniq⟩ := (hsch N).2.2.2.1 _ _ ((invLimGraph_adj G f).mp hpadj N)
    by_cases h1 : α c₁ N (p.1.1 N, p.2.1 N) = 0
    · exact Or.inl h1
    · right; by_contra h2; exact hne ((huniq c₁ h1).trans (huniq c₂ h2).symm)
  · rw [hedge]
    filter_upwards [ae_all_iff.mpr fun c ↦
        ae_eventually_eq_stabilizedEdgeLimit hprop (α c) U hsumm_U (hstab c),
      ae_mem_adjSet_invLimEdge G f hprop] with p hp hpadj
    choose N_fn hN_fn using fun c : Fin d ↦ Filter.eventually_atTop.mp (hp c)
    let N := Finset.univ.sup N_fn
    have hEq : ∀ c : Fin d, stabilizedEdgeLimit f (α c) p = α c N (p.1.1 N, p.2.1 N) := fun c ↦
      (hN_fn c N (Finset.le_sup (Finset.mem_univ c))).symm.trans (liftEdgeFun_apply ..)
    simp_rw [hEq]
    obtain ⟨c₀, hc₀, huniq⟩ := (hsch N).2.2.2.1 _ _ ((invLimGraph_adj G f).mp hpadj N)
    have hsum : ∑ c : Fin d, α c N (p.1.1 N, p.2.1 N) = α c₀ N (p.1.1 N, p.2.1 N) :=
      Finset.sum_eq_single c₀ (fun c _ hc ↦ by by_contra hn; exact hc (huniq c hn))
        (fun h ↦ absurd (Finset.mem_univ c₀) h)
    rw [hsum]
    rcases (hsch N).2.2.1 c₀ (p.1.1 N) (p.2.1 N) with h | h | h
    · exact Or.inr h
    · exact absurd h hc₀
    · exact Or.inl h
  · rw [invLimGraphing_of_summable_nonLocalIso_measure]
    have hgraph : 𝒢.graph = invLimGraph G f :=
      invLimGraphing_of_summable_nonLocalIso_graph hprop (by omega) hsumm_bij
    filter_upwards [ae_goodTail_and_ball_compl hprop hsumm_bij U hsumm_U] with x ⟨m, hgood, hnotU⟩
    have hbij := neighborSet_bijOn_of_goodTail (isDProperSeq_hom hprop) hgood
    have hlift_uniq : ∀ (c : Fin d) (s : ℝ),
        (∃! v : V m, (G m).Adj (x.1 m) v ∧ α c m (x.1 m, v) = s) →
        ∃! y : InvLimVert V f, 𝒢.graph.Adj x y ∧ stabilizedEdgeLimit f (α c) (x, y) = s := by
      intro c s ⟨v₀, ⟨hv₀_adj, hv₀_val⟩, hv₀_uniq⟩
      rw [hgraph]
      obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := hbij.surjOn hv₀_adj
      have hy₀_adj : (invLimGraph G f).Adj x y₀ := hy₀_mem
      have hy₀_m : y₀.1 m = v₀ := hy₀_eq
      refine ⟨y₀, ⟨hy₀_adj, ?_⟩, fun y ⟨hy_adj, hy_val⟩ ↦ ?_⟩
      · rw [stabilizedEdgeLimit_eq_level_of_not_mem (α c) U (hstab c) hy₀_adj
          fun n hn ↦ hnotU n hn y₀ hy₀_adj, hy₀_m]
        exact hv₀_val
      · rw [stabilizedEdgeLimit_eq_level_of_not_mem (α c) U (hstab c) hy_adj
          fun n hn ↦ hnotU n hn y hy_adj] at hy_val
        have hyv : y.1 m = v₀ := hv₀_uniq (y.1 m) ⟨(invLimGraph_adj G f).mp hy_adj m, hy_val⟩
        exact hbij.injOn hy_adj hy₀_adj (hyv.trans hy₀_m.symm)
    intro c
    exact ⟨hlift_uniq c 1 ((hsch m).2.2.2.2.1 c (x.1 m)),
      hlift_uniq c (-1) ((hsch m).2.2.2.2.2 c (x.1 m))⟩

end StabilizedStructures

section BipartiteAndEdgeColoring

/-- Bipartition part of `InvLimVert V f` pulled back from a compatible vertex 2-coloring `bicol`. -/
def invLimBicolPart {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n)
    (bicol : ∀ n, V n → Bool) (b : Bool) : Set (InvLimVert V f) :=
  {x | bicol 0 (x.1 0) = b}

lemma invLimBicolPart_def {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n)
    (bicol : ∀ n, V n → Bool) (b : Bool) :
    invLimBicolPart f bicol b = {x | bicol 0 (x.1 0) = b} := by rfl

@[simp, grind =] lemma mem_invLimBicolPart_iff {V : ℕ → Type*} {f : ∀ n, V (n + 1) → V n}
    {bicol : ∀ n, V n → Bool} {b : Bool} {x : InvLimVert V f} :
    x ∈ invLimBicolPart f bicol b ↔ bicol 0 (x.1 0) = b := by
  rw [invLimBicolPart_def]; exact Iff.rfl

private lemma bicol_proj_eq_zero {V : ℕ → Type*} {f : ∀ n, V (n + 1) → V n}
    (bicol : ∀ n, V n → Bool) (hbicol_compat : ∀ n u, bicol (n + 1) u = bicol n (f n u))
    (x : InvLimVert V f) : ∀ n : ℕ, bicol n (x.1 n) = bicol 0 (x.1 0)
  | 0 => rfl
  | n + 1 => by
    rw [hbicol_compat n (x.1 (n + 1)),
      show f n (x.1 (n + 1)) = x.1 n from by
        rw [← bondSeq_succ_self f n]; exact x.bond (Nat.le_succ n)]
    exact bicol_proj_eq_zero bicol hbicol_compat x n

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
  [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]

/-- A compatible proper vertex 2-coloring along the inverse tower induces a measurable bipartition
of the inverse-limit graphing. -/
theorem isBipartite_invLimGraphing_of_bicol {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (bicol : ∀ n, V n → Bool)
    (hbicol_adj : ∀ n u v, (G n).Adj u v → bicol n u ≠ bicol n v) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).IsBipartite
      (invLimBicolPart f bicol false) (invLimBicolPart f bicol true) := by
  have hmeas : ∀ b : Bool, MeasurableSet (invLimBicolPart f bicol b) := fun b ↦ by
    rw [show invLimBicolPart f bicol b =
        Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) 0 ⁻¹' {u | bicol 0 u = b} by
      ext x; simp [invLimBicolPart_def]]
    exact (Topology.DirectedInverseLimit.measurable_proj 0) MeasurableSet.of_discrete
  refine SimpleGraph.Graphing.isBipartite_iff.mpr ⟨hmeas false, hmeas true, ?_⟩
  rw [invLimGraphing_of_summable_nonLocalIso_graph]
  refine ⟨Set.disjoint_left.mpr (fun x h1 h2 ↦ by
      simp only [mem_invLimBicolPart_iff] at h1 h2; rw [h1] at h2; cases h2),
    fun x y hxy ↦ ?_⟩
  have hne : bicol 0 (x.1 0) ≠ bicol 0 (y.1 0) :=
    hbicol_adj 0 (x.1 0) (y.1 0) ((invLimGraph_adj G f).mp hxy 0)
  simp only [mem_invLimBicolPart_iff]
  cases hx : bicol 0 (x.1 0) <;> cases hy : bicol 0 (y.1 0) <;> simp_all

/-- Adjacency in `invLimGraphing_of_summable_nonLocalIso` projects to level-`n` adjacency. -/
lemma invLimGraphing_adj_proj {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {d : ℕ} {hprop : IsDProperSeq G f d} {hd : 1 ≤ d}
    {hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal)}
    {x y : InvLimVert V f}
    (h : (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).graph.Adj x y)
    (n : ℕ) : (G n).Adj (x.1 n) (y.1 n) :=
  (invLimGraph_adj G f).mp (invLimGraphing_of_summable_nonLocalIso_graph hprop hd hsumm_bij ▸ h) n

/-- Pointwise stabilized `Fin d`-edge coloring on the inverse-limit graphing (taking default color
`0` on edges whose finite-level color sequence does not eventually stabilize). -/
noncomputable def stabilizedEdgeColor (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n)
    {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (col : ∀ n, (G n).EdgeLabeling (Fin d)) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).graph.EdgeLabeling (Fin d) := by
  classical
  refine SimpleGraph.EdgeLabeling.mk
    (fun x y h ↦
      if hex : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          (col n).get (x.1 n) (y.1 n) (invLimGraphing_adj_proj h n) =
          (col N).get (x.1 N) (y.1 N) (invLimGraphing_adj_proj h N)
      then (col hex.choose).get (x.1 hex.choose) (y.1 hex.choose)
        (invLimGraphing_adj_proj h hex.choose)
      else ⟨0, by omega⟩)
    (fun x y h ↦ ?_)
  have hcomm : ∀ n : ℕ,
      (col n).get (y.1 n) (x.1 n) (invLimGraphing_adj_proj h.symm n) =
      (col n).get (x.1 n) (y.1 n) (invLimGraphing_adj_proj h n) := fun n ↦
    SimpleGraph.EdgeLabeling.get_comm ..
  split_ifs with h1 h2 h2
  · let M := max h1.choose h2.choose
    rw [← h1.choose_spec M (le_max_left _ _), ← h2.choose_spec M (le_max_right _ _), hcomm M]
  · refine False.elim (h2 ⟨h1.choose, fun n hn ↦ ?_⟩)
    rw [← hcomm n, ← hcomm h1.choose]
    exact h1.choose_spec n hn
  · refine False.elim (h1 ⟨h2.choose, fun n hn ↦ ?_⟩)
    rw [hcomm n, hcomm h2.choose]
    exact h2.choose_spec n hn
  · rfl

lemma stabilizedEdgeColor_get_of_eventually_const {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (col : ∀ n, (G n).EdgeLabeling (Fin d)) {x y : InvLimVert V f}
    (h : (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).graph.Adj x y) {N : ℕ}
    (hN : ∀ n : ℕ, N ≤ n →
      (col n).get (x.1 n) (y.1 n) (invLimGraphing_adj_proj h n) =
      (col N).get (x.1 N) (y.1 N) (invLimGraphing_adj_proj h N)) :
    (stabilizedEdgeColor G f hprop hd hsumm_bij col).get x y h =
      (col N).get (x.1 N) (y.1 N) (invLimGraphing_adj_proj h N) := by
  classical
  simp only [stabilizedEdgeColor, SimpleGraph.EdgeLabeling.get_mk]
  split_ifs with hex
  · exact (hex.choose_spec (max N hex.choose) (le_max_right _ _)).symm.trans
      (hN (max N hex.choose) (le_max_left _ _))
  · exact absurd ⟨N, hN⟩ hex

private lemma stabilizedEdgeColor_get_of_not_eventually_const {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (col : ∀ n, (G n).EdgeLabeling (Fin d)) {x y : InvLimVert V f}
    (h : (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).graph.Adj x y)
    (hnot : ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (col n).get (x.1 n) (y.1 n) (invLimGraphing_adj_proj h n) =
      (col N).get (x.1 N) (y.1 N) (invLimGraphing_adj_proj h N)) :
    (stabilizedEdgeColor G f hprop hd hsumm_bij col).get x y h = ⟨0, by omega⟩ := by
  classical
  simp only [stabilizedEdgeColor, SimpleGraph.EdgeLabeling.get_mk]
  exact dite_eq_right hnot

private lemma col_eventually_const_of_not_mem {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (col : ∀ n, (G n).EdgeLabeling (Fin d)) (U : ∀ n, Set (V (n + 1)))
    (hstab : ∀ n u v (h : (G (n + 1)).Adj u v), u ∉ U n → v ∉ U n →
      (col (n + 1)).get u v h =
        (col n).get (f n u) (f n v) (isDProperSeq_hom hprop n u v h))
    {x y : InvLimVert V f}
    (h : (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).graph.Adj x y) {N : ℕ}
    (hN : ∀ n : ℕ, N ≤ n → x.1 (n + 1) ∉ U n ∧ y.1 (n + 1) ∉ U n) :
    ∀ n : ℕ, N ≤ n →
      (col n).get (x.1 n) (y.1 n) (invLimGraphing_adj_proj h n) =
      (col N).get (x.1 N) (y.1 N) (invLimGraphing_adj_proj h N) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => rfl
  | succ k ih =>
    have hnot := hN (N + k) (Nat.le_add_right N k)
    have hadj : (G (N + k + 1)).Adj (x.1 (N + k + 1)) (y.1 (N + k + 1)) :=
      invLimGraphing_adj_proj h (N + k + 1)
    have hb1 : f (N + k) (x.1 (N + k + 1)) = x.1 (N + k) := by
      rw [← bondSeq_succ_self f (N + k)]; exact x.bond (Nat.le_succ (N + k))
    have hb2 : f (N + k) (y.1 (N + k + 1)) = y.1 (N + k) := by
      rw [← bondSeq_succ_self f (N + k)]; exact y.bond (Nat.le_succ (N + k))
    have hstep := hstab (N + k) (x.1 (N + k + 1)) (y.1 (N + k + 1)) hadj hnot.1 hnot.2
    have hcast : (col (N + k)).get (f (N + k) (x.1 (N + k + 1))) (f (N + k) (y.1 (N + k + 1)))
        (isDProperSeq_hom hprop (N + k) _ _ hadj) =
        (col (N + k)).get (x.1 (N + k)) (y.1 (N + k)) (invLimGraphing_adj_proj h (N + k)) := by
      simp only [SimpleGraph.EdgeLabeling.get]
      exact congrArg (col (N + k)) (Subtype.ext
        (show s(f (N + k) (x.1 (N + k + 1)), f (N + k) (y.1 (N + k + 1))) =
            s(x.1 (N + k), y.1 (N + k)) by rw [hb1, hb2]))
    exact (hstep.trans hcast).trans (ih (Nat.le_add_right N k))

lemma measurableSet_matchingOfColor_stabilizedEdgeColor {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (col : ∀ n, (G n).EdgeLabeling (Fin d)) (j : Fin d) :
    MeasurableSet
      ((invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).matchingOfColor
        (stabilizedEdgeColor G f hprop hd hsumm_bij col) j) := by
  classical
  let 𝒢 := invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij
  let C : ℕ → Fin d → Set (InvLimVert V f × InvLimVert V f) := fun n c ↦
    {p | ∃ h : (G n).Adj (p.1.1 n) (p.2.1 n), (col n).get (p.1.1 n) (p.2.1 n) h = c}
  have hCm : ∀ n c, MeasurableSet (C n c) := fun n c ↦ by
    have hpre : C n c = (fun p : InvLimVert V f × InvLimVert V f ↦ (p.1.1 n, p.2.1 n)) ⁻¹'
        {q : V n × V n | ∃ h : (G n).Adj q.1 q.2, (col n).get q.1 q.2 h = c} := rfl
    rw [hpre]
    exact (((Topology.DirectedInverseLimit.measurable_proj n).comp measurable_fst).prodMk
      ((Topology.DirectedInverseLimit.measurable_proj n).comp measurable_snd))
      MeasurableSet.of_discrete
  let T : ℕ → Set (InvLimVert V f × InvLimVert V f) := fun N ↦
    𝒢.graph.adjSet ∩ ⋂ (n : ℕ) (_ : N ≤ n), ⋃ c : Fin d, C n c ∩ C N c
  have hTm : ∀ N, MeasurableSet (T N) := fun N ↦
    𝒢.isBorelGraph.measurableSet_adjSet.inter
      (MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iUnion fun c ↦ (hCm n c).inter (hCm N c))
  have hT_iff : ∀ N (p : InvLimVert V f × InvLimVert V f), p ∈ T N ↔
      ∃ h : 𝒢.graph.Adj p.1 p.2, ∀ n : ℕ, N ≤ n →
        (col n).get (p.1.1 n) (p.2.1 n) (invLimGraphing_adj_proj h n) =
        (col N).get (p.1.1 N) (p.2.1 N) (invLimGraphing_adj_proj h N) := fun N p ↦ by
    simp only [T, Set.mem_inter_iff, SimpleGraph.mem_adjSet, Set.mem_iInter, Set.mem_iUnion, C,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, hAll⟩
      refine ⟨h, fun n hn ↦ ?_⟩
      obtain ⟨c, ⟨_, hcn⟩, ⟨_, hcN⟩⟩ := hAll n hn
      exact hcn.trans hcN.symm
    · rintro ⟨h, hAll⟩
      refine ⟨h, fun n hn ↦ ⟨(col N).get (p.1.1 N) (p.2.1 N) (invLimGraphing_adj_proj h N),
        ⟨invLimGraphing_adj_proj h n, hAll n hn⟩, ⟨invLimGraphing_adj_proj h N, rfl⟩⟩⟩
  let E : ℕ → Set (InvLimVert V f × InvLimVert V f) := fun N ↦ T N \ ⋃ k < N, T k
  have hset : 𝒢.matchingOfColor (stabilizedEdgeColor G f hprop hd hsumm_bij col) j =
      (⋃ N : ℕ, E N ∩ C N j) ∪
        (if j = ⟨0, by omega⟩ then 𝒢.graph.adjSet \ ⋃ N : ℕ, T N else ∅) := by
    ext p
    simp only [SimpleGraph.Graphing.mem_matchingOfColor_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨h, hcol_j⟩
      by_cases hex : ∃ N : ℕ, p ∈ T N
      · let N₀ := Nat.find hex
        have hN₀_mem : p ∈ T N₀ := Nat.find_spec hex
        have hN₀_spec := (hT_iff N₀ p).mp hN₀_mem
        have hE : p ∈ E N₀ := ⟨hN₀_mem, by
          simp only [Set.mem_iUnion, not_exists]
          exact fun _ hk ↦ Nat.find_min hex hk⟩
        refine Or.inl ⟨N₀, hE, invLimGraphing_adj_proj h N₀, ?_⟩
        rw [← stabilizedEdgeColor_get_of_eventually_const hprop hd hsumm_bij col h hN₀_spec.2,
          hcol_j]
      · have hnot : ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            (col n).get (p.1.1 n) (p.2.1 n) (invLimGraphing_adj_proj h n) =
            (col N).get (p.1.1 N) (p.2.1 N) (invLimGraphing_adj_proj h N) :=
          fun ⟨N, hN⟩ ↦ hex ⟨N, (hT_iff N p).mpr ⟨h, hN⟩⟩
        have hj0 : j = ⟨0, by omega⟩ :=
          hcol_j.symm.trans
            (stabilizedEdgeColor_get_of_not_eventually_const hprop hd hsumm_bij col h hnot)
        refine Or.inr ?_
        rw [ite_eq_left hj0]
        exact ⟨h, by simpa using hex⟩
    · rintro (⟨N, ⟨hTN, _⟩, ⟨_, hCNj⟩⟩ | hdef)
      · obtain ⟨h, hN⟩ := (hT_iff N p).mp hTN
        refine ⟨h, ?_⟩
        rw [stabilizedEdgeColor_get_of_eventually_const hprop hd hsumm_bij col h hN, hCNj]
      · split_ifs at hdef with hj0
        · rcases hdef with ⟨h, hnotT⟩
          have hnot : ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
              (col n).get (p.1.1 n) (p.2.1 n) (invLimGraphing_adj_proj h n) =
              (col N).get (p.1.1 N) (p.2.1 N) (invLimGraphing_adj_proj h N) :=
            fun ⟨N, hN⟩ ↦ hnotT (Set.mem_iUnion.mpr ⟨N, (hT_iff N p).mpr ⟨h, hN⟩⟩)
          exact ⟨h, (stabilizedEdgeColor_get_of_not_eventually_const hprop hd hsumm_bij col h
            hnot).trans hj0.symm⟩
        · exact False.elim hdef
  change MeasurableSet (𝒢.matchingOfColor (stabilizedEdgeColor G f hprop hd hsumm_bij col) j)
  rw [hset]
  refine (MeasurableSet.iUnion fun N ↦
    ((hTm N).diff (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hTm k)).inter
      (hCm N j)).union ?_
  split_ifs
  · exact 𝒢.isBorelGraph.measurableSet_adjSet.diff (MeasurableSet.iUnion hTm)
  · exact MeasurableSet.empty

/-- A sequence of proper `d`-edge colorings stabilizing outside summable bad vertex sets lifts to a
proper measurable `d`-edge coloring on the inverse-limit graphing. -/
theorem isProperEdgeColoring_stabilizedEdgeColor {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (col : ∀ n, (G n).EdgeLabeling (Fin d))
    (hcol : ∀ n, (G n).IsProperEdgeColoring (col n))
    (U : ∀ n, Set (V (n + 1)))
    (hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hstab : ∀ n u v (h : (G (n + 1)).Adj u v), u ∉ U n → v ∉ U n →
      (col (n + 1)).get u v h =
        (col n).get (f n u) (f n v) (isDProperSeq_hom hprop n u v h)) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).IsProperEdgeColoring
      (stabilizedEdgeColor G f hprop hd hsumm_bij col) := by
  refine SimpleGraph.Graphing.isProperEdgeColoring_iff.mpr
    ⟨fun j ↦ measurableSet_matchingOfColor_stabilizedEdgeColor hprop hd hsumm_bij col j, ?_⟩
  have hgraph := invLimGraphing_of_summable_nonLocalIso_graph hprop hd hsumm_bij
  rw [invLimGraphing_of_summable_nonLocalIso_measure]
  filter_upwards [ae_goodTail_and_ball_compl hprop hsumm_bij U hsumm_U] with x ⟨m, hgood, hnotU⟩
  have hbij := neighborSet_bijOn_of_goodTail (isDProperSeq_hom hprop) hgood
  intro y z hy hz heq
  have hy' : (invLimGraph G f).Adj x y := hgraph ▸ hy
  have hz' : (invLimGraph G f).Adj x z := hgraph ▸ hz
  rw [stabilizedEdgeColor_get_of_eventually_const hprop hd hsumm_bij col hy
      (col_eventually_const_of_not_mem hprop hd hsumm_bij col U hstab hy
        fun n hn ↦ hnotU n hn y hy'),
    stabilizedEdgeColor_get_of_eventually_const hprop hd hsumm_bij col hz
      (col_eventually_const_of_not_mem hprop hd hsumm_bij col U hstab hz
        fun n hn ↦ hnotU n hn z hz')] at heq
  have hproj_eq : y.1 m = z.1 m :=
    (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp (hcol m)) (x.1 m) (y.1 m) (z.1 m)
      (invLimGraphing_adj_proj hy m) (invLimGraphing_adj_proj hz m) heq
  exact hbij.injOn hy' hz' hproj_eq

omit [∀ n, Nonempty (V n)] [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)] in
/-- Compatibility of `bipartiteColorCirc` with stabilizing edge colorings outside `U n`. -/
lemma bipartiteColorCirc_stabilize {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (bicol : ∀ n, V n → Bool)
    (hbicol_compat : ∀ n u, bicol (n + 1) u = bicol n (f n u))
    (col : ∀ n, (G n).EdgeLabeling (Fin d)) (U : ∀ n, Set (V (n + 1)))
    (hstab : ∀ n u v (h : (G (n + 1)).Adj u v), u ∉ U n → v ∉ U n →
      (col (n + 1)).get u v h =
        (col n).get (f n u) (f n v) (isDProperSeq_hom hprop n u v h))
    (j : Fin d) (n : ℕ) (u v : V (n + 1)) (h : (G (n + 1)).Adj u v)
    (hu : u ∉ U n) (hv : v ∉ U n) :
    bipartiteColorCirc (G (n + 1)) (bicol (n + 1)) (col (n + 1)) j (u, v) =
      bipartiteColorCirc (G n) (bicol n) (col n) j (f n u, f n v) := by
  have hhom := isDProperSeq_hom hprop n u v h
  rw [bipartiteColorCirc_of_adj (G (n + 1)) (bicol (n + 1)) (col (n + 1)) j h,
    bipartiteColorCirc_of_adj (G n) (bicol n) (col n) j hhom,
    hbicol_compat n u, hstab n u v h hu hv]

/-- For each color `j : Fin d`, the inverse-limit bipartite matching circulation of color class `j`
of `stabilizedEdgeColor` agrees `𝒢.edgeMeasure`-a.e. with the stabilized limit of the finite-level
bipartite color circulations `bipartiteColorCirc`. -/
theorem bipartiteMatchingCirc_matchingOfColor_ae_eq_stabilizedEdgeLimit
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (bicol : ∀ n, V n → Bool)
    (hbicol_compat : ∀ n u, bicol (n + 1) u = bicol n (f n u))
    (col : ∀ n, (G n).EdgeLabeling (Fin d))
    (U : ∀ n, Set (V (n + 1)))
    (hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hstab : ∀ n u v (h : (G (n + 1)).Adj u v), u ∉ U n → v ∉ U n →
      (col (n + 1)).get u v h =
        (col n).get (f n u) (f n v) (isDProperSeq_hom hprop n u v h))
    (j : Fin d) :
    let 𝒢 := invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij
    𝒢.bipartiteMatchingCirc d (invLimBicolPart f bicol false) (invLimBicolPart f bicol true)
      (𝒢.matchingOfColor (stabilizedEdgeColor G f hprop hd hsumm_bij col) j) =ᵐ[𝒢.edgeMeasure]
      stabilizedEdgeLimit f (fun n ↦ bipartiteColorCirc (G n) (bicol n) (col n) j) := by
  classical
  let 𝒢 := invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij
  have hgraph := invLimGraphing_of_summable_nonLocalIso_graph hprop hd hsumm_bij
  change 𝒢.bipartiteMatchingCirc d (invLimBicolPart f bicol false) (invLimBicolPart f bicol true)
      (𝒢.matchingOfColor (stabilizedEdgeColor G f hprop hd hsumm_bij col) j) =ᵐ[𝒢.edgeMeasure]
    stabilizedEdgeLimit f (fun n ↦ bipartiteColorCirc (G n) (bicol n) (col n) j)
  have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  refine SimpleGraph.Graphing.ae_edgeMeasure_of_ae_forall_neighbor 𝒢 ?_
  rw [invLimGraphing_of_summable_nonLocalIso_measure]
  filter_upwards [ae_goodTail_and_ball_compl hprop hsumm_bij U hsumm_U]
    with x ⟨m, _, hnotU⟩ y hxy
  have hxy' : (invLimGraph G f).Adj x y := hgraph ▸ hxy
  have hcol_eq : (stabilizedEdgeColor G f hprop hd hsumm_bij col).get x y hxy =
      (col m).get (x.1 m) (y.1 m) (invLimGraphing_adj_proj hxy m) :=
    stabilizedEdgeColor_get_of_eventually_const hprop hd hsumm_bij col hxy
      (col_eventually_const_of_not_mem hprop hd hsumm_bij col U hstab hxy
        fun n hn ↦ hnotU n hn y hxy')
  have hstab_circ : stabilizedEdgeLimit f (fun n ↦ bipartiteColorCirc (G n) (bicol n) (col n) j)
      (x, y) = bipartiteColorCirc (G m) (bicol m) (col m) j (x.1 m, y.1 m) :=
    stabilizedEdgeLimit_eq_level_of_not_mem (fun n ↦ bipartiteColorCirc (G n) (bicol n) (col n) j)
      U (fun n u v huv hu hv ↦ bipartiteColorCirc_stabilize hprop bicol hbicol_compat col U hstab
        j n u v huv hu hv) hxy' (fun n hn ↦ hnotU n hn y hxy')
  rw [hstab_circ, bipartiteColorCirc_of_adj (G m) (bicol m) (col m) j
      (invLimGraphing_adj_proj hxy m),
    SimpleGraph.Graphing.bipartiteMatchingCirc_def, SimpleGraph.mem_adjSet, ite_eq_left hxy]
  have hmem_match : (x, y) ∈ 𝒢.matchingOfColor (stabilizedEdgeColor G f hprop hd hsumm_bij col) j ↔
      (col m).get (x.1 m) (y.1 m) (invLimGraphing_adj_proj hxy m) = j := by
    simp only [SimpleGraph.Graphing.mem_matchingOfColor_iff]
    exact ⟨fun ⟨_, h⟩ ↦ hcol_eq ▸ h, fun h ↦ ⟨hxy, hcol_eq.trans h⟩⟩
  have hbicol_m := bicol_proj_eq_zero bicol hbicol_compat x m
  simp only [mem_invLimBicolPart_iff, ← hbicol_m, hmem_match, hsub, neg_div]
  cases bicol m (x.1 m) <;> split_ifs <;> simp_all

end BipartiteAndEdgeColoring

end Papers.arxiv_2512_17071
