module

public import PaperLib.Combinatorics.Graphing.BalancedOrientation
public import PaperLib.Combinatorics.Graphing.Schreier
public import Papers.arxiv_2512_17071.BaseGraphs
public import Papers.arxiv_2512_17071.Elimination
public import Papers.arxiv_2512_17071.ExtensionLemma
public import Papers.arxiv_2512_17071.TowerStabilization

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
# Main Theorems: Finite-Dimensional Circulation Treeings and Balanced Orientation

Formalizes the headline circulation-elimination and balanced-orientation theorems of Kun–Tóth
(`arXiv:2512.17071`), together with faithful recalls of Lovász's potential-vs-circulation
characterization and the Section 3.4 elimination lemmas:

1. **Paper-item recalls**:
   - `lem_potential_vs_circulation` (`\label{lem:potential_vs_circulation}`):
     `SimpleGraph.Graphing.isCirculation_iff_integral_mul_gradPotential_eq_zero`.
   - `lemma_alpha_norms` (`\label{lemma:alpha_norms}`): finite-level and limiting `L^2` norm
     bounds for the stabilized circulations `α_i^n` and `α_i`.
   - `lemma_almost_orthogonal` (`\label{lemma:almost_orthogonal}`): eventual
     `(ε / (4 * k))`-almost-orthogonality of finite-level conditional expectations `γ_n` to `α_i^n`.
   - `lemma_net_approx` (net-approximation lemma in Section 3.4): `ε`-approximation of `γ_n` by a
     rational net element `β_m ∈ ℬ_m` via Gram projection.
   - `lemma_nabla_h_norm` (`\label{lemma:nabla_h_norm}`): `L^2` bound `‖∇h‖ < 1 + 3 * ε`.
2. **Theorem `thm:finitely_many_circ` (`thm_finitely_many_circ`)**:
   for every `d ≥ 3` and `k : ℕ`, constructs a `d`-regular standard Borel treeing whose `L^2`
   circulation subspace has dimension `k`.
3. **Theorem `thm:balanced_orientation` (`thm_balanced_orientation`)**:
   for every `d ≥ 2`, constructs a `2 * d`-regular standard Borel treeing carrying a measurable
   balanced orientation `o` whose `L^2` span equals the entire circulation subspace, precluding
   any measurable `d`-label Schreier decoration or generating essentially free `F_d`-action.

Proven under standard Lean axioms.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology Papers.arxiv_2512_17071

namespace Papers.arxiv_2512_17071

section PaperItemRecalls

/-- Lovász's potential-vs-circulation characterization: an integrable, a.e. antisymmetric edge
function on a standard Borel graphing is a circulation iff it is orthogonal in `L^2(η)` to the
gradient of every bounded measurable vertex potential. -/
theorem lem_potential_vs_circulation {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]
    (G : SimpleGraph.Graphing J) {f : J × J → ℝ}
    (hf_meas : AEStronglyMeasurable f G.edgeMeasure) (hf_int : Integrable f G.edgeMeasure)
    (hf_anti : ∀ᵐ p ∂G.edgeMeasure, f p.swap = -f p) :
    G.IsCirculation f ↔
      ∀ h : J → ℝ, Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
        ∫ p, f p * SimpleGraph.Graphing.gradPotential h p ∂G.edgeMeasure = 0 :=
  G.isCirculation_iff_integral_mul_gradPotential_eq_zero hf_meas hf_int hf_anti

/-- Finite-level and limiting `L^2` norm-squared bounds for a stabilizing sequence of bounded
edge functions whose good set `Uᶜ` has uniform fiber cardinality over the previous level. -/
theorem lemma_alpha_norms {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1))) {θ : ℕ → ℝ}
    (hθ_le : ∀ n, θ n ≤ 1) (hsumm_θ : Summable θ)
    (hU : ∀ n, ((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) ≤ θ n)
    (hbij : ∀ n, ∀ u : V (n + 1), u ∉ U n →
      Set.BijOn (f n) ((G (n + 1)).neighborSet u) ((G n).neighborSet (f n u)))
    (hunif : ∀ n, ∃ k₀ : ℕ, ∀ x : V n, {u : V (n + 1) | u ∉ U n ∧ f n u = x}.ncard = k₀)
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → α (n + 1) (u, v) = α n (f n u, f n v))
    {M : ℝ} (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M)
    (h0 : finiteEdgeNormSq (G 0) (α 0) = 1) :
    (∀ n : ℕ,
      ∏ j ∈ Finset.range n, (1 - θ j) ≤ finiteEdgeNormSq (G n) (α n) ∧
        finiteEdgeNormSq (G n) (α n) ≤ 1 + ∑ j ∈ Finset.range n, θ j * M ^ 2) ∧
    (∏' j : ℕ, (1 - θ j) ≤
        ‖(memLp_stabilizedEdgeLimit_of_bound G f hprop α hbound 2).toLp
          (stabilizedEdgeLimit f α)‖ ^ 2 ∧
      ‖(memLp_stabilizedEdgeLimit_of_bound G f hprop α hbound 2).toLp
          (stabilizedEdgeLimit f α)‖ ^ 2 ≤ 1 + ∑' j : ℕ, θ j * M ^ 2) := by
  classical
  have hθ_nn : ∀ n, 0 ≤ θ n := fun n ↦ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
    (hU n)
  have hV0 : ∀ n, (1 - θ n) * finiteEdgeNormSq (G n) (α n) ≤
      (∑ u : V (n + 1), if u ∉ U n then
        ∑ v : V (n + 1), if (G (n + 1)).Adj u v then α (n + 1) (u, v) ^ 2 else 0 else 0) /
        (dirEdgeCount (G (n + 1)) : ℝ) := by
    intro n
    rw [V0_edgeNormSq_eq_of_localBij_uniform (G n) (G (n + 1)) (f n)
      (isDProperSeq_reg hprop n) (isDProperSeq_reg hprop (n + 1)) hd (U n) (hbij n) (hunif n)
      (α n) (α (n + 1)) (hstab n)]
    have hV_pos : (0 : ℝ) < (Fintype.card (V (n + 1)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcompl_eq : (((U n)ᶜ : Set (V (n + 1))).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) =
        1 - ((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) := by
      have hcast : ((U n).ncard : ℝ) + (((U n)ᶜ : Set (V (n + 1))).ncard : ℝ) =
          (Fintype.card (V (n + 1)) : ℝ) := by
        exact_mod_cast (by rw [Set.ncard_add_ncard_compl (U n), Nat.card_eq_fintype_card] :
          (U n).ncard + ((U n)ᶜ : Set (V (n + 1))).ncard = Fintype.card (V (n + 1)))
      field_simp [hV_pos.ne']; linarith
    have hle : 1 - θ n ≤ (((U n)ᶜ : Set (V (n + 1))).ncard : ℝ) /
        (Fintype.card (V (n + 1)) : ℝ) := by linarith [hU n]
    exact mul_le_mul_of_nonneg_right hle (finiteEdgeNormSq_nonneg (G n) (α n))
  exact ⟨fun n ↦
    ⟨alpha_normSq_ge_prod_one_sub hprop hd α U hθ_le hV0 h0.ge n,
      alpha_normSq_le_add_sum_single hprop hd α U hU hstab hbound h0.le n⟩,
    ⟨prod_one_sub_le_norm_stabilizedEdgeLimit_sq hprop hd α U hθ_nn hθ_le hsumm_θ hU
        (fun n u v huv hu _ ↦ hstab n u v huv hu) hV0 hbound h0.ge,
      norm_stabilizedEdgeLimit_sq_le_add_tsum_single hprop hd α U hsumm_θ hU hstab hbound h0.le⟩⟩

/-- Eventual almost orthogonality of finite-level conditional expectations `γ_n` to the
finite-level circulations `α_i^n` when `γ` is orthogonal to every stabilized limit `α_i`. -/
theorem lemma_almost_orthogonal {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (γ : Lp ℝ 2 (invLimEdgeMeasure G f hprop))
    {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ∀ n, V n × V n → ℝ) (U : Fin k → ∀ n, Set (V (n + 1)))
    (hsumm_U : ∀ i : Fin k, Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U i n)).toReal))
    (hstab : ∀ i : Fin k, ∀ n u v, (G (n + 1)).Adj u v → u ∉ U i n → v ∉ U i n →
      α i (n + 1) (u, v) = α i n (f n u, f n v))
    {M : ℝ} (hbound : ∀ i : Fin k, ∀ n u v, (G n).Adj u v → |α i n (u, v)| ≤ M)
    (horth : ∀ i : Fin k, @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _ γ
      ((memLp_stabilizedEdgeLimit_of_bound G f hprop (α i) (hbound i) 2).toLp
        (stabilizedEdgeLimit f (α i))) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin k,
      |finiteEdgeInner (G n) (levelCondExp G f hprop γ n) (α i n)| ≤ ε / (4 * (k : ℝ)) :=
  eventually_forall_abs_finiteEdgeInner_levelCondExp_le hprop γ α U hsumm_U hstab hbound horth
    (div_pos hε (by positivity))

/-- Net-approximation lemma: subtracting the Gram-projected linear combination of
`α_0, ..., α_{r-1}` from an almost-orthogonal edge function `γ₀` and choosing an `(ε / 2)`-net
approximant `β ∈ ℬ` yields `‖β - γ₀‖ < ε`. -/
theorem lemma_net_approx {V : Type*} [Fintype V] (H : SimpleGraph V)
    {r : ℕ} (α : Fin r → V × V → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hα_symm : ∀ i : Fin r, ∀ u v : V, H.Adj u v → α i (v, u) = -α i (u, v))
    (hα_bound : ∀ i : Fin r, ∀ u v : V, H.Adj u v → |α i (u, v)| ≤ M)
    {C_gram : ℝ}
    (hG : GramBounded (Matrix.of fun i j : Fin r ↦ finiteEdgeInner H (α i) (α j)) C_gram)
    (γ₀ : V × V → ℝ) (hγ₀_symm : ∀ u v : V, H.Adj u v → γ₀ (v, u) = -γ₀ (u, v))
    {ε δ M_m : ℝ} (hδ : 0 ≤ δ) (hCδM : C_gram * δ * M < ε / 2)
    (hb : ∀ i : Fin r, |finiteEdgeInner H γ₀ (α i)| ≤ δ)
    (hγ₀_bound : finiteEdgeSupNorm H γ₀ + C_gram * δ * M ≤ M_m)
    (ℬ : Set (V × V → ℝ))
    (hℬ_bound : ∀ β ∈ ℬ, ∀ u v : V, H.Adj u v → |β (u, v)| ≤ M_m)
    (hnet : ∀ w : V × V → ℝ,
      (∀ u v : V, H.Adj u v → w (v, u) = -w (u, v)) →
      (∀ i : Fin r, finiteEdgeInner H (α i) w = 0) →
      (∀ u v : V, H.Adj u v → |w (u, v)| ≤ M_m) →
      ∃ β ∈ ℬ, finiteEdgeNorm H (β - w) < ε / 2) :
    ∃ β ∈ ℬ, (∀ u v : V, H.Adj u v → |β (u, v)| ≤ M_m) ∧ finiteEdgeNorm H (β - γ₀) < ε :=
  exists_net_approx_of_gramBounded H α hM hα_symm hα_bound hG γ₀ hγ₀_symm hδ hCδM hb hγ₀_bound
    ℬ hℬ_bound hnet

/-- Potential-gradient `L^2` norm bound: when `θ_m ≤ ε ^ 2 / M_m ^ 2` and `|‖β_m‖ - 1| < 2 * ε`,
the lifted potential `h = liftVertexPotential f m h_β` satisfies `‖∇h‖ < 1 + 3 * ε`. -/
theorem lemma_nabla_h_norm {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (hd : 1 ≤ d) (m : ℕ) (U_m : Set (V (m + 1))) {θ_m : ℝ}
    (hU : ((U_m).ncard : ℝ) / (Fintype.card (V (m + 1)) : ℝ) ≤ θ_m)
    (β_m : V m × V m → ℝ) {M_m ε : ℝ} (hM_m : 0 < M_m)
    (hβ_bound : ∀ u v : V m, (G m).Adj u v → |β_m (u, v)| ≤ M_m) (h_β : V (m + 1) → ℝ)
    (hh_grad_bound : ∀ u v : V (m + 1), (G (m + 1)).Adj u v → |h_β v - h_β u| ≤ M_m)
    (hh_V0 : ∀ u v : V (m + 1), (G (m + 1)).Adj u v → u ∉ U_m → v ∉ U_m →
      h_β v - h_β u = β_m (f m u, f m v))
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hβ_norm : |finiteEdgeNorm (G m) β_m - 1| < 2 * ε) (hθ_bound : θ_m ≤ ε ^ 2 / M_m ^ 2)
    (hm : MemLp (SimpleGraph.Graphing.gradPotential (liftVertexPotential f m h_β)) 2
      (invLimEdgeMeasure G f hprop)) :
    ‖hm.toLp (SimpleGraph.Graphing.gradPotential (liftVertexPotential f m h_β))‖ < 1 + 3 * ε := by
  obtain ⟨hge_f, hle_f⟩ := finiteEdge_pullback_grad_inner_and_normSq hprop hd m U_m hU β_m hM_m.le
    hβ_bound h_β hh_grad_bound hh_V0
  obtain ⟨_, hnorm_lt⟩ := one_sub_four_mul_lt_and_grad_norm_lt (G m) (G (m + 1)) β_m
    (fun q : V (m + 1) × V (m + 1) ↦ h_β q.2 - h_β q.1) _ hM_m hε0 hε1 hβ_norm hθ_bound
    hge_f hle_f
  exact norm_gradPotential_liftVertexPotential_lt_of_finiteEdgeNorm_lt hprop m h_β hnorm_lt

end PaperItemRecalls

section TowerParametersAndHelpers

private def towerMSeq (n : ℕ) : ℕ := 2 * (n + 1)

private lemma towerMSeq_ge_two (n : ℕ) : 2 ≤ towerMSeq n := by
  dsimp only [towerMSeq]; omega

private lemma even_towerMSeq (n : ℕ) : Even (towerMSeq n) :=
  ⟨n + 1, by dsimp only [towerMSeq]; omega⟩

private lemma towerMSeq_pos_real (n : ℕ) : (0 : ℝ) < (towerMSeq n : ℝ) :=
  Nat.cast_pos.mpr (by have := towerMSeq_ge_two n; omega)

private lemma tendsto_towerMSeq : Tendsto (fun n : ℕ ↦ (towerMSeq n : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ by exact_mod_cast (by dsimp only [towerMSeq]; omega : n ≤
    towerMSeq n))
    tendsto_natCast_atTop_atTop

private noncomputable def towerEpsSeq (n : ℕ) : ℝ := 1 / ((n + 1 : ℕ) : ℝ)

private lemma towerEpsSeq_pos (n : ℕ) : 0 < towerEpsSeq n := by
  dsimp only [towerEpsSeq]; positivity

private lemma tendsto_towerEpsSeq_half : Tendsto (fun n : ℕ ↦ towerEpsSeq n / 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [towerEpsSeq, Nat.cast_add, Nat.cast_one, zero_div] using h1.div_const 2

private noncomputable def thetaSeq (A : ℝ) (n : ℕ) : ℝ :=
  1 / (A * ((towerMSeq n : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (n + 1))

private lemma thetaSeq_pos {A : ℝ} (hA : 0 < A) (n : ℕ) : 0 < thetaSeq A n := by
  dsimp only [thetaSeq]; have hM := towerMSeq_pos_real n; positivity

private lemma thetaSeq_le_pow {A : ℝ} (hA : 1 ≤ A) (n : ℕ) : thetaSeq A n ≤ (1 / 2 : ℝ) ^ n := by
  dsimp only [thetaSeq]
  have hMn : (1 : ℝ) ≤ ((towerMSeq n : ℕ) : ℝ) ^ 2 := by
    have h2 := towerMSeq_ge_two n; exact_mod_cast Nat.one_le_pow 2 (towerMSeq n) (by omega)
  have hcoeff : (1 : ℝ) ≤ A * ((towerMSeq n : ℕ) : ℝ) ^ 2 * 2 := by nlinarith
  have hden : (2 : ℝ) ^ n ≤ A * ((towerMSeq n : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (n + 1) := by
    calc (2 : ℝ) ^ n = 1 * (2 : ℝ) ^ n := (one_mul _).symm
      _ ≤ (A * ((towerMSeq n : ℕ) : ℝ) ^ 2 * 2) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = A * ((towerMSeq n : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  simp only [one_div, inv_pow]; exact inv_anti₀ (by positivity) hden

private lemma summable_thetaSeq {A : ℝ} (hA : 1 ≤ A) : Summable (thetaSeq A) :=
  Summable.of_nonneg_of_le (fun n ↦ (thetaSeq_pos (by linarith) n).le) (thetaSeq_le_pow hA)
    summable_geometric_two

private lemma tendsto_thetaSeq_mul_M {A : ℝ} (hA : A ≠ 0) :
    Tendsto (fun n : ℕ ↦ thetaSeq A n * (towerMSeq n : ℝ) ^ 2) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ thetaSeq A n * (towerMSeq n : ℝ) ^ 2) =
      fun n : ℕ ↦ (1 / (A * 2)) * (1 / 2 : ℝ) ^ n := by
    ext n
    have hMn : (towerMSeq n : ℝ) ≠ 0 := (towerMSeq_pos_real n).ne'
    have h2 : (2 : ℝ) ^ (n + 1) = (2 : ℝ) * (2 : ℝ) ^ n := by rw [pow_succ, mul_comm]
    dsimp only [thetaSeq]; rw [h2, one_div (2 : ℝ), inv_pow]; field_simp [hA, hMn]
  rw [heq]
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).const_mul (1 / (A * 2))

private lemma summable_vertexLevelMeasure_of_lt {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (U : ∀ n, Set (V (n + 1))) {θ : ℕ → ℝ} (hsumm_θ : Summable θ)
    (hU : ∀ n, ((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) < θ n) :
    Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal) :=
  Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg)
    (fun n ↦ by rw [vertexLevelMeasure_toReal]; exact (hU n).le) hsumm_θ

private lemma summable_nonLocalBij_of_subset {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)] [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} (U : ∀ n, Set (V (n + 1)))
    (hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hbij : ∀ n, ∀ u : V (n + 1), u ∉ U n →
      Set.BijOn (f n) ((G (n + 1)).neighborSet u) ((G n).neighborSet (f n u))) :
    Summable (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) hsumm_U
  have hsub : {u : V (n + 1) | ¬ IsLocalBijAt G f n u} ⊆ U n := fun u hu ↦ by
    by_contra hnot; exact hu ((isLocalBijAt_iff).mpr (hbij n u hnot))
  have hne_top : vertexLevelMeasure V (n + 1) (U n) ≠ ∞ := by
    rw [vertexLevelMeasure_apply]
    exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact ENNReal.toReal_mono hne_top (measure_mono hsub)

private lemma isAtomless_invLimVertexMeasure_of_double {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)] [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d)
    (hdouble : ∀ n : ℕ, 2 * Fintype.card (V n) ≤ Fintype.card (V (n + 1))) :
    IsAtomless (invLimVertexMeasure G f hprop) := by
  have hpow : ∀ n : ℕ, 2 ^ n ≤ Fintype.card (V n) := fun n ↦ by
    induction n with
    | zero => simpa using Nat.succ_le_of_lt (Fintype.card_pos (α := V 0))
    | succ n ih => exact (by ring : 2 ^ (n + 1) = 2 * 2 ^ n) ▸
        (Nat.mul_le_mul_left 2 ih).trans (hdouble n)
  exact isAtomless_invLimVertexMeasure hprop fun M ↦ ⟨M, Nat.lt_two_pow_self.le.trans (hpow M)⟩

private lemma finiteEdgeInner_self_of_isBalancedOrientation {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} {deg : ℕ} (hdeg : 1 ≤ deg)
    (hreg : ∀ u : W, (H.neighborSet u).ncard = deg) {o : W × W → ℝ}
    (ho : H.IsBalancedOrientation o) : finiteEdgeInner H o o = 1 := by
  classical
  rw [finiteEdgeInner_def]
  have hdir_pos : (0 : ℝ) < (dirEdgeCount H : ℝ) := by
    rw [dirEdgeCount_eq_mul_of_regular H hreg, Nat.cast_mul]
    exact mul_pos (Nat.cast_pos.mpr hdeg) (Nat.cast_pos.mpr Fintype.card_pos)
  have hnum : (∑ u : W, ∑ v : W, if H.Adj u v then o (u, v) * o (u, v) else 0) =
      (dirEdgeCount H : ℝ) := by
    have h1 : (∑ u : W, ∑ v : W, if H.Adj u v then o (u, v) * o (u, v) else 0) =
        ∑ u : W, ∑ v : W, if H.Adj u v then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        split_ifs with huv
        · rcases ho.2.1 u v huv with h | h <;> norm_num [h]
        · rfl
    rw [h1, dirEdgeCount_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hnb : (Finset.univ.filter fun v : W ↦ H.Adj u v).card = (H.neighborSet u).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [SimpleGraph.mem_neighborSet]
    simp [Finset.sum_boole, hnb]
  rw [hnum, div_self hdir_pos.ne']

private lemma tower_net_of_step {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {r : ℕ}
    (α : Fin r → ∀ n, V n × V n → ℝ) (ℬ : ∀ n, Set (V n × V n → ℝ))
    (hℬ_net : ∀ n, ∀ w : V n × V n → ℝ,
      (∀ u v, (G n).Adj u v → w (v, u) = -w (u, v)) →
      (∀ i, finiteEdgeInner (G n) (α i n) w = 0) →
      (∀ u v, (G n).Adj u v → |w (u, v)| ≤ (towerMSeq n : ℝ)) →
      ∃ β ∈ ℬ n, finiteEdgeNorm (G n) (β - w) < towerEpsSeq n / 2)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ w : V n × V n → ℝ,
      (∀ u v, (G n).Adj u v → w (v, u) = -w (u, v)) →
      (∀ i, finiteEdgeInner (G n) (α i n) w = 0) →
      (∀ u v, (G n).Adj u v → |w (u, v)| ≤ (towerMSeq n : ℝ)) →
      ∃ β ∈ ℬ n, finiteEdgeNorm (G n) (β - w) < η := by
  filter_upwards [tendsto_towerEpsSeq_half (Iio_mem_nhds hη)] with n hn w hanti horth hw
  obtain ⟨β, hβ_mem, hβ_dist⟩ := hℬ_net n w hanti horth hw
  exact ⟨β, hβ_mem, hβ_dist.trans hn⟩

private lemma tower_ext_of_step {V : ℕ → Type*} (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) (U : ∀ n, Set (V (n + 1))) (ℬ : ∀ n, Set (V n × V n → ℝ))
    (K : ℕ → ℕ)
    (hext : ∀ n, ∀ β ∈ ℬ n, ∃ h_β : V (n + 1) → ℝ,
      (∀ u, |h_β u| ≤ ((K n * towerMSeq n : ℕ) : ℝ)) ∧
      (∀ u v, (G (n + 1)).Adj u v → |h_β v - h_β u| ≤ (towerMSeq n : ℝ)) ∧
      (∀ u v, (G (n + 1)).Adj u v → u ∉ U n → h_β v - h_β u = β (f n u, f n v))) :
    ∀ n, ∀ β ∈ ℬ n, ∃ h_β : V (n + 1) → ℝ,
      (∀ u, |h_β u| ≤ (K n : ℝ) * (towerMSeq n : ℝ)) ∧
      (∀ u v, (G (n + 1)).Adj u v → |h_β v - h_β u| ≤ (towerMSeq n : ℝ)) ∧
      (∀ u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n → h_β v - h_β u = β (f n u, f n v)) :=
  fun n β hβ ↦ let ⟨h_β, hb1, hb2, hb3⟩ := hext n β hβ
    ⟨h_β, fun u ↦ by simpa only [Nat.cast_mul] using hb1 u, hb2, fun u v huv hu _ ↦ hb3 u v huv hu⟩

end TowerParametersAndHelpers

section FinitelyManyCirculationsTheorem

private def baseFlowLevel {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    FlowLevel d k (d * (d + 1) * (k + 1)) 1 where
  V := BaseFlowVert d k
  fintypeV := inferInstance
  nonemptyV := baseFlowVert_nonempty k hd
  decEqV := inferInstance
  G := baseFlowGraph d k
  decRelG := instDecidableRelBaseFlowGraphAdj d k
  hreg := baseFlowGraph_ncard_neighborSet hd
  hconn := baseFlowGraph_connected hd
  hnb := not_isBipartiteGraph_baseFlowGraph hd
  hcard := baseFlowVert_card_ineq hd
  α := fun i e ↦ (baseFlowCirc d k i e : ℝ)
  hα_circ := isFiniteCirculation_baseFlowCirc hd
  hα_zero := fun i u v h ↦ by rw [baseFlowCirc_eq_zero_of_not_adj hd i h, Rat.cast_zero]
  hα_bound := fun i u v _ ↦ baseFlowCirc_abs_le d k i (u, v)
  hα_den := fun i u v _ ↦ baseFlowCirc_real_denom d k i (u, v)

private noncomputable def flowThetaConst (k M : ℕ) : ℝ :=
  8 * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 2

private lemma one_le_flowThetaConst (k M : ℕ) : 1 ≤ flowThetaConst k M := by
  have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have h2 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast Nat.one_le_pow 2 (M + 1) (Nat.succ_pos M)
  dsimp only [flowThetaConst]; nlinarith

private lemma flowThetaSeq_pos (k M n : ℕ) : 0 < thetaSeq (flowThetaConst k M) n :=
  thetaSeq_pos (lt_of_lt_of_le zero_lt_one (one_le_flowThetaConst k M)) n

private noncomputable def flowTowerLevel {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    ℕ → FlowLevel d k (d * (d + 1) * (k + 1)) 1
  | 0 => baseFlowLevel hd k
  | n + 1 => (exists_extension_step_flow hd Nat.zero_lt_one (flowTowerLevel hd k n)
      (towerMSeq_ge_two n) (even_towerMSeq n) (towerEpsSeq_pos n)
      (flowThetaSeq_pos k (d * (d + 1) * (k + 1)) n)).choose

private noncomputable def flowTowerBond {d : ℕ} (hd : 3 ≤ d) (k n : ℕ) :
    (flowTowerLevel hd k (n + 1)).V → (flowTowerLevel hd k n).V :=
  (exists_extension_step_flow hd Nat.zero_lt_one (flowTowerLevel hd k n) (towerMSeq_ge_two n)
    (even_towerMSeq n) (towerEpsSeq_pos n)
    (flowThetaSeq_pos k (d * (d + 1) * (k + 1)) n)).choose_spec.choose

private noncomputable def flowTowerBad {d : ℕ} (hd : 3 ≤ d) (k n : ℕ) :
    Set (flowTowerLevel hd k (n + 1)).V :=
  (exists_extension_step_flow hd Nat.zero_lt_one (flowTowerLevel hd k n) (towerMSeq_ge_two n)
    (even_towerMSeq n) (towerEpsSeq_pos n)
    (flowThetaSeq_pos k (d * (d + 1) * (k + 1)) n)).choose_spec.choose_spec.choose

private noncomputable def flowTowerNet {d : ℕ} (hd : 3 ≤ d) (k n : ℕ) :
    Set ((flowTowerLevel hd k n).V × (flowTowerLevel hd k n).V → ℝ) :=
  (exists_extension_step_flow hd Nat.zero_lt_one (flowTowerLevel hd k n) (towerMSeq_ge_two n)
    (even_towerMSeq n) (towerEpsSeq_pos n)
    (flowThetaSeq_pos k (d * (d + 1) * (k + 1)) n)).choose_spec.choose_spec.choose_spec.choose

private noncomputable def flowTowerScale {d : ℕ} (hd : 3 ≤ d) (k n : ℕ) : ℕ :=
  (exists_extension_step_flow hd Nat.zero_lt_one (flowTowerLevel hd k n) (towerMSeq_ge_two n)
    (even_towerMSeq n) (towerEpsSeq_pos n) (flowThetaSeq_pos k (d * (d + 1) * (k + 1)) n))
    |>.choose_spec.choose_spec.choose_spec.choose_spec.choose

private lemma flowTowerStep_spec {d : ℕ} (hd : 3 ≤ d) (k n : ℕ) :
    IsDProperStep (flowTowerLevel hd k (n + 1)).G (flowTowerLevel hd k n).G
      (flowTowerBond hd k n) d ∧
    2 * Fintype.card (flowTowerLevel hd k n).V ≤ Fintype.card (flowTowerLevel hd k (n + 1)).V ∧
    ((flowTowerBad hd k n).ncard : ℝ) / (Fintype.card (flowTowerLevel hd k (n + 1)).V : ℝ) <
      thetaSeq (flowThetaConst k (d * (d + 1) * (k + 1))) n ∧
    (∀ u ∉ flowTowerBad hd k n, Set.BijOn (flowTowerBond hd k n)
      ((flowTowerLevel hd k (n + 1)).G.neighborSet u)
      ((flowTowerLevel hd k n).G.neighborSet (flowTowerBond hd k n u))) ∧
    (∀ i u v, (flowTowerLevel hd k (n + 1)).G.Adj u v → u ∉ flowTowerBad hd k n →
      (flowTowerLevel hd k (n + 1)).α i (u, v) = (flowTowerLevel hd k n).α i
        (flowTowerBond hd k n u, flowTowerBond hd k n v)) ∧
    (∀ i j, |finiteEdgeInner (flowTowerLevel hd k (n + 1)).G ((flowTowerLevel hd k (n + 1)).α i)
        ((flowTowerLevel hd k (n + 1)).α j) - finiteEdgeInner (flowTowerLevel hd k n).G
          ((flowTowerLevel hd k n).α i) ((flowTowerLevel hd k n).α j)| ≤
      2 * thetaSeq (flowThetaConst k (d * (d + 1) * (k + 1))) n *
        ((d * (d + 1) * (k + 1) : ℕ) : ℝ) ^ 2) ∧
    ((flowTowerNet hd k n).Finite ∧ ∀ β ∈ flowTowerNet hd k n, ∀ u v,
      (flowTowerLevel hd k n).G.Adj u v → |β (u, v)| ≤ (towerMSeq n : ℝ)) ∧
    (∀ w : (flowTowerLevel hd k n).V × (flowTowerLevel hd k n).V → ℝ,
      (∀ u v, (flowTowerLevel hd k n).G.Adj u v → w (v, u) = -w (u, v)) →
      (∀ i, finiteEdgeInner (flowTowerLevel hd k n).G ((flowTowerLevel hd k n).α i) w = 0) →
      (∀ u v, (flowTowerLevel hd k n).G.Adj u v → |w (u, v)| ≤ (towerMSeq n : ℝ)) →
      ∃ β ∈ flowTowerNet hd k n,
        finiteEdgeNorm (flowTowerLevel hd k n).G (β - w) < towerEpsSeq n / 2) ∧
    (∀ β ∈ flowTowerNet hd k n, ∃ h_β : (flowTowerLevel hd k (n + 1)).V → ℝ,
      (∀ u, |h_β u| ≤ ((flowTowerScale hd k n * towerMSeq n : ℕ) : ℝ)) ∧
      (∀ u v, (flowTowerLevel hd k (n + 1)).G.Adj u v → |h_β v - h_β u| ≤ (towerMSeq n : ℝ)) ∧
      (∀ u v, (flowTowerLevel hd k (n + 1)).G.Adj u v → u ∉ flowTowerBad hd k n →
        h_β v - h_β u = β (flowTowerBond hd k n u, flowTowerBond hd k n v))) :=
  (exists_extension_step_flow hd Nat.zero_lt_one (flowTowerLevel hd k n) (towerMSeq_ge_two n)
    (even_towerMSeq n) (towerEpsSeq_pos n) (flowThetaSeq_pos k (d * (d + 1) * (k + 1)) n))
    |>.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

private lemma flowTower_gram_diff_le {d : ℕ} (hd : 3 ≤ d) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    let M := d * (d + 1) * (k + 1)
    2 * thetaSeq (flowThetaConst k M) n * (M : ℝ) ^ 2 ≤ (1 / (4 * (k : ℝ))) * (1 / 2 : ℝ) ^ n := by
  dsimp only [thetaSeq, flowThetaConst]
  set M : ℕ := d * (d + 1) * (k + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have h2 : (2 : ℝ) ≤ (towerMSeq n : ℝ) := by exact_mod_cast towerMSeq_ge_two n
  have hMn_le : (4 : ℝ) ≤ ((towerMSeq n : ℕ) : ℝ) ^ 2 := by nlinarith
  have h1 : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
  have hM_le : (M : ℝ) ^ 2 ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have h2pow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hden_ge : 8 * (k : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 2 * 4 * (2 : ℝ) ^ n ≤ 8 * ((k + 1 : ℕ) : ℝ) *
      ((M + 1 : ℕ) : ℝ) ^ 2 * ((towerMSeq n : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (n + 1) := by gcongr
  calc 2 * (1 / (8 * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 2 *
          ((towerMSeq n : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (n + 1))) * (M : ℝ) ^ 2
      ≤ 2 * (1 / (8 * (k : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 2 * 4 * (2 : ℝ) ^ n)) *
          ((M + 1 : ℕ) : ℝ) ^ 2 := by gcongr
    _ = (1 / (16 * (k : ℝ))) * (1 / 2 : ℝ) ^ n := by
        simp only [one_div, inv_pow]; field_simp [hk_pos.ne',
          (by positivity : ((M + 1 : ℕ) : ℝ) ≠ 0), pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
        ring
    _ ≤ (1 / (4 * (k : ℝ))) * (1 / 2 : ℝ) ^ n := by gcongr; norm_num

private lemma flowTower_gram_close {d : ℕ} (hd : 3 ≤ d) {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (i j : Fin k) :
    |finiteEdgeInner (flowTowerLevel hd k n).G ((flowTowerLevel hd k n).α i)
      ((flowTowerLevel hd k n).α j) - (if i = j then (1 : ℝ) else 0)| ≤ 1 / (2 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrec : ∀ m : ℕ, |finiteEdgeInner (flowTowerLevel hd k m).G ((flowTowerLevel hd k m).α i)
        ((flowTowerLevel hd k m).α j) - (if i = j then (1 : ℝ) else 0)| ≤
        ∑ r ∈ Finset.range m, (1 / (4 * (k : ℝ))) * (1 / 2 : ℝ) ^ r := fun m ↦ by
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have h0 : finiteEdgeInner (flowTowerLevel hd k 0).G ((flowTowerLevel hd k 0).α i)
          ((flowTowerLevel hd k 0).α j) = finiteEdgeInner (baseFlowGraph d k)
            (fun e ↦ (baseFlowCirc d k i e : ℝ)) (fun e ↦ (baseFlowCirc d k j e : ℝ)) := rfl
      rw [h0]; by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ← finiteEdgeNormSq_def, finiteEdgeNormSq_baseFlowCirc hd i,
          sub_self, abs_zero]
      · rw [ite_eq_right hij, finiteEdgeInner_baseFlowCirc_ne hd hij, sub_zero, abs_zero]
    | succ m ih =>
      have hstep :=
        ((flowTowerStep_spec hd k m).2.2.2.2.2.1 i j).trans (flowTower_gram_diff_le hd hk m)
      have htri := abs_sub_le
        (finiteEdgeInner (flowTowerLevel hd k (m + 1)).G ((flowTowerLevel hd k (m + 1)).α i)
          ((flowTowerLevel hd k (m + 1)).α j))
        (finiteEdgeInner (flowTowerLevel hd k m).G ((flowTowerLevel hd k m).α i)
          ((flowTowerLevel hd k m).α j)) (if i = j then (1 : ℝ) else 0)
      rw [Finset.sum_range_succ]; linarith
  calc _ ≤ ∑ r ∈ Finset.range n, (1 / (4 * (k : ℝ))) * (1 / 2 : ℝ) ^ r := hrec n
    _ = (1 / (4 * (k : ℝ))) * ∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r := (Finset.mul_sum ..).symm
    _ ≤ (1 / (4 * (k : ℝ))) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (by positivity)
    _ = 1 / (2 * (k : ℝ)) := by field_simp [hk_pos.ne']; ring

/-- For every `d ≥ 3` and `k : ℕ`, there exists a `d`-regular standard Borel treeing whose `L^2`
circulation subspace is finite-dimensional with dimension equal to `k`. -/
theorem thm_finitely_many_circ {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (𝒯 : SimpleGraph.Graphing X),
      𝒯.IsRegular d ∧ 𝒯.IsTreeing ∧
      FiniteDimensional ℝ 𝒯.circulationSubspace ∧
      Module.finrank ℝ 𝒯.circulationSubspace = k := by
  let M : ℕ := d * (d + 1) * (k + 1)
  let A : ℝ := flowThetaConst k M
  have hA : 1 ≤ A := one_le_flowThetaConst k M
  let V : ℕ → Type := fun n ↦ (flowTowerLevel hd k n).V
  let _ : ∀ n, Fintype (V n) := fun n ↦ (flowTowerLevel hd k n).fintypeV
  let _ : ∀ n, Nonempty (V n) := fun n ↦ (flowTowerLevel hd k n).nonemptyV
  let _ : ∀ n, MeasurableSpace (V n) := fun _ ↦ ⊤
  have _ : ∀ n, MeasurableSingletonClass (V n) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let G : ∀ n, SimpleGraph (V n) := fun n ↦ (flowTowerLevel hd k n).G
  let α : Fin k → ∀ n, V n × V n → ℝ := fun i n ↦ (flowTowerLevel hd k n).α i
  let f : ∀ n, V (n + 1) → V n := flowTowerBond hd k
  let U : ∀ n, Set (V (n + 1)) := flowTowerBad hd k
  let ℬ : ∀ n, Set (V n × V n → ℝ) := flowTowerNet hd k
  let K : ∀ n, ℕ := flowTowerScale hd k
  have hspec := flowTowerStep_spec hd k
  have hprop : IsDProperSeq G f d := isDProperSeq_of_steps fun n ↦ (hspec n).1
  have hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal) :=
    summable_vertexLevelMeasure_of_lt U (summable_thetaSeq hA) fun n ↦ (hspec n).2.2.1
  have hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal) :=
    summable_nonLocalBij_of_subset U hsumm_U fun n ↦ (hspec n).2.2.2.1
  have hd1 : 1 ≤ d := by omega
  let 𝒯 := invLimGraphing_of_summable_nonLocalIso G f hprop hd1 hsumm_bij
  have _ : IsAtomless 𝒯.measure := by
    rw [invLimGraphing_of_summable_nonLocalIso_measure]
    exact isAtomless_invLimVertexMeasure_of_double hprop fun n ↦ (hspec n).2.1
  have hα_bound := fun (i : Fin k) n ↦ (flowTowerLevel hd k n).hα_bound i
  have hGram_all : ∀ n : ℕ, GramBounded
      (Matrix.of fun i j : Fin k ↦ finiteEdgeInner (G n) (α i n) (α j n)) (2 * (k : ℝ)) := by
    intro n; rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa only [Nat.cast_zero, mul_zero] using gramBounded_zero_dim _
    · exact gramBounded_of_almost_ortho hk _
        (fun i ↦ by simpa using flowTower_gram_close hd hk n i i)
        fun i j hij ↦ by simpa [hij] using flowTower_gram_close hd hk n i j
  let α_lim : Fin k → Lp ℝ 2 𝒯.edgeMeasure := fun i ↦
    (memLp_stabilizedEdgeLimit_edgeMeasure G f hprop hd1 hsumm_bij (α i)
      (hα_bound i) 2).toLp (stabilizedEdgeLimit f (α i))
  have hα_lim : ∀ i : Fin k, (α_lim i : InvLimVert V f × InvLimVert V f → ℝ) =ᵐ[𝒯.edgeMeasure]
      stabilizedEdgeLimit f (α i) := fun i ↦ (memLp_stabilizedEdgeLimit_edgeMeasure G f hprop hd1
    hsumm_bij (α i) (hα_bound i) 2).coeFn_toLp
  have hle : 𝒯.circulationSubspace ≤ Submodule.span ℝ (Set.range α_lim) :=
    circulationSubspace_le_span hprop hd1 hsumm_bij α (fun _ ↦ U) (fun _ ↦ hsumm_U)
      (fun i n u v huv hu _ ↦ (hspec n).2.2.2.2.1 i u v huv hu)
      (fun i n ↦ (flowTowerLevel hd k n).hα_circ i) (Nat.cast_nonneg M) hα_bound
      (by positivity) (Eventually.of_forall hGram_all) ℬ towerMSeq_pos_real tendsto_towerMSeq
      (fun n ↦ (hspec n).2.2.2.2.2.2.1.2)
      (fun {η} hη ↦ tower_net_of_step α ℬ (fun n ↦ (hspec n).2.2.2.2.2.2.2.1) hη) U
      (fun n ↦ (hspec n).2.2.1.le) (tendsto_thetaSeq_mul_M (by linarith))
      (tower_ext_of_step G f U ℬ K fun n ↦ (hspec n).2.2.2.2.2.2.2.2) α_lim hα_lim
  have heq : 𝒯.circulationSubspace = Submodule.span ℝ (Set.range α_lim) :=
    circulationSubspace_eq_span hprop hd1 hsumm_bij α (fun _ ↦ U) (fun _ ↦ hsumm_U)
      (fun i n u v huv hu _ ↦ (hspec n).2.2.2.2.1 i u v huv hu)
      (fun i n ↦ (flowTowerLevel hd k n).hα_circ i) hα_bound α_lim hα_lim hle
  have hGram_lim : GramBounded
      (Matrix.of fun i j : Fin k ↦ @inner ℝ _ _ (α_lim i) (α_lim j)) (2 * (k : ℝ)) :=
    gramBounded_limit
      (fun n ↦ Matrix.of fun i j : Fin k ↦ finiteEdgeInner (G n) (α i n) (α j n))
      (Matrix.of fun i j : Fin k ↦ @inner ℝ _ _ (α_lim i) (α_lim j))
      (fun i j ↦ tendsto_finiteEdgeInner_stabilizedEdgeLimit hprop hd1 hsumm_bij (α i) (α j) U U
        hsumm_U hsumm_U (fun n u v huv hu _ ↦ (hspec n).2.2.2.2.1 i u v huv hu)
        (fun n u v huv hu _ ↦ (hspec n).2.2.2.2.1 j u v huv hu)
        (hα_bound i) (hα_bound j) (α_lim i) (α_lim j) (hα_lim i) (hα_lim j))
      (by positivity) (N₀ := 0) (fun n _ ↦ hGram_all n)
  exact ⟨InvLimVert V f, inferInstance, inferInstance, 𝒯,
    invLimGraphing_isRegular hprop hd1 hsumm_bij,
    isTreeing_of_circulationSubspace_le_span hprop hd1 hsumm_bij α_lim hle,
    heq ▸ FiniteDimensional.span_of_finite ℝ (Set.finite_range α_lim),
    finrank_circulationSubspace_eq hprop hd1 hsumm_bij α_lim heq
      (linearIndependent_of_gramBounded α_lim hGram_lim)⟩

end FinitelyManyCirculationsTheorem

section BalancedOrientationTheorem

private def baseBalancedLevel {d : ℕ} (hd : 2 ≤ d) : BalancedLevel d where
  V := ZMod (2 * d + 1)
  fintypeV := inferInstance
  nonemptyV := inferInstance
  decEqV := inferInstance
  G := baseBalancedGraph d
  decRelG := instDecidableRelBaseBalancedGraphAdj d
  hreg := baseBalancedGraph_ncard_neighborSet d
  hconn := baseBalancedGraph_connected d
  hnb := not_isBipartiteGraph_baseBalancedGraph hd
  o := baseBalancedOrient d
  ho := isBalancedOrientation_baseBalancedGraph d
  ho_zero := fun _ _ h ↦ baseBalancedOrient_eq_zero_of_not_adj d h

private lemma balThetaSeq_pos (n : ℕ) : 0 < thetaSeq 1 n := thetaSeq_pos zero_lt_one n

private noncomputable def balancedTowerLevel {d : ℕ} (hd : 2 ≤ d) : ℕ → BalancedLevel d
  | 0 => baseBalancedLevel hd
  | n + 1 => (exists_extension_step_balanced hd (balancedTowerLevel hd n)
      (towerMSeq_ge_two n) (towerEpsSeq_pos n) (balThetaSeq_pos n)).choose

private noncomputable def balancedTowerBond {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (balancedTowerLevel hd (n + 1)).V → (balancedTowerLevel hd n).V :=
  (exists_extension_step_balanced hd (balancedTowerLevel hd n)
    (towerMSeq_ge_two n) (towerEpsSeq_pos n) (balThetaSeq_pos n)).choose_spec.choose

private noncomputable def balancedTowerBad {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Set (balancedTowerLevel hd (n + 1)).V :=
  (exists_extension_step_balanced hd (balancedTowerLevel hd n)
    (towerMSeq_ge_two n) (towerEpsSeq_pos n) (balThetaSeq_pos n)).choose_spec.choose_spec.choose

private noncomputable def balancedTowerNet {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Set ((balancedTowerLevel hd n).V × (balancedTowerLevel hd n).V → ℝ) :=
  (exists_extension_step_balanced hd (balancedTowerLevel hd n) (towerMSeq_ge_two n)
    (towerEpsSeq_pos n) (balThetaSeq_pos n)).choose_spec.choose_spec.choose_spec.choose

private noncomputable def balancedTowerScale {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : ℕ :=
  (exists_extension_step_balanced hd (balancedTowerLevel hd n) (towerMSeq_ge_two n)
    (towerEpsSeq_pos n) (balThetaSeq_pos n)).choose_spec.choose_spec.choose_spec.choose_spec.choose

private lemma balancedTowerStep_spec {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    IsDProperStep (balancedTowerLevel hd (n + 1)).G (balancedTowerLevel hd n).G
      (balancedTowerBond hd n) (2 * d) ∧
    2 * Fintype.card (balancedTowerLevel hd n).V ≤ Fintype.card (balancedTowerLevel hd (n + 1)).V ∧
    ((balancedTowerBad hd n).ncard : ℝ) / (Fintype.card (balancedTowerLevel hd (n + 1)).V : ℝ) <
      thetaSeq 1 n ∧
    (∀ u ∉ balancedTowerBad hd n, Set.BijOn (balancedTowerBond hd n)
      ((balancedTowerLevel hd (n + 1)).G.neighborSet u)
      ((balancedTowerLevel hd n).G.neighborSet (balancedTowerBond hd n u))) ∧
    (∀ u v, (balancedTowerLevel hd (n + 1)).G.Adj u v → u ∉ balancedTowerBad hd n →
      (balancedTowerLevel hd (n + 1)).o (u, v) =
        (balancedTowerLevel hd n).o (balancedTowerBond hd n u, balancedTowerBond hd n v)) ∧
    |finiteEdgeInner (balancedTowerLevel hd (n + 1)).G (balancedTowerLevel hd (n + 1)).o
        (balancedTowerLevel hd (n + 1)).o - finiteEdgeInner (balancedTowerLevel hd n).G
          (balancedTowerLevel hd n).o (balancedTowerLevel hd n).o| ≤ 2 * thetaSeq 1 n ∧
    ((balancedTowerNet hd n).Finite ∧ ∀ β ∈ balancedTowerNet hd n, ∀ u v,
      (balancedTowerLevel hd n).G.Adj u v → |β (u, v)| ≤ (towerMSeq n : ℝ)) ∧
    (∀ w : (balancedTowerLevel hd n).V × (balancedTowerLevel hd n).V → ℝ,
      (∀ u v, (balancedTowerLevel hd n).G.Adj u v → w (v, u) = -w (u, v)) →
      finiteEdgeInner (balancedTowerLevel hd n).G (balancedTowerLevel hd n).o w = 0 →
      (∀ u v, (balancedTowerLevel hd n).G.Adj u v → |w (u, v)| ≤ (towerMSeq n : ℝ)) →
      ∃ β ∈ balancedTowerNet hd n,
        finiteEdgeNorm (balancedTowerLevel hd n).G (β - w) < towerEpsSeq n / 2) ∧
    (∀ β ∈ balancedTowerNet hd n, ∃ h_β : (balancedTowerLevel hd (n + 1)).V → ℝ,
      (∀ u, |h_β u| ≤ ((balancedTowerScale hd n * towerMSeq n : ℕ) : ℝ)) ∧
      (∀ u v, (balancedTowerLevel hd (n + 1)).G.Adj u v → |h_β v - h_β u| ≤ (towerMSeq n : ℝ)) ∧
      (∀ u v, (balancedTowerLevel hd (n + 1)).G.Adj u v → u ∉ balancedTowerBad hd n →
        h_β v - h_β u = β (balancedTowerBond hd n u, balancedTowerBond hd n v))) :=
  (exists_extension_step_balanced hd (balancedTowerLevel hd n) (towerMSeq_ge_two n)
    (towerEpsSeq_pos n) (balThetaSeq_pos n))
    |>.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

/-- For every `d ≥ 2`, there exists a `(2 * d)`-regular standard Borel treeing admitting a
measurable balanced orientation `o` whose `L^2` span equals the entire circulation subspace; in
particular, it has no measurable `d`-label Schreier decoration and is not generated by an
essentially free `FreeGroup (Fin d)`-action. -/
theorem thm_balanced_orientation {d : ℕ} (hd : 2 ≤ d) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (𝒯 : SimpleGraph.Graphing X) (o : X × X → ℝ)
      (ho : 𝒯.IsBalancedOrientation o),
      𝒯.IsRegular (2 * d) ∧ 𝒯.IsTreeing ∧
      𝒯.circulationSubspace = Submodule.span ℝ ({ho.memLp.toLp o} : Set (Lp ℝ 2 𝒯.edgeMeasure)) ∧
      (¬ ∃ α : Fin d → X × X → ℝ, 𝒯.IsSchreierDecoration d α) ∧
      (¬ ∃ (_ : MulAction (FreeGroup (Fin d)) X),
        𝒯.GeneratesByFreeGroup d ∧
          MulAction.IsEssentiallyFree (FreeGroup (Fin d)) X 𝒯.measure) := by
  let V : ℕ → Type := fun n ↦ (balancedTowerLevel hd n).V
  let _ : ∀ n, Fintype (V n) := fun n ↦ (balancedTowerLevel hd n).fintypeV
  let _ : ∀ n, Nonempty (V n) := fun n ↦ (balancedTowerLevel hd n).nonemptyV
  let _ : ∀ n, MeasurableSpace (V n) := fun _ ↦ ⊤
  have _ : ∀ n, MeasurableSingletonClass (V n) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let G : ∀ n, SimpleGraph (V n) := fun n ↦ (balancedTowerLevel hd n).G
  let o_seq : ∀ n, V n × V n → ℝ := fun n ↦ (balancedTowerLevel hd n).o
  let f : ∀ n, V (n + 1) → V n := balancedTowerBond hd
  let U : ∀ n, Set (V (n + 1)) := balancedTowerBad hd
  let ℬ : ∀ n, Set (V n × V n → ℝ) := balancedTowerNet hd
  let K : ∀ n, ℕ := balancedTowerScale hd
  have hspec := balancedTowerStep_spec hd
  have hprop : IsDProperSeq G f (2 * d) := isDProperSeq_of_steps fun n ↦ (hspec n).1
  have hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal) :=
    summable_vertexLevelMeasure_of_lt U (summable_thetaSeq le_rfl) fun n ↦ (hspec n).2.2.1
  have hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal) :=
    summable_nonLocalBij_of_subset U hsumm_U fun n ↦ (hspec n).2.2.2.1
  have hd1 : 1 ≤ 2 * d := by omega
  let 𝒯 := invLimGraphing_of_summable_nonLocalIso G f hprop hd1 hsumm_bij
  have _ : IsAtomless 𝒯.measure := by
    rw [invLimGraphing_of_summable_nonLocalIso_measure]
    exact isAtomless_invLimVertexMeasure_of_double hprop fun n ↦ (hspec n).2.1
  let o : InvLimVert V f × InvLimVert V f → ℝ := stabilizedEdgeLimit f o_seq
  have ho : 𝒯.IsBalancedOrientation o :=
    isBalancedOrientation_stabilizedEdgeLimit hprop hd1 hsumm_bij o_seq U hsumm_U
      (fun n u v huv hu _ ↦ (hspec n).2.2.2.2.1 u v huv hu) fun n ↦ (balancedTowerLevel hd n).ho
  let α : Fin 1 → ∀ n, V n × V n → ℝ := fun _ ↦ o_seq
  have hα_circ : ∀ i : Fin 1, ∀ n : ℕ, IsFiniteCirculation (G n) (α i n) := fun _ n ↦ by
    let _ : (G n).LocallyFinite := fun _ ↦ Fintype.ofFinite _
    have holf := (SimpleGraph.isBalancedOrientation_iff_locallyFinite (G n) (o_seq n)).mp
      (balancedTowerLevel hd n).ho
    exact isFiniteCirculation_iff_neighborFinset.mpr ⟨fun u v _ ↦ holf.1 u v, fun u ↦ holf.2.2 u⟩
  have hα_bound : ∀ i : Fin 1, ∀ n u v, (G n).Adj u v → |α i n (u, v)| ≤ (1 : ℝ) := fun _ n u v
      huv ↦ by rcases (balancedTowerLevel hd n).ho.2.1 u v huv with h | h <;> norm_num [α, o_seq, h]
  have hGram : ∀ᶠ n : ℕ in atTop,
      GramBounded (Matrix.of fun i j : Fin 1 ↦ finiteEdgeInner (G n) (α i n) (α j n))
        ((1 : ℕ) / (1 : ℝ)) := Eventually.of_forall fun n ↦ by
    have hmat : (Matrix.of fun i j : Fin 1 ↦ finiteEdgeInner (G n) (α i n) (α j n)) =
        (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simpa [α] using finiteEdgeInner_self_of_isBalancedOrientation hd1
        (isDProperSeq_reg hprop n) (balancedTowerLevel hd n).ho
    rw [hmat]; exact gramBounded_const_mul_one zero_lt_one
  let α_lim : Fin 1 → Lp ℝ 2 𝒯.edgeMeasure := fun _ ↦ ho.memLp.toLp o
  have hα_lim : ∀ i : Fin 1, (α_lim i : InvLimVert V f × InvLimVert V f → ℝ) =ᵐ[𝒯.edgeMeasure]
      stabilizedEdgeLimit f (α i) := fun _ ↦ ho.memLp.coeFn_toLp
  have hrange : Set.range α_lim = {ho.memLp.toLp o} := Set.range_const
  have hle : 𝒯.circulationSubspace ≤
      Submodule.span ℝ ({ho.memLp.toLp o} : Set (Lp ℝ 2 𝒯.edgeMeasure)) := by
    rw [← hrange]
    exact circulationSubspace_le_span hprop hd1 hsumm_bij α (fun _ ↦ U) (fun _ ↦ hsumm_U)
      (fun _ n u v huv hu _ ↦ (hspec n).2.2.2.2.1 u v huv hu) hα_circ zero_le_one hα_bound
      (by norm_num) hGram ℬ towerMSeq_pos_real tendsto_towerMSeq
      (fun n ↦ (hspec n).2.2.2.2.2.2.1.2)
      (fun {η} hη ↦ tower_net_of_step α ℬ
        (fun n w ha ho hw ↦ (hspec n).2.2.2.2.2.2.2.1 w ha (ho 0) hw) hη)
      U (fun n ↦ (hspec n).2.2.1.le) (tendsto_thetaSeq_mul_M one_ne_zero)
      (tower_ext_of_step G f U ℬ K fun n ↦ (hspec n).2.2.2.2.2.2.2.2) α_lim hα_lim
  have heq : 𝒯.circulationSubspace =
      Submodule.span ℝ ({ho.memLp.toLp o} : Set (Lp ℝ 2 𝒯.edgeMeasure)) := by
    rw [← hrange]
    exact circulationSubspace_eq_span hprop hd1 hsumm_bij α (fun _ ↦ U) (fun _ ↦ hsumm_U)
      (fun _ n u v huv hu _ ↦ (hspec n).2.2.2.2.1 u v huv hu) hα_circ hα_bound α_lim hα_lim
      (hrange ▸ hle)
  exact ⟨InvLimVert V f, inferInstance, inferInstance, 𝒯, o, ho,
    invLimGraphing_isRegular hprop hd1 hsumm_bij,
    isTreeing_of_circulationSubspace_le_span hprop hd1 hsumm_bij α_lim (hrange ▸ hle), heq,
    𝒯.not_isSchreierDecoration_of_circulationSubspace_le_span_singleton hd (ho.memLp.toLp o) hle,
    𝒯.not_exists_freeGroupAction_of_circulationSubspace_le_span_singleton hd (ho.memLp.toLp o) hle⟩

end BalancedOrientationTheorem

end Papers.arxiv_2512_17071
