module

public import PaperLib.Combinatorics.Graphing.FreeProductAction
public import PaperLib.Combinatorics.Graphing.Schreier
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_17071.BaseGraphs
import Papers.arxiv_2512_17071.Elimination
import Papers.arxiv_2512_17071.ExtensionCore
import Papers.arxiv_2512_17071.ExtensionLemmaApps
import Papers.arxiv_2512_17071.InverseLimitGraphing
import Papers.arxiv_2512_17071.SurgeryColorComb
import Papers.arxiv_2512_17071.TowerStabilization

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
# Applications: Free-Group Schreier Treeings and Unique Perfect Matchings

Formalizes the main application theorems of Kun–Tóth (`arXiv:2512.17071`, Section 1 &
Section 4, `Graphings_with_few_circulations.tex:125-133`):

1. **Theorem 1.3 (`thm_Schreier_graphing`, `\label{thm:Schreier_graphing}`)**:
   For every integer `d ≥ 2`, constructs an essentially free pmp action of `FreeGroup (Fin d)`
   generating a `2d`-regular treeing `𝒯` on a standard Borel probability space whose `L²`
   circulation space equals the `d`-dimensional span of the canonical generator circulations.
2. **Theorem 1.4 (`thm_perfect_matching`, `\label{thm:perfect_matching}`)**:
   For every integer `d ≥ 3`, constructs an essentially free pmp action of
   `(ℤ / 2ℤ)^(*d)` (`CoprodZModTwo d`) generating a `d`-regular treeing `𝒯` on a standard
   Borel probability space whose `d` generator matchings are the unique measurable perfect
   matchings of `𝒯` up to `𝒯.edgeMeasure`-null sets.

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology Papers.arxiv_2512_17071 symmDiff

section ParameterSequences

private def appMSeq (n : ℕ) : ℕ := 2 * (n + 1)

private noncomputable def appEpsSeq (n : ℕ) : ℝ := 1 / ((n + 1 : ℕ) : ℝ)

private noncomputable def appThetaSeq (n : ℕ) : ℝ :=
  1 / (((appMSeq n : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (n + 1))

private lemma appMSeq_ge_two (n : ℕ) : 2 ≤ appMSeq n := by
  dsimp only [appMSeq]; omega

private lemma appMSeq_pos (n : ℕ) : (0 : ℝ) < (appMSeq n : ℝ) := by
  exact_mod_cast (by dsimp only [appMSeq]; omega : 0 < appMSeq n)

private lemma tendsto_appMSeq : Tendsto (fun n : ℕ ↦ (appMSeq n : ℝ)) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : B < (N : ℝ) := hN
  have h2 : (N : ℝ) ≤ (appMSeq n : ℝ) := by
    exact_mod_cast (by dsimp only [appMSeq]; omega : N ≤ appMSeq n)
  linarith

private lemma appEpsSeq_pos (n : ℕ) : 0 < appEpsSeq n := by
  dsimp only [appEpsSeq]; positivity

private lemma appEpsSeq_half_eventually_lt {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, appEpsSeq n / 2 < η := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have h1 : appEpsSeq n / 2 < appEpsSeq n := half_lt_self (appEpsSeq_pos n)
  have h2 : appEpsSeq n ≤ 1 / ((N : ℝ) + 1) := by
    dsimp only [appEpsSeq]
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  exact h1.trans (h2.trans_lt hN)

private lemma appThetaSeq_pos (n : ℕ) : 0 < appThetaSeq n := by
  have := appMSeq_pos n
  dsimp only [appThetaSeq]
  positivity

private lemma appThetaSeq_mul_sq (n : ℕ) :
    appThetaSeq n * ((appMSeq n : ℕ) : ℝ) ^ 2 = (1 / 2 : ℝ) ^ (n + 1) := by
  have hM_ne : ((appMSeq n : ℕ) : ℝ) ≠ 0 := (appMSeq_pos n).ne'
  dsimp only [appThetaSeq]
  rw [one_div_pow]
  field_simp [hM_ne]

private lemma tendsto_appThetaSeq_mul_sq :
    Tendsto (fun n : ℕ ↦ appThetaSeq n * ((appMSeq n : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
  simp_rw [appThetaSeq_mul_sq]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

private lemma summable_appThetaSeq : Summable appThetaSeq := by
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    have h0 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa only [pow_succ'] using h0.mul_left (1 / 2 : ℝ)
  refine Summable.of_nonneg_of_le (fun n ↦ (appThetaSeq_pos n).le) (fun n ↦ ?_) hgeom
  have hM1 : (1 : ℝ) ≤ ((appMSeq n : ℕ) : ℝ) ^ 2 := by
    have hge : (1 : ℝ) ≤ (appMSeq n : ℝ) := by exact_mod_cast (by have := appMSeq_ge_two n; omega)
    nlinarith
  have hle : (2 : ℝ) ^ (n + 1) ≤ ((appMSeq n : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (n + 1) :=
    le_mul_of_one_le_left (by positivity) hM1
  rw [appThetaSeq, one_div_pow, one_div, one_div]
  exact inv_anti₀ (by positivity) hle

end ParameterSequences

section TowerHelpers

private lemma summable_of_lt_theta {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (U : ∀ n, Set (V (n + 1)))
    (hU : ∀ n, ((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) < appThetaSeq n) :
    Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
    summable_appThetaSeq
  rw [vertexLevelMeasure_toReal]
  exact (hU n).le

private lemma summable_nonLocalBij_of_sub {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) (U : ∀ n, Set (V (n + 1)))
    (hbij : ∀ n (u : V (n + 1)),
      u ∉ U n → Set.BijOn (f n) ((G (n + 1)).neighborSet u) ((G n).neighborSet (f n u)))
    (hsummU : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal)) :
    Summable (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) hsummU
  have hsub : {u : V (n + 1) | ¬ IsLocalBijAt G f n u} ⊆ U n := fun u hu ↦ by
    by_contra hn
    exact hu (isLocalBijAt_iff.mpr (hbij n u hn))
  rw [vertexLevelMeasure_toReal, vertexLevelMeasure_toReal]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))) (Nat.cast_nonneg _)

private lemma card_ge_two_pow {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hdbl : ∀ n, 2 * Fintype.card (V n) ≤ Fintype.card (V (n + 1))) (n : ℕ) :
    2 ^ n ≤ Fintype.card (V n) := by
  induction n with
  | zero => exact Fintype.card_pos
  | succ n ih =>
    calc 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      _ ≤ 2 * Fintype.card (V n) := Nat.mul_le_mul_left 2 ih
      _ ≤ Fintype.card (V (n + 1)) := hdbl n

private lemma exists_card_ge_of_double {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hdbl : ∀ n, 2 * Fintype.card (V n) ≤ Fintype.card (V (n + 1))) (M : ℕ) :
    ∃ n : ℕ, M ≤ Fintype.card (V n) :=
  ⟨M, (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans (card_ge_two_pow hdbl M)⟩

private lemma finiteEdgeInner_ne_of_schreier {V : Type*} [Fintype V] {H : SimpleGraph V}
    {d : ℕ} {α : Fin d → V × V → ℝ} (hdec : IsFiniteSchreierDecoration H d α)
    {i j : Fin d} (hij : i ≠ j) :
    finiteEdgeInner H (α i) (α j) = 0 := by
  classical
  rw [finiteEdgeInner_def, div_eq_zero_iff]
  left
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  split_ifs with huv
  · obtain ⟨_, _, huniq⟩ := hdec.2.2.2.1 u v huv
    by_cases hi : α i (u, v) = 0
    · simp [hi]
    · have hj : α j (u, v) = 0 := by
        by_contra hn
        exact hij ((huniq i hi).trans (huniq j hn).symm)
      simp [hj]
  · rfl

private lemma finiteEdgeInner_self_of_schreier {V : Type*} [Fintype V] [Nonempty V]
    {H : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d) (hreg : ∀ u : V, (H.neighborSet u).ncard = 2 * d)
    {α : Fin d → V × V → ℝ} (hdec : IsFiniteSchreierDecoration H d α) (i : Fin d) :
    finiteEdgeInner H (α i) (α i) = (d : ℝ)⁻¹ := by
  classical
  rw [finiteEdgeInner_def]
  have hdir : (dirEdgeCount H : ℝ) = (2 * d : ℝ) * (Fintype.card V : ℝ) := by
    rw [dirEdgeCount_eq_mul_of_regular H hreg, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hV0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdir_ne : (dirEdgeCount H : ℝ) ≠ 0 := by rw [hdir]; positivity
  have hsum : (∑ u : V, ∑ v : V, if H.Adj u v then α i (u, v) * α i (u, v) else 0) =
      ∑ _u : V, (2 : ℝ) :=
    Finset.sum_congr rfl fun u _ ↦ by
      obtain ⟨y₁, ⟨hadj₁, hy₁⟩, hu₁⟩ := hdec.2.2.2.2.1 i u
      obtain ⟨y₂, ⟨hadj₂, hy₂⟩, hu₂⟩ := hdec.2.2.2.2.2 i u
      have hne : y₁ ≠ y₂ := fun h ↦ by subst h; linarith [hy₁, hy₂]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y₂⟩)]
      have hz : ∑ y ∈ (Finset.univ.erase y₁).erase y₂,
          (if H.Adj u y then α i (u, y) * α i (u, y) else 0) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          have hne2 : y ≠ y₂ := Finset.ne_of_mem_erase hy
          have hne1 : y ≠ y₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
          split_ifs with hadj
          · have hmem := hdec.2.2.1 i u y
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with h | h | h
            · exact absurd (hu₂ y ⟨hadj, h⟩) hne2
            · simp [h]
            · exact absurd (hu₁ y ⟨hadj, h⟩) hne1
          · rfl
      rw [ite_eq_left hadj₁, ite_eq_left hadj₂, hy₁, hy₂, hz]
      norm_num
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm _ (2 : ℝ), hdir]
  field_simp [hd0, hV0]

private lemma gramBounded_schreier {V : Type*} [Fintype V] [Nonempty V] {H : SimpleGraph V}
    {d : ℕ} (hd : 1 ≤ d) (hreg : ∀ u : V, (H.neighborSet u).ncard = 2 * d)
    {α : Fin d → V × V → ℝ} (hdec : IsFiniteSchreierDecoration H d α) :
    GramBounded (Matrix.of fun i j : Fin d ↦ finiteEdgeInner H (α i) (α j)) ((d : ℝ) ^ 2) := by
  have hmat : Matrix.of (fun i j : Fin d ↦ finiteEdgeInner H (α i) (α j)) =
      (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply_eq, finiteEdgeInner_self_of_schreier hd hreg hdec i]
    · simp [Matrix.one_apply_ne hij, finiteEdgeInner_ne_of_schreier hdec hij]
  rw [hmat, show (d : ℝ) ^ 2 = (d : ℝ) / (d : ℝ)⁻¹ by rw [div_inv_eq_mul, sq]]
  exact gramBounded_const_mul_one (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < d)))

private lemma gramBounded_color_first {V : Type*} [Fintype V] [Nonempty V] {H : SimpleGraph V}
    [H.LocallyFinite] {d : ℕ} (hd : 3 ≤ d) (hreg : ∀ u : V, (H.neighborSet u).ncard = d)
    (bicol : V → Bool) (hbicol : ∀ u v, H.Adj u v → bicol u ≠ bicol v)
    (col : H.EdgeLabeling (Fin d)) (hcol : H.IsProperEdgeColoring col) :
    GramBounded (Matrix.of fun i j : Fin (d - 1) ↦
      finiteEdgeInner H
        (bipartiteColorCirc H bicol col ⟨i.1, by omega⟩)
        (bipartiteColorCirc H bicol col ⟨j.1, by omega⟩))
      (((d - 1 : ℕ) : ℝ) ^ 3) := by
  have hdeg : ∀ u : V, H.degree u = d :=
    fun u ↦ (SimpleGraph.ncard_neighborSet H u).symm.trans (hreg u)
  refine gramBounded_color_gram hd _ (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · simp only [Matrix.of_apply, ← finiteEdgeNormSq_def]
    exact bipartiteColorCirc_normSq hd H hdeg bicol hbicol col hcol ⟨i.1, by omega⟩
  · have hij' : (⟨i.1, by omega⟩ : Fin d) ≠ ⟨j.1, by omega⟩ :=
      fun h ↦ hij (Fin.ext (congrArg (Fin.val (n := d)) h))
    simp only [Matrix.of_apply]
    exact bipartiteColorCirc_inner_ne hd H hdeg bicol hbicol col hcol hij'

end TowerHelpers

section SchreierTheorem

private noncomputable def baseSchreierLevel {d : ℕ} (hd : 2 ≤ d) : SchreierLevel d :=
  let _ : NeZero (2 * d + 1) := ⟨by omega⟩
  { V := ZMod (2 * d + 1)
    fintypeV := inferInstance
    nonemptyV := inferInstance
    decEqV := inferInstance
    G := baseSchreierGraph d
    decRelG := inferInstance
    hreg := baseSchreierGraph_ncard_neighborSet d
    hconn := baseSchreierGraph_connected d
    hnb := not_isBipartiteGraph_baseSchreierGraph hd
    hcard := baseSchreierVert_card_ineq hd
    α := baseSchreierFlow d
    hα_dec := isFiniteSchreierDecoration_iff.mpr
      ⟨baseSchreierFlow_antisymm d,
       fun c _ _ hnot ↦ baseSchreierFlow_eq_zero_of_not_adj d c hnot,
       fun c x y ↦ baseSchreierFlow_mem d c (x, y),
       fun _ _ h ↦ baseSchreierFlow_unique_label d h,
       fun c u ↦ baseSchreierFlow_unique_pos d u c,
       fun c u ↦ baseSchreierFlow_unique_neg d u c⟩
    hα_circ := isFiniteCirculation_baseSchreierFlow d
    hα_zero := fun c _ _ hnot ↦ baseSchreierFlow_eq_zero_of_not_adj d c hnot }

private structure SchreierStep (d n : ℕ) (L : SchreierLevel d) where
  next : SchreierLevel d
  f : next.V → L.V
  U : Set next.V
  ℬ : Set (L.V × L.V → ℝ)
  K : ℕ
  hprop : IsDProperStep next.G L.G f (2 * d)
  hcard : 2 * Fintype.card L.V ≤ Fintype.card next.V
  hU_lt : (U.ncard : ℝ) / (Fintype.card next.V : ℝ) < appThetaSeq n
  hbij : ∀ u : next.V, u ∉ U → Set.BijOn f (next.G.neighborSet u) (L.G.neighborSet (f u))
  hstab : ∀ c : Fin d, ∀ u v : next.V, next.G.Adj u v → u ∉ U → v ∉ U →
    next.α c (u, v) = L.α c (f u, f v)
  hℬ_bound : ∀ β ∈ ℬ, ∀ u v : L.V, L.G.Adj u v → |β (u, v)| ≤ (appMSeq n : ℝ)
  hℬ_net : ∀ w : L.V × L.V → ℝ,
    (∀ u v, L.G.Adj u v → w (v, u) = -w (u, v)) →
    (∀ c : Fin d, finiteEdgeInner L.G (L.α c) w = 0) →
    (∀ u v, L.G.Adj u v → |w (u, v)| ≤ (appMSeq n : ℝ)) →
    ∃ β ∈ ℬ, finiteEdgeNorm L.G (β - w) < appEpsSeq n / 2
  hext : ∀ β ∈ ℬ, ∃ h_β : next.V → ℝ,
    (∀ u, |h_β u| ≤ ((K * appMSeq n : ℕ) : ℝ)) ∧
    (∀ u v, next.G.Adj u v → |h_β v - h_β u| ≤ (appMSeq n : ℝ)) ∧
    (∀ u v, next.G.Adj u v → u ∉ U → v ∉ U → h_β v - h_β u = β (f u, f v))

private noncomputable def schreierStep {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (L : SchreierLevel d) :
    SchreierStep d n L :=
  let h := exists_extension_step_schreier hd L (appMSeq_ge_two n) (appEpsSeq_pos n)
    (appThetaSeq_pos n)
  let L' := h.choose
  let h1 := h.choose_spec
  let f := h1.choose
  let h2 := h1.choose_spec
  let U := h2.choose
  let h3 := h2.choose_spec
  let ℬ := h3.choose
  let h4 := h3.choose_spec
  let K := h4.choose
  let hs := h4.choose_spec
  { next := L'
    f := f
    U := U
    ℬ := ℬ
    K := K
    hprop := hs.1
    hcard := hs.2.1
    hU_lt := hs.2.2.1
    hbij := hs.2.2.2.1
    hstab := hs.2.2.2.2.1
    hℬ_bound := hs.2.2.2.2.2.1
    hℬ_net := hs.2.2.2.2.2.2.1
    hext := hs.2.2.2.2.2.2.2 }

private noncomputable def schreierLevelSeq {d : ℕ} (hd : 2 ≤ d) : ℕ → SchreierLevel d
  | 0 => baseSchreierLevel hd
  | n + 1 => (schreierStep hd n (schreierLevelSeq hd n)).next

/-- Free-group Schreier treeing theorem (`arXiv:2512.17071`, `\label{thm:Schreier_graphing}`):
for every `d ≥ 2`, there exists an essentially free pmp action of `FreeGroup (Fin d)` generating a
`2d`-regular treeing `𝒯` on a standard Borel probability space whose `L²` circulation subspace
equals the `d`-dimensional span of its canonical generator circulations. -/
theorem thm_Schreier_graphing {d : ℕ} (hd : 2 ≤ d) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (𝒯 : SimpleGraph.Graphing X) (_ : MulAction (FreeGroup (Fin d)) X),
      ∃ (hgen : 𝒯.GeneratesByFreeGroup d)
        (hfree : MulAction.IsEssentiallyFree (FreeGroup (Fin d)) X 𝒯.measure),
        𝒯.IsRegular (2 * d) ∧ 𝒯.IsTreeing ∧
        𝒯.circulationSubspace =
          Submodule.span ℝ (Set.range fun i : Fin d ↦
            ((hgen.isSchreierDecoration_schreierGeneratorCirc hfree).memLp i).toLp
              (𝒯.schreierGeneratorCirc d i)) ∧
        Module.finrank ℝ 𝒯.circulationSubspace = d := by
  have hd_pos : 1 ≤ d := by omega
  have h2d : 1 ≤ 2 * d := by omega
  let L := schreierLevelSeq hd
  let V : ℕ → Type := fun n ↦ (L n).V
  let G : ∀ n, SimpleGraph (V n) := fun n ↦ (L n).G
  let f : ∀ n, V (n + 1) → V n := fun n ↦ (schreierStep hd n (L n)).f
  let U : ∀ n, Set (V (n + 1)) := fun n ↦ (schreierStep hd n (L n)).U
  let ℬ : ∀ n, Set (V n × V n → ℝ) := fun n ↦ (schreierStep hd n (L n)).ℬ
  let α : Fin d → ∀ n, V n × V n → ℝ := fun c n ↦ (L n).α c
  let _ : ∀ n, MeasurableSpace (V n) := fun _ ↦ ⊤
  let _ : ∀ n, MeasurableSingletonClass (V n) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have hprop : IsDProperSeq G f (2 * d) :=
    isDProperSeq_of_steps fun n ↦ (schreierStep hd n (L n)).hprop
  have hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal) :=
    summable_of_lt_theta U fun n ↦ (schreierStep hd n (L n)).hU_lt
  have hsumm_bij :
      Summable (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal) :=
    summable_nonLocalBij_of_sub G f U (fun n ↦ (schreierStep hd n (L n)).hbij) hsumm_U
  let 𝒯 := invLimGraphing_of_summable_nonLocalIso G f hprop h2d hsumm_bij
  have hreg : 𝒯.IsRegular (2 * d) := invLimGraphing_isRegular hprop h2d hsumm_bij
  have hatom : MeasureTheory.IsAtomless 𝒯.measure := by
    rw [invLimGraphing_of_summable_nonLocalIso_measure]
    exact isAtomless_invLimVertexMeasure hprop
      (exists_card_ge_of_double fun n ↦ (schreierStep hd n (L n)).hcard)
  let α_stab : Fin d → InvLimVert V f × InvLimVert V f → ℝ := fun c ↦ stabilizedEdgeLimit f (α c)
  have hdec : 𝒯.IsSchreierDecoration d α_stab :=
    isSchreierDecoration_stabilizedEdgeLimit hprop hd_pos hsumm_bij α U hsumm_U
      (fun c n u v huv hu hv ↦ (schreierStep hd n (L n)).hstab c u v huv hu hv)
      (fun n ↦ (L n).hα_dec)
  let α_lim : Fin d → Lp ℝ 2 𝒯.edgeMeasure := fun c ↦ (hdec.memLp c).toLp (α_stab c)
  have hα_bound : ∀ c : Fin d, ∀ n u v, (G n).Adj u v → |α c n (u, v)| ≤ 1 := by
    intro c n u v _
    have hm := (isFiniteSchreierDecoration_iff.mp (L n).hα_dec).2.2.1 c u v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    dsimp only [α]
    rcases hm with h | h | h <;> norm_num [h]
  have hℬ_net : ∀ {η : ℝ}, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ w : V n × V n → ℝ,
      (∀ u v : V n, (G n).Adj u v → w (v, u) = -w (u, v)) →
      (∀ i : Fin d, finiteEdgeInner (G n) (α i n) w = 0) →
      (∀ u v : V n, (G n).Adj u v → |w (u, v)| ≤ (appMSeq n : ℝ)) →
      ∃ β ∈ ℬ n, finiteEdgeNorm (G n) (β - w) < η := fun {η} hη ↦ by
    refine (appEpsSeq_half_eventually_lt hη).mono fun n hn w hw_anti hw_orth hw_bound ↦ ?_
    obtain ⟨β, hβ_mem, hβ_dist⟩ := (schreierStep hd n (L n)).hℬ_net w hw_anti hw_orth hw_bound
    exact ⟨β, hβ_mem, hβ_dist.trans hn⟩
  have hle : 𝒯.circulationSubspace ≤ Submodule.span ℝ (Set.range α_lim) :=
    circulationSubspace_le_span hprop h2d hsumm_bij α (fun _ ↦ U) (fun _ ↦ hsumm_U)
      (fun c n u v huv hu hv ↦ (schreierStep hd n (L n)).hstab c u v huv hu hv)
      (fun c n ↦ (L n).hα_circ c) zero_le_one hα_bound (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2)
      (Eventually.of_forall fun n ↦ gramBounded_schreier hd_pos (L n).hreg (L n).hα_dec)
      ℬ (fun n ↦ appMSeq_pos n) tendsto_appMSeq
      (fun n β hβ u v huv ↦ (schreierStep hd n (L n)).hℬ_bound β hβ u v huv)
      hℬ_net U (fun n ↦ (schreierStep hd n (L n)).hU_lt.le) tendsto_appThetaSeq_mul_sq
      (K_seq := fun n ↦ ((schreierStep hd n (L n)).K : ℝ))
      (fun n β hβ ↦ by
        obtain ⟨h_β, hb, hg, hv⟩ := (schreierStep hd n (L n)).hext β hβ
        exact ⟨h_β, fun u ↦ by rw [← Nat.cast_mul]; exact hb u, hg, hv⟩)
      α_lim (fun c ↦ (hdec.memLp c).coeFn_toLp)
  have htree : 𝒯.IsTreeing :=
    isTreeing_of_circulationSubspace_le_span hprop h2d hsumm_bij α_lim hle
  obtain ⟨instAct, hgen, hfree, h_ae⟩ :=
    SimpleGraph.Graphing.exists_essentiallyFree_freeGroupAction_of_isSchreierDecoration
      𝒯 htree hdec
  have hdec_gen := hgen.isSchreierDecoration_schreierGeneratorCirc hfree
  have h_lp_eq : ∀ i : Fin d,
      (hdec_gen.memLp i).toLp (𝒯.schreierGeneratorCirc d i) = α_lim i := fun i ↦
    Lp.ext (((hdec_gen.memLp i).coeFn_toLp).trans
      ((h_ae i).trans (hdec.memLp i).coeFn_toLp.symm))
  have hspan_eq : 𝒯.circulationSubspace = Submodule.span ℝ (Set.range α_lim) :=
    circulationSubspace_eq_span hprop h2d hsumm_bij α (fun _ ↦ U) (fun _ ↦ hsumm_U)
      (fun c n u v huv hu hv ↦ (schreierStep hd n (L n)).hstab c u v huv hu hv)
      (fun c n ↦ (L n).hα_circ c) hα_bound α_lim (fun c ↦ (hdec.memLp c).coeFn_toLp) hle
  have hli : LinearIndependent ℝ α_lim :=
    (hdec.toLp_linearIndependent hd_pos).map'
      𝒯.circulationSubspace.subtype (Submodule.ker_subtype _)
  have hfinrank : Module.finrank ℝ 𝒯.circulationSubspace = d :=
    finrank_circulationSubspace_eq hprop h2d hsumm_bij α_lim hspan_eq hli
  refine ⟨InvLimVert V f, inferInstance, standardBorelSpace_invLimVert f, 𝒯, instAct,
    hgen, hfree, hreg, htree, ?_, hfinrank⟩
  simpa only [h_lp_eq] using hspan_eq

end SchreierTheorem

section PerfectMatchingTheorem

private noncomputable def baseColorLevel {d : ℕ} (hd : 3 ≤ d) : ColorLevel d :=
  { V := BaseColorVert d
    fintypeV := inferInstance
    nonemptyV := ⟨Sum.inl ⟨0, by omega⟩⟩
    decEqV := inferInstance
    G := baseColorGraph d
    decRelG := inferInstance
    hreg := baseColorGraph_ncard_neighborSet d
    hconn := baseColorGraph_connected (by omega : 1 ≤ d)
    hcard := baseColorVert_card_ineq hd
    bicol := baseColorBicol d
    hbicol := baseColorBicol_proper d
    col := baseColorEdgeCol d
    hcol := isProperEdgeColoring_baseColorEdgeCol d }

private structure ColorStep (d n : ℕ) (L : ColorLevel d) where
  next : ColorLevel d
  f : next.V → L.V
  U : Set next.V
  ℬ : Set (L.V × L.V → ℝ)
  K : ℕ
  hprop : IsDProperStep next.G L.G f d
  hcard : 2 * Fintype.card L.V ≤ Fintype.card next.V
  hbicol_compat : ∀ u : next.V, next.bicol u = L.bicol (f u)
  hU_lt : (U.ncard : ℝ) / (Fintype.card next.V : ℝ) < appThetaSeq n
  hbij : ∀ u : next.V, u ∉ U → Set.BijOn f (next.G.neighborSet u) (L.G.neighborSet (f u))
  hcol_stab : ∀ u v : next.V, ∀ (h : next.G.Adj u v) (h' : L.G.Adj (f u) (f v)),
    u ∉ U → v ∉ U → next.col.get u v h = L.col.get (f u) (f v) h'
  hℬ_bound : ∀ β ∈ ℬ, ∀ u v : L.V, L.G.Adj u v → |β (u, v)| ≤ (appMSeq n : ℝ)
  hℬ_net : ∀ w : L.V × L.V → ℝ,
    (∀ u v, L.G.Adj u v → w (v, u) = -w (u, v)) →
    (∀ i : Fin (d - 1),
      finiteEdgeInner L.G (bipartiteColorCirc L.G L.bicol L.col ⟨i.1, by omega⟩) w = 0) →
    (∀ u v, L.G.Adj u v → |w (u, v)| ≤ (appMSeq n : ℝ)) →
    ∃ β ∈ ℬ, finiteEdgeNorm L.G (β - w) < appEpsSeq n / 2
  hext : ∀ β ∈ ℬ, ∃ h_β : next.V → ℝ,
    (∀ u, |h_β u| ≤ ((K * appMSeq n : ℕ) : ℝ)) ∧
    (∀ u v, next.G.Adj u v → |h_β v - h_β u| ≤ (appMSeq n : ℝ)) ∧
    (∀ u v, next.G.Adj u v → u ∉ U → v ∉ U → h_β v - h_β u = β (f u, f v))

private noncomputable def colorStep {d : ℕ} (hd : 3 ≤ d) (n : ℕ) (L : ColorLevel d) :
    ColorStep d n L :=
  let h := exists_extension_step_color hd L (appMSeq_ge_two n) (appEpsSeq_pos n)
    (appThetaSeq_pos n)
  let L' := h.choose
  let h1 := h.choose_spec
  let f := h1.choose
  let h2 := h1.choose_spec
  let U := h2.choose
  let h3 := h2.choose_spec
  let ℬ := h3.choose
  let h4 := h3.choose_spec
  let K := h4.choose
  let hs := h4.choose_spec
  { next := L'
    f := f
    U := U
    ℬ := ℬ
    K := K
    hprop := hs.1
    hcard := hs.2.1
    hbicol_compat := hs.2.2.1
    hU_lt := hs.2.2.2.1
    hbij := hs.2.2.2.2.1
    hcol_stab := hs.2.2.2.2.2.1
    hℬ_bound := hs.2.2.2.2.2.2.1
    hℬ_net := hs.2.2.2.2.2.2.2.1
    hext := hs.2.2.2.2.2.2.2.2 }

private noncomputable def colorLevelSeq {d : ℕ} (hd : 3 ≤ d) : ℕ → ColorLevel d
  | 0 => baseColorLevel hd
  | n + 1 => (colorStep hd n (colorLevelSeq hd n)).next

/-- Unique perfect matchings theorem (`arXiv:2512.17071`, `\label{thm:perfect_matching}`):
for every `d ≥ 3`, there exists an essentially free pmp action of `(ℤ / 2ℤ)^(*d)`
(`CoprodZModTwo d`) generating a `d`-regular treeing `𝒯` on a standard Borel probability space
whose `d` generator matchings are pairwise non-equivalent and exhaust all measurable perfect
matchings of `𝒯` up to `𝒯.edgeMeasure`-null sets. -/
theorem thm_perfect_matching {d : ℕ} (hd : 3 ≤ d) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (𝒯 : SimpleGraph.Graphing X) (_ : MulAction (SimpleGraph.Graphing.CoprodZModTwo d) X),
      𝒯.IsRegular d ∧ 𝒯.IsTreeing ∧
      𝒯.GeneratesByCoprodZModTwo d ∧
      MulAction.IsEssentiallyFree (SimpleGraph.Graphing.CoprodZModTwo d) X 𝒯.measure ∧
      (∀ i : Fin d, 𝒯.IsPerfectMatching (𝒯.matchingOfGenerator d i)) ∧
      (∀ i j : Fin d, i ≠ j →
        𝒯.edgeMeasure (𝒯.matchingOfGenerator d i ∆ 𝒯.matchingOfGenerator d j) ≠ 0) ∧
      (∀ M : Set (X × X), 𝒯.IsPerfectMatching M →
        ∃! j : Fin d, 𝒯.edgeMeasure (M ∆ 𝒯.matchingOfGenerator d j) = 0) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  let L := colorLevelSeq hd
  let V : ℕ → Type := fun n ↦ (L n).V
  let G : ∀ n, SimpleGraph (V n) := fun n ↦ (L n).G
  let f : ∀ n, V (n + 1) → V n := fun n ↦ (colorStep hd n (L n)).f
  let U : ∀ n, Set (V (n + 1)) := fun n ↦ (colorStep hd n (L n)).U
  let ℬ : ∀ n, Set (V n × V n → ℝ) := fun n ↦ (colorStep hd n (L n)).ℬ
  let bicol : ∀ n, V n → Bool := fun n ↦ (L n).bicol
  let col : ∀ n, (G n).EdgeLabeling (Fin d) := fun n ↦ (L n).col
  let α : Fin (d - 1) → ∀ n, V n × V n → ℝ :=
    fun i n ↦ bipartiteColorCirc (G n) (bicol n) (col n) ⟨i.1, by omega⟩
  let _ : ∀ n, MeasurableSpace (V n) := fun _ ↦ ⊤
  let _ : ∀ n, MeasurableSingletonClass (V n) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let _ : StandardBorelSpace (InvLimVert V f) := standardBorelSpace_invLimVert f
  have hprop : IsDProperSeq G f d := isDProperSeq_of_steps fun n ↦ (colorStep hd n (L n)).hprop
  have hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal) :=
    summable_of_lt_theta U fun n ↦ (colorStep hd n (L n)).hU_lt
  have hsumm_bij :
      Summable (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal) :=
    summable_nonLocalBij_of_sub G f U (fun n ↦ (colorStep hd n (L n)).hbij) hsumm_U
  let 𝒯 := invLimGraphing_of_summable_nonLocalIso G f hprop hd1 hsumm_bij
  have hreg : 𝒯.IsRegular d := invLimGraphing_isRegular hprop hd1 hsumm_bij
  have hatom : MeasureTheory.IsAtomless 𝒯.measure := by
    rw [invLimGraphing_of_summable_nonLocalIso_measure]
    exact isAtomless_invLimVertexMeasure hprop
      (exists_card_ge_of_double fun n ↦ (colorStep hd n (L n)).hcard)
  have hbicol_compat : ∀ n (u : V (n + 1)), bicol (n + 1) u = bicol n (f n u) :=
    fun n u ↦ (colorStep hd n (L n)).hbicol_compat u
  have hcol_stab : ∀ n u v (h : (G (n + 1)).Adj u v), u ∉ U n → v ∉ U n →
      (col (n + 1)).get u v h = (col n).get (f n u) (f n v) (isDProperSeq_hom hprop n u v h) :=
    fun n u v h hu hv ↦ (colorStep hd n (L n)).hcol_stab u v h _ hu hv
  have hα_stab : ∀ i : Fin (d - 1), ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α i (n + 1) (u, v) = α i n (f n u, f n v) :=
    fun i n u v h hu hv ↦
      bipartiteColorCirc_stabilize hprop bicol hbicol_compat col U hcol_stab ⟨i.1, by omega⟩ n u v h
        hu hv
  have hα_circ : ∀ i : Fin (d - 1), ∀ n : ℕ, IsFiniteCirculation (G n) (α i n) := fun i n ↦
    isFiniteCirculation_bipartiteColorCirc hd (G n)
      (fun u ↦ (SimpleGraph.ncard_neighborSet (G n) u).symm.trans ((L n).hreg u))
      (bicol n) (L n).hbicol (col n) (L n).hcol ⟨i.1, by omega⟩
  have hα_bound : ∀ i : Fin (d - 1), ∀ n u v, (G n).Adj u v → |α i n (u, v)| ≤ 1 :=
    fun i n u v _ ↦ abs_bipartiteColorCirc_le hd (G n) (bicol n) (col n) ⟨i.1, by omega⟩ (u, v)
  have hmem_α : ∀ i : Fin (d - 1), MemLp (stabilizedEdgeLimit f (α i)) 2 𝒯.edgeMeasure :=
    fun i ↦ memLp_stabilizedEdgeLimit_edgeMeasure G f hprop hd1 hsumm_bij (α i) (hα_bound i) 2
  let α_lim : Fin (d - 1) → Lp ℝ 2 𝒯.edgeMeasure :=
    fun i ↦ (hmem_α i).toLp (stabilizedEdgeLimit f (α i))
  have hℬ_net : ∀ {η : ℝ}, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ w : V n × V n → ℝ,
      (∀ u v : V n, (G n).Adj u v → w (v, u) = -w (u, v)) →
      (∀ i : Fin (d - 1), finiteEdgeInner (G n) (α i n) w = 0) →
      (∀ u v : V n, (G n).Adj u v → |w (u, v)| ≤ (appMSeq n : ℝ)) →
      ∃ β ∈ ℬ n, finiteEdgeNorm (G n) (β - w) < η := fun {η} hη ↦ by
    refine (appEpsSeq_half_eventually_lt hη).mono fun n hn w hw_anti hw_orth hw_bound ↦ ?_
    obtain ⟨β, hβ_mem, hβ_dist⟩ := (colorStep hd n (L n)).hℬ_net w hw_anti hw_orth hw_bound
    exact ⟨β, hβ_mem, hβ_dist.trans hn⟩
  have hle_stab : 𝒯.circulationSubspace ≤ Submodule.span ℝ (Set.range α_lim) :=
    circulationSubspace_le_span hprop hd1 hsumm_bij α (fun _ ↦ U) (fun _ ↦ hsumm_U)
      hα_stab hα_circ zero_le_one hα_bound (by positivity : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) ^ 3)
      (Eventually.of_forall fun n ↦
        gramBounded_color_first hd (L n).hreg (bicol n) (L n).hbicol (col n) (L n).hcol)
      ℬ (fun n ↦ appMSeq_pos n) tendsto_appMSeq
      (fun n β hβ u v huv ↦ (colorStep hd n (L n)).hℬ_bound β hβ u v huv)
      hℬ_net U (fun n ↦ (colorStep hd n (L n)).hU_lt.le) tendsto_appThetaSeq_mul_sq
      (K_seq := fun n ↦ ((colorStep hd n (L n)).K : ℝ))
      (fun n β hβ ↦ by
        obtain ⟨h_β, hb, hg, hv⟩ := (colorStep hd n (L n)).hext β hβ
        exact ⟨h_β, fun u ↦ by rw [← Nat.cast_mul]; exact hb u, hg, hv⟩)
      α_lim (fun i ↦ (hmem_α i).coeFn_toLp)
  have htree : 𝒯.IsTreeing :=
    isTreeing_of_circulationSubspace_le_span hprop hd1 hsumm_bij α_lim hle_stab
  let B : Set (InvLimVert V f) := invLimBicolPart f bicol false
  let W : Set (InvLimVert V f) := invLimBicolPart f bicol true
  have hBW : 𝒯.IsBipartite B W :=
    isBipartite_invLimGraphing_of_bicol hprop hd1 hsumm_bij bicol fun n ↦ (L n).hbicol
  let c := stabilizedEdgeColor G f hprop hd1 hsumm_bij col
  have hc : 𝒯.IsProperEdgeColoring c :=
    isProperEdgeColoring_stabilizedEdgeColor hprop hd1 hsumm_bij col
      (fun n ↦ (L n).hcol) U hsumm_U hcol_stab
  obtain ⟨instAct, hgen, hfree, h_symm⟩ :=
    SimpleGraph.Graphing.exists_essentiallyFree_coprodZModTwoAction_of_isProperEdgeColoring
      𝒯 htree hreg hd1 hc
  have hpm_gen : ∀ j : Fin d, 𝒯.IsPerfectMatching (𝒯.matchingOfGenerator d j) :=
    fun j ↦ hgen.isPerfectMatching_matchingOfGenerator hfree j
  have hcirc_ae : ∀ j : Fin d,
      𝒯.bipartiteMatchingCirc d B W (𝒯.matchingOfGenerator d j) =ᵐ[𝒯.edgeMeasure]
      𝒯.bipartiteMatchingCirc d B W (𝒯.matchingOfColor c j) := fun j ↦ by
    have hae := (SimpleGraph.Graphing.ae_eq_edgeMeasure_iff_measure_symmDiff_eq_zero 𝒯 _ _).mpr
      (h_symm j)
    refine hae.mono fun p hp ↦ ?_
    simp only [SimpleGraph.Graphing.bipartiteMatchingCirc_def]
    by_cases hm : p ∈ 𝒯.matchingOfGenerator d j
    · have hm' : p ∈ 𝒯.matchingOfColor c j := hp.mp hm
      simp only [hm, hm', ↓reduceIte]
    · have hm' : p ∉ 𝒯.matchingOfColor c j := fun h ↦ hm (hp.mpr h)
      simp only [hm, hm', ↓reduceIte]
  have h_lp_eq : ∀ i : Fin (d - 1), α_lim i =
      (SimpleGraph.Graphing.memLp_bipartiteMatchingCirc hd2 hBW
        (hpm_gen ⟨i.1, by omega⟩)).toLp
        (𝒯.bipartiteMatchingCirc d B W (𝒯.matchingOfGenerator d ⟨i.1, by omega⟩)) := fun i ↦ by
    have hstab_eq := bipartiteMatchingCirc_matchingOfColor_ae_eq_stabilizedEdgeLimit hprop
      hd1 hsumm_bij bicol hbicol_compat col U hsumm_U hcol_stab ⟨i.1, by omega⟩
    refine Lp.ext ?_
    exact ((hmem_α i).coeFn_toLp).trans
      (hstab_eq.symm.trans ((hcirc_ae ⟨i.1, by omega⟩).symm.trans
        (SimpleGraph.Graphing.memLp_bipartiteMatchingCirc hd2 hBW
          (hpm_gen ⟨i.1, by omega⟩)).coeFn_toLp.symm))
  have hspan_gen : 𝒯.circulationSubspace ≤ Submodule.span ℝ (Set.range fun j : Fin d ↦
      (SimpleGraph.Graphing.memLp_bipartiteMatchingCirc hd2 hBW
        (hpm_gen j)).toLp (𝒯.bipartiteMatchingCirc d B W (𝒯.matchingOfGenerator d j))) := by
    refine hle_stab.trans (Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.1, by omega⟩, (h_lp_eq i).symm⟩
  have huniq : ∀ M : Set (InvLimVert V f × InvLimVert V f), 𝒯.IsPerfectMatching M →
      ∃! j : Fin d, 𝒯.edgeMeasure (M ∆ 𝒯.matchingOfGenerator d j) = 0 := fun M hM ↦
    SimpleGraph.Graphing.existsUnique_generator_symmDiff_eq_zero_of_isPerfectMatching 𝒯 hd hgen
      hfree hBW hspan_gen hM
  have hdist : ∀ i j : Fin d, i ≠ j →
      𝒯.edgeMeasure (𝒯.matchingOfGenerator d i ∆ 𝒯.matchingOfGenerator d j) ≠ 0 := by
    intro i j hij h0
    obtain ⟨k, _, hk⟩ := huniq (𝒯.matchingOfGenerator d i) (hpm_gen i)
    have hi : i = k := hk i (by simp)
    have hj : j = k := hk j h0
    exact hij (hi.trans hj.symm)
  exact ⟨InvLimVert V f, inferInstance, inferInstance, 𝒯, instAct, hreg, htree, hgen, hfree,
    hpm_gen, hdist, huniq⟩

end PerfectMatchingTheorem

end Papers.arxiv_2512_17071
