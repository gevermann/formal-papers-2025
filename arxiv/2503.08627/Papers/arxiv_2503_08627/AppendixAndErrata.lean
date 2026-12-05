module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Nils van de Berg, Robin
   Simoens, "Counting cospectral graphs obtained via switching", arXiv:2503.08627,
   https://arxiv.org/abs/2503.08627, DOI: https://doi.org/10.1016/j.disc.2025.114775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08627.FamilyBridge
public import Papers.arxiv_2503_08627.FanoAndAH6
import Mathlib.Tactic.FinCases

/-!
# Formalization Notes and Disproofs (`lem:combine`, `AH_6` Remark, and `WQH_8` Orbit Count)

This module formalizes counterexamples and disproofs for Abiad, van de Berg, and Simoens,
*Counting cospectral graphs obtained via switching* (`arXiv:2503.08627`), under standard Lean
axioms (the `WQH_8` `20213/576` disproof is in `SmallOrderApplications`, and the Appendix
construction/erratum is in `AppendixWQH`):

1. **Erratum 1 (`lem:combine`, lines 627–632)**: `erratum_lem_combine_counterexample` shows that
   with `Q = Matrix.qReg3x3`, `Γ₁ = (⊥ : SimpleGraph (Fin 3))`, and `Γ₂ = (⊤ : SimpleGraph
   (Fin 3))`, both `(Q, Γ₁)` and `(Q, Γ₂)` are valid non-isomorphic `Q`-switching methods whose
   combined mate count `qMethodMateCount Q {⊥, ⊤} n` is identically `0`, refuting the literal
   asymptotic claim of Lemma 16 when distinguishing and mate-producing hypotheses are omitted.
2. **Erratum 2 (Remark on `AH_6`, line 929)**: `not_ah6_base_asymptotic_line929` disproves
   `16^(n - 6) * g_{n - 6} ~ n^6 * g_{n - 2}` using `ah6_base_asymptotic_sharp`.
3. **Erratum 3b (`WQH_8` orbit count, line 934)**: defines `stabQSetoid`, `graphOfMask8`, and the
   `S_4 ≀ S_2`-invariant `regHalfStat`, exhibits 100 pairwise `stab_{WQH_8}`-inequivalent
   switching graphs on `Fin 8`, and proves `wqh8_stabQ_orbits_ge_100` and
   `not_wqh8_orbits_eq_98`.

## Main declarations

- `Papers.«arxiv-2503.08627».qMethodMateCount_qReg3x3_pair_eq_zero`,
  `Papers.«arxiv-2503.08627».erratum_lem_combine_counterexample`
- `Papers.«arxiv-2503.08627».not_ah6_base_asymptotic_line929`
- `Papers.«arxiv-2503.08627».stabQSetoid`, `Papers.«arxiv-2503.08627».pairIdx8`,
  `Papers.«arxiv-2503.08627».graphOfMask8`, `Papers.«arxiv-2503.08627».halfSameDeg`,
  `Papers.«arxiv-2503.08627».regHalfStat`, `Papers.«arxiv-2503.08627».wqh8Masks`,
  `Papers.«arxiv-2503.08627».wqh8_stabQ_orbits_ge_100`,
  `Papers.«arxiv-2503.08627».not_wqh8_orbits_eq_98`

## Source correspondence

Corresponds to `paper_enumeration.tex` (`arXiv:2503.08627`):
- Section 4.1, `\label{lem:combine}` (lines 627–632).
- Section 4.3, `AH_6` remark (line 929) and `WQH_8` switching-graph count (line 934).

## Formalization notes

Documents and formalizes three discrepancies in `arXiv:2503.08627`:
1. Lemma 16 (`lem:combine`, lines 627–632) omits distinguishing and mate-producing hypotheses.
2. Line 929 writes `16^{n-6} g_{n-6} = n^6 g_{n-2} (1 + o(1))` instead of `(1/64) n^4 g_{n-2}`.
3. Line 934 reports `98` `WQH_8`-switching graphs up to `stab_Q`-equivalence; at least `100`
   distinct orbits exist (`2K_4` and its complement split into distinct orbits under `S_4 ≀ S_2`).
-/

public section

namespace Papers.arxiv_2503_08627

open Filter Asymptotics
open scoped Topology Finset Matrix

/-! ### 1. Erratum 1 (`lem:combine`, lines 627–632) -/

private lemma qReg3x3_respectingVecs_eq_zero_or_one {v : Fin 3 → ℝ}
    (hv : v ∈ Matrix.qReg3x3.respectingVecs) : v = 0 ∨ v = 1 := by
  by_contra hne
  push Not at hne
  have hq0 := hv.2 0
  have hq1 := hv.2 1
  have hq2 := hv.2 2
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.qReg3x3_apply] at hq0 hq1 hq2
  rcases hv.1 0 with h0 | h0 <;> rcases hv.1 1 with h1 | h1 <;> rcases hv.1 2 with h2 | h2
  · exact hne.1 (funext fun k ↦ by fin_cases k <;> assumption)
  · simp [h0, h1, h2] at hq2; norm_num at hq2
  · simp [h0, h1, h2] at hq1; norm_num at hq1
  · simp [h0, h1, h2] at hq1; norm_num at hq1
  · simp [h0, h1, h2] at hq0; norm_num at hq0
  · simp [h0, h1, h2] at hq0; norm_num at hq0
  · simp [h0, h1, h2] at hq0; norm_num at hq0
  · exact hne.2 (funext fun k ↦ by fin_cases k <;> assumption)

private lemma qReg3x3_transpose_mulVec_one (i : Fin 3) :
    (Matrix.qReg3x3ᵀ *ᵥ (1 : Fin 3 → ℝ)) i = 1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply, mul_one,
    Fin.sum_univ_three, Matrix.qReg3x3_apply]
  fin_cases i <;> norm_num

private lemma qSwitch_qReg3x3_adj_outside {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {Γ : SimpleGraph (Fin 3)} {X : Fin 3 ↪ W}
    (hGX : G.HasQGammaSwitchingTuple Matrix.qReg3x3 Γ X) (i : Fin 3) {v : W}
    (hv : v ∉ Set.range X) :
    (G.qSwitch Matrix.qReg3x3 X).Adj (X i) v ↔ G.Adj (X i) v := by
  rw [SimpleGraph.qSwitch_adj_tuple_outside G Matrix.qReg3x3 X i hv]
  have hres : (fun k ↦ if G.Adj (X k) v then (1 : ℝ) else 0) ∈
      Matrix.qReg3x3.respectingVecs :=
    (Matrix.mem_respectingVecs _ _).mpr (hGX.2.2 v hv)
  rcases qReg3x3_respectingVecs_eq_zero_or_one hres with hvec | hvec
  · have hfalse : ¬ G.Adj (X i) v := fun ha ↦ by
      have hi := congrFun hvec i; simp [ha] at hi
    rw [hvec, Matrix.mulVec_zero]; simp [hfalse]
  · have htrue : G.Adj (X i) v := by
      by_contra ha; have hi := congrFun hvec i; simp [ha] at hi
    rw [hvec, qReg3x3_transpose_mulVec_one]; simp [htrue]

private lemma qSwitch_qReg3x3_eq_self {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {Γ : SimpleGraph (Fin 3)}
    (hΓ : Γ = ⊥ ∨ Γ = ⊤) {X : Fin 3 ↪ W}
    (hGX : G.HasQGammaSwitchingTuple Matrix.qReg3x3 Γ X) :
    G.qSwitch Matrix.qReg3x3 X = G := by
  ext u v
  by_cases hu : u ∈ Set.range X <;> by_cases hv : v ∈ Set.range X
  · obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    change ((G.qSwitch Matrix.qReg3x3 X).comap X).Adj i j ↔ (G.comap X).Adj i j
    rw [SimpleGraph.comap_qSwitch_adj_iff]
    have hbot_adj : (⊥ : SimpleGraph (Fin 3)).adjMatrix ℝ = 0 := by
      ext a b; simp [SimpleGraph.adjMatrix_apply]
    have hbot_sw : Matrix.switchedAdjMatrix Matrix.qReg3x3 (⊥ : SimpleGraph (Fin 3)) = 0 := by
      rw [Matrix.switchedAdjMatrix_def, hbot_adj, Matrix.mul_zero, Matrix.zero_mul]
    rcases hΓ with rfl | rfl
    · have hadj : (G.comap X).adjMatrix ℝ = (⊥ : SimpleGraph (Fin 3)).adjMatrix ℝ := by
        ext a b; simp [SimpleGraph.adjMatrix_apply, hGX.1]
      have hsw : Matrix.qReg3x3.switchedAdjMatrix (G.comap X) =
          Matrix.qReg3x3.switchedAdjMatrix (⊥ : SimpleGraph (Fin 3)) := by
        rw [Matrix.switchedAdjMatrix_def, Matrix.switchedAdjMatrix_def, hadj]
      rw [hsw, hbot_sw, show (G.comap X).Adj i j ↔ (⊥ : SimpleGraph (Fin 3)).Adj i j by rw [hGX.1]]
      simp
    · have htop : (⊤ : SimpleGraph (Fin 3)) = (⊥ : SimpleGraph (Fin 3))ᶜ := by ext a b; simp
      have hadj : (G.comap X).adjMatrix ℝ = (⊥ : SimpleGraph (Fin 3))ᶜ.adjMatrix ℝ := by
        ext a b; simp [SimpleGraph.adjMatrix_apply, hGX.1, ← htop]
      have hsw : Matrix.qReg3x3.switchedAdjMatrix (G.comap X) =
          Matrix.qReg3x3.switchedAdjMatrix (⊥ : SimpleGraph (Fin 3))ᶜ := by
        rw [Matrix.switchedAdjMatrix_def, Matrix.switchedAdjMatrix_def, hadj]
      rw [hsw, Matrix.switchedAdjMatrix_compl Matrix.qReg3x3_isRegularOrthogonal, hbot_sw,
        sub_zero, show (G.comap X).Adj i j ↔ (⊤ : SimpleGraph (Fin 3)).Adj i j by rw [hGX.1]]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Matrix.one_apply_ne hij]
  · obtain ⟨i, rfl⟩ := hu; exact qSwitch_qReg3x3_adj_outside hGX i hv
  · obtain ⟨j, rfl⟩ := hv
    rw [(G.qSwitch Matrix.qReg3x3 X).adj_comm, G.adj_comm]
    exact qSwitch_qReg3x3_adj_outside hGX j hu
  · exact SimpleGraph.qSwitch_adj_outside G Matrix.qReg3x3 X hu hv

/-- Every `n`-vertex graph has zero cospectral mates through `qReg3x3`-switching with switching
graph in `{⊥, ⊤}`. -/
theorem qMethodMateCount_qReg3x3_pair_eq_zero (n : ℕ) :
    qMethodMateCount Matrix.qReg3x3 ({⊥, ⊤} : Set (SimpleGraph (Fin 3))) n = 0 := by
  classical
  rw [qMethodMateCount_def, SimpleGraph.unlabeledCount_def]
  have hemp : IsEmpty {C : SimpleGraph.UnlabeledGraph n //
      SimpleGraph.liftUnlabeled
        (fun G ↦ HasCospectralMateViaMethod G Matrix.qReg3x3 ({⊥, ⊤} : Set (SimpleGraph (Fin 3))))
        C} := by
    refine ⟨fun ⟨_, G, _, hM⟩ ↦ ?_⟩
    obtain ⟨Γ, hΓ, hGΓ⟩ := (hasCospectralMateViaMethod_iff G Matrix.qReg3x3 _).mp hM
    obtain ⟨X, hGX, hmate⟩ := (hasCospectralMateViaQGamma_iff G Matrix.qReg3x3 Γ).mp hGΓ
    rw [isCospectralMate_iff] at hmate
    have hΓ' : Γ = ⊥ ∨ Γ = ⊤ := by simpa using hΓ
    have heq := qSwitch_qReg3x3_eq_self hΓ' hGX
    exact hmate.2.false (heq.symm ▸ (SimpleGraph.Iso.refl : G ≃g G))
  exact Nat.card_of_isEmpty

/-- **Erratum 1 (`lem:combine`, lines 627–632)**: `Matrix.qReg3x3` and the non-isomorphic
switching graphs `⊥, ⊤ : SimpleGraph (Fin 3)` satisfy every stated hypothesis of Lemma 16 in the
source paper, yet `qMethodMateCount Matrix.qReg3x3 {⊥, ⊤} n = 0` for all `n`, refuting the
literal asymptotic conclusion when distinguishing and mate-producing hypotheses are omitted. -/
theorem erratum_lem_combine_counterexample :
    IsQSwitchingMatrix Matrix.qReg3x3 ∧
    (⊥ : SimpleGraph (Fin 3)) ∈ switchingGraphs Matrix.qReg3x3 ∧
    (⊤ : SimpleGraph (Fin 3)) ∈ switchingGraphs Matrix.qReg3x3 ∧
    IsEmpty ((⊥ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3))) ∧
    (∀ n : ℕ, qMethodMateCount Matrix.qReg3x3 ({⊥, ⊤} : Set (SimpleGraph (Fin 3))) n = 0) ∧
    ¬ ((fun n ↦ (qMethodMateCount Matrix.qReg3x3
        ({⊥, ⊤} : Set (SimpleGraph (Fin 3))) n : ℝ)) ~[atTop]
      fun n ↦ (1 / (Nat.card ((⊥ : SimpleGraph (Fin 3)).autQ Matrix.qReg3x3) : ℝ) +
          1 / (Nat.card ((⊤ : SimpleGraph (Fin 3)).autQ Matrix.qReg3x3) : ℝ)) *
        (Nat.card Matrix.qReg3x3.respectingVecs : ℝ) ^ (n - 3) *
        (SimpleGraph.unlabeledGraphCount (n - 3) : ℝ)) := by
  have hQ : IsQSwitchingMatrix Matrix.qReg3x3 :=
    (isQSwitchingMatrix_iff _).mpr
      ⟨Matrix.qReg3x3_isRegularOrthogonal.mem_orthogonalGroup, Matrix.qReg3x3_hasNoIntegralCols⟩
  have hbot : (⊥ : SimpleGraph (Fin 3)) ∈ switchingGraphs Matrix.qReg3x3 :=
    (mem_switchingGraphs_iff _ _).mpr Matrix.isSwitchingGraph_qReg3x3_bot
  have htop : (⊤ : SimpleGraph (Fin 3)) ∈ switchingGraphs Matrix.qReg3x3 := by
    have hcompl : (⊤ : SimpleGraph (Fin 3)) = (⊥ : SimpleGraph (Fin 3))ᶜ := by ext a b; simp
    rw [hcompl, mem_switchingGraphs_iff]
    exact Matrix.isSwitchingGraph_qReg3x3_bot.compl Matrix.qReg3x3_isRegularOrthogonal
  have hnoniso : IsEmpty ((⊥ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3))) := by
    refine ⟨fun e ↦ ?_⟩
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj (e 0) (e 1) ↔
        (⊥ : SimpleGraph (Fin 3)).Adj 0 1 := e.map_rel_iff
    have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
    simp [hne] at hadj
  refine ⟨hQ, hbot, htop, hnoniso, qMethodMateCount_qReg3x3_pair_eq_zero, fun hequiv ↦ ?_⟩
  let v : ℕ → ℝ := fun n ↦
    (1 / (Nat.card ((⊥ : SimpleGraph (Fin 3)).autQ Matrix.qReg3x3) : ℝ) +
      1 / (Nat.card ((⊤ : SimpleGraph (Fin 3)).autQ Matrix.qReg3x3) : ℝ)) *
      (Nat.card Matrix.qReg3x3.respectingVecs : ℝ) ^ (n - 3) *
      (SimpleGraph.unlabeledGraphCount (n - 3) : ℝ)
  have : Finite ((⊥ : SimpleGraph (Fin 3)) ≃g (⊥ : SimpleGraph (Fin 3))) :=
    Finite.of_injective _ RelIso.toEquiv_injective
  have : Finite ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3))) :=
    Finite.of_injective _ RelIso.toEquiv_injective
  have hv_pos : ∀ n : ℕ, 0 < v n := fun n ↦ by
    have h1 : (0 : ℝ) < Nat.card ((⊥ : SimpleGraph (Fin 3)).autQ Matrix.qReg3x3) :=
      Nat.cast_pos.mpr Nat.card_pos
    have h2 : (0 : ℝ) < Nat.card ((⊤ : SimpleGraph (Fin 3)).autQ Matrix.qReg3x3) :=
      Nat.cast_pos.mpr Nat.card_pos
    have h3 : (0 : ℝ) < Nat.card Matrix.qReg3x3.respectingVecs :=
      Nat.cast_pos.mpr (card_respectingVecs_pos Matrix.qReg3x3)
    have h4 : (0 : ℝ) < SimpleGraph.unlabeledGraphCount (n - 3) :=
      Nat.cast_pos.mpr (SimpleGraph.unlabeledGraphCount_pos (n - 3))
    exact mul_pos (mul_pos (add_pos (one_div_pos.mpr h1) (one_div_pos.mpr h2))
      (pow_pos h3 _)) h4
  have htend1 : Tendsto
      (fun n ↦ (qMethodMateCount Matrix.qReg3x3
        ({⊥, ⊤} : Set (SimpleGraph (Fin 3))) n : ℝ) / v n) atTop (nhds 1) :=
    (isEquivalent_iff_tendsto_one (Eventually.of_forall fun n ↦ (hv_pos n).ne')).mp hequiv
  have hzero : (fun n ↦ (qMethodMateCount Matrix.qReg3x3
      ({⊥, ⊤} : Set (SimpleGraph (Fin 3))) n : ℝ) / v n) = fun _ ↦ (0 : ℝ) := by
    ext n
    rw [qMethodMateCount_qReg3x3_pair_eq_zero n, Nat.cast_zero, zero_div]
  rw [hzero, tendsto_const_nhds_iff] at htend1
  exact zero_ne_one htend1

/-! ### 2. Erratum 2 (Remark at line 929 on `AH_6`) -/

/-- **Erratum 2 (line 929)**: disproves `16^(n - 6) * g_{n - 6} ~ n^6 * g_{n - 2}` using the
sharp asymptotic `ah6_base_asymptotic_sharp` (`(1 / 64) * n^4 * g_{n - 2}`). -/
theorem not_ah6_base_asymptotic_line929 :
    ¬ ((fun n ↦ (16 : ℝ) ^ (n - 6) * (SimpleGraph.unlabeledGraphCount (n - 6) : ℝ)) ~[atTop]
      fun n ↦ (n : ℝ) ^ 6 * (SimpleGraph.unlabeledGraphCount (n - 2) : ℝ)) := by
  intro hbad
  have heq : (fun n : ℕ ↦ (1 / 64 : ℝ) * (n : ℝ) ^ 4 *
        (SimpleGraph.unlabeledGraphCount (n - 2) : ℝ)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 6 * (SimpleGraph.unlabeledGraphCount (n - 2) : ℝ) :=
    ah6_base_asymptotic_sharp.symm.trans hbad
  have hpos : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) ^ 6 * (SimpleGraph.unlabeledGraphCount (n - 2) : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg0 : (SimpleGraph.unlabeledGraphCount (n - 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (SimpleGraph.unlabeledGraphCount_pos (n - 2)).ne'
    exact mul_ne_zero (pow_ne_zero 6 hn0) hg0
  have htend1 := (isEquivalent_iff_tendsto_one hpos).mp heq
  have htend0 : Tendsto (fun n : ℕ ↦ (1 / 64 : ℝ) / (n : ℝ) ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have htend_eq : Tendsto
      (fun n : ℕ ↦ ((1 / 64 : ℝ) * (n : ℝ) ^ 4 *
        (SimpleGraph.unlabeledGraphCount (n - 2) : ℝ)) /
        ((n : ℝ) ^ 6 * (SimpleGraph.unlabeledGraphCount (n - 2) : ℝ)))
      atTop (nhds 0) := by
    refine htend0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg0 : (SimpleGraph.unlabeledGraphCount (n - 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (SimpleGraph.unlabeledGraphCount_pos (n - 2)).ne'
    field_simp [hn0, hg0]
  exact one_ne_zero (tendsto_nhds_unique htend1 htend_eq)

/-! ### 3. Erratum 3b (`WQH_8` Orbit Count at line 934) -/

/-- Setoid of `AreStabQEquivalent Q` on `switchingGraphs Q`. -/
def stabQSetoid {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) :
    Setoid {Γ : SimpleGraph (Fin m) // Γ ∈ switchingGraphs Q} where
  r x y := AreStabQEquivalent Q x.1 y.1
  iseqv :=
    { refl := fun x ↦ AreStabQEquivalent.refl Q x.1
      symm := fun h ↦ AreStabQEquivalent.symm h
      trans := fun h₁ h₂ ↦ AreStabQEquivalent.trans h₁ h₂ }

theorem stabQSetoid_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (x y : {Γ : SimpleGraph (Fin m) // Γ ∈ switchingGraphs Q}) :
    (stabQSetoid Q).r x y = AreStabQEquivalent Q x.1 y.1 := by rfl

@[simp, grind =]
theorem stabQSetoid_iff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (x y : {Γ : SimpleGraph (Fin m) // Γ ∈ switchingGraphs Q}) :
    (stabQSetoid Q).r x y ↔ AreStabQEquivalent Q x.1 y.1 := by rfl

/-- Bit position `0..27` of an unordered pair `{a, b}` (`a ≠ b`) in `Fin 8` under lexicographic
order `(0,1), (0,2), ..., (6,7)`. -/
def pairIdx8 (a b : Fin 8) : ℕ :=
  let x := min a.1 b.1
  let y := max a.1 b.1
  (15 - x) * x / 2 + (y - x - 1)

theorem pairIdx8_def (a b : Fin 8) :
    pairIdx8 a b =
      (15 - min a.1 b.1) * min a.1 b.1 / 2 + (max a.1 b.1 - min a.1 b.1 - 1) := by rfl

theorem pairIdx8_comm (a b : Fin 8) : pairIdx8 a b = pairIdx8 b a := by
  simp only [pairIdx8_def, min_comm, max_comm]

/-- Simple graph on `Fin 8` decoded from a 28-bit integer edge mask. -/
def graphOfMask8 (m : ℕ) : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ m.testBit (pairIdx8 u v) = true
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [pairIdx8_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem graphOfMask8_adj (m : ℕ) (u v : Fin 8) :
    (graphOfMask8 m).Adj u v ↔ u ≠ v ∧ m.testBit (pairIdx8 u v) = true := by rfl

instance instDecidableRelGraphOfMask8 (m : ℕ) : DecidableRel (graphOfMask8 m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ m.testBit (pairIdx8 u v) = true))

/-- Number of same-half neighbors of `u : Fin 8` in `R : SimpleGraph (Fin 8)`. -/
def halfSameDeg (R : SimpleGraph (Fin 8)) [DecidableRel R.Adj] (u : Fin 8) : ℕ :=
  (Finset.univ.filter fun v : Fin 8 ↦ (u.1 < 4 ↔ v.1 < 4) ∧ R.Adj u v).card

theorem halfSameDeg_def (R : SimpleGraph (Fin 8)) [DecidableRel R.Adj] (u : Fin 8) :
    halfSameDeg R u =
      (Finset.univ.filter fun v : Fin 8 ↦ (u.1 < 4 ↔ v.1 < 4) ∧ R.Adj u v).card := by rfl

/-- Ordered half-pair triple invariant on `(H, O)` used in `regHalfStat`. -/
def regHalfStatAux (R : SimpleGraph (Fin 8)) [DecidableRel R.Adj]
    (H O : Finset (Fin 8)) : ℕ × ℕ × ℕ :=
  (∑ u ∈ H, halfSameDeg R u ^ 2,
   ∑ u ∈ H, ∑ v ∈ O,
     if R.Adj u v then (halfSameDeg R u + 1) ^ 2 * (halfSameDeg R v + 1) else 0,
   ∑ u ∈ H, ∑ v ∈ H,
     if u ≠ v then (∑ w : Fin 8, if R.Adj u w ∧ R.Adj v w then 1 else 0) ^ 2 else 0)

theorem regHalfStatAux_def (R : SimpleGraph (Fin 8)) [DecidableRel R.Adj]
    (H O : Finset (Fin 8)) :
    regHalfStatAux R H O =
      (∑ u ∈ H, halfSameDeg R u ^ 2,
       ∑ u ∈ H, ∑ v ∈ O,
         if R.Adj u v then (halfSameDeg R u + 1) ^ 2 * (halfSameDeg R v + 1) else 0,
       ∑ u ∈ H, ∑ v ∈ H,
         if u ≠ v then (∑ w : Fin 8, if R.Adj u w ∧ R.Adj v w then 1 else 0) ^ 2 else 0) := by
  rfl

/-- `(S_4 ≀ S_2)`-invariant for regular `SimpleGraph (Fin 8)` under block-preserving or
block-swapping permutations of `{0..3}` and `{4..7}`. -/
def regHalfStat (R : SimpleGraph (Fin 8)) [DecidableRel R.Adj] :
    ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  let H₀ : Finset (Fin 8) := Finset.univ.filter fun u : Fin 8 ↦ u.1 < 4
  let H₁ : Finset (Fin 8) := Finset.univ.filter fun u : Fin 8 ↦ ¬ u.1 < 4
  let a := regHalfStatAux R H₀ H₁
  let b := regHalfStatAux R H₁ H₀
  (R.degree 0, min a b, max a b)

theorem regHalfStat_def (R : SimpleGraph (Fin 8)) [DecidableRel R.Adj] :
    regHalfStat R =
      (R.degree 0,
       min (regHalfStatAux R (Finset.univ.filter fun u : Fin 8 ↦ u.1 < 4)
             (Finset.univ.filter fun u : Fin 8 ↦ ¬ u.1 < 4))
           (regHalfStatAux R (Finset.univ.filter fun u : Fin 8 ↦ ¬ u.1 < 4)
             (Finset.univ.filter fun u : Fin 8 ↦ u.1 < 4)),
       max (regHalfStatAux R (Finset.univ.filter fun u : Fin 8 ↦ u.1 < 4)
             (Finset.univ.filter fun u : Fin 8 ↦ ¬ u.1 < 4))
           (regHalfStatAux R (Finset.univ.filter fun u : Fin 8 ↦ ¬ u.1 < 4)
             (Finset.univ.filter fun u : Fin 8 ↦ u.1 < 4))) := by rfl

private lemma regHalfStat_congr_decidable (R : SimpleGraph (Fin 8))
    (d₁ d₂ : DecidableRel R.Adj) :
    @regHalfStat R d₁ = @regHalfStat R d₂ := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma regHalfStatAux_congr_decidable (R : SimpleGraph (Fin 8))
    (d₁ d₂ : DecidableRel R.Adj) (H O : Finset (Fin 8)) :
    @regHalfStatAux R d₁ H O = @regHalfStatAux R d₂ H O := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma map_perm_adj_iff (σ : Equiv.Perm (Fin 8)) (R : SimpleGraph (Fin 8)) (u v : Fin 8) :
    (R.map σ.toEmbedding).Adj (σ u) (σ v) ↔ R.Adj u v := by
  rw [SimpleGraph.map_adj]
  refine ⟨?_, fun h ↦ ⟨u, v, h, rfl, rfl⟩⟩
  rintro ⟨u', v', h, hu, hv⟩
  rw [← σ.injective hu, ← σ.injective hv]
  exact h

private lemma halfSameDeg_map (R : SimpleGraph (Fin 8)) [DecidableRel R.Adj]
    (σ : Equiv.Perm (Fin 8))
    (hsame : ∀ a b : Fin 8, ((σ a).1 < 4 ↔ (σ b).1 < 4) ↔ (a.1 < 4 ↔ b.1 < 4))
    [DecidableRel (R.map σ.toEmbedding).Adj] (u : Fin 8) :
    halfSameDeg (R.map σ.toEmbedding) (σ u) = halfSameDeg R u := by
  rw [halfSameDeg_def, halfSameDeg_def]
  have himg : (Finset.univ.filter fun v : Fin 8 ↦
      ((σ u).1 < 4 ↔ v.1 < 4) ∧ (R.map σ.toEmbedding).Adj (σ u) v) =
      (Finset.univ.filter fun v' : Fin 8 ↦ (u.1 < 4 ↔ v'.1 < 4) ∧ R.Adj u v').map
        σ.toEmbedding := by
    ext v
    rw [Finset.mem_map_equiv]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    conv_lhs => rw [← σ.apply_symm_apply v]
    change ((σ u).1 < 4 ↔ (σ (σ.symm v)).1 < 4) ∧
        (R.map σ.toEmbedding).Adj (σ u) (σ (σ.symm v)) ↔ _
    rw [map_perm_adj_iff, hsame u (σ.symm v)]
  rw [himg, Finset.card_map]

private lemma regHalfStatAux_map (R : SimpleGraph (Fin 8)) [DecidableRel R.Adj]
    (σ : Equiv.Perm (Fin 8))
    (hsame : ∀ a b : Fin 8, ((σ a).1 < 4 ↔ (σ b).1 < 4) ↔ (a.1 < 4 ↔ b.1 < 4))
    [DecidableRel (R.map σ.toEmbedding).Adj] (H O : Finset (Fin 8)) :
    regHalfStatAux (R.map σ.toEmbedding) (H.map σ.toEmbedding) (O.map σ.toEmbedding) =
      regHalfStatAux R H O := by
  rw [regHalfStatAux_def, regHalfStatAux_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> simp only [Finset.sum_map]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    change halfSameDeg (R.map σ.toEmbedding) (σ u) ^ 2 = halfSameDeg R u ^ 2
    rw [halfSameDeg_map R σ hsame]
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    change (if (R.map σ.toEmbedding).Adj (σ u) (σ v) then
      (halfSameDeg (R.map σ.toEmbedding) (σ u) + 1) ^ 2 *
        (halfSameDeg (R.map σ.toEmbedding) (σ v) + 1) else 0) = _
    by_cases huv : R.Adj u v
    · have huv' : (R.map σ.toEmbedding).Adj (σ u) (σ v) := (map_perm_adj_iff σ R u v).mpr huv
      simp only [huv, huv', ↓reduceIte, halfSameDeg_map R σ hsame]
    · have huv' : ¬ (R.map σ.toEmbedding).Adj (σ u) (σ v) :=
        fun h ↦ huv ((map_perm_adj_iff σ R u v).mp h)
      simp only [huv, huv', ↓reduceIte]
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Equiv.coe_toEmbedding, σ.injective.ne_iff]
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [← Equiv.sum_comp σ]
      exact congrArg (· ^ 2) (Finset.sum_congr rfl fun w _ ↦ by
        change (if (R.map σ.toEmbedding).Adj (σ u) (σ w) ∧
          (R.map σ.toEmbedding).Adj (σ v) (σ w) then 1 else 0) = _
        have hm1 := map_perm_adj_iff σ R u w
        have hm2 := map_perm_adj_iff σ R v w
        by_cases hw : R.Adj u w ∧ R.Adj v w
        · have hw' : (R.map σ.toEmbedding).Adj (σ u) (σ w) ∧
              (R.map σ.toEmbedding).Adj (σ v) (σ w) := ⟨hm1.mpr hw.1, hm2.mpr hw.2⟩
          simp only [hw, hw']
        · have hw' : ¬ ((R.map σ.toEmbedding).Adj (σ u) (σ w) ∧
              (R.map σ.toEmbedding).Adj (σ v) (σ w)) := fun h ↦ hw ⟨hm1.mp h.1, hm2.mp h.2⟩
          simp only [hw, hw'])

private lemma halfCompl_map_of_halves {R : SimpleGraph (Fin 8)} {σ : Equiv.Perm (Fin 8)}
    (hsame : ∀ a b : Fin 8, ((σ a).1 < 4 ↔ (σ b).1 < 4) ↔ (a.1 < 4 ↔ b.1 < 4)) :
    (halfCompl (k := 4) R).map σ.toEmbedding = halfCompl (k := 4) (R.map σ.toEmbedding) := by
  ext u v
  obtain ⟨a, rfl⟩ := σ.surjective u
  obtain ⟨b, rfl⟩ := σ.surjective v
  rw [map_perm_adj_iff, halfCompl_adj, halfCompl_adj, map_perm_adj_iff, σ.injective.ne_iff]
  simp only [hsame a b]

/-- If `R₁` is regular and `AreStabQEquivalent (qWQH 4) (halfCompl R₁) (halfCompl R₂)`, then
`regHalfStat R₁ = regHalfStat R₂`. -/
theorem regHalfStat_eq_of_areStabQEquivalent {R₁ R₂ : SimpleGraph (Fin 8)}
    [DecidableRel R₁.Adj] [DecidableRel R₂.Adj] (hreg : IsRegularGraph (R₁.degree 0) R₁)
    (heq : AreStabQEquivalent (qWQH 4) (halfCompl (k := 4) R₁) (halfCompl (k := 4) R₂)) :
    regHalfStat R₁ = regHalfStat R₂ := by
  classical
  obtain ⟨σ₀, hσ, hmap⟩ := (areStabQEquivalent_iff (qWQH 4) _ _).mp heq
  let σ : Equiv.Perm (Fin 8) := σ₀
  have hhalves : (∀ i : Fin 8, (σ i).1 < 4 ↔ i.1 < 4) ∨
      (∀ i : Fin 8, (σ i).1 < 4 ↔ ¬ i.1 < 4) :=
    (mem_respectingVecsStab_qWQH_iff (by decide : 3 ≤ 4) σ₀).mp hσ
  have hsame : ∀ a b : Fin 8, ((σ a).1 < 4 ↔ (σ b).1 < 4) ↔ (a.1 < 4 ↔ b.1 < 4) := fun a b ↦ by
    rcases hhalves with hpres | hswap
    · rw [hpres a, hpres b]
    · rw [hswap a, hswap b, not_iff_not]
  have hR₂ : R₂ = R₁.map σ.toEmbedding := by
    have hhc := congrArg (halfCompl (k := 4)) hmap
    change halfCompl (k := 4) (halfCompl (k := 4) R₂) =
        halfCompl (k := 4) ((halfCompl (k := 4) R₁).map σ.toEmbedding) at hhc
    rwa [halfCompl_map_of_halves hsame, halfCompl_halfCompl, halfCompl_halfCompl] at hhc
  subst hR₂
  let H₀ : Finset (Fin 8) := Finset.univ.filter fun u : Fin 8 ↦ u.1 < 4
  let H₁ : Finset (Fin 8) := Finset.univ.filter fun u : Fin 8 ↦ ¬ u.1 < 4
  have hdeg : (R₁.map σ.toEmbedding).degree 0 = R₁.degree 0 := by
    have hiso : R₁ ≃g R₁.map σ.toEmbedding := SimpleGraph.Iso.map σ R₁
    exact (hiso.symm.degree_eq 0).symm.trans ((isRegularGraph_iff.mp hreg).degree_eq (hiso.symm 0))
  conv_rhs => rw [regHalfStat_congr_decidable _ _ (Classical.decRel _)]
  rw [regHalfStat_def, regHalfStat_def]
  have haux : ∀ (A B : Finset (Fin 8)), H₀.map σ.toEmbedding = A → H₁.map σ.toEmbedding = B →
      @regHalfStatAux (R₁.map σ.toEmbedding) (Classical.decRel _) A B =
        regHalfStatAux R₁ H₀ H₁ ∧
      @regHalfStatAux (R₁.map σ.toEmbedding) (Classical.decRel _) B A =
        regHalfStatAux R₁ H₁ H₀ := by
    rintro A B rfl rfl
    exact ⟨@regHalfStatAux_map R₁ _ σ hsame (Classical.decRel _) H₀ H₁,
      @regHalfStatAux_map R₁ _ σ hsame (Classical.decRel _) H₁ H₀⟩
  refine Prod.ext (by convert hdeg.symm) (Prod.ext ?_ ?_)
  · rcases hhalves with hpres | hswap
    · have hm0 : H₀.map σ.toEmbedding = H₀ := by
        ext v; rw [Finset.mem_map_equiv]
        have hp := hpres (σ.symm v); simp only [σ, Equiv.apply_symm_apply] at hp
        simp only [H₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp.symm
      have hm1 : H₁.map σ.toEmbedding = H₁ := by
        ext v; rw [Finset.mem_map_equiv]
        have hp := hpres (σ.symm v); simp only [σ, Equiv.apply_symm_apply] at hp
        simp only [H₁, Finset.mem_filter, Finset.mem_univ, true_and]; exact not_congr hp.symm
      obtain ⟨ha, hb⟩ := haux H₀ H₁ hm0 hm1
      dsimp only [H₀, H₁] at ha hb
      rw [ha, hb]
    · have hm0 : H₀.map σ.toEmbedding = H₁ := by
        ext v; rw [Finset.mem_map_equiv]
        have hs := hswap (σ.symm v); simp only [σ, Equiv.apply_symm_apply] at hs
        simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hm1 : H₁.map σ.toEmbedding = H₀ := by
        ext v; rw [Finset.mem_map_equiv]
        have hs := hswap (σ.symm v); simp only [σ, Equiv.apply_symm_apply] at hs
        simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      obtain ⟨ha, hb⟩ := haux H₁ H₀ hm0 hm1
      dsimp only [H₀, H₁] at ha hb
      rw [ha, hb, inf_comm]
  · rcases hhalves with hpres | hswap
    · have hm0 : H₀.map σ.toEmbedding = H₀ := by
        ext v; rw [Finset.mem_map_equiv]
        have hp := hpres (σ.symm v); simp only [σ, Equiv.apply_symm_apply] at hp
        simp only [H₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp.symm
      have hm1 : H₁.map σ.toEmbedding = H₁ := by
        ext v; rw [Finset.mem_map_equiv]
        have hp := hpres (σ.symm v); simp only [σ, Equiv.apply_symm_apply] at hp
        simp only [H₁, Finset.mem_filter, Finset.mem_univ, true_and]; exact not_congr hp.symm
      obtain ⟨ha, hb⟩ := haux H₀ H₁ hm0 hm1
      dsimp only [H₀, H₁] at ha hb
      rw [ha, hb]
    · have hm0 : H₀.map σ.toEmbedding = H₁ := by
        ext v; rw [Finset.mem_map_equiv]
        have hs := hswap (σ.symm v); simp only [σ, Equiv.apply_symm_apply] at hs
        simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hm1 : H₁.map σ.toEmbedding = H₀ := by
        ext v; rw [Finset.mem_map_equiv]
        have hs := hswap (σ.symm v); simp only [σ, Equiv.apply_symm_apply] at hs
        simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      obtain ⟨ha, hb⟩ := haux H₁ H₀ hm0 hm1
      dsimp only [H₀, H₁] at ha hb
      rw [ha, hb, sup_comm]

/-- Explicit 50-element list of 28-bit edge-mask integers for regular graphs on `Fin 8` of degree
`≤ 3`, whose graphs and complements yield `100` pairwise `stab_{WQH_8}`-inequivalent
`WQH_8`-switching graphs after half-complementation. -/
def wqh8Masks : List ℕ :=
  [0, 2163720, 134226952, 50331780, 3343896, 3312152, 136390168, 136358424,
   134772760, 201401112, 201351984, 50473240, 184557976, 52495500, 184558732, 125829510,
   3888696, 136998456, 136903224, 135068776, 203515704, 202532664, 201795384, 201747768,
   201698136, 201680752, 52635448, 51557176, 218213148, 235039516, 184755996, 184724252,
   184708380, 237003704, 235168752, 186688440, 185115624, 53675676, 53643932, 186721948,
   186690204, 185215644, 184954012, 185104540, 185103532, 184857772, 185103028, 251732892,
   251683764, 125970844]

theorem wqh8Masks_def :
    wqh8Masks =
      [0, 2163720, 134226952, 50331780, 3343896, 3312152, 136390168, 136358424,
       134772760, 201401112, 201351984, 50473240, 184557976, 52495500, 184558732, 125829510,
       3888696, 136998456, 136903224, 135068776, 203515704, 202532664, 201795384, 201747768,
       201698136, 201680752, 52635448, 51557176, 218213148, 235039516, 184755996, 184724252,
       184708380, 237003704, 235168752, 186688440, 185115624, 53675676, 53643932, 186721948,
       186690204, 185215644, 184954012, 185104540, 185103532, 184857772, 185103028, 251732892,
       251683764, 125970844] := by rfl

private def maskAdjTable (m : ℕ) (comp : Bool) : List (List Bool) :=
  (List.finRange 8).map fun u ↦
    (List.finRange 8).map fun v ↦
      if u == v then false
      else if comp then !(m.testBit (pairIdx8 u v))
      else m.testBit (pairIdx8 u v)

private def tableAdj (tbl : List (List Bool)) (u v : ℕ) : Bool :=
  (tbl.getD u []).getD v false

private def tableDeg (tbl : List (List Bool)) (u : ℕ) : ℕ :=
  ((tbl.getD u []).filter id).length

private def tableHalfDeg (tbl : List (List Bool)) (u : ℕ) : ℕ :=
  ((List.range 8).filter fun v ↦ decide (u < 4 ↔ v < 4) && tableAdj tbl u v).length

private def tableStatAux (tbl : List (List Bool)) (ds : List ℕ)
    (H O : List ℕ) : ℕ × ℕ × ℕ :=
  ((H.map fun u ↦ (ds.getD u 0) ^ 2).sum,
   (H.map fun u ↦
     (O.map fun v ↦ if tableAdj tbl u v then
       (ds.getD u 0 + 1) ^ 2 * (ds.getD v 0 + 1) else 0).sum).sum,
   (H.map fun u ↦
     (H.map fun v ↦ if u ≠ v then
       ((List.range 8).filter fun w ↦ tableAdj tbl u w && tableAdj tbl v w).length ^ 2
       else 0).sum).sum)

private def maskHalfStat (m : ℕ) (comp : Bool) : ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  let tbl := maskAdjTable m comp
  let ds := (List.range 8).map fun u ↦ tableHalfDeg tbl u
  let a := tableStatAux tbl ds [0, 1, 2, 3] [4, 5, 6, 7]
  let b := tableStatAux tbl ds [4, 5, 6, 7] [0, 1, 2, 3]
  (tableDeg tbl 0, min a b, max a b)

private lemma wqh8Masks_length : wqh8Masks.length = 50 := by decide

private lemma wqh8Masks_regular_table :
    (wqh8Masks.all fun m ↦
      let tbl := maskAdjTable m false
      let d0 := tableDeg tbl 0
      decide (d0 ≤ 3) && (List.range 8).all fun u ↦ decide (tableDeg tbl u = d0)) = true := by
  decide

private lemma wqh8Masks_stats_nodup :
    ((wqh8Masks.map fun m ↦ maskHalfStat m false) ++
      (wqh8Masks.map fun m ↦ maskHalfStat m true)).Nodup := by
  decide

private lemma getD_map_finRange8 {α : Type*} (f : Fin 8 → α) (d : α) (u : Fin 8) :
    ((List.finRange 8).map f).getD u.1 d = f u := by fin_cases u <;> rfl

private lemma getD_map_range8 {α : Type*} (f : ℕ → α) (d : α) (u : Fin 8) :
    ((List.range 8).map f).getD u.1 d = f u.1 := by fin_cases u <;> rfl

private lemma tableAdj_maskAdjTable (m : ℕ) (comp : Bool) (R : SimpleGraph (Fin 8))
    (hR : ∀ u v : Fin 8, R.Adj u v ↔
      (u ≠ v ∧ (if comp then !m.testBit (pairIdx8 u v) else m.testBit (pairIdx8 u v)) = true))
    (u v : Fin 8) [Decidable (R.Adj u v)] :
    tableAdj (maskAdjTable m comp) u.1 v.1 = decide (R.Adj u v) := by
  rw [tableAdj, maskAdjTable, getD_map_finRange8, getD_map_finRange8]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [beq_false_of_ne huv, Bool.false_eq_true, ↓reduceIte]
    have hiff := hR u v
    by_cases hadj : R.Adj u v
    · simp [hadj, (hiff.mp hadj).2]
    · have hfal :
          (if comp = true then !m.testBit (pairIdx8 u v) else m.testBit (pairIdx8 u v)) = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hadj (hiff.mpr ⟨huv, ht⟩)
      simp [hadj, hfal]

private lemma filter_range8_card (p : ℕ → Bool) (q : Fin 8 → Prop) [DecidablePred q]
    (hpq : ∀ v : Fin 8, p v.1 = decide (q v)) :
    ((List.range 8).filter p).length = (Finset.univ.filter q).card := by
  have hr : List.range 8 = (List.finRange 8).map Fin.val := by decide
  rw [hr, List.filter_map, List.length_map]
  have hfl : ((List.finRange 8).filter (p ∘ Fin.val)) =
      (List.finRange 8).filter fun v ↦ decide (q v) := List.filter_congr fun v _ ↦ hpq v
  have hto : Finset.univ.filter q =
      ((List.finRange 8).filter fun v ↦ decide (q v)).toFinset := by ext v; simp
  rw [hfl, hto, List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter _)]

private lemma tableDeg_eq_degree (m : ℕ) (comp : Bool) (R : SimpleGraph (Fin 8))
    [DecidableRel R.Adj]
    (hR : ∀ u v : Fin 8, R.Adj u v ↔
      (u ≠ v ∧ (if comp then !m.testBit (pairIdx8 u v) else m.testBit (pairIdx8 u v)) = true))
    (u : Fin 8) :
    tableDeg (maskAdjTable m comp) u.1 = R.degree u := by
  have hrow : (maskAdjTable m comp).getD u.1 [] =
      (List.finRange 8).map fun v ↦ decide (R.Adj u v) := by
    rw [maskAdjTable, getD_map_finRange8]
    refine List.map_congr_left fun v _ ↦ ?_
    have h := tableAdj_maskAdjTable m comp R hR u v
    rwa [tableAdj, maskAdjTable, getD_map_finRange8, getD_map_finRange8] at h
  rw [tableDeg, hrow, List.filter_map]
  simp only [List.length_map, Function.comp_def, id_eq]
  have hto : (Finset.univ.filter fun v : Fin 8 ↦ R.Adj u v) =
      ((List.finRange 8).filter fun v ↦ decide (R.Adj u v)).toFinset := by ext v; simp
  rw [SimpleGraph.degree, show R.neighborFinset u = Finset.univ.filter (R.Adj u) by
    ext v; simp [SimpleGraph.mem_neighborFinset], hto, List.toFinset_card_of_nodup]
  exact (List.nodup_finRange 8).filter _

private lemma sum_fin8_list (A : List (Fin 8)) (hA : A.Nodup) (f : Fin 8 → ℕ) :
    (A.map f).sum = ∑ x ∈ A.toFinset, f x := by
  induction A with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hA
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (mt List.mem_toFinset.mp hA.1), ih hA.2]

private lemma maskHalfStat_eq_regHalfStat (m : ℕ) (comp : Bool) (R : SimpleGraph (Fin 8))
    [DecidableRel R.Adj]
    (hR : ∀ u v : Fin 8, R.Adj u v ↔
      (u ≠ v ∧ (if comp then !m.testBit (pairIdx8 u v) else m.testBit (pairIdx8 u v)) = true)) :
    maskHalfStat m comp = regHalfStat R := by
  let tbl := maskAdjTable m comp
  have hadj : ∀ u v : Fin 8, tableAdj tbl u.1 v.1 = decide (R.Adj u v) := fun u v ↦
    tableAdj_maskAdjTable m comp R hR u v
  have hds_get : ∀ u : Fin 8,
      ((List.range 8).map fun k ↦ tableHalfDeg tbl k).getD u.1 0 = halfSameDeg R u := fun u ↦ by
    rw [getD_map_range8, tableHalfDeg, halfSameDeg_def]
    exact filter_range8_card _ _ fun v ↦ by simp [hadj u v]
  have haux : ∀ (H L : List (Fin 8)), H.Nodup → L.Nodup →
      tableStatAux tbl ((List.range 8).map fun k ↦ tableHalfDeg tbl k)
        (H.map Fin.val) (L.map Fin.val) = regHalfStatAux R H.toFinset L.toFinset := by
    intro H L hsH hsL
    rw [tableStatAux, regHalfStatAux_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · rw [List.map_map, sum_fin8_list H hsH]
      exact Finset.sum_congr rfl fun u _ ↦ by dsimp only [Function.comp_def]; rw [hds_get u]
    · rw [List.map_map, sum_fin8_list H hsH]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [List.map_map, sum_fin8_list L hsL]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [Function.comp_def]; rw [hadj u v, hds_get u, hds_get v]
      by_cases huv : R.Adj u v <;> simp [huv]
    · rw [List.map_map, sum_fin8_list H hsH]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [List.map_map, sum_fin8_list H hsH]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [Function.comp_def]; simp only [Fin.val_injective.ne_iff]
      by_cases huv : u = v
      · simp [huv]
      · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [filter_range8_card _ (fun w : Fin 8 ↦ R.Adj u w ∧ R.Adj v w) fun w ↦ by
          simp [hadj], ← Finset.card_filter]
  let L₀ : List (Fin 8) := (List.finRange 8).filter fun u : Fin 8 ↦ decide (u.1 < 4)
  let L₁ : List (Fin 8) := (List.finRange 8).filter fun u : Fin 8 ↦ decide (¬ u.1 < 4)
  have hH0 : [0, 1, 2, 3] = L₀.map Fin.val := by decide
  have hH1 : [4, 5, 6, 7] = L₁.map Fin.val := by decide
  have ht0 : L₀.toFinset = Finset.univ.filter fun u : Fin 8 ↦ u.1 < 4 := by ext u; simp [L₀]
  have ht1 : L₁.toFinset = Finset.univ.filter fun u : Fin 8 ↦ ¬ u.1 < 4 := by ext u; simp [L₁]
  have ha := haux L₀ L₁ ((List.nodup_finRange 8).filter _) ((List.nodup_finRange 8).filter _)
  have hb := haux L₁ L₀ ((List.nodup_finRange 8).filter _) ((List.nodup_finRange 8).filter _)
  rw [← hH0, ← hH1, ht0, ht1] at ha hb
  dsimp only [maskHalfStat]
  rw [regHalfStat_def, ← tableDeg_eq_degree m comp R hR 0, ha, hb]
  rfl

private lemma wqh8Masks_regular (m : ℕ) (hm : m ∈ wqh8Masks) :
    ∃ d : ℕ, IsRegularGraph d (graphOfMask8 m) := by
  have hall := List.all_eq_true.mp wqh8Masks_regular_table m hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hall
  refine ⟨tableDeg (maskAdjTable m false) 0, isRegularGraph_iff.mpr fun u ↦ ?_⟩
  rw [← tableDeg_eq_degree m false (graphOfMask8 m) (fun x y ↦ by simp) u]
  exact hall.2 u.1 u.2

private lemma isRegularGraph_compl {n d : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsRegularGraph d G) : IsRegularGraph (n - 1 - d) Gᶜ := by
  classical
  refine isRegularGraph_iff.mpr fun v ↦ ?_
  rw [SimpleGraph.degree_compl, Fintype.card_fin, (isRegularGraph_iff.mp h).degree_eq v]

/-- **Erratum 3b (`WQH_8`, line 934)**: there are at least `100` distinct `stab_{WQH_8}`-orbits
of `WQH_8`-switching graphs on `Fin 8` (refuting the reported count `98`). -/
theorem wqh8_stabQ_orbits_ge_100 :
    100 ≤ Nat.card (Quotient (stabQSetoid (qWQH 4))) := by
  classical
  let GList : List (SimpleGraph (Fin 8)) :=
    (wqh8Masks.map graphOfMask8) ++ (wqh8Masks.map fun m ↦ (graphOfMask8 m)ᶜ)
  have hGList_len : GList.length = 100 := by simp [GList, wqh8Masks_length]
  have hGList_reg : ∀ R ∈ GList, IsRegularGraph (R.degree 0) R := by
    intro R hR
    have hex : ∃ d : ℕ, IsRegularGraph d R := by
      simp only [GList, List.mem_append, List.mem_map] at hR
      rcases hR with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
      · exact wqh8Masks_regular m hm
      · obtain ⟨d, hd⟩ := wqh8Masks_regular m hm
        exact ⟨8 - 1 - d, isRegularGraph_compl hd⟩
    obtain ⟨d, hd⟩ := hex
    rwa [(isRegularGraph_iff.mp hd).degree_eq 0]
  have hGList_mem : ∀ R ∈ GList, halfCompl (k := 4) R ∈ switchingGraphs (qWQH 4) := by
    intro R hR
    rw [← halfCompl_mem_switchingGraphs_qGM_iff (by decide : 1 ≤ 4), halfCompl_halfCompl,
      isSwitchingGraph_qGM_iff (by decide : 1 ≤ 4)]
    exact ⟨R.degree 0, isRegularGraph_iff.mp (hGList_reg R hR)⟩
  have hGList_stat : (GList.map fun R ↦ regHalfStat R).Nodup := by
    have heq1 : (wqh8Masks.map fun m ↦ maskHalfStat m false) =
        (wqh8Masks.map graphOfMask8).map fun R ↦ regHalfStat R := by
      rw [List.map_map]; refine List.map_congr_left fun m _ ↦ ?_; dsimp only [Function.comp_def]
      rw [maskHalfStat_eq_regHalfStat m false (graphOfMask8 m) (fun u v ↦ by simp),
        regHalfStat_congr_decidable]
    have heq2 : (wqh8Masks.map fun m ↦ maskHalfStat m true) =
        (wqh8Masks.map fun m ↦ (graphOfMask8 m)ᶜ).map fun R ↦ regHalfStat R := by
      rw [List.map_map]; refine List.map_congr_left fun m _ ↦ ?_; dsimp only [Function.comp_def]
      rw [maskHalfStat_eq_regHalfStat m true (graphOfMask8 m)ᶜ (fun u v ↦ by
        simp [SimpleGraph.compl_adj]; tauto), regHalfStat_congr_decidable]
    have hn := wqh8Masks_stats_nodup
    rwa [heq1, heq2, ← List.map_append] at hn
  let f : Fin 100 → Quotient (stabQSetoid (qWQH 4)) := fun i ↦
    let R := GList[i.1]'(by rw [hGList_len]; exact i.2)
    Quotient.mk (stabQSetoid (qWQH 4))
      ⟨halfCompl (k := 4) R, hGList_mem R (List.getElem_mem _)⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hrel : AreStabQEquivalent (qWQH 4)
        (halfCompl (k := 4) (GList[i.1]'(by rw [hGList_len]; exact i.2)))
        (halfCompl (k := 4) (GList[j.1]'(by rw [hGList_len]; exact j.2))) :=
      (stabQSetoid_iff (qWQH 4) _ _).mp (Quotient.exact hij)
    have hstat : regHalfStat (GList[i.1]'(by rw [hGList_len]; exact i.2)) =
        regHalfStat (GList[j.1]'(by rw [hGList_len]; exact j.2)) :=
      regHalfStat_eq_of_areStabQEquivalent
        (hGList_reg _ (List.getElem_mem _)) hrel
    have hget : (GList.map fun R ↦ regHalfStat R)[i.1]'(by simp [hGList_len, i.2]) =
        (GList.map fun R ↦ regHalfStat R)[j.1]'(by simp [hGList_len, j.2]) := by simpa using hstat
    have hnod := List.nodup_iff_injective_getElem.mp hGList_stat
      (a₁ := ⟨i.1, by simp [hGList_len, i.2]⟩)
      (a₂ := ⟨j.1, by simp [hGList_len, j.2]⟩) hget
    exact Fin.ext (congrArg Fin.val hnod)
  have hfin : Finite (Quotient (stabQSetoid (qWQH 4))) := Quotient.finite _
  calc 100 = Nat.card (Fin 100) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    _ ≤ Nat.card (Quotient (stabQSetoid (qWQH 4))) :=
        Nat.card_le_card_of_injective f hf_inj

/-- **Erratum 3b (`WQH_8`, line 934)**: the number of `stab_{WQH_8}`-orbits of `WQH_8`-switching
graphs is not `98`. -/
theorem not_wqh8_orbits_eq_98 :
    Nat.card (Quotient (stabQSetoid (qWQH 4))) ≠ 98 := by
  have := wqh8_stabQ_orbits_ge_100
  omega

end Papers.arxiv_2503_08627
