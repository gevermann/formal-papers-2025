module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingwen Li, "Applying Hurlbert's Linear
   Optimization Technique to Establish Bounds on Pebbling Numbers", arXiv:2509.11024v1,
   https://arxiv.org/abs/2509.11024v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphPebbling.PathGraph
public import PaperLib.Combinatorics.GraphPebbling.WeightMethod
public import Papers.arxiv_2509_11024.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Hurlbert's Weight Function Lemma and Linear Optimization Technique (Sections 4.1–4.3)

This module formalizes Sections 4.1–4.2 and the general linear-combination bound of Section 4.3
(`main.tex:1151-1178`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Path weight function (`pathWeight`) and base case**: `path_total_weight_unsolvable` proves
   Lemma 4.1 (`main.tex:909-911`) by the paper's induction on the path order `n ≥ 2`, and
   `path_base_case_weight` establishes Corollary 4.2 (`main.tex:961-966`) against
   `pathMaxUnsolvableConfig` (`\mathbf{P}_n`).
2. **Rooted-tree strategy definition (discrepancy and repair)**: `IsLiteralStrategy` formalizes
   the unguarded parent-doubling condition in Definition 4.3 (`main.tex:991-994`, `ω(r) = 0` and
   `ω(v^+) = 2 * ω(v)` for all child relations including children of `r`); `literalStrategy_eq_zero`
   proves that every such weight function vanishes on `T.verts`, and
   `literalStrategy_refuted_on_path` exhibits the nontrivial path strategy `(0, 2, 1)` on
   `pathGraph 3` failing `IsLiteralStrategy` at `(0, 1)` while satisfying the repaired `Strategy`
   (`SimpleGraph.IsTreeStrategy`). We also define `treeMaxUnsolvableConfig` (`\mathbf{T}`).
3. **Weight Function Lemma (Lemma 4.4)**: `weight_function_lemma` establishes
   `∑ v, ω v * (C v : ℚ) ≤ ∑ v, ω v * (treeMaxUnsolvableConfig T r v : ℚ)` for every
   `r`-unsolvable configuration `C` and strategy `Strategy G T r ω`.
4. **Linear optimization technique (Section 4.2 & Section 4.3, `main.tex:1151-1178`)**: defines
   `lpOptBound` (`z_{G, r}`) in `ℕ∞` for arbitrary finite graphs `G` and roots `r`, proves
   `rootPebblingNum_le_lpOptBound` (Corollary 4.5, `π(G, r) ≤ lpOptBound G r + 1`),
   characterizes finiteness via `lpOptBound_lt_top_iff_forall_reachable` and
   `lpOptBound_bot_fin_two_eq_top`, and—for the general linear-combination bound of Section 4.3
   (`main.tex:1151-1178`)—derives `linear_combination_root_bound`,
   `linear_combination_pebbling_bound`, and universe-polymorphic
   `linear_combination_pebbling_bound_of_forall_roots`, exhibits the non-vertex-transitive
   counterexample `linear_combination_non_vertex_transitive_counterexample` on `pathGraph 3` at
   `r = 1`, and proves `min_all_vertices_weight_eq_zero` showing that taking the minimum of
   `∑ i, ω_i(v)` over all vertices including `r` evaluates to `0`.
-/

public section

namespace Papers.arxiv_2509_11024

open SimpleGraph

/-! ## Section 4.1: Path Weight Function and Base Case -/

section PathWeight

/-- Weight function on `P_n = pathGraph n` rooted at `0` (`v_1`): `ω(v_{n-i}) = 2 ^ i`, i.e.,
`pathWeight n v = 2 ^ (n - 1 - v.1)`. -/
def pathWeight (n : ℕ) (v : Fin n) : ℕ :=
  2 ^ (n - 1 - v.1)

/-- Definitional identity for `pathWeight`. -/
theorem pathWeight_def (n : ℕ) (v : Fin n) :
    pathWeight n v = 2 ^ (n - 1 - v.1) := by
  rfl

/-- Applied evaluation lemma for `pathWeight`. -/
@[simp]
theorem pathWeight_apply (n : ℕ) (v : Fin n) :
    pathWeight n v = 2 ^ (n - 1 - v.1) := by
  rfl

private lemma pathWeight_succ (k : ℕ) (i : Fin k) :
    pathWeight (k + 1) i.succ = pathWeight k i := by
  simp only [pathWeight_def, Fin.val_succ]
  congr 1
  omega

private def liftPathConfig {k : ℕ} (D : Fin k → ℕ) : Fin (k + 1) → ℕ :=
  Fin.cases 0 D

private lemma liftPathConfig_zero {k : ℕ} (D : Fin k → ℕ) :
    liftPathConfig D 0 = 0 := by
  rfl

private lemma liftPathConfig_succ {k : ℕ} (D : Fin k → ℕ) (i : Fin k) :
    liftPathConfig D i.succ = D i := by
  rfl

private lemma pebblingStep_liftPathConfig {k : ℕ} {D₁ D₂ : Fin k → ℕ}
    (hs : (pathGraph k).PebblingStep D₁ D₂) :
    (pathGraph (k + 1)).PebblingStep (liftPathConfig D₁) (liftPathConfig D₂) := by
  obtain ⟨u, v, hadj, hu, hdu, hdv, hdw⟩ := pebblingStep_iff.mp hs
  rw [pebblingStep_iff]
  refine ⟨u.succ, v.succ, ?_, hu, hdu, hdv, fun w hwu hwv ↦ ?_⟩
  · rw [pathGraph_adj] at hadj ⊢
    rcases hadj with h | h <;> simp [h]
  · cases w using Fin.cases with
    | zero => rfl
    | succ j =>
      exact hdw j (fun h ↦ hwu (congrArg Fin.succ h)) (fun h ↦ hwv (congrArg Fin.succ h))

private lemma pebblingSteps_liftPathConfig {k : ℕ} {D₁ D₂ : Fin k → ℕ}
    (hr : (pathGraph k).PebblingSteps D₁ D₂) :
    (pathGraph (k + 1)).PebblingSteps (liftPathConfig D₁) (liftPathConfig D₂) := by
  rw [pebblingSteps_def] at hr
  induction hr with
  | refl => exact PebblingSteps.refl _
  | tail _ hs ih => exact ih.trans (PebblingSteps.single (pebblingStep_liftPathConfig hs))

private lemma sum_erase_succ_eq {k : ℕ} (hk : 1 ≤ k) (f : Fin (k + 1) → ℕ) :
    ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (k + 1)), f i =
      f ⟨1, by omega⟩ +
        ∑ i ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), f i.succ := by
  let r₀ : Fin (k + 1) := ⟨0, by omega⟩
  let rₖ : Fin k := ⟨0, hk⟩
  let v₁ : Fin (k + 1) := rₖ.succ
  have hv₁_eq : v₁ = ⟨1, by omega⟩ := rfl
  have h1mem : v₁ ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨by
    intro h
    have := congrArg Fin.val h
    simp [v₁, r₀] at this, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ f h1mem, hv₁_eq]
  congr 1
  refine (Finset.sum_nbij Fin.succ ?_ ?_ ?_ ?_).symm
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
    refine ⟨fun h ↦ hi (Fin.succ_injective _ h), fun h ↦ ?_⟩
    have := congrArg Fin.val h
    simp [r₀] at this
  · intro a _ b _ h
    exact Fin.succ_injective _ h
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hj
    cases j using Fin.cases with
    | zero => exact absurd rfl hj.2
    | succ i =>
      refine ⟨i, Finset.mem_erase.mpr
        ⟨fun h ↦ by subst h; exact hj.1 rfl, Finset.mem_univ i⟩, rfl⟩
  · intro _ _; rfl

private lemma sum_pathWeight_pebblingMove_toward {n : ℕ} {C : Fin n → ℕ} {u v : Fin n}
    (hvu : v.1 + 1 = u.1) (hu : 2 ≤ C u) :
    ∑ x : Fin n, pathWeight n x * pebblingMove C u v x = ∑ x : Fin n, pathWeight n x * C x := by
  have hne : u ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
  have hw : pathWeight n v = 2 * pathWeight n u := by
    simp only [pathWeight_def]
    rw [show n - 1 - v.1 = (n - 1 - u.1) + 1 by omega, pow_succ']
  have hpt : ∀ x : Fin n,
      pathWeight n x * pebblingMove C u v x + (if x = u then 2 * pathWeight n u else 0) =
        pathWeight n x * C x + (if x = v then pathWeight n v else 0) := by
    intro x
    by_cases hxu : x = u
    · subst hxu
      rw [pebblingMove_apply_source C hne, Nat.mul_sub_left_distrib]
      have h2 : 2 * pathWeight n x ≤ pathWeight n x * C x := by
        rw [Nat.mul_comm (pathWeight n x) (C x)]
        exact Nat.mul_le_mul_right _ hu
      have hmul : pathWeight n x * 2 = 2 * pathWeight n x := Nat.mul_comm _ _
      simp only [hne, ite_false, ite_true]
      omega
    · by_cases hxv : x = v
      · subst hxv
        simp [hxu, mul_add]
      · rw [pebblingMove_apply_of_ne C hxu hxv]
        simp [hxu, hxv]
  have hsum := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ hpt x
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  omega

private lemma sum_erase_pathWeight_le_of_le_one {k : ℕ} (C : Fin (k + 1) → ℕ)
    (hle : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (k + 1)), C i ≤ 1) :
    ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (k + 1)), pathWeight (k + 1) i * C i ≤
      2 ^ k - 1 := by
  have hsum_pow : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 ^ j = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      have := Nat.one_le_two_pow (n := m)
      omega
  have hle_sum : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (k + 1)), pathWeight (k + 1) i * C i ≤
      ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (k + 1)), pathWeight (k + 1) i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simpa using Nat.mul_le_mul_left (pathWeight (k + 1) i) (hle i hi)
  have hbij : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (k + 1)), pathWeight (k + 1) i =
      ∑ j ∈ Finset.range k, 2 ^ j := by
    refine Finset.sum_bij (fun i _ ↦ k - i.1) ?_ ?_ ?_ ?_
    · intro i hi
      have hi0 : i.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hi₁ (Fin.ext h)
      have h2 : i₂.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hi₂ (Fin.ext h)
      have hlt1 := i₁.isLt
      have hlt2 := i₂.isLt
      exact Fin.ext (by omega)
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨⟨k - j, by omega⟩, ?_, by dsimp only; omega⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩
    · intro i _
      simp
  rw [hbij, hsum_pow k] at hle_sum
  exact hle_sum

/-- **Path Total Weight Lemma**: for `2 ≤ n` and any `0`-unsolvable configuration `C` on
`pathGraph n`, `∑ i ∈ Finset.univ.erase ⟨0, _⟩, pathWeight n i * C i ≤ 2 ^ (n - 1) - 1`. -/
theorem path_total_weight_unsolvable {n : ℕ} (hn : 2 ≤ n) {C : Fin n → ℕ}
    (hunsol : ¬ (pathGraph n).PebblingReachable C ⟨0, by omega⟩) :
    ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), pathWeight n i * C i ≤ 2 ^ (n - 1) - 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hC1 : C 1 ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ C 1 := by omega
      have hadj : (pathGraph 2).Adj 1 0 := pathGraph_adj.mpr (Or.inr rfl)
      exact hunsol (pebblingReachable_iff_exists.mpr ⟨pebblingMove C 1 0,
        PebblingSteps.single (pebblingStep_pebblingMove hadj h2), by simp⟩)
    have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, her, Finset.sum_singleton, pathWeight_def]
    simpa using hC1
  | succ k hk ih =>
    let r₀ : Fin (k + 1) := ⟨0, by omega⟩
    let rₖ : Fin k := ⟨0, by omega⟩
    let v₁ : Fin (k + 1) := ⟨1, by omega⟩
    have hv1_zero : rₖ.succ = v₁ := rfl
    have hcase1 : ∀ D : Fin (k + 1) → ℕ,
        ¬ (pathGraph (k + 1)).PebblingReachable D r₀ →
        D v₁ = 1 →
        ∑ i ∈ Finset.univ.erase r₀, pathWeight (k + 1) i * D i ≤ 2 ^ k - 1 := by
      intro D hDunsol hDv1
      let Dtail : Fin k → ℕ := fun i ↦ if i = rₖ then 0 else D i.succ
      have htail_unsol : ¬ (pathGraph k).PebblingReachable Dtail rₖ := by
        intro hsol
        obtain ⟨E, hreachE, hE0⟩ := pebblingReachable_iff_exists.mp hsol
        have hlift := pebblingSteps_liftPathConfig hreachE
        have hsum_le : Pi.single v₁ 1 + liftPathConfig Dtail ≤ D := by
          intro x
          cases x using Fin.cases with
          | zero => simp [v₁, liftPathConfig_zero]
          | succ j =>
            by_cases hj : j = rₖ
            · subst hj
              rw [Pi.add_apply, liftPathConfig_succ, hv1_zero, Pi.single_eq_same]
              simp [Dtail, hDv1]
            · have hjv : j.succ ≠ v₁ := fun h ↦ hj (Fin.succ_injective _ (h.trans hv1_zero.symm))
              simp only [Pi.add_apply, Pi.single_eq_of_ne hjv, zero_add, liftPathConfig_succ,
                Dtail, ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
              exact le_rfl
        have hreach_tot := hlift.add_left (Pi.single v₁ 1)
        obtain ⟨D', hreachD', hle'⟩ := hreach_tot.exists_le_of_le hsum_le
        have hDv1_2 : 2 ≤ D' v₁ := by
          have hle_v1 : 1 + E rₖ ≤ D' v₁ := by
            have h0 := hle' v₁
            rw [Pi.add_apply, Pi.single_eq_same, ← hv1_zero, liftPathConfig_succ] at h0
            exact h0
          omega
        have hadj : (pathGraph (k + 1)).Adj v₁ r₀ := pathGraph_adj.mpr (Or.inr rfl)
        exact hDunsol (pebblingReachable_iff_exists.mpr ⟨pebblingMove D' v₁ r₀,
          hreachD'.trans (PebblingSteps.single (pebblingStep_pebblingMove hadj hDv1_2)),
          by simp⟩)
      have hih : ∑ i ∈ Finset.univ.erase rₖ, pathWeight k i * Dtail i ≤ 2 ^ (k - 1) - 1 :=
        ih htail_unsol
      rw [sum_erase_succ_eq (by omega : 1 ≤ k) (fun i ↦ pathWeight (k + 1) i * D i)]
      have hw1 : pathWeight (k + 1) v₁ = 2 ^ (k - 1) := by
        simp [v₁]
      have hsub_eq : ∑ i ∈ Finset.univ.erase rₖ, pathWeight (k + 1) i.succ * D i.succ =
          ∑ i ∈ Finset.univ.erase rₖ, pathWeight k i * Dtail i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : i ≠ rₖ := Finset.ne_of_mem_erase hi
        rw [pathWeight_succ]
        simp [Dtail, hi0]
      change pathWeight (k + 1) v₁ * D v₁ +
        ∑ i ∈ Finset.univ.erase rₖ, pathWeight (k + 1) i.succ * D i.succ ≤ 2 ^ k - 1
      rw [hDv1, mul_one, hw1, hsub_eq]
      have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ', show (k - 1) + 1 = k by omega]
      omega
    have hpush : ∀ m : ℕ, ∀ D : Fin (k + 1) → ℕ, pebblingSize D = m →
        ¬ (pathGraph (k + 1)).PebblingReachable D r₀ →
        ∑ i ∈ Finset.univ.erase r₀, pathWeight (k + 1) i * D i ≤ 2 ^ k - 1 := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro D hm hDunsol
        have hDr0 : D r₀ = 0 := by
          by_contra hne
          have h1 : 1 ≤ D ⟨0, by omega⟩ := by change 1 ≤ D r₀; omega
          exact hDunsol (canReachTarget_of_le h1)
        have hDv1_le : D v₁ ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ D v₁ := by omega
          have hadj : (pathGraph (k + 1)).Adj v₁ r₀ := pathGraph_adj.mpr (Or.inr rfl)
          exact hDunsol (pebblingReachable_iff_exists.mpr ⟨pebblingMove D v₁ r₀,
            PebblingSteps.single (pebblingStep_pebblingMove hadj h2),
            by simp⟩)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hDv1_le with hD0 | hD1
        · by_cases hle1 : ∀ i ∈ Finset.univ.erase r₀, D i ≤ 1
          · exact sum_erase_pathWeight_le_of_le_one D hle1
          · push Not at hle1
            obtain ⟨u, hu_mem, hu2⟩ := hle1
            have hu_ne_r0 : u ≠ r₀ := Finset.ne_of_mem_erase hu_mem
            have hu_ne_v1 : u ≠ v₁ := fun h ↦ by rw [h, hD0] at hu2; omega
            have hu_ge2 : 2 ≤ u.1 := by
              have h0 : u.1 ≠ 0 := fun h ↦ hu_ne_r0 (Fin.ext h)
              have h1 : u.1 ≠ 1 := fun h ↦ hu_ne_v1 (Fin.ext h)
              omega
            let p : Fin (k + 1) := ⟨u.1 - 1, by omega⟩
            have hp_ne_r0 : p ≠ r₀ := fun h ↦ by
              have := congrArg Fin.val h; dsimp [p, r₀] at this; omega
            have hpu : p.1 + 1 = u.1 := by dsimp [p]; omega
            have hadj : (pathGraph (k + 1)).Adj u p := pathGraph_adj.mpr (Or.inr hpu)
            let D' := pebblingMove D u p
            have hstep : (pathGraph (k + 1)).PebblingStep D D' :=
              pebblingStep_pebblingMove hadj hu2
            have hD'unsol : ¬ (pathGraph (k + 1)).PebblingReachable D' r₀ := fun h ↦
              hDunsol ((PebblingSteps.single hstep).canReachTarget h)
            have hcnt_lt : pebblingSize D' < m := by
              have := hstep.pebblingSize_add_one; omega
            have hD'_ih := ihm (pebblingSize D') hcnt_lt D' rfl hD'unsol
            have hD'r0 : D' r₀ = 0 := by
              dsimp only [D']
              rw [pebblingMove_apply_of_ne D hu_ne_r0.symm hp_ne_r0.symm, hDr0]
            have hwt_eq := sum_pathWeight_pebblingMove_toward hpu hu2
            have hsumD : ∑ i : Fin (k + 1), pathWeight (k + 1) i * D i =
                ∑ i ∈ Finset.univ.erase r₀, pathWeight (k + 1) i * D i := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), hDr0, mul_zero,
                zero_add]
            have hsumD' : ∑ i : Fin (k + 1), pathWeight (k + 1) i * D' i =
                ∑ i ∈ Finset.univ.erase r₀, pathWeight (k + 1) i * D' i := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), hD'r0, mul_zero,
                zero_add]
            change ∑ i ∈ Finset.univ.erase r₀, pathWeight (k + 1) i * D i ≤ 2 ^ k - 1
            dsimp only [D'] at hsumD' hD'_ih
            omega
        · exact hcase1 D hDunsol hD1
    rw [Nat.add_sub_cancel]
    exact hpush (pebblingSize C) C rfl hunsol

/-- The canonical `0`-unsolvable configuration `\mathbf{P}_n` on `pathGraph n`, placing `0`
pebbles on `0` (`v_1`) and `1` pebble on every other vertex. -/
def pathMaxUnsolvableConfig (n : ℕ) (v : Fin n) : ℕ :=
  if v.1 = 0 then 0 else 1

/-- Definitional identity for `pathMaxUnsolvableConfig`. -/
theorem pathMaxUnsolvableConfig_def (n : ℕ) (v : Fin n) :
    pathMaxUnsolvableConfig n v = if v.1 = 0 then 0 else 1 := by
  rfl

/-- Applied evaluation lemma for `pathMaxUnsolvableConfig`. -/
@[simp]
theorem pathMaxUnsolvableConfig_apply (n : ℕ) (v : Fin n) :
    pathMaxUnsolvableConfig n v = if v.1 = 0 then 0 else 1 := by
  rfl

/-- The configuration `\mathbf{P}_n` is `0`-unsolvable on `pathGraph n` for `1 ≤ n`. -/
theorem pathMaxUnsolvableConfig_unsolvable {n : ℕ} (hn : 1 ≤ n) :
    ¬ (pathGraph n).PebblingReachable (pathMaxUnsolvableConfig n) ⟨0, hn⟩ := by
  intro h
  obtain ⟨C', hreach, hr⟩ := pebblingReachable_iff_exists.mp h
  have heq := hreach.eq_of_forall_lt_two fun v ↦ by
    by_cases hv : v.1 = 0 <;> simp [hv]
  subst heq
  simp at hr

/-- Exact weight evaluation of `\mathbf{P}_n`: `ω(\mathbf{P}_n) = 2 ^ (n - 1) - 1`. -/
theorem sum_pathWeight_mul_pathMaxUnsolvableConfig {n : ℕ} (hn : 1 ≤ n) :
    ∑ v : Fin n, pathWeight n v * pathMaxUnsolvableConfig n v = 2 ^ (n - 1) - 1 := by
  have hsum_pow : ∀ k : ℕ, ∑ j ∈ Finset.range k, 2 ^ j = 2 ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      have := Nat.one_le_two_pow (n := k)
      omega
  let r₀ : Fin n := ⟨0, hn⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
  have hr0 : pathWeight n r₀ * pathMaxUnsolvableConfig n r₀ = 0 := by
    simp [r₀]
  rw [hr0, zero_add]
  have hbij : ∑ v ∈ Finset.univ.erase r₀, pathWeight n v * pathMaxUnsolvableConfig n v =
      ∑ j ∈ Finset.range (n - 1), 2 ^ j := by
    refine Finset.sum_bij (fun v _ ↦ n - 1 - v.1) ?_ ?_ ?_ ?_
    · intro v hv
      have hv0 : v.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hv (Fin.ext h)
      exact Finset.mem_range.mpr (by omega)
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 : v₁.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hv₁ (Fin.ext h)
      have h2 : v₂.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hv₂ (Fin.ext h)
      have hlt1 := v₁.isLt
      have hlt2 := v₂.isLt
      exact Fin.ext (by omega)
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨⟨n - 1 - j, by omega⟩, ?_, by dsimp only; omega⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; dsimp [r₀] at this; omega, Finset.mem_univ _⟩
    · intro v hv
      have hv0 : v.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hv (Fin.ext h)
      simp [hv0]
  rw [hbij, hsum_pow (n - 1)]

/-- **Base Case Corollary (`Corollary 4.2`, `main.tex:961-966`)**: for `1 ≤ n` and any
`0`-unsolvable configuration `C` on `pathGraph n`, `ω(C) ≤ ω(\mathbf{P}_n)`. -/
theorem path_base_case_weight {n : ℕ} (hn : 1 ≤ n) {C : Fin n → ℕ}
    (hunsol : ¬ (pathGraph n).PebblingReachable C ⟨0, hn⟩) :
    ∑ v : Fin n, pathWeight n v * C v ≤
      ∑ v : Fin n, pathWeight n v * pathMaxUnsolvableConfig n v := by
  rw [sum_pathWeight_mul_pathMaxUnsolvableConfig hn]
  have hC0 : C ⟨0, hn⟩ = 0 := by
    by_contra hne
    exact hunsol (canReachTarget_of_le (by omega))
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
    hC0, mul_zero, zero_add]
  by_cases hn2 : 2 ≤ n
  · exact path_total_weight_unsolvable hn2 hunsol
  · have hn1 : n = 1 := by omega
    subst hn1
    have her : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
    rw [show (⟨0, hn⟩ : Fin 1) = 0 from rfl, her]
    simp

end PathWeight

/-! ## Section 4.1 (cont.): Tree Strategies, Source Discrepancy, and Weight Function Lemma -/

section TreeStrategyAndWFL

/-- Literal formalization of the unguarded strategy condition in `main.tex:993`:
`ω(r) = 0` and `ω(u) = 2 * ω(v)` for every parent-child pair `(u, v)` in `(T, r)`, including
depth-1 children `v` of `r` (for which `u = r`). -/
def IsLiteralStrategy {V : Type*} (G : SimpleGraph V) (T : G.Subgraph) (r : V)
    (ω : V → ℚ) : Prop :=
  ∃ (hr : r ∈ T.verts) (hT : T.coe.IsTree),
    ω r = 0 ∧ ∀ u v : T.verts, hT.IsChild ⟨r, hr⟩ u v → ω u.1 = 2 * ω v.1

/-- Definitional identity for `IsLiteralStrategy`. -/
theorem isLiteralStrategy_def {V : Type*} (G : SimpleGraph V) (T : G.Subgraph) (r : V)
    (ω : V → ℚ) :
    IsLiteralStrategy G T r ω =
      (∃ (hr : r ∈ T.verts) (hT : T.coe.IsTree),
        ω r = 0 ∧ ∀ u v : T.verts, hT.IsChild ⟨r, hr⟩ u v → ω u.1 = 2 * ω v.1) := by
  rfl

/-- Equivalence characterization for `IsLiteralStrategy`. -/
theorem isLiteralStrategy_iff {V : Type*} {G : SimpleGraph V} {T : G.Subgraph} {r : V}
    {ω : V → ℚ} :
    IsLiteralStrategy G T r ω ↔
      ∃ (hr : r ∈ T.verts) (hT : T.coe.IsTree),
        ω r = 0 ∧ ∀ u v : T.verts, hT.IsChild ⟨r, hr⟩ u v → ω u.1 = 2 * ω v.1 := by
  rfl

/-- Any function satisfying the unguarded `IsLiteralStrategy` vanishes identically on `T.verts`. -/
theorem literalStrategy_eq_zero {V : Type*} {G : SimpleGraph V} {T : G.Subgraph} {r : V}
    {ω : V → ℚ} (hω : IsLiteralStrategy G T r ω) :
    ∀ v ∈ T.verts, ω v = 0 := by
  obtain ⟨hr, hT, hroot, hchild⟩ := hω
  have hdist : ∀ d : ℕ, ∀ v : T.verts, T.coe.dist ⟨r, hr⟩ v = d → ω v.1 = 0 := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have hvr : v = ⟨r, hr⟩ := (hT.connected.dist_eq_zero_iff.mp hv).symm
      rw [hvr]
      exact hroot
    | succ d ih =>
      intro v hv
      have hv_ne : v ≠ ⟨r, hr⟩ := fun h ↦ by rw [h, dist_self] at hv; omega
      let p : T.verts := hT.treeParent ⟨r, hr⟩ v
      have hp_dist : T.coe.dist ⟨r, hr⟩ p = d := by
        have hlen := hT.vertexLength_treeParent_add_one hv_ne
        rw [vertexLength_def, vertexLength_def] at hlen
        dsimp only [p]
        omega
      have hp0 : ω p.1 = 0 := ih p hp_dist
      have hrel := hchild p v (hT.isChild_treeParent hv_ne)
      linarith
  intro v hv
  exact hdist (T.coe.dist ⟨r, hr⟩ ⟨v, hv⟩) ⟨v, hv⟩ rfl

/-- Repaired rooted-tree strategy `S(T, r, ω)` on a subtree `T` of `G` rooted at `r`, bridged
directly to `SimpleGraph.IsTreeStrategy` (nonnegativity, `ω r = 0`, support inside `T.verts`,
and `ω(v⁺) = 2 * ω(v)` restricted to `v ≠ r` and `v⁺ ≠ r`). -/
def Strategy {V : Type*} (G : SimpleGraph V) (T : G.Subgraph) (r : V) (ω : V → ℚ) : Prop :=
  G.IsTreeStrategy T r ω

/-- Definitional identity for `Strategy`. -/
theorem strategy_def {V : Type*} (G : SimpleGraph V) (T : G.Subgraph) (r : V) (ω : V → ℚ) :
    Strategy G T r ω = G.IsTreeStrategy T r ω := by
  rfl

/-- Equivalence characterization for `Strategy`. -/
@[simp]
theorem strategy_iff {V : Type*} {G : SimpleGraph V} {T : G.Subgraph} {r : V} {ω : V → ℚ} :
    Strategy G T r ω ↔ G.IsTreeStrategy T r ω := by
  rfl

/-- Lifting an `ℕ`-valued tree strategy to a `ℚ`-valued `Strategy`. -/
theorem Strategy.of_isNatTreeStrategy {V : Type*} {G : SimpleGraph V} {T : G.Subgraph}
    {r : V} {w : V → ℕ} (hw : G.IsNatTreeStrategy T r w) :
    Strategy G T r (fun v ↦ (w v : ℚ)) :=
  hw.isTreeStrategy

/-- Counterexample and sharp repair for the strategy definition (`main.tex:991-994`): on
`pathGraph 3` rooted at `0`, the nontrivial path weight `ω = (0, 2, 1)` fails `IsLiteralStrategy`
at the child edge `(0, 1)` (`0 ≠ 2 * 2`), whereas `Strategy` holds. -/
theorem literalStrategy_refuted_on_path :
    ¬ IsLiteralStrategy (pathGraph 3) ⊤ 0
        (fun v ↦ if v = 0 then 0 else (pathWeight 3 v : ℚ)) ∧
      Strategy (pathGraph 3) ⊤ 0
        (fun v ↦ if v = 0 then 0 else (pathWeight 3 v : ℚ)) := by
  let T : (pathGraph 3).Subgraph := ⊤
  let ω : Fin 3 → ℚ := fun v ↦ if v = 0 then 0 else (pathWeight 3 v : ℚ)
  let eTop : pathGraph 3 ≃g T.coe :=
    { toFun := fun v ↦ ⟨v, trivial⟩
      invFun := fun v ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro a b; simp [T] }
  have hT : T.coe.IsTree := eTop.isTree_iff.mp (pathGraph_isTree (by omega))
  have hr : (0 : Fin 3) ∈ T.verts := trivial
  have hnot : ¬ IsLiteralStrategy (pathGraph 3) T 0 ω := by
    intro ⟨hr', hT', hroot, hchild⟩
    have hch : hT'.IsChild ⟨0, hr'⟩ ⟨0, hr'⟩ ⟨1, trivial⟩ := by
      rw [IsTree.isChild_def]
      refine ⟨?_, ?_⟩
      · simp [T, pathGraph_adj]
      · exact hT'.isAncestor_root ⟨0, hr'⟩ ⟨1, trivial⟩
    have heq := hchild ⟨0, hr'⟩ ⟨1, trivial⟩ hch
    have h0 : ω 0 = 0 := by simp [ω]
    have h1 : ω 1 = 2 := by simp [ω]
    linarith
  have hstrat : Strategy (pathGraph 3) T 0 ω := by
    have hdist_le : ∀ u : T.verts, T.coe.dist ⟨0, hr⟩ u ≤ 2 := by
      intro u
      have he0 : eTop 0 = ⟨0, hr⟩ := rfl
      have heu : eTop u.1 = u := rfl
      rw [← he0, ← heu, eTop.dist_eq]
      have hlen : (isTree_pathGraph.mpr (by omega) |>.uniquePath 0 u.1).support.length ≤ 3 := by
        simpa [Fintype.card_fin] using
          (isTree_pathGraph.mpr (by omega) |>.uniquePath_isPath 0 u.1).support_nodup.length_le_card
      rw [Walk.length_support, (isTree_pathGraph.mpr (by omega)).uniquePath_length_eq_dist] at hlen
      omega
    have hnat := isNatTreeStrategy_treeDepthStrategyWeight hr hT hdist_le
    have hstrat' := Strategy.of_isNatTreeStrategy hnat
    have heq_fn : (fun v ↦ (treeDepthStrategyWeight T hr 2 v : ℚ)) = ω := by
      funext v
      have hvT : v ∈ T.verts := trivial
      have hdist_v : T.coe.dist ⟨0, hr⟩ ⟨v, hvT⟩ = v.1 := by
        have he0 : eTop 0 = ⟨0, hr⟩ := rfl
        have hev : eTop v = ⟨v, hvT⟩ := rfl
        rw [← he0, ← hev, eTop.dist_eq]
        have hdist2 : (pathGraph 3).dist 0 2 = 2 := by
          let hwalk : (pathGraph 3).Walk 0 2 :=
            Walk.cons (by decide : (pathGraph 3).Adj 0 1)
              (Walk.cons (by decide : (pathGraph 3).Adj 1 2) Walk.nil)
          have hle : (pathGraph 3).dist 0 2 ≤ 2 :=
            (dist_le hwalk).trans_eq rfl
          have hge : 2 ≤ (pathGraph 3).dist 0 2 := by
            by_contra hlt
            have hd1 : (pathGraph 3).dist 0 2 ≤ 1 := by omega
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with hd0 | hd1'
            · have : (0 : Fin 3) = 2 :=
                (pathGraph_isTree (by omega)).connected.dist_eq_zero_iff.mp hd0
              contradiction
            · have hadj := dist_eq_one_iff_adj.mp hd1'
              rw [pathGraph_adj] at hadj
              omega
          omega
        have hdist_fin : ∀ x : Fin 3, (pathGraph 3).dist 0 x = x.1 := by
          intro x
          fin_cases x
          · exact dist_self
          · exact dist_eq_one_iff_adj.mpr (by decide : (pathGraph 3).Adj 0 1)
          · exact hdist2
        exact hdist_fin v
      fin_cases v
      · simp [ω, treeDepthStrategyWeight_root]
      · rw [treeDepthStrategyWeight_apply_mem T hr 2 hvT (by decide), hdist_v]
        simp [ω]
      · rw [treeDepthStrategyWeight_apply_mem T hr 2 hvT (by decide), hdist_v]
        simp [ω]
    simpa [heq_fn] using hstrat'
  exact ⟨hnot, hstrat⟩

/-- Canonical configuration `\mathbf{T}` associated to a subtree `T` rooted at `r`: `1` pebble
on each vertex in `T.verts \ {r}`, and `0` elsewhere (`r` and vertices outside `T.verts`). -/
noncomputable def treeMaxUnsolvableConfig {V : Type*} {G : SimpleGraph V}
    (T : G.Subgraph) (r v : V) : ℕ :=
  @ite ℕ (v ∈ T.verts ∧ v ≠ r) (Classical.propDecidable _) 1 0

/-- Definitional identity for `treeMaxUnsolvableConfig`. -/
theorem treeMaxUnsolvableConfig_def {V : Type*} {G : SimpleGraph V}
    (T : G.Subgraph) (r v : V) :
    treeMaxUnsolvableConfig T r v =
      @ite ℕ (v ∈ T.verts ∧ v ≠ r) (Classical.propDecidable _) 1 0 := by
  rfl

/-- `treeMaxUnsolvableConfig` vanishes at the root `r`. -/
@[simp]
theorem treeMaxUnsolvableConfig_root {V : Type*} {G : SimpleGraph V}
    (T : G.Subgraph) (r : V) :
    treeMaxUnsolvableConfig T r r = 0 := by
  simp [treeMaxUnsolvableConfig_def]

/-- `treeMaxUnsolvableConfig` vanishes outside `T.verts`. -/
@[simp]
theorem treeMaxUnsolvableConfig_of_notMem {V : Type*} {G : SimpleGraph V}
    (T : G.Subgraph) (r : V) {v : V} (hv : v ∉ T.verts) :
    treeMaxUnsolvableConfig T r v = 0 := by
  simp [treeMaxUnsolvableConfig_def, hv]

/-- `treeMaxUnsolvableConfig` equals `1` on `T.verts \ {r}`. -/
theorem treeMaxUnsolvableConfig_apply_mem {V : Type*} {G : SimpleGraph V}
    (T : G.Subgraph) (r : V) {v : V} (hv : v ∈ T.verts) (hvr : v ≠ r) :
    treeMaxUnsolvableConfig T r v = 1 := by
  simp [treeMaxUnsolvableConfig_def, hv, hvr]

/-- Weight evaluation of `\mathbf{T}` for any strategy `Strategy G T r ω`:
`ω(\mathbf{T}) = ∑ v, ω(v)`. -/
theorem sum_strategy_mul_treeMaxUnsolvableConfig {V : Type*} [Fintype V] {G : SimpleGraph V}
    {T : G.Subgraph} {r : V} {ω : V → ℚ} (hω : Strategy G T r ω) :
    ∑ v : V, ω v * (treeMaxUnsolvableConfig T r v : ℚ) = ∑ v : V, ω v := by
  obtain ⟨_, _, _, hroot, hout, _⟩ := isTreeStrategy_iff.mp (strategy_iff.mp hω)
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hvT : v ∈ T.verts
  · by_cases hvr : v = r
    · subst hvr
      simp [hroot]
    · rw [treeMaxUnsolvableConfig_apply_mem T r hvT hvr, Nat.cast_one, mul_one]
  · rw [treeMaxUnsolvableConfig_of_notMem T r hvT, hout v hvT, zero_mul]

/-- **Weight Function Lemma (`Lemma 4.4`, `main.tex:1000-1004`)**: for any strategy
`Strategy G T r ω` and any `r`-unsolvable configuration `C` on a finite graph `G`,
`ω(C) ≤ ω(\mathbf{T})`. -/
theorem weight_function_lemma {V : Type*} [Fintype V] {G : SimpleGraph V} {T : G.Subgraph}
    {r : V} {ω : V → ℚ} (hω : Strategy G T r ω) {C : V → ℕ}
    (hunsol : ¬ G.PebblingReachable C r) :
    ∑ v : V, ω v * (C v : ℚ) ≤ ∑ v : V, ω v * (treeMaxUnsolvableConfig T r v : ℚ) := by
  rw [sum_strategy_mul_treeMaxUnsolvableConfig hω]
  exact SimpleGraph.weightFunctionLemma (strategy_iff.mp hω) hunsol

/-- Erased-root version of `weight_function_lemma`. -/
theorem weight_function_lemma_erase {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : G.Subgraph} {r : V} {ω : V → ℚ} (hω : Strategy G T r ω) {C : V → ℕ}
    (hunsol : ¬ G.PebblingReachable C r) :
    ∑ v ∈ Finset.univ.erase r, ω v * (C v : ℚ) ≤
      ∑ v ∈ Finset.univ.erase r, ω v * (treeMaxUnsolvableConfig T r v : ℚ) := by
  have h := weight_function_lemma hω hunsol
  obtain ⟨_, _, _, hroot, _⟩ := isTreeStrategy_iff.mp (strategy_iff.mp hω)
  rw [← Finset.add_sum_erase Finset.univ (fun v ↦ ω v * (C v : ℚ)) (Finset.mem_univ r),
    ← Finset.add_sum_erase Finset.univ
      (fun v ↦ ω v * (treeMaxUnsolvableConfig T r v : ℚ)) (Finset.mem_univ r)] at h
  simpa [hroot] using h

end TreeStrategyAndWFL

/-! ## Section 4.2: The Linear Optimization Technique -/

section LinearOptimization

/-- The extended-integer linear optimization upper bound `z_{G, r}` (`main.tex:1110`) in `ℕ∞`:
the supremum of `∑ v ≠ r, C v` over all configurations `C : V → ℕ` satisfying `ω(C) ≤ ω(\mathbf{T})`
for every `r`-strategy `Strategy G T r ω` (taking `⊤` when some vertex is unreachable from `r`). -/
noncomputable def lpOptBound {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) : ℕ∞ :=
  sSup ((Nat.cast '' {n : ℕ | ∃ C : V → ℕ,
    (∀ (T : G.Subgraph) (ω : V → ℚ), Strategy G T r ω →
      ∑ v : V, ω v * (C v : ℚ) ≤
        ∑ v : V, ω v * (treeMaxUnsolvableConfig T r v : ℚ)) ∧
    ∑ v ∈ @Finset.erase V (Classical.decEq V) Finset.univ r, C v = n}) : Set ℕ∞)

/-- Definitional identity for `lpOptBound` with any `[DecidableEq V]` instance. -/
theorem lpOptBound_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V) :
    lpOptBound G r =
      sSup ((Nat.cast '' {n : ℕ | ∃ C : V → ℕ,
        (∀ (T : G.Subgraph) (ω : V → ℚ), Strategy G T r ω →
          ∑ v : V, ω v * (C v : ℚ) ≤
            ∑ v : V, ω v * (treeMaxUnsolvableConfig T r v : ℚ)) ∧
        ∑ v ∈ Finset.univ.erase r, C v = n}) : Set ℕ∞) := by
  have heq : @Finset.erase V (Classical.decEq V) Finset.univ r = Finset.univ.erase r := by
    congr 1
    exact Subsingleton.elim _ _
  rw [lpOptBound]
  simp_rw [heq]

private lemma exists_strategy_pos_at_vertex {V : Type*} {G : SimpleGraph V}
    {r v : V} (hreach : G.Reachable r v) (hvr : v ≠ r) :
    ∃ (T : G.Subgraph) (ω : V → ℚ), Strategy G T r ω ∧ 1 ≤ ω v := by
  classical
  obtain ⟨p, hp, _⟩ := hreach.exists_path_of_dist
  let T : G.Subgraph := p.toSubgraph
  have hr : r ∈ T.verts := p.start_mem_verts_toSubgraph
  have hv : v ∈ T.verts := p.end_mem_verts_toSubgraph
  let e : pathGraph (p.length + 1) ≃g T.coe := hp.pathGraphIsoToSubgraph
  have hPT : (pathGraph (p.length + 1)).IsTree := isTree_pathGraph.mpr (by omega)
  have hT : T.coe.IsTree := e.isTree_iff.mp hPT
  have hdist_le : ∀ u : T.verts, T.coe.dist ⟨r, hr⟩ u ≤ p.length := by
    intro u
    rw [← e.symm.dist_eq ⟨r, hr⟩ u]
    have hlen :
        (hPT.uniquePath (e.symm ⟨r, hr⟩) (e.symm u)).support.length ≤ p.length + 1 := by
      simpa [Fintype.card_fin] using
        (hPT.uniquePath_isPath (e.symm ⟨r, hr⟩) (e.symm u)).support_nodup.length_le_card
    rw [Walk.length_support, hPT.uniquePath_length_eq_dist] at hlen
    omega
  let w := treeDepthStrategyWeight T hr p.length
  have hw := isNatTreeStrategy_treeDepthStrategyWeight hr hT hdist_le
  refine ⟨T, fun x ↦ (w x : ℚ), Strategy.of_isNatTreeStrategy hw, ?_⟩
  dsimp only [w]
  rw [treeDepthStrategyWeight_apply_mem T hr p.length hv hvr]
  exact_mod_cast (Nat.one_le_two_pow (n := p.length - T.coe.dist ⟨r, hr⟩ ⟨v, hv⟩))

private lemma exists_upper_lpOptSet {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r : V} (hreach : ∀ u : V, G.Reachable r u) :
    ∃ M : ℕ, ∀ n : ℕ, (∃ C : V → ℕ,
      (∀ (T : G.Subgraph) (ω : V → ℚ), Strategy G T r ω →
        ∑ v : V, ω v * (C v : ℚ) ≤
          ∑ v : V, ω v * (treeMaxUnsolvableConfig T r v : ℚ)) ∧
      ∑ v ∈ Finset.univ.erase r, C v = n) → n ≤ M := by
  have hbound : ∀ v : V, v ≠ r → ∃ B : ℕ, ∀ C : V → ℕ,
      (∀ (T : G.Subgraph) (ω : V → ℚ), Strategy G T r ω →
        ∑ x : V, ω x * (C x : ℚ) ≤
          ∑ x : V, ω x * (treeMaxUnsolvableConfig T r x : ℚ)) →
      C v ≤ B := by
    intro v hvr
    obtain ⟨T, ω, hω, hv1⟩ := exists_strategy_pos_at_vertex (hreach v) hvr
    refine ⟨Int.toNat ⌈∑ x : V, ω x⌉, fun C hC ↦ ?_⟩
    have hle := hC T ω hω
    rw [sum_strategy_mul_treeMaxUnsolvableConfig hω] at hle
    have hnonneg := (isTreeStrategy_iff.mp (strategy_iff.mp hω)).2.2.1
    have hsingle : (C v : ℚ) ≤ ∑ x : V, ω x * (C x : ℚ) := by
      calc
        (C v : ℚ) = 1 * (C v : ℚ) := (one_mul _).symm
        _ ≤ ω v * (C v : ℚ) := mul_le_mul_of_nonneg_right hv1 (Nat.cast_nonneg _)
        _ ≤ ∑ x : V, ω x * (C x : ℚ) :=
          Finset.single_le_sum (f := fun x ↦ ω x * (C x : ℚ))
            (fun x _ ↦ mul_nonneg (hnonneg x) (Nat.cast_nonneg _)) (Finset.mem_univ v)
    have hceil : (C v : ℤ) ≤ ⌈∑ x : V, ω x⌉ := by
      exact_mod_cast (hsingle.trans hle).trans (Int.le_ceil _)
    omega
  let B : V → ℕ := fun v ↦ if hv : v = r then 0 else Classical.choose (hbound v hv)
  refine ⟨∑ v ∈ Finset.univ.erase r, B v, ?_⟩
  rintro n ⟨C, hC, rfl⟩
  refine Finset.sum_le_sum fun v hv ↦ ?_
  have hvr : v ≠ r := Finset.ne_of_mem_erase hv
  simpa [B, hvr] using Classical.choose_spec (hbound v hvr) C hC

/-- **Linear Optimization Bound (`Corollary 4.5`, `main.tex:1107-1120`)**: for every finite graph
`G` and root `r`, `G.rootPebblingNumber r ≤ lpOptBound G r + 1`. -/
theorem rootPebblingNum_le_lpOptBound {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) :
    G.rootPebblingNumber r ≤ lpOptBound G r + 1 := by
  classical
  cases hL : lpOptBound G r with
  | top =>
    rw [top_add]
    exact le_top
  | coe M =>
    refine (rootPebblingNumber_le_of_unsolvable_sum_le fun C hunsol ↦ ?_).trans_eq
      (by push_cast; rfl)
    have hmem : ((∑ v ∈ Finset.univ.erase r, C v : ℕ) : ℕ∞) ≤ lpOptBound G r := by
      rw [lpOptBound_def]
      exact le_sSup ⟨_, ⟨C, fun T ω hω ↦ weight_function_lemma hω hunsol, rfl⟩, rfl⟩
    rw [hL] at hmem
    exact Nat.cast_le.mp hmem

/-- Exact finiteness characterization of `lpOptBound`: `lpOptBound G r < ⊤` iff every vertex of
`G` is reachable from `r`. -/
theorem lpOptBound_lt_top_iff_forall_reachable {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : V) :
    lpOptBound G r < ⊤ ↔ ∀ u : V, G.Reachable r u := by
  classical
  constructor
  · intro hlt u
    by_contra hnr
    have hur : u ≠ r := by rintro rfl; exact hnr (Reachable.refl _)
    have hle_all : ∀ n : ℕ, (n : ℕ∞) ≤ lpOptBound G r := by
      intro n
      rw [lpOptBound_def]
      refine le_sSup ⟨n, ⟨pebblingSingleStack u n, ?_, ?_⟩, rfl⟩
      · intro T ω hω
        obtain ⟨hr, hT, hnonneg, -, hout, -⟩ := isTreeStrategy_iff.mp (strategy_iff.mp hω)
        have huT : u ∉ T.verts := fun hu ↦
          hnr ((hT.connected ⟨r, hr⟩ ⟨u, hu⟩).map T.hom)
        have hzero : ∑ v : V, ω v * (pebblingSingleStack u n v : ℚ) = 0 := by
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          obtain rfl | hvu := eq_or_ne v u
          · simp [hout v huT]
          · simp [pebblingSingleStack_of_ne n hvu]
        rw [hzero]
        exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (hnonneg v) (Nat.cast_nonneg _)
      · rw [Finset.sum_eq_single u]
        · exact pebblingSingleStack_self u n
        · intro v _ hvu
          exact pebblingSingleStack_of_ne n hvu
        · intro hu_mem
          exact absurd (Finset.mem_erase.mpr ⟨hur, Finset.mem_univ u⟩) hu_mem
    cases hL : lpOptBound G r with
    | top =>
      rw [hL] at hlt
      exact absurd hlt (lt_irrefl ⊤)
    | coe m =>
      have h1 := hle_all (m + 1)
      rw [hL, Nat.cast_le] at h1
      omega
  · intro hreach
    obtain ⟨M, hM⟩ := exists_upper_lpOptSet hreach
    refine lt_of_le_of_lt ?_ (ENat.natCast_lt_top M)
    rw [lpOptBound_def]
    refine sSup_le ?_
    rintro _ ⟨n, hn, rfl⟩
    exact Nat.cast_le.mpr (hM n hn)

/-- On the disconnected two-vertex edgeless graph `⊥ : SimpleGraph (Fin 2)`, `lpOptBound`
evaluates to `⊤`, matching `(⊥ : SimpleGraph (Fin 2)).rootPebblingNumber 0 = ⊤`. -/
theorem lpOptBound_bot_fin_two_eq_top :
    lpOptBound (⊥ : SimpleGraph (Fin 2)) 0 = ⊤ := by
  by_contra hne
  have hlt : lpOptBound (⊥ : SimpleGraph (Fin 2)) 0 < ⊤ := lt_top_iff_ne_top.mpr hne
  have hreach := (lpOptBound_lt_top_iff_forall_reachable (⊥ : SimpleGraph (Fin 2)) 0).mp hlt 1
  simp [reachable_bot] at hreach

/-! ### Section 4.3 (General Bound): Linear Combination of Strategies (`main.tex:1151-1178`) -/

/-- Rational-weight linear combination root bound (Section 4.3, `main.tex:1151-1177`): given a
finite family
of `r`-strategies `Strategy G (T i) r (ω i)` with minimum non-root weight sum `κ > 0` and total
weight sum `χ`, `G.rootPebblingNumber r ≤ Int.toNat ⌊χ / κ⌋ + 1`. -/
theorem linear_combination_root_bound_rat {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {r : V} (hne : (Finset.univ.erase r).Nonempty)
    (T : ι → G.Subgraph) (ω : ι → V → ℚ)
    (hω : ∀ i, Strategy G (T i) r (ω i))
    (hκ : 0 < (Finset.univ.erase r).inf' hne (fun v ↦ ∑ i : ι, ω i v)) :
    G.rootPebblingNumber r ≤
      ((Int.toNat ⌊(∑ i : ι, ∑ v ∈ Finset.univ.erase r, ω i v) /
          ((Finset.univ.erase r).inf' hne (fun v ↦ ∑ i : ι, ω i v))⌋ + 1 : ℕ) : ℕ∞) := by
  let κ : ℚ := (Finset.univ.erase r).inf' hne (fun v ↦ ∑ i : ι, ω i v)
  let χ : ℚ := ∑ i : ι, ∑ v ∈ Finset.univ.erase r, ω i v
  refine rootPebblingNumber_le_of_unsolvable_sum_le fun C hunsol ↦ ?_
  have hwf : ∑ i : ι, ∑ v ∈ Finset.univ.erase r, ω i v * (C v : ℚ) ≤ χ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle := weight_function_lemma_erase (hω i) hunsol
    refine hle.trans (Finset.sum_le_sum fun v _ ↦ ?_)
    have hnonneg := (isTreeStrategy_iff.mp (strategy_iff.mp (hω i))).2.2.1 v
    have hTle : (treeMaxUnsolvableConfig (T i) r v : ℚ) ≤ 1 := by
      by_cases hvT : v ∈ (T i).verts <;> by_cases hvr : v = r <;>
        simp [treeMaxUnsolvableConfig_def, hvT, hvr]
    calc
      ω i v * (treeMaxUnsolvableConfig (T i) r v : ℚ) ≤ ω i v * 1 :=
        mul_le_mul_of_nonneg_left hTle hnonneg
      _ = ω i v := mul_one _
  have hswap : ∑ v ∈ Finset.univ.erase r, (∑ i : ι, ω i v) * (C v : ℚ) ≤ χ := by
    calc
      ∑ v ∈ Finset.univ.erase r, (∑ i : ι, ω i v) * (C v : ℚ)
          = ∑ v ∈ Finset.univ.erase r, ∑ i : ι, ω i v * (C v : ℚ) :=
            Finset.sum_congr rfl fun v _ ↦ Finset.sum_mul _ _ _
      _ = ∑ i : ι, ∑ v ∈ Finset.univ.erase r, ω i v * (C v : ℚ) := Finset.sum_comm
      _ ≤ χ := hwf
  have hκ_mul : κ * ((∑ v ∈ Finset.univ.erase r, C v : ℕ) : ℚ) ≤ χ := by
    calc
      κ * ((∑ v ∈ Finset.univ.erase r, C v : ℕ) : ℚ)
          = ∑ v ∈ Finset.univ.erase r, κ * (C v : ℚ) := by
            push_cast
            rw [Finset.mul_sum]
      _ ≤ ∑ v ∈ Finset.univ.erase r, (∑ i : ι, ω i v) * (C v : ℚ) := by
            refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact Finset.inf'_le (fun u ↦ ∑ i : ι, ω i u) hv
      _ ≤ χ := hswap
  have hdiv : ((∑ v ∈ Finset.univ.erase r, C v : ℕ) : ℚ) ≤ χ / κ := by
    rwa [le_div_iff₀ hκ, mul_comm]
  have hfloor : ((∑ v ∈ Finset.univ.erase r, C v : ℕ) : ℤ) ≤ ⌊χ / κ⌋ :=
    Int.le_floor.mpr (by exact_mod_cast hdiv)
  dsimp only [κ, χ] at hfloor
  omega

private lemma inf'_nat_cast_eq {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℕ) :
    (s.inf' hs (fun a ↦ (f a : ℚ))) = ((s.inf' hs f : ℕ) : ℚ) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs' ih =>
    rw [Finset.inf'_cons (H := hs'), Finset.inf'_cons (H := hs'), ih, Nat.cast_min]

private lemma toNat_floor_nat_div {a b : ℕ} (hb : 0 < b) :
    Int.toNat ⌊(a : ℚ) / (b : ℚ)⌋ = a / b := by
  have hb_q : (0 : ℚ) < b := by exact_mod_cast hb
  have hlow : ((a / b : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
    rw [le_div_iff₀ hb_q]
    exact_mod_cast Nat.div_mul_le_self a b
  have hup : (a : ℚ) / (b : ℚ) < ((a / b : ℕ) : ℚ) + 1 := by
    rw [div_lt_iff₀ hb_q]
    have hlt : a < (a / b + 1) * b := by
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ a hb
    exact_mod_cast hlt
  have hfl : ⌊(a : ℚ) / (b : ℚ)⌋ = (a / b : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlow, by exact_mod_cast hup⟩
  rw [hfl]
  exact Int.toNat_natCast (a / b)

/-- Linear combination root bound (`ℕ` strategies, Section 4.3, `main.tex:1151-1177`): given a
finite family
of `ℕ`-valued `r`-strategies `G.IsNatTreeStrategy (T i) r (w i)` with minimum non-root weight sum
`κ = min_{v ≠ r} ∑ i, w i v > 0` and `χ = ∑ i, ∑_{v ≠ r} w i v`,
`G.rootPebblingNumber r ≤ χ / κ + 1`. -/
theorem linear_combination_root_bound {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {r : V} (hne : (Finset.univ.erase r).Nonempty)
    (T : ι → G.Subgraph) (w : ι → V → ℕ)
    (hw : ∀ i, G.IsNatTreeStrategy (T i) r (w i))
    (hκ : 0 < (Finset.univ.erase r).inf' hne (fun v ↦ ∑ i : ι, w i v)) :
    G.rootPebblingNumber r ≤
      (((∑ i : ι, ∑ v ∈ Finset.univ.erase r, w i v) /
          ((Finset.univ.erase r).inf' hne (fun v ↦ ∑ i : ι, w i v)) + 1 : ℕ) : ℕ∞) := by
  let ω : ι → V → ℚ := fun i v ↦ (w i v : ℚ)
  have hω : ∀ i, Strategy G (T i) r (ω i) := fun i ↦ Strategy.of_isNatTreeStrategy (hw i)
  have hκ_eq : (Finset.univ.erase r).inf' hne (fun v ↦ ∑ i : ι, ω i v) =
      (((Finset.univ.erase r).inf' hne (fun v ↦ ∑ i : ι, w i v) : ℕ) : ℚ) := by
    have hfun : (fun v ↦ ∑ i : ι, ω i v) = (fun v ↦ ((∑ i : ι, w i v : ℕ) : ℚ)) := by
      funext v
      push_cast
      rfl
    rw [hfun, inf'_nat_cast_eq hne (fun v ↦ ∑ i : ι, w i v)]
  have hκ_pos : 0 < (Finset.univ.erase r).inf' hne (fun v ↦ ∑ i : ι, ω i v) := by
    rw [hκ_eq]
    exact_mod_cast hκ
  have hχ_eq : ∑ i : ι, ∑ v ∈ Finset.univ.erase r, ω i v =
      ((∑ i : ι, ∑ v ∈ Finset.univ.erase r, w i v : ℕ) : ℚ) := by
    push_cast
    rfl
  have hbound := linear_combination_root_bound_rat hne T ω hω hκ_pos
  rw [hχ_eq, hκ_eq, toNat_floor_nat_div hκ] at hbound
  exact hbound

/-- Linear combination global pebbling bound on a vertex-transitive graph (Section 4.3,
`main.tex:1177`):
a single `r`-strategy family with `κ > 0` bounds `G.pebblingNumber ≤ χ / κ + 1`. -/
theorem linear_combination_pebbling_bound {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} (hvt : ∀ u v : V, ∃ e : G ≃g G, e u = v)
    {r : V} (hne : (Finset.univ.erase r).Nonempty)
    (T : ι → G.Subgraph) (w : ι → V → ℕ)
    (hw : ∀ i, G.IsNatTreeStrategy (T i) r (w i))
    (hκ : 0 < (Finset.univ.erase r).inf' hne (fun v ↦ ∑ i : ι, w i v)) :
    G.pebblingNumber ≤
      (((∑ i : ι, ∑ v ∈ Finset.univ.erase r, w i v) /
          ((Finset.univ.erase r).inf' hne (fun v ↦ ∑ i : ι, w i v)) + 1 : ℕ) : ℕ∞) := by
  rw [pebblingNumber_eq_iSup_rootPebblingNumber]
  refine iSup_le fun u ↦ ?_
  obtain ⟨e, rfl⟩ := hvt r u
  rw [e.rootPebblingNumber_eq r]
  exact linear_combination_root_bound hne T w hw hκ

/-- Rational-weight linear combination global pebbling bound on a vertex-transitive graph. -/
theorem linear_combination_pebbling_bound_rat {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} (hvt : ∀ u v : V, ∃ e : G ≃g G, e u = v)
    {r : V} (hne : (Finset.univ.erase r).Nonempty)
    (T : ι → G.Subgraph) (ω : ι → V → ℚ)
    (hω : ∀ i, Strategy G (T i) r (ω i))
    (hκ : 0 < (Finset.univ.erase r).inf' hne (fun v ↦ ∑ i : ι, ω i v)) :
    G.pebblingNumber ≤
      ((Int.toNat ⌊(∑ i : ι, ∑ v ∈ Finset.univ.erase r, ω i v) /
          ((Finset.univ.erase r).inf' hne (fun v ↦ ∑ i : ι, ω i v))⌋ + 1 : ℕ) : ℕ∞) := by
  rw [pebblingNumber_eq_iSup_rootPebblingNumber]
  refine iSup_le fun u ↦ ?_
  obtain ⟨e, rfl⟩ := hvt r u
  rw [e.rootPebblingNumber_eq r]
  exact linear_combination_root_bound_rat hne T ω hω hκ

/-- General global pebbling bound from a root-by-root family of `ℕ`-strategies satisfying a
uniform `χ / κ ≤ B` bound. -/
theorem linear_combination_pebbling_bound_of_forall_roots {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {B : ℕ}
    (h : ∀ r : V, ∃ (m : ℕ) (hne : (Finset.univ.erase r).Nonempty)
      (T : Fin m → G.Subgraph) (w : Fin m → V → ℕ),
        (∀ i, G.IsNatTreeStrategy (T i) r (w i)) ∧
        0 < (Finset.univ.erase r).inf' hne (fun v ↦ ∑ i : Fin m, w i v) ∧
        (∑ i : Fin m, ∑ v ∈ Finset.univ.erase r, w i v) /
          ((Finset.univ.erase r).inf' hne (fun v ↦ ∑ i : Fin m, w i v)) ≤ B) :
    G.pebblingNumber ≤ ((B + 1 : ℕ) : ℕ∞) := by
  rw [pebblingNumber_eq_iSup_rootPebblingNumber]
  refine iSup_le fun r ↦ ?_
  obtain ⟨m, hne, T, w, hw, hκ, hB⟩ := h r
  exact (linear_combination_root_bound hne T w hw hκ).trans
    (Nat.cast_le.mpr (Nat.add_le_add_right hB 1))

private lemma isNatTreeStrategy_singleEdge {V : Type*} {G : SimpleGraph V} {r x : V}
    (hadj : G.Adj r x) (w : V → ℕ) (hrw : w r = 0) (hxw : ∀ v, v ≠ r → v ≠ x → w v = 0) :
    G.IsNatTreeStrategy (Walk.cons hadj Walk.nil).toSubgraph r w := by
  classical
  let p : G.Walk r x := Walk.cons hadj Walk.nil
  let T : G.Subgraph := p.toSubgraph
  have hr : r ∈ T.verts := p.start_mem_verts_toSubgraph
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    exact List.nodup_cons.mpr ⟨by simp [hadj.ne], List.nodup_singleton _⟩
  have hPT : (pathGraph (p.length + 1)).IsTree := isTree_pathGraph.mpr (by omega)
  have hT : T.coe.IsTree := hp.pathGraphIsoToSubgraph.isTree_iff.mp hPT
  refine isNatTreeStrategy_iff.mpr ⟨hr, hT, hrw, ?_, ?_⟩
  · intro v hv
    have hv_supp : v ∉ p.support := fun h ↦ hv (p.mem_verts_toSubgraph.mpr h)
    have hsupp : p.support = [r, x] := rfl
    rw [hsupp, List.mem_cons, List.mem_singleton, not_or] at hv_supp
    exact hxw v hv_supp.1 hv_supp.2
  · intro u hu hpu
    have hsupp : p.support = [r, x] := rfl
    have hu_mem : u.1 ∈ p.support := p.mem_verts_toSubgraph.mp u.2
    have hp_mem : (hT.treeParent ⟨r, hr⟩ u).1 ∈ p.support :=
      p.mem_verts_toSubgraph.mp (hT.treeParent ⟨r, hr⟩ u).2
    rw [hsupp, List.mem_cons, List.mem_singleton] at hu_mem hp_mem
    have hux : u.1 = x := hu_mem.resolve_left hu
    have hpx : (hT.treeParent ⟨r, hr⟩ u).1 = x := hp_mem.resolve_left hpu
    have heq : hT.treeParent ⟨r, hr⟩ u = u := Subtype.ext (hpx.trans hux.symm)
    have hu_ne : u ≠ ⟨r, hr⟩ := fun h ↦ hu (congrArg Subtype.val h)
    have hadj_par := hT.adj_treeParent hu_ne
    rw [heq] at hadj_par
    exact absurd rfl hadj_par.ne

/-- **Non-Vertex-Transitive Counterexample (Section 4.3, `main.tex:1151-1178`)**: on the
non-vertex-transitive path graph
`pathGraph 3` rooted at `r = 1`, the two single-edge strategies on `[(1, 0)]` with weights
`(1, 0, 0)` and `[(1, 2)]` with weights `(0, 0, 1)` form a valid `1`-strategy family with
`κ = 1 > 0` and `χ = 2`. This proves `(pathGraph 3).rootPebblingNumber 1 = 3 ≤ 2 / 1 + 1`, while
`((2 / 1 + 1 : ℕ) : ℕ∞) < (pathGraph 3).pebblingNumber = 4`, refuting the global inequality
claimed at `main.tex:1177` without vertex-transitivity or per-root strategy families. -/
theorem linear_combination_non_vertex_transitive_counterexample :
    ∃ (T : Fin 2 → (pathGraph 3).Subgraph) (w : Fin 2 → Fin 3 → ℕ)
      (hne : (Finset.univ.erase (1 : Fin 3)).Nonempty),
      let κ : ℕ := (Finset.univ.erase (1 : Fin 3)).inf' hne (fun v ↦ ∑ i : Fin 2, w i v)
      let χ : ℕ := ∑ i : Fin 2, ∑ v ∈ Finset.univ.erase (1 : Fin 3), w i v
      (∀ i : Fin 2, (pathGraph 3).IsNatTreeStrategy (T i) 1 (w i)) ∧
      (∀ i : Fin 2, Strategy (pathGraph 3) (T i) 1 (fun v ↦ (w i v : ℚ))) ∧
      κ = 1 ∧ 0 < κ ∧ χ = 2 ∧
      (pathGraph 3).rootPebblingNumber 1 = 3 ∧
      (pathGraph 3).rootPebblingNumber 1 ≤ ((χ / κ + 1 : ℕ) : ℕ∞) ∧
      (pathGraph 3).pebblingNumber = 4 ∧
      ¬ (pathGraph 3).pebblingNumber ≤ ((χ / κ + 1 : ℕ) : ℕ∞) ∧
      ((χ / κ + 1 : ℕ) : ℕ∞) < (pathGraph 3).pebblingNumber := by
  have hadj0 : (pathGraph 3).Adj 1 0 := pathGraph_adj.mpr (Or.inr rfl)
  have hadj2 : (pathGraph 3).Adj 1 2 := pathGraph_adj.mpr (Or.inl rfl)
  let T₀ : (pathGraph 3).Subgraph := (Walk.cons hadj0 Walk.nil).toSubgraph
  let T₁ : (pathGraph 3).Subgraph := (Walk.cons hadj2 Walk.nil).toSubgraph
  let T : Fin 2 → (pathGraph 3).Subgraph := fun i ↦ if i = 0 then T₀ else T₁
  let w₀ : Fin 3 → ℕ := fun v ↦ if v = 0 then 1 else 0
  let w₁ : Fin 3 → ℕ := fun v ↦ if v = 2 then 1 else 0
  let w : Fin 2 → Fin 3 → ℕ := fun i ↦ if i = 0 then w₀ else w₁
  have hne : (Finset.univ.erase (1 : Fin 3)).Nonempty := by decide
  have hw₀ : (pathGraph 3).IsNatTreeStrategy T₀ 1 w₀ :=
    isNatTreeStrategy_singleEdge hadj0 w₀ (by decide) fun v _ hv0 ↦ by simp [w₀, hv0]
  have hw₁ : (pathGraph 3).IsNatTreeStrategy T₁ 1 w₁ :=
    isNatTreeStrategy_singleEdge hadj2 w₁ (by decide) fun v _ hv2 ↦ by simp [w₁, hv2]
  have hw : ∀ i : Fin 2, (pathGraph 3).IsNatTreeStrategy (T i) 1 (w i) := fun i ↦ by
    fin_cases i
    · exact hw₀
    · exact hw₁
  have hstrat : ∀ i : Fin 2, Strategy (pathGraph 3) (T i) 1 (fun v ↦ (w i v : ℚ)) :=
    fun i ↦ Strategy.of_isNatTreeStrategy (hw i)
  have hκ : (Finset.univ.erase (1 : Fin 3)).inf' hne (fun v ↦ ∑ i : Fin 2, w i v) = 1 := by
    refine le_antisymm ?_ ?_
    · have h0 : (0 : Fin 3) ∈ Finset.univ.erase (1 : Fin 3) := by decide
      exact (Finset.inf'_le (fun v ↦ ∑ i : Fin 2, w i v) h0).trans_eq (by decide)
    · refine Finset.le_inf' hne _ fun v hv ↦ ?_
      fin_cases v <;> first | exact absurd hv (by decide) | decide
  have hχ : (∑ i : Fin 2, ∑ v ∈ Finset.univ.erase (1 : Fin 3), w i v) = 2 := by
    decide
  have hroot : (pathGraph 3).rootPebblingNumber 1 = 3 :=
    rootPebblingNumber_pathGraph_three_witness.1
  have hpeb : (pathGraph 3).pebblingNumber = 4 := by
    rw [pebblingNumber_pathGraph (by omega)]
    exact congrArg Nat.cast (by decide)
  refine ⟨T, w, hne, hw, hstrat, hκ, by omega, hχ, hroot, ?_, hpeb, ?_, ?_⟩
  · rw [hroot, hκ, hχ]
    norm_num
  · rw [hpeb, hκ, hχ]
    norm_num
  · rw [hpeb, hκ, hχ]
    exact ENat.natCast_lt_natCast.mpr (by decide)

/-- Source discrepancy for the all-vertex minimum (Section 4.3, `main.tex:1165`): taking the
minimum of
`∑ i, ω i v` over *all* vertices `v ∈ Finset.univ` (including the root `r`) always evaluates to
`0`, because `ω i r = 0` for every `r`-strategy `Strategy G (T i) r (ω i)` and `0 ≤ ω i v`
everywhere. -/
theorem min_all_vertices_weight_eq_zero {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    {G : SimpleGraph V} {r : V} (T : ι → G.Subgraph) (ω : ι → V → ℚ)
    (hw : ∀ i, Strategy G (T i) r (ω i)) :
    Finset.univ.inf' Finset.univ_nonempty (fun v : V ↦ ∑ i : ι, ω i v) = 0 := by
  refine le_antisymm ?_ ?_
  · calc
      Finset.univ.inf' Finset.univ_nonempty (fun v : V ↦ ∑ i : ι, ω i v)
          ≤ ∑ i : ι, ω i r := Finset.inf'_le (fun v ↦ ∑ i : ι, ω i v) (Finset.mem_univ r)
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ (isTreeStrategy_iff.mp (strategy_iff.mp (hw i))).2.2.2.1
  · refine Finset.le_inf' Finset.univ_nonempty (fun v ↦ ∑ i : ι, ω i v) fun v _ ↦ ?_
    exact Finset.sum_nonneg fun i _ ↦ (isTreeStrategy_iff.mp (strategy_iff.mp (hw i))).2.2.1 v

/-- Natural-number variant of `min_all_vertices_weight_eq_zero`. -/
theorem min_all_vertices_natWeight_eq_zero {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    {G : SimpleGraph V} {r : V} (T : ι → G.Subgraph) (w : ι → V → ℕ)
    (hw : ∀ i, G.IsNatTreeStrategy (T i) r (w i)) :
    Finset.univ.inf' Finset.univ_nonempty (fun v : V ↦ ∑ i : ι, w i v) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  calc
    Finset.univ.inf' Finset.univ_nonempty (fun v : V ↦ ∑ i : ι, w i v)
        ≤ ∑ i : ι, w i r := Finset.inf'_le (fun v ↦ ∑ i : ι, w i v) (Finset.mem_univ r)
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ (isNatTreeStrategy_iff.mp (hw i)).2.2.1

end LinearOptimization

end Papers.arxiv_2509_11024
