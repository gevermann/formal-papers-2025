module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayara Antunes, Bernardo Carvalho,
   Welington Cordeiro, "L-shadowing for the induced hyperspace homeomorphism", arXiv:2512.08677
   (v1), https://arxiv.org/abs/2512.08677. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08677.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.UnitInterval

/-!
# Shift Map on the Hilbert Cube

This module formalizes the Hilbert cube example from Section 3 of Antunes, Carvalho, and
Cordeiro, *L-shadowing for the induced hyperspace homeomorphism* (`arXiv:2512.08677v1`): the
two-sided shift $\sigma : [0, 1]^{\mathbb{Z}} \to [0, 1]^{\mathbb{Z}}$ equipped with the weighted
metric $d(x, y) = \sum_{i \in \mathbb{Z}} |x_i - y_i| / 2^{|i|}$.

## Main declarations

- `Papers.arxiv_2512_08677.HilbertCube`,
  `Papers.arxiv_2512_08677.instMetricSpaceHilbertCube`,
  `Papers.arxiv_2512_08677.hilbertCubeHomeomorph`,
  `Papers.arxiv_2512_08677.instCompactSpaceHilbertCube`,
  `Papers.arxiv_2512_08677.hilbertCubeShift`: the two-sided Hilbert cube $[0, 1]^{\mathbb{Z}}$
  with its weighted $2^{-|i|}$ metric, product-topology homeomorphism, compactness, and shift
  homeomorphism $\sigma((x_i)_{i \in \mathbb{Z}}) = (x_{i+1})_{i \in \mathbb{Z}}$.
- `Papers.arxiv_2512_08677.not_hasUniformAsympLocalProductStructure_hilbertCubeShift`:
  Proposition 3.14 showing that $\sigma$ does not have a uniform asymptotic
  local-product-structure.
- `Papers.arxiv_2512_08677.hilbertCubeStableCube`,
  `Papers.arxiv_2512_08677.hilbertCubeUnstableCube`,
  `Papers.arxiv_2512_08677.isCompact_hilbertCubeStableCube`,
  `Papers.arxiv_2512_08677.isConnected_hilbertCubeStableCube`,
  `Papers.arxiv_2512_08677.isCompact_hilbertCubeUnstableCube`,
  `Papers.arxiv_2512_08677.isConnected_hilbertCubeUnstableCube`,
  `Papers.arxiv_2512_08677.diam_hilbertCubeStableCube_mem_Icc`,
  `Papers.arxiv_2512_08677.diam_hilbertCubeUnstableCube_mem_Icc`: the local stable and
  unstable continua $D^s_\varepsilon(x)$ and $D^u_\varepsilon(x)$, their compactness and
  connectedness, and their $[\varepsilon, 4\varepsilon]$ diameter bounds.
- `hilbertCubeShift_uniform_cube_contraction`: Proposition 3.15 proving uniform forward
  contraction of $D^s_\varepsilon(x)$ and uniform
  backward contraction of $D^u_\varepsilon(x)$.
- `Papers.arxiv_2512_08677.not_hilbertCubeShift_cube_lps`,
  `Papers.arxiv_2512_08677.hilbertCubeSplice`,
  `Papers.arxiv_2512_08677.hilbertCubeStableCube_inter_hilbertCubeUnstableCube_nonempty_iff`,
  `Papers.arxiv_2512_08677.hilbertCubeShift_cube_lps_of_sup_dist_le_and_subset_jet`,
  `Papers.arxiv_2512_08677.hilbertCubeShift_splice_lps`: counterexample to the literal
  $D^s_\varepsilon(x) \cap D^u_\varepsilon(y) \neq \emptyset$ clause of Proposition 3.16 together
  with the sharp repaired characterization of $D^s_\varepsilon(x) \cap D^u_\varepsilon(y)$ and
  uniform asymptotic convergence of the spliced point $z_{(x, y)}$.

## Source correspondence

Corresponds to Section 3 ("Shift map on the Hilbert cube", lines 773–871) of
`PetropolisII__1_.tex` (`arXiv:2512.08677v1`):
- Weighted metric and shift $\sigma$: `HilbertCube`, `instMetricSpaceHilbertCube`,
  `hilbertCubeShift`.
- Proposition 3.14: `not_hasUniformAsympLocalProductStructure_hilbertCubeShift`.
- Local continua $D^s_\varepsilon(x), D^u_\varepsilon(x)$ and diameter bounds:
  `hilbertCubeStableCube`, `hilbertCubeUnstableCube`, `isCompact_hilbertCubeStableCube`,
  `isConnected_hilbertCubeStableCube`, `isCompact_hilbertCubeUnstableCube`,
  `isConnected_hilbertCubeUnstableCube`, `diam_hilbertCubeStableCube_mem_Icc`,
  `diam_hilbertCubeUnstableCube_mem_Icc`.
- Proposition 3.15: `hilbertCubeShift_uniform_cube_contraction`.
- Proposition 3.16: `not_hilbertCubeShift_cube_lps`,
  `hilbertCubeShift_cube_lps_of_sup_dist_le_and_subset_jet`, `hilbertCubeShift_splice_lps`.

## Formalization Notes

In Proposition 3.16 of `PetropolisII__1_.tex` (`arXiv:2512.08677v1`), the statement asserts that
for every $\varepsilon > 0$ there exists $\delta \in (0, \varepsilon)$ such that $d(x, y) < \delta$
implies $D^s_\varepsilon(x) \cap D^u_\varepsilon(y) \neq \emptyset$ and
$D^s_\varepsilon(x) \cap D^u_\varepsilon(y) \subseteq \Gamma_{\varepsilon, \underline{k}}(x, y)$.
For any $\varepsilon \in (0, 1)$ and any $\delta > 0$, choosing $N \in \mathbb{N}$ with
$2^{-N} < \delta$, $x = (0)_{i \in \mathbb{Z}}$, and $y = (\mathbf{1}_{i = N})_{i \in \mathbb{Z}}$
gives $d(x, y) = 2^{-N} < \delta$, whereas every $z \in D^s_\varepsilon(x)$ has $z_N = 0$ and
every $z \in D^u_\varepsilon(y)$ has $z_N \in [1 - \varepsilon, 1]$, so
$D^s_\varepsilon(x) \cap D^u_\varepsilon(y) = \emptyset$ (`not_hilbertCubeShift_cube_lps`).
The intersection $D^s_\varepsilon(x) \cap D^u_\varepsilon(y)$ is nonempty if and only if
$\sup_{i \in \mathbb{Z}} |x_i - y_i| \le \varepsilon$
(`hilbertCubeStableCube_inter_hilbertCubeUnstableCube_nonempty_iff`), in which case it equals
$\{z_{(x, y)}\} \subseteq \Gamma_{2\varepsilon, \underline{k}}(x, y)$
(`hilbertCubeShift_cube_lps_of_sup_dist_le_and_subset_jet`), while for $d(x, y) < \varepsilon / 4$
the spliced sequence $z_{(x, y)}$ lies directly in $\Gamma_{\varepsilon, \underline{k}}(x, y)$
(`hilbertCubeShift_splice_lps`).
-/

@[expose] public section

namespace Papers.arxiv_2512_08677

open Filter Topology TopologicalSpace Dynamics

/-! ### Two-sided geometric series helpers -/

section IntSeriesHelpers

private lemma hasSum_int_of_nat_neg {f : ℤ → ℝ} {a b : ℝ}
    (ha : HasSum (fun n : ℕ ↦ f (n : ℤ)) a)
    (hb : HasSum (fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ))) b) :
    HasSum f (a + b) := by
  let f₁ : ℤ → ℝ := fun i ↦ if 0 ≤ i then f i else 0
  let f₂ : ℤ → ℝ := fun i ↦ if i < 0 then f i else 0
  have hinj₁ : Function.Injective (fun n : ℕ ↦ (n : ℤ)) := fun _ _ h ↦ Nat.cast_injective h
  have hinj₂ : Function.Injective (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)) :=
    fun a b (h : -((a + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ)) ↦ by omega
  have h1 : HasSum f₁ a := by
    refine (hinj₁.hasSum_iff (f := f₁) fun i hi ↦ ?_).mp ?_
    · dsimp only [f₁]
      exact ite_eq_right_iff.mpr fun hge ↦ absurd ⟨i.toNat, Int.toNat_of_nonneg hge⟩ hi
    · have hcomp : (f₁ ∘ fun n : ℕ ↦ (n : ℤ)) = fun n : ℕ ↦ f (n : ℤ) := by
        funext n; dsimp only [Function.comp_def, f₁]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg n) h
      rwa [hcomp]
  have h2 : HasSum f₂ b := by
    refine (hinj₂.hasSum_iff (f := f₂) fun i hi ↦ ?_).mp ?_
    · dsimp only [f₂]
      refine ite_eq_right_iff.mpr fun hlt ↦ absurd ⟨(-i - 1).toNat, ?_⟩ hi
      dsimp only
      have hto : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
      rw [Nat.cast_add_one, hto]
      omega
    · have hcomp : (f₂ ∘ fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)) =
          fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ)) := by
        funext n; dsimp only [Function.comp_def, f₂]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : -((n + 1 : ℕ) : ℤ) < 0) h
      rwa [hcomp]
  have heq : (fun i ↦ f₁ i + f₂ i) = f := by
    funext i; dsimp only [f₁, f₂]
    by_cases hi : 0 ≤ i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i < 0) h), zero_add]
  exact heq ▸ h1.add h2

private lemma summable_int_iff_nat {f : ℤ → ℝ} :
    Summable f ↔
      Summable (fun n : ℕ ↦ f (n : ℤ)) ∧ Summable (fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ))) :=
  ⟨fun hf ↦ ⟨hf.comp_injective (fun _ _ h ↦ Nat.cast_injective h),
    hf.comp_injective (fun _ _ h ↦ by omega)⟩,
   fun ⟨hp, hn⟩ ↦ (hasSum_int_of_nat_neg hp.hasSum hn.hasSum).summable⟩

private lemma tsum_int_eq_nat_add_neg {f : ℤ → ℝ} (hf : Summable f) :
    ∑' i : ℤ, f i =
      (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
  obtain ⟨hpos, hneg⟩ := summable_int_iff_nat.mp hf
  exact (hasSum_int_of_nat_neg hpos.hasSum hneg.hasSum).tsum_eq

private lemma summable_two_pow_neg_natAbs :
    Summable (fun i : ℤ ↦ (1 / 2 : ℝ) ^ i.natAbs) := by
  rw [summable_int_iff_nat]
  refine ⟨?_, ?_⟩
  · simpa only [Int.natAbs_natCast] using summable_geometric_two
  · have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)).natAbs) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      funext n; rw [Int.natAbs_neg, Int.natAbs_natCast, pow_succ']
    rw [h]
    exact summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_two_pow_neg_natAbs_nonneg :
    (∑' n : ℕ, (1 / 2 : ℝ) ^ ((n : ℤ)).natAbs) = 2 := by
  simpa only [Int.natAbs_natCast] using tsum_geometric_two

private lemma tsum_two_pow_neg_natAbs_neg :
    (∑' n : ℕ, (1 / 2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)).natAbs) = 1 := by
  have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)).natAbs) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    funext n; rw [Int.natAbs_neg, Int.natAbs_natCast, pow_succ']
  rw [h, summable_geometric_two.tsum_mul_left (1 / 2 : ℝ), tsum_geometric_two]
  norm_num

private lemma tendsto_const_div_two_pow_add (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ c / (2 : ℝ) ^ (k + n)) atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + k)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat k)
  have hmul : Tendsto (fun n : ℕ ↦ c * (1 / 2 : ℝ) ^ (n + k)) atTop (nhds 0) := by
    simpa only [mul_zero] using hpow.const_mul c
  have hfn : (fun n : ℕ ↦ c / (2 : ℝ) ^ (k + n)) = fun n : ℕ ↦ c * (1 / 2 : ℝ) ^ (n + k) := by
    funext n; rw [add_comm k n, div_eq_mul_inv, ← inv_pow, ← one_div]
  rwa [hfn]

end IntSeriesHelpers

/-! ### The Hilbert cube $[0, 1]^{\mathbb{Z}}$ and its weighted metric -/

section HilbertCubeCarrier

/-- The two-sided Hilbert cube $[0, 1]^{\mathbb{Z}}$ of bi-infinite sequences in `[0, 1]`. -/
def HilbertCube : Type := ℤ → unitInterval

instance instCoeFunHilbertCube : CoeFun HilbertCube (fun _ ↦ ℤ → unitInterval) :=
  ⟨fun x ↦ x⟩

/-- Extensionality for points in `HilbertCube`. -/
@[ext]
theorem HilbertCube.ext {x y : HilbertCube} (h : ∀ i : ℤ, x i = y i) : x = y :=
  funext h

private def hilbertCubeZero : HilbertCube :=
  fun _ ↦ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

private lemma unitInterval_abs_sub_le_one (a b : unitInterval) :
    |(a : ℝ) - (b : ℝ)| ≤ 1 := by
  rw [abs_le]
  have ha := a.2
  have hb := b.2
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private lemma summable_hilbertCubeDist_term (x y : HilbertCube) :
    Summable (fun i : ℤ ↦ |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ i.natAbs) := by
  refine summable_two_pow_neg_natAbs.of_nonneg_of_le
    (fun i ↦ div_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) i.natAbs)) (fun i ↦ ?_)
  rw [one_div_pow, div_eq_mul_inv, one_div]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i.natAbs))
    (unitInterval_abs_sub_le_one (x i) (y i))

/-- Weighted series distance $d(x, y) = \sum_{i \in \mathbb{Z}} |x_i - y_i| / 2^{|i|}$ on
`HilbertCube`. -/
noncomputable def hilbertCubeDist (x y : HilbertCube) : ℝ :=
  ∑' i : ℤ, |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ i.natAbs

/-- Definitional unfolding of `hilbertCubeDist`. -/
lemma hilbertCubeDist_def (x y : HilbertCube) :
    hilbertCubeDist x y = ∑' i : ℤ, |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ i.natAbs := rfl

/-- Metric space structure on `HilbertCube` given by
$d(x, y) = \sum_{i \in \mathbb{Z}} |x_i - y_i| / 2^{|i|}$. -/
noncomputable instance instMetricSpaceHilbertCube : MetricSpace HilbertCube where
  dist := hilbertCubeDist
  dist_self x := by
    simp [hilbertCubeDist_def]
  dist_comm x y := by
    simp only [hilbertCubeDist_def, abs_sub_comm]
  dist_triangle x y z := by
    simp only [hilbertCubeDist_def]
    have hle : ∀ i : ℤ,
        |(x i : ℝ) - (z i : ℝ)| / (2 : ℝ) ^ i.natAbs ≤
          |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ i.natAbs +
            |(y i : ℝ) - (z i : ℝ)| / (2 : ℝ) ^ i.natAbs := fun i ↦ by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) (pow_nonneg (by norm_num) _)
    exact ((summable_hilbertCubeDist_term x z).tsum_le_tsum hle
      ((summable_hilbertCubeDist_term x y).add (summable_hilbertCubeDist_term y z))).trans_eq
      ((summable_hilbertCubeDist_term x y).tsum_add (summable_hilbertCubeDist_term y z))
  eq_of_dist_eq_zero {x y} hxy := by
    rw [hilbertCubeDist_def] at hxy
    ext i
    have hnonneg : 0 ≤ |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ i.natAbs :=
      div_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) _)
    have hle : |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ i.natAbs ≤ 0 :=
      ((summable_hilbertCubeDist_term x y).le_tsum i
        (fun _ _ ↦ div_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) _))).trans_eq hxy
    have hzero : |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ i.natAbs = 0 := le_antisymm hle hnonneg
    have hpos : (2 : ℝ) ^ i.natAbs ≠ 0 := by positivity
    have habs : |(x i : ℝ) - (y i : ℝ)| = 0 := (div_eq_zero_iff.mp hzero).resolve_right hpos
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)

/-- Formula for the metric distance on `HilbertCube`. -/
@[simp, grind =]
lemma dist_hilbertCube_eq (x y : HilbertCube) :
    dist x y = ∑' i : ℤ, |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ i.natAbs := rfl

private lemma coord_abs_sub_le_two_pow_mul_dist (x y : HilbertCube) (i : ℤ) :
    |(x i : ℝ) - (y i : ℝ)| ≤ (2 : ℝ) ^ i.natAbs * dist x y := by
  have hterm : |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ i.natAbs ≤ dist x y := by
    rw [dist_hilbertCube_eq]
    exact (summable_hilbertCubeDist_term x y).le_tsum i
      (fun _ _ ↦ div_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) _))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ i.natAbs := by positivity
  calc |(x i : ℝ) - (y i : ℝ)|
      = (2 : ℝ) ^ i.natAbs * (|(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ i.natAbs) := by
          field_simp
    _ ≤ (2 : ℝ) ^ i.natAbs * dist x y :=
          mul_le_mul_of_nonneg_left hterm hpos.le

private lemma dist_hilbertCube_le_partial_add_tail (x y : HilbertCube) (N : ℕ) :
    dist x y ≤
      (∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ i.natAbs) +
        (2 : ℝ) / (2 : ℝ) ^ N := by
  let f : ℤ → ℝ := fun i ↦ |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ i.natAbs
  have hf : Summable f := summable_hilbertCubeDist_term x y
  obtain ⟨hf_pos, hf_neg⟩ := summable_int_iff_nat.mp hf
  have hsplit_pos : ∑' n : ℕ, f (n : ℤ) =
      (∑ n ∈ Finset.range (N + 1), f (n : ℤ)) + ∑' k : ℕ, f ((k + (N + 1) : ℕ) : ℤ) :=
    (hf_pos.sum_add_tsum_nat_add (N + 1)).symm
  have hsplit_neg : ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) =
      (∑ n ∈ Finset.range N, f (-((n + 1 : ℕ) : ℤ))) +
        ∑' k : ℕ, f (-((k + N + 1 : ℕ) : ℤ)) :=
    (hf_neg.sum_add_tsum_nat_add N).symm
  have htail_pos : (∑' k : ℕ, f ((k + (N + 1) : ℕ) : ℤ)) ≤ 1 / (2 : ℝ) ^ N := by
    have hs : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k) :=
      summable_geometric_two.mul_left _
    have hle : ∀ k : ℕ,
        f ((k + (N + 1) : ℕ) : ℤ) ≤ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := fun k ↦ by
      dsimp only [f]
      rw [Int.natAbs_natCast, div_eq_mul_inv, ← inv_pow, ← one_div, ← pow_add,
        add_comm (N + 1) k]
      exact mul_le_of_le_one_left (by positivity) (unitInterval_abs_sub_le_one _ _)
    calc ∑' k : ℕ, f ((k + (N + 1) : ℕ) : ℤ)
        ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k :=
          (hf_pos.comp_injective (add_left_injective (N + 1))).tsum_le_tsum hle hs
      _ = (1 / 2 : ℝ) ^ (N + 1) * 2 := by
          rw [summable_geometric_two.tsum_mul_left, tsum_geometric_two]
      _ = 1 / (2 : ℝ) ^ N := by
          rw [one_div_pow, pow_succ]
          field_simp
  have htail_neg : (∑' k : ℕ, f (-((k + N + 1 : ℕ) : ℤ))) ≤ 1 / (2 : ℝ) ^ N := by
    have hs : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k) :=
      summable_geometric_two.mul_left _
    have hle : ∀ k : ℕ,
        f (-((k + N + 1 : ℕ) : ℤ)) ≤ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := fun k ↦ by
      dsimp only [f]
      rw [Int.natAbs_neg, Int.natAbs_natCast, div_eq_mul_inv, ← inv_pow, ← one_div, ← pow_add,
        show N + 1 + k = k + N + 1 by omega]
      exact mul_le_of_le_one_left (by positivity) (unitInterval_abs_sub_le_one _ _)
    calc ∑' k : ℕ, f (-((k + N + 1 : ℕ) : ℤ))
        ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k :=
          (hf_neg.comp_injective (add_left_injective N)).tsum_le_tsum hle hs
      _ = (1 / 2 : ℝ) ^ (N + 1) * 2 := by
          rw [summable_geometric_two.tsum_mul_left, tsum_geometric_two]
      _ = 1 / (2 : ℝ) ^ N := by
          rw [one_div_pow, pow_succ]
          field_simp
  have hfin : (∑ n ∈ Finset.range (N + 1), f (n : ℤ)) +
      (∑ n ∈ Finset.range N, f (-((n + 1 : ℕ) : ℤ))) ≤
      ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f i := by
    have hmap1 : ∑ n ∈ Finset.range (N + 1), f (n : ℤ) =
        ∑ i ∈ (Finset.range (N + 1)).image (fun n : ℕ ↦ (n : ℤ)), f i := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
    have hmap2 : ∑ n ∈ Finset.range N, f (-((n + 1 : ℕ) : ℤ)) =
        ∑ i ∈ (Finset.range N).image (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)), f i := by
      rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    rw [hmap1, hmap2, ← Finset.sum_union]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun i _ _ ↦ div_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) _))
      intro i hi
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi1
        rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi2
        rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      obtain ⟨n₁, _, rfl⟩ := Finset.mem_image.mp hi1
      obtain ⟨n₂, _, h2⟩ := Finset.mem_image.mp hi2
      omega
  have h2pow : (1 : ℝ) / (2 : ℝ) ^ N + (1 : ℝ) / (2 : ℝ) ^ N = (2 : ℝ) / (2 : ℝ) ^ N := by ring
  have htot : ∑' i : ℤ, f i ≤
      (∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f i) + (2 : ℝ) / (2 : ℝ) ^ N := by
    rw [tsum_int_eq_nat_add_neg hf, hsplit_pos, hsplit_neg]
    linarith
  dsimp only [f] at htot
  rwa [dist_hilbertCube_eq]

/-- Canonical type equivalence between `HilbertCube` and `ℤ → unitInterval`. -/
def hilbertCubeEquiv : HilbertCube ≃ (ℤ → unitInterval) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical homeomorphism between `HilbertCube` (with its weighted $2^{-|i|}$ metric topology)
and `ℤ → unitInterval` equipped with the product topology. -/
noncomputable def hilbertCubeHomeomorph : HilbertCube ≃ₜ (ℤ → unitInterval) where
  toEquiv := hilbertCubeEquiv
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    have hlip : LipschitzWith ⟨(2 : ℝ) ^ i.natAbs, by positivity⟩
        (fun x : HilbertCube ↦ hilbertCubeEquiv x i) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Subtype.dist_eq, Real.dist_eq]
        exact coord_abs_sub_le_two_pow_mul_dist x y i
    exact hlip.continuous
  continuous_invFun := by
    rw [Metric.continuous_iff']
    intro x ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 : ℝ) / (2 : ℝ) ^ N < ε / 2 := by
      have htend : Tendsto (fun N : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ N) atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (2 : ℝ)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds (half_pos hε)))
      refine ⟨N, ?_⟩
      have h0 := hN N le_rfl
      rwa [one_div_pow, ← div_eq_mul_one_div] at h0
    let M : ℕ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).card
    let δ : ℝ := ε / (2 * (M + 1 : ℝ))
    have hδ : 0 < δ := by positivity
    let U : Set (ℤ → unitInterval) :=
      Set.pi (↑(Finset.Icc (-(N : ℤ)) (N : ℤ))) (fun i ↦ Metric.ball (x i) δ)
    have hU : U ∈ nhds x :=
      isOpen_set_pi (Finset.finite_toSet _) (fun _ _ ↦ Metric.isOpen_ball) |>.mem_nhds
        (fun i _ ↦ Metric.mem_ball_self hδ)
    refine Filter.eventually_of_mem hU fun y hy ↦ ?_
    have hsum : (∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        |(y i : ℝ) - (x i : ℝ)| / (2 : ℝ) ^ i.natAbs) ≤ (M : ℝ) * δ := by
      calc ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            |(y i : ℝ) - (x i : ℝ)| / (2 : ℝ) ^ i.natAbs
          ≤ ∑ _ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), δ := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hyi := Metric.mem_ball.mp (hy i (Finset.mem_coe.mpr hi))
            rw [Subtype.dist_eq, Real.dist_eq] at hyi
            calc |(y i : ℝ) - (x i : ℝ)| / (2 : ℝ) ^ i.natAbs
                ≤ |(y i : ℝ) - (x i : ℝ)| / 1 :=
                  div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one
                    (one_le_pow₀ (by norm_num))
              _ = |(y i : ℝ) - (x i : ℝ)| := div_one _
              _ ≤ δ := hyi.le
        _ = (M : ℝ) * δ := by simp [M]
    have hMδ : (M : ℝ) * δ < ε / 2 := by
      dsimp only [δ]
      have hM1 : (0 : ℝ) < (M + 1 : ℝ) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc dist (hilbertCubeEquiv.symm y) (hilbertCubeEquiv.symm x)
        ≤ (∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            |(y i : ℝ) - (x i : ℝ)| / (2 : ℝ) ^ i.natAbs) + (2 : ℝ) / (2 : ℝ) ^ N :=
          dist_hilbertCube_le_partial_add_tail (hilbertCubeEquiv.symm y)
            (hilbertCubeEquiv.symm x) N
      _ < ε / 2 + ε / 2 := add_lt_add (hsum.trans_lt hMδ) hN
      _ = ε := add_halves ε

/-- Evaluation of `hilbertCubeHomeomorph` at coordinate $i \in \mathbb{Z}$. -/
@[simp, grind =]
lemma hilbertCubeHomeomorph_apply (x : HilbertCube) (i : ℤ) :
    hilbertCubeHomeomorph x i = x i := rfl

/-- Evaluation of `hilbertCubeHomeomorph.symm` at coordinate $i \in \mathbb{Z}$. -/
@[simp, grind =]
lemma hilbertCubeHomeomorph_symm_apply (x : ℤ → unitInterval) (i : ℤ) :
    hilbertCubeHomeomorph.symm x i = x i := rfl

instance instCompactSpaceHilbertCube : CompactSpace HilbertCube :=
  hilbertCubeHomeomorph.symm.compactSpace

end HilbertCubeCarrier

/-! ### The shift homeomorphism on the Hilbert cube -/

section HilbertCubeShiftDef

/-- The backward shift homeomorphism $\sigma : [0, 1]^{\mathbb{Z}} \simeq_t [0, 1]^{\mathbb{Z}}$
sending $(x_i)_{i \in \mathbb{Z}}$ to $(x_{i+1})_{i \in \mathbb{Z}}$. -/
noncomputable def hilbertCubeShift : HilbertCube ≃ₜ HilbertCube :=
  hilbertCubeHomeomorph.trans ((twoSidedShift unitInterval).trans hilbertCubeHomeomorph.symm)

/-- Coordinatewise evaluation of `hilbertCubeShift`. -/
@[simp, grind =]
lemma hilbertCubeShift_apply (x : HilbertCube) (i : ℤ) :
    hilbertCubeShift x i = x (i + 1) := rfl

/-- Coordinatewise evaluation of `hilbertCubeShift.symm`. -/
@[simp, grind =]
lemma hilbertCubeShift_symm_apply (x : HilbertCube) (i : ℤ) :
    hilbertCubeShift.symm x i = x (i - 1) := rfl

/-- Coordinatewise evaluation of any integer power `hilbertCubeShift ^ m`. -/
@[simp]
lemma hilbertCubeShift_zpow_apply (m : ℤ) (x : HilbertCube) (i : ℤ) :
    ((hilbertCubeShift ^ m) x) i = x (i + m) := by
  have hconj : Function.Semiconj (⇑hilbertCubeHomeomorph)
      (⇑hilbertCubeShift) (⇑(twoSidedShift unitInterval)) := fun _ ↦ rfl
  have hzpow := semiconj_homeomorph_zpow hconj m x
  exact (congrFun hzpow i).trans (twoSidedShift_zpow_apply m (hilbertCubeHomeomorph x) i)

private lemma summable_hilbertCubeShift_zpow_term (m : ℤ) (x y : HilbertCube) :
    Summable (fun i : ℤ ↦ |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ (i - m).natAbs) := by
  let g : ℤ → ℝ := fun i ↦ |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ (i - m).natAbs
  refine ((Equiv.addRight m).summable_iff).mp ?_
  have hcomp : (g ∘ ⇑(Equiv.addRight m)) = fun j : ℤ ↦
      |(((hilbertCubeShift ^ m) x) j : ℝ) -
        (((hilbertCubeShift ^ m) y) j : ℝ)| / (2 : ℝ) ^ j.natAbs := by
    funext j
    have hev : (Equiv.addRight m) j = j + m := rfl
    simp only [Function.comp_def, hev, hilbertCubeShift_zpow_apply, add_sub_cancel_right, g]
  rw [hcomp]
  exact summable_hilbertCubeDist_term ((hilbertCubeShift ^ m) x) ((hilbertCubeShift ^ m) y)

private lemma dist_hilbertCubeShift_zpow_eq (m : ℤ) (x y : HilbertCube) :
    dist ((hilbertCubeShift ^ m) x) ((hilbertCubeShift ^ m) y) =
      ∑' i : ℤ, |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ (i - m).natAbs := by
  rw [dist_hilbertCube_eq, ← (Equiv.subRight m).tsum_eq]
  congr 1 with j
  have hev : (Equiv.subRight m) j = j - m := rfl
  simp only [hev, hilbertCubeShift_zpow_apply, sub_add_cancel]

end HilbertCubeShiftDef

/-! ### Proposition 3.14: Failure of uniform asymptotic local-product-structure -/

section Prop314

private noncomputable def prop314Witness (n m : ℕ) (hn : 2 ≤ n) : HilbertCube :=
  fun i ↦
    if i = (m : ℤ) ∨ i = -(m : ℤ) then
      ⟨1 / (n : ℝ), by positivity, by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        exact div_le_one_of_le₀ hn1 (by positivity)⟩
    else
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

private lemma coe_prop314Witness_apply (n m : ℕ) (hn : 2 ≤ n) (i : ℤ) :
    (prop314Witness n m hn i : ℝ) =
      if i = (m : ℤ) ∨ i = -(m : ℤ) then 1 / (n : ℝ) else 0 := by
  dsimp only [prop314Witness]
  split_ifs <;> rfl

private lemma dist_hilbertCubeZero_zpow_prop314Witness (n m : ℕ) (hn : 2 ≤ n) (hm : n < m)
    (k : ℤ) :
    dist ((hilbertCubeShift ^ k) hilbertCubeZero)
        ((hilbertCubeShift ^ k) (prop314Witness n m hn)) =
      (1 / (n : ℝ)) / (2 : ℝ) ^ ((m : ℤ) - k).natAbs +
        (1 / (n : ℝ)) / (2 : ℝ) ^ (-(m : ℤ) - k).natAbs := by
  rw [dist_hilbertCube_eq]
  let g : ℤ → ℝ := fun i ↦
    |(((hilbertCubeShift ^ k) hilbertCubeZero) i : ℝ) -
      (((hilbertCubeShift ^ k) (prop314Witness n m hn)) i : ℝ)| / (2 : ℝ) ^ i.natAbs
  have h1 : (m : ℤ) - k ≠ -(m : ℤ) - k := by omega
  have hsupp : ∀ i : ℤ, i ∉ ({(m : ℤ) - k, -(m : ℤ) - k} : Finset ℤ) → g i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    dsimp only [g]
    rw [hilbertCubeShift_zpow_apply, hilbertCubeShift_zpow_apply,
      coe_prop314Witness_apply, ite_eq_right_iff.mpr (by omega)]
    change |(0 : ℝ) - 0| / (2 : ℝ) ^ i.natAbs = 0
    simp
  rw [tsum_eq_sum hsupp, Finset.sum_pair h1]
  dsimp only [g]
  have hv1 : |(((hilbertCubeShift ^ k) hilbertCubeZero) ((m : ℤ) - k) : ℝ) -
      (((hilbertCubeShift ^ k) (prop314Witness n m hn)) ((m : ℤ) - k) : ℝ)| = 1 / (n : ℝ) := by
    rw [hilbertCubeShift_zpow_apply, hilbertCubeShift_zpow_apply,
      coe_prop314Witness_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl (by omega)) h)]
    change |(0 : ℝ) - 1 / (n : ℝ)| = 1 / (n : ℝ)
    rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
  have hv2 : |(((hilbertCubeShift ^ k) hilbertCubeZero) (-(m : ℤ) - k) : ℝ) -
      (((hilbertCubeShift ^ k) (prop314Witness n m hn)) (-(m : ℤ) - k) : ℝ)| = 1 / (n : ℝ) := by
    rw [hilbertCubeShift_zpow_apply, hilbertCubeShift_zpow_apply,
      coe_prop314Witness_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr (by omega)) h)]
    change |(0 : ℝ) - 1 / (n : ℝ)| = 1 / (n : ℝ)
    rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
  rw [hv1, hv2]

/-- **Proposition 3.14 (`arXiv:2512.08677v1`)**: The backward shift
$\sigma : [0, 1]^{\mathbb{Z}} \simeq_t [0, 1]^{\mathbb{Z}}$ on the Hilbert cube does not satisfy
the uniform asymptotic local-product-structure. -/
theorem not_hasUniformAsympLocalProductStructure_hilbertCubeShift :
    ¬ HasUniformAsympLocalProductStructure hilbertCubeShift := by
  intro hlps
  obtain ⟨δ, hδ0, k, hk_tend, hpair⟩ := hlps (1 / 4) (by norm_num)
  let δ' : ℝ := min δ (1 / 16)
  have hδ'0 : 0 < δ' := lt_min hδ0 (by norm_num)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 / δ')
  let n : ℕ := n₀ + 2
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n_lt : 1 / (n : ℝ) < δ' / 2 := by
    have hn_gt : 2 / δ' < (n : ℝ) := by
      have hcast : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n₀ ≤ n)
      linarith
    rw [div_lt_div_iff₀ hn_pos (by norm_num)]
    have hmul : 2 < (n : ℝ) * δ' := (div_lt_iff₀ hδ'0).mp hn_gt
    linarith
  have h1n_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hev_k : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), n < k r :=
    hk_tend.eventually (eventually_gt_atTop n)
  have hev_r : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r ∈ Set.Ioo (0 : ℝ) (1 / (n : ℝ)) :=
    Ioo_mem_nhdsGT h1n_pos
  obtain ⟨r, hkr, hr0, hr1n⟩ := (hev_k.and hev_r).exists
  let m : ℕ := k r
  have hm_gt : n < m := hkr
  let z : HilbertCube := prop314Witness n m hn2
  have hz_stable : z ∈ asympLocalStableSet hilbertCubeShift (1 / 4) hilbertCubeZero := by
    refine ⟨?_, ?_⟩
    · rw [mem_stableSet_iff]
      have hd : ∀ j : ℕ,
          dist ((hilbertCubeShift ^ (j : ℤ)) hilbertCubeZero)
              ((hilbertCubeShift ^ (j : ℤ)) z) =
            (1 / (n : ℝ)) / (2 : ℝ) ^ ((m : ℤ) - (j : ℤ)).natAbs +
              (1 / (n : ℝ)) / (2 : ℝ) ^ (-(m : ℤ) - (j : ℤ)).natAbs := fun j ↦
        dist_hilbertCubeZero_zpow_prop314Witness n m hn2 hm_gt (j : ℤ)
      simp_rw [hd]
      have ht1 : Tendsto (fun j : ℕ ↦ (1 / (n : ℝ)) / (2 : ℝ) ^ ((m : ℤ) - (j : ℤ)).natAbs)
          atTop (nhds 0) := by
        have hpow : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ ((m : ℤ) - (j : ℤ)).natAbs)
            atTop (nhds 0) := by
          refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp ?_
          rw [tendsto_atTop_atTop]; intro B; refine ⟨B + m, fun j hj ↦ ?_⟩; omega
        have hfn : (fun j : ℕ ↦ (1 / (n : ℝ)) / (2 : ℝ) ^ ((m : ℤ) - (j : ℤ)).natAbs) =
            fun j : ℕ ↦ (1 / (n : ℝ)) * (1 / 2 : ℝ) ^ ((m : ℤ) - (j : ℤ)).natAbs := by
          funext j; rw [div_eq_mul_inv, ← inv_pow, ← one_div]
        rw [hfn]; simpa only [mul_zero] using hpow.const_mul (1 / (n : ℝ))
      have ht2 : Tendsto (fun j : ℕ ↦ (1 / (n : ℝ)) / (2 : ℝ) ^ (-(m : ℤ) - (j : ℤ)).natAbs)
          atTop (nhds 0) := by
        have hpow : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (-(m : ℤ) - (j : ℤ)).natAbs)
            atTop (nhds 0) := by
          refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp ?_
          rw [tendsto_atTop_atTop]; intro B; refine ⟨B, fun j hj ↦ ?_⟩; omega
        have hfn : (fun j : ℕ ↦ (1 / (n : ℝ)) / (2 : ℝ) ^ (-(m : ℤ) - (j : ℤ)).natAbs) =
            fun j : ℕ ↦ (1 / (n : ℝ)) * (1 / 2 : ℝ) ^ (-(m : ℤ) - (j : ℤ)).natAbs := by
          funext j; rw [div_eq_mul_inv, ← inv_pow, ← one_div]
        rw [hfn]; simpa only [mul_zero] using hpow.const_mul (1 / (n : ℝ))
      simpa only [add_zero] using ht1.add ht2
    · rw [mem_localStableSet_iff]
      intro j
      rw [dist_hilbertCubeZero_zpow_prop314Witness n m hn2 hm_gt]
      have hb1 : (1 / (n : ℝ)) / (2 : ℝ) ^ ((m : ℤ) - (j : ℤ)).natAbs ≤ 1 / (n : ℝ) :=
        div_le_self h1n_pos.le (one_le_pow₀ (by norm_num))
      have hb2 : (1 / (n : ℝ)) / (2 : ℝ) ^ (-(m : ℤ) - (j : ℤ)).natAbs ≤ 1 / (n : ℝ) :=
        div_le_self h1n_pos.le (one_le_pow₀ (by norm_num))
      have hδ'_le : δ' ≤ 1 / 16 := min_le_right _ _
      linarith
  have hz_unstable : z ∈ asympLocalUnstableSet hilbertCubeShift (1 / 4) hilbertCubeZero := by
    refine ⟨?_, ?_⟩
    · rw [mem_unstableSet_iff]
      have hd : ∀ j : ℕ,
          dist ((hilbertCubeShift ^ (-(j : ℤ))) hilbertCubeZero)
              ((hilbertCubeShift ^ (-(j : ℤ))) z) =
            (1 / (n : ℝ)) / (2 : ℝ) ^ ((m : ℤ) - -(j : ℤ)).natAbs +
              (1 / (n : ℝ)) / (2 : ℝ) ^ (-(m : ℤ) - -(j : ℤ)).natAbs := fun j ↦
        dist_hilbertCubeZero_zpow_prop314Witness n m hn2 hm_gt (-(j : ℤ))
      simp_rw [hd]
      have ht1 : Tendsto (fun j : ℕ ↦ (1 / (n : ℝ)) / (2 : ℝ) ^ ((m : ℤ) - -(j : ℤ)).natAbs)
          atTop (nhds 0) := by
        have hpow : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ ((m : ℤ) - -(j : ℤ)).natAbs)
            atTop (nhds 0) := by
          refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp ?_
          rw [tendsto_atTop_atTop]; intro B; refine ⟨B, fun j hj ↦ ?_⟩; omega
        have hfn : (fun j : ℕ ↦ (1 / (n : ℝ)) / (2 : ℝ) ^ ((m : ℤ) - -(j : ℤ)).natAbs) =
            fun j : ℕ ↦ (1 / (n : ℝ)) * (1 / 2 : ℝ) ^ ((m : ℤ) - -(j : ℤ)).natAbs := by
          funext j; rw [div_eq_mul_inv, ← inv_pow, ← one_div]
        rw [hfn]; simpa only [mul_zero] using hpow.const_mul (1 / (n : ℝ))
      have ht2 : Tendsto (fun j : ℕ ↦ (1 / (n : ℝ)) / (2 : ℝ) ^ (-(m : ℤ) - -(j : ℤ)).natAbs)
          atTop (nhds 0) := by
        have hpow : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (-(m : ℤ) - -(j : ℤ)).natAbs)
            atTop (nhds 0) := by
          refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp ?_
          rw [tendsto_atTop_atTop]; intro B; refine ⟨B + m, fun j hj ↦ ?_⟩; omega
        have hfn : (fun j : ℕ ↦ (1 / (n : ℝ)) / (2 : ℝ) ^ (-(m : ℤ) - -(j : ℤ)).natAbs) =
            fun j : ℕ ↦ (1 / (n : ℝ)) * (1 / 2 : ℝ) ^ (-(m : ℤ) - -(j : ℤ)).natAbs := by
          funext j; rw [div_eq_mul_inv, ← inv_pow, ← one_div]
        rw [hfn]; simpa only [mul_zero] using hpow.const_mul (1 / (n : ℝ))
      simpa only [add_zero] using ht1.add ht2
    · rw [mem_localUnstableSet_iff]
      intro j
      rw [dist_hilbertCubeZero_zpow_prop314Witness n m hn2 hm_gt]
      have hb1 : (1 / (n : ℝ)) / (2 : ℝ) ^ ((m : ℤ) - -(j : ℤ)).natAbs ≤ 1 / (n : ℝ) :=
        div_le_self h1n_pos.le (one_le_pow₀ (by norm_num))
      have hb2 : (1 / (n : ℝ)) / (2 : ℝ) ^ (-(m : ℤ) - -(j : ℤ)).natAbs ≤ 1 / (n : ℝ) :=
        div_le_self h1n_pos.le (one_le_pow₀ (by norm_num))
      have hδ'_le : δ' ≤ 1 / 16 := min_le_right _ _
      linarith
  have hz_jet : z ∈ uniformAsympLPSJet hilbertCubeShift (1 / 4) k hilbertCubeZero hilbertCubeZero :=
    (hpair hilbertCubeZero hilbertCubeZero (by simpa only [dist_self] using hδ0)).2
      ⟨hz_stable, hz_unstable⟩
  have hmr := (mem_uniformAsympLPSJet_iff.mp hz_jet).2 r hr0
  have hle_r : dist ((hilbertCubeShift ^ (m : ℤ)) hilbertCubeZero)
      ((hilbertCubeShift ^ (m : ℤ)) z) ≤ r := by
    have h0 := mem_localStableSet_iff.mp (mem_asympLocalStableSet_iff.mp hmr.1).2 0
    simpa only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply, m] using h0
  rw [dist_hilbertCubeZero_zpow_prop314Witness n m hn2 hm_gt] at hle_r
  have hself : (1 / (n : ℝ)) / (2 : ℝ) ^ ((m : ℤ) - (m : ℤ)).natAbs = 1 / (n : ℝ) := by
    rw [sub_self, Int.natAbs_zero, pow_zero, div_one]
  have hnonneg : 0 ≤ (1 / (n : ℝ)) / (2 : ℝ) ^ (-(m : ℤ) - (m : ℤ)).natAbs := by positivity
  linarith

end Prop314

/-! ### Local stable and unstable continua $D^s_\varepsilon(x)$ and $D^u_\varepsilon(x)$ -/

section LocalCubes

/-- The local stable cube $D^s_\varepsilon(x)$ in `HilbertCube`, consisting of sequences with
$z_i \in [x_i - \varepsilon, x_i + \varepsilon] \cap [0, 1]$ for $i < 0$ and $z_i = x_i$ for
$i \ge 0$. -/
def hilbertCubeStableCube (ε : ℝ) (x : HilbertCube) : Set HilbertCube :=
  {z : HilbertCube |
    (∀ i : ℤ, i < 0 → (z i : ℝ) ∈ Set.Icc ((x i : ℝ) - ε) ((x i : ℝ) + ε)) ∧
      (∀ i : ℤ, 0 ≤ i → z i = x i)}

/-- Definitional unfolding of `hilbertCubeStableCube`. -/
lemma hilbertCubeStableCube_def (ε : ℝ) (x : HilbertCube) :
    hilbertCubeStableCube ε x =
      {z : HilbertCube |
        (∀ i : ℤ, i < 0 → (z i : ℝ) ∈ Set.Icc ((x i : ℝ) - ε) ((x i : ℝ) + ε)) ∧
          (∀ i : ℤ, 0 ≤ i → z i = x i)} := rfl

/-- Membership characterization for `hilbertCubeStableCube`. -/
@[simp, grind =]
lemma mem_hilbertCubeStableCube_iff {ε : ℝ} {x z : HilbertCube} :
    z ∈ hilbertCubeStableCube ε x ↔
      (∀ i : ℤ, i < 0 → (z i : ℝ) ∈ Set.Icc ((x i : ℝ) - ε) ((x i : ℝ) + ε)) ∧
        (∀ i : ℤ, 0 ≤ i → z i = x i) := Iff.rfl

/-- For $\varepsilon \ge 0$, every point $x$ belongs to $D^s_\varepsilon(x)$. -/
theorem self_mem_hilbertCubeStableCube {ε : ℝ} (hε : 0 ≤ ε) (x : HilbertCube) :
    x ∈ hilbertCubeStableCube ε x :=
  ⟨fun _ _ ↦ ⟨by linarith, by linarith⟩, fun _ _ ↦ rfl⟩

/-- The local unstable cube $D^u_\varepsilon(x)$ in `HilbertCube`, consisting of sequences with
$z_i = x_i$ for $i < 0$ and $z_i \in [x_i - \varepsilon, x_i + \varepsilon] \cap [0, 1]$ for
$i \ge 0$. -/
def hilbertCubeUnstableCube (ε : ℝ) (x : HilbertCube) : Set HilbertCube :=
  {z : HilbertCube |
    (∀ i : ℤ, i < 0 → z i = x i) ∧
      (∀ i : ℤ, 0 ≤ i → (z i : ℝ) ∈ Set.Icc ((x i : ℝ) - ε) ((x i : ℝ) + ε))}

/-- Definitional unfolding of `hilbertCubeUnstableCube`. -/
lemma hilbertCubeUnstableCube_def (ε : ℝ) (x : HilbertCube) :
    hilbertCubeUnstableCube ε x =
      {z : HilbertCube |
        (∀ i : ℤ, i < 0 → z i = x i) ∧
          (∀ i : ℤ, 0 ≤ i → (z i : ℝ) ∈ Set.Icc ((x i : ℝ) - ε) ((x i : ℝ) + ε))} := rfl

/-- Membership characterization for `hilbertCubeUnstableCube`. -/
@[simp, grind =]
lemma mem_hilbertCubeUnstableCube_iff {ε : ℝ} {x z : HilbertCube} :
    z ∈ hilbertCubeUnstableCube ε x ↔
      (∀ i : ℤ, i < 0 → z i = x i) ∧
        (∀ i : ℤ, 0 ≤ i → (z i : ℝ) ∈ Set.Icc ((x i : ℝ) - ε) ((x i : ℝ) + ε)) := Iff.rfl

/-- For $\varepsilon \ge 0$, every point $x$ belongs to $D^u_\varepsilon(x)$. -/
theorem self_mem_hilbertCubeUnstableCube {ε : ℝ} (hε : 0 ≤ ε) (x : HilbertCube) :
    x ∈ hilbertCubeUnstableCube ε x :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨by linarith, by linarith⟩⟩

private def unitIntervalSlice (ε : ℝ) (u : unitInterval) : Set unitInterval :=
  {v : unitInterval | (v : ℝ) ∈ Set.Icc ((u : ℝ) - ε) ((u : ℝ) + ε)}

private lemma mem_unitIntervalSlice_iff {ε : ℝ} {u v : unitInterval} :
    v ∈ unitIntervalSlice ε u ↔ (v : ℝ) ∈ Set.Icc ((u : ℝ) - ε) ((u : ℝ) + ε) := Iff.rfl

private lemma isCompact_unitIntervalSlice (ε : ℝ) (u : unitInterval) :
    IsCompact (unitIntervalSlice ε u) :=
  (isClosed_Icc.preimage continuous_subtype_val).isCompact

private lemma isConnected_unitIntervalSlice {ε : ℝ} (hε : 0 ≤ ε) (u : unitInterval) :
    IsConnected (unitIntervalSlice ε u) := by
  refine ⟨⟨u, by simp [unitIntervalSlice, hε]⟩, ?_⟩
  have hord : (unitIntervalSlice ε u).OrdConnected := ⟨fun a ha b hb c hc ↦ ⟨by
    have hca : (a : ℝ) ≤ (c : ℝ) := hc.1
    linarith [ha.1], by
    have hcb : (c : ℝ) ≤ (b : ℝ) := hc.2
    linarith [hb.2]⟩⟩
  exact hord.isPreconnected

private lemma hilbertCubeStableCube_eq_image_pi (ε : ℝ) (x : HilbertCube) :
    hilbertCubeStableCube ε x =
      hilbertCubeHomeomorph.symm ''
        Set.pi Set.univ (fun i : ℤ ↦ if i < 0 then unitIntervalSlice ε (x i) else {x i}) := by
  rw [Homeomorph.image_symm]
  ext z
  simp only [mem_hilbertCubeStableCube_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    forall_true_left, hilbertCubeHomeomorph_apply]
  refine ⟨fun ⟨hneg, hpos⟩ i ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · by_cases hi : i < 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      exact mem_unitIntervalSlice_iff.mpr (hneg i hi)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      exact hpos i (by omega)
  · have hi' := h i
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hi h')] at hi'
    exact mem_unitIntervalSlice_iff.mp hi'
  · have hi' := h i
    rwa [ite_eq_right_iff.mpr (fun h' ↦ absurd h' (by omega))] at hi'

private lemma hilbertCubeUnstableCube_eq_image_pi (ε : ℝ) (x : HilbertCube) :
    hilbertCubeUnstableCube ε x =
      hilbertCubeHomeomorph.symm ''
        Set.pi Set.univ (fun i : ℤ ↦ if 0 ≤ i then unitIntervalSlice ε (x i) else {x i}) := by
  rw [Homeomorph.image_symm]
  ext z
  simp only [mem_hilbertCubeUnstableCube_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    forall_true_left, hilbertCubeHomeomorph_apply]
  refine ⟨fun ⟨hneg, hpos⟩ i ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · by_cases hi : 0 ≤ i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      exact mem_unitIntervalSlice_iff.mpr (hpos i hi)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      exact hneg i (by omega)
  · have hi' := h i
    rwa [ite_eq_right_iff.mpr (fun h' ↦ absurd h' (by omega))] at hi'
  · have hi' := h i
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hi h')] at hi'
    exact mem_unitIntervalSlice_iff.mp hi'

/-- Every local stable cube $D^s_\varepsilon(x)$ is compact in `HilbertCube`. -/
theorem isCompact_hilbertCubeStableCube (ε : ℝ) (x : HilbertCube) :
    IsCompact (hilbertCubeStableCube ε x) := by
  rw [hilbertCubeStableCube_eq_image_pi]
  refine (isCompact_univ_pi fun i ↦ ?_).image hilbertCubeHomeomorph.symm.continuous
  split_ifs
  · exact isCompact_unitIntervalSlice ε (x i)
  · exact isCompact_singleton

/-- For $\varepsilon \ge 0$, every local stable cube $D^s_\varepsilon(x)$ is connected in
`HilbertCube`. -/
theorem isConnected_hilbertCubeStableCube {ε : ℝ} (hε : 0 ≤ ε) (x : HilbertCube) :
    IsConnected (hilbertCubeStableCube ε x) := by
  rw [hilbertCubeStableCube_eq_image_pi]
  refine (isConnected_univ_pi.mpr fun i ↦ ?_).image _
    hilbertCubeHomeomorph.symm.continuous.continuousOn
  split_ifs
  · exact isConnected_unitIntervalSlice hε (x i)
  · exact isConnected_singleton

/-- Every local unstable cube $D^u_\varepsilon(x)$ is compact in `HilbertCube`. -/
theorem isCompact_hilbertCubeUnstableCube (ε : ℝ) (x : HilbertCube) :
    IsCompact (hilbertCubeUnstableCube ε x) := by
  rw [hilbertCubeUnstableCube_eq_image_pi]
  refine (isCompact_univ_pi fun i ↦ ?_).image hilbertCubeHomeomorph.symm.continuous
  split_ifs
  · exact isCompact_unitIntervalSlice ε (x i)
  · exact isCompact_singleton

/-- For $\varepsilon \ge 0$, every local unstable cube $D^u_\varepsilon(x)$ is connected in
`HilbertCube`. -/
theorem isConnected_hilbertCubeUnstableCube {ε : ℝ} (hε : 0 ≤ ε) (x : HilbertCube) :
    IsConnected (hilbertCubeUnstableCube ε x) := by
  rw [hilbertCubeUnstableCube_eq_image_pi]
  refine (isConnected_univ_pi.mpr fun i ↦ ?_).image _
    hilbertCubeHomeomorph.symm.continuous.continuousOn
  split_ifs
  · exact isConnected_unitIntervalSlice hε (x i)
  · exact isConnected_singleton

private lemma exists_unitInterval_step {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (u : unitInterval) :
    ∃ v : unitInterval,
      (v : ℝ) ∈ Set.Icc ((u : ℝ) - ε) ((u : ℝ) + ε) ∧ |(v : ℝ) - (u : ℝ)| = ε := by
  have hu := u.2
  by_cases hhalf : (u : ℝ) ≤ 1 / 2
  · refine ⟨⟨(u : ℝ) + ε, by linarith [hu.1], by linarith⟩,
      ⟨by linarith, le_rfl⟩, ?_⟩
    rw [add_sub_cancel_left, abs_of_pos hε0]
  · push Not at hhalf
    refine ⟨⟨(u : ℝ) - ε, by linarith, by linarith [hu.2]⟩,
      ⟨le_rfl, by linarith⟩, ?_⟩
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε0]

private lemma dist_zpow_stableCube_le {ε : ℝ} (x : HilbertCube) (n : ℕ)
    {y z : HilbertCube} (hy : y ∈ hilbertCubeStableCube ε x) (hz : z ∈ hilbertCubeStableCube ε x) :
    dist ((hilbertCubeShift ^ (n : ℤ)) y) ((hilbertCubeShift ^ (n : ℤ)) z) ≤
      (2 * ε) / (2 : ℝ) ^ n := by
  rw [dist_hilbertCubeShift_zpow_eq,
    tsum_int_eq_nat_add_neg (summable_hilbertCubeShift_zpow_term (n : ℤ) y z)]
  have hpos_zero : (∑' m : ℕ,
      |(y (m : ℤ) : ℝ) - (z (m : ℤ) : ℝ)| / (2 : ℝ) ^ ((m : ℤ) - (n : ℤ)).natAbs) = 0 := by
    have hall : ∀ m : ℕ,
        |(y (m : ℤ) : ℝ) - (z (m : ℤ) : ℝ)| / (2 : ℝ) ^ ((m : ℤ) - (n : ℤ)).natAbs = 0 :=
      fun m ↦ by
        rw [hy.2 (m : ℤ) (Int.natCast_nonneg m), hz.2 (m : ℤ) (Int.natCast_nonneg m),
          sub_self, abs_zero, zero_div]
    simp only [hall, tsum_zero]
  have hneg_le : (∑' m : ℕ,
      |(y (-((m + 1 : ℕ) : ℤ)) : ℝ) - (z (-((m + 1 : ℕ) : ℤ)) : ℝ)| /
        (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - (n : ℤ)).natAbs) ≤ (2 * ε) / (2 : ℝ) ^ n := by
    have hs : Summable (fun m : ℕ ↦ ((2 * ε) / (2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ (m + 1)) :=
      (summable_geometric_two.comp_injective (add_left_injective 1)).mul_left _
    have hle : ∀ m : ℕ,
        |(y (-((m + 1 : ℕ) : ℤ)) : ℝ) - (z (-((m + 1 : ℕ) : ℤ)) : ℝ)| /
          (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - (n : ℤ)).natAbs ≤
        ((2 * ε) / (2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
      have hsub : (-((m + 1 : ℕ) : ℤ) - (n : ℤ)).natAbs = n + (m + 1) := by omega
      have hyi := hy.1 (-((m + 1 : ℕ) : ℤ)) (by omega)
      have hzi := hz.1 (-((m + 1 : ℕ) : ℤ)) (by omega)
      have habs : |(y (-((m + 1 : ℕ) : ℤ)) : ℝ) - (z (-((m + 1 : ℕ) : ℤ)) : ℝ)| ≤ 2 * ε := by
        rw [abs_le]
        constructor <;> linarith [hyi.1, hyi.2, hzi.1, hzi.2]
      rw [hsub, pow_add, ← div_div, div_eq_mul_inv, ← inv_pow, ← one_div]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right habs (pow_nonneg (by norm_num) n))
        (pow_nonneg (by norm_num) _)
    have hgeom : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) = 1 := by
      simpa only [Int.natAbs_neg, Int.natAbs_natCast] using tsum_two_pow_neg_natAbs_neg
    calc ∑' m : ℕ,
          |(y (-((m + 1 : ℕ) : ℤ)) : ℝ) - (z (-((m + 1 : ℕ) : ℤ)) : ℝ)| /
            (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - (n : ℤ)).natAbs
        ≤ ∑' m : ℕ, ((2 * ε) / (2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ (m + 1) :=
          (summable_int_iff_nat.mp (summable_hilbertCubeShift_zpow_term (n : ℤ) y z)).2.tsum_le_tsum
            hle hs
      _ = ((2 * ε) / (2 : ℝ) ^ n) * ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) :=
          (summable_geometric_two.comp_injective (add_left_injective 1)).tsum_mul_left _
      _ = (2 * ε) / (2 : ℝ) ^ n := by rw [hgeom, mul_one]
  linarith

private lemma dist_neg_zpow_unstableCube_le {ε : ℝ} (x : HilbertCube) (n : ℕ)
    {y z : HilbertCube} (hy : y ∈ hilbertCubeUnstableCube ε x)
    (hz : z ∈ hilbertCubeUnstableCube ε x) :
    dist ((hilbertCubeShift ^ (-(n : ℤ))) y) ((hilbertCubeShift ^ (-(n : ℤ))) z) ≤
      (4 * ε) / (2 : ℝ) ^ n := by
  rw [dist_hilbertCubeShift_zpow_eq,
    tsum_int_eq_nat_add_neg (summable_hilbertCubeShift_zpow_term (-(n : ℤ)) y z)]
  have hneg_zero : (∑' m : ℕ,
      |(y (-((m + 1 : ℕ) : ℤ)) : ℝ) - (z (-((m + 1 : ℕ) : ℤ)) : ℝ)| /
        (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - -(n : ℤ)).natAbs) = 0 := by
    have hall : ∀ m : ℕ,
        |(y (-((m + 1 : ℕ) : ℤ)) : ℝ) - (z (-((m + 1 : ℕ) : ℤ)) : ℝ)| /
          (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - -(n : ℤ)).natAbs = 0 := fun m ↦ by
      rw [hy.1 (-((m + 1 : ℕ) : ℤ)) (by omega), hz.1 (-((m + 1 : ℕ) : ℤ)) (by omega),
        sub_self, abs_zero, zero_div]
    simp only [hall, tsum_zero]
  have hpos_le : (∑' m : ℕ,
      |(y (m : ℤ) : ℝ) - (z (m : ℤ) : ℝ)| / (2 : ℝ) ^ ((m : ℤ) - -(n : ℤ)).natAbs) ≤
      (4 * ε) / (2 : ℝ) ^ n := by
    have hs : Summable (fun m : ℕ ↦ ((2 * ε) / (2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ m) :=
      summable_geometric_two.mul_left _
    have hle : ∀ m : ℕ,
        |(y (m : ℤ) : ℝ) - (z (m : ℤ) : ℝ)| / (2 : ℝ) ^ ((m : ℤ) - -(n : ℤ)).natAbs ≤
        ((2 * ε) / (2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ m := fun m ↦ by
      have hadd : ((m : ℤ) - -(n : ℤ)).natAbs = n + m := by omega
      have hyi := hy.2 (m : ℤ) (Int.natCast_nonneg m)
      have hzi := hz.2 (m : ℤ) (Int.natCast_nonneg m)
      have habs : |(y (m : ℤ) : ℝ) - (z (m : ℤ) : ℝ)| ≤ 2 * ε := by
        rw [abs_le]
        constructor <;> linarith [hyi.1, hyi.2, hzi.1, hzi.2]
      rw [hadd, pow_add, ← div_div, div_eq_mul_inv, ← inv_pow, ← one_div]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right habs (pow_nonneg (by norm_num) n))
        (pow_nonneg (by norm_num) _)
    calc ∑' m : ℕ,
          |(y (m : ℤ) : ℝ) - (z (m : ℤ) : ℝ)| / (2 : ℝ) ^ ((m : ℤ) - -(n : ℤ)).natAbs
        ≤ ∑' m : ℕ, ((2 * ε) / (2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ m :=
          (summable_int_iff_nat.mp
            (summable_hilbertCubeShift_zpow_term (-(n : ℤ)) y z)).1.tsum_le_tsum hle hs
      _ = ((2 * ε) / (2 : ℝ) ^ n) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m :=
          summable_geometric_two.tsum_mul_left _
      _ = (4 * ε) / (2 : ℝ) ^ n := by
          rw [tsum_geometric_two]
          ring
  linarith

/-- Diameter bounds $\varepsilon \le \mathrm{diam}(D^s_\varepsilon(x)) \le 4\varepsilon$ for every
$\varepsilon \in (0, 1/4)$ and $x \in [0, 1]^{\mathbb{Z}}$. -/
theorem diam_hilbertCubeStableCube_mem_Icc {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (x : HilbertCube) :
    Metric.diam (hilbertCubeStableCube ε x) ∈ Set.Icc ε (4 * ε) := by
  refine ⟨?_, ?_⟩
  · choose v hv_mem hv_dist using fun i : ℤ ↦ exists_unitInterval_step hε0 (by linarith) (x i)
    let y : HilbertCube := fun i ↦ if i < 0 then v i else x i
    have hy : y ∈ hilbertCubeStableCube ε x := by
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · dsimp only [y]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
        exact hv_mem i
      · dsimp only [y]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    have hdist : dist x y = ε := by
      rw [dist_hilbertCube_eq, tsum_int_eq_nat_add_neg (summable_hilbertCubeDist_term x y)]
      have hpos_zero :
          (∑' n : ℕ, |(x (n : ℤ) : ℝ) - (y (n : ℤ) : ℝ)| / (2 : ℝ) ^ ((n : ℤ)).natAbs) = 0 := by
        have hall : ∀ n : ℕ,
            |(x (n : ℤ) : ℝ) - (y (n : ℤ) : ℝ)| / (2 : ℝ) ^ ((n : ℤ)).natAbs = 0 := fun n ↦ by
          rw [hy.2 (n : ℤ) (Int.natCast_nonneg n), sub_self, abs_zero, zero_div]
        simp only [hall, tsum_zero]
      have hneg_eq :
          (∑' n : ℕ, |(x (-((n + 1 : ℕ) : ℤ)) : ℝ) - (y (-((n + 1 : ℕ) : ℤ)) : ℝ)| /
            (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)).natAbs) = ε := by
        have hall : ∀ n : ℕ,
            |(x (-((n + 1 : ℕ) : ℤ)) : ℝ) - (y (-((n + 1 : ℕ) : ℤ)) : ℝ)| /
              (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)).natAbs =
            ε * (1 / 2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)).natAbs := fun n ↦ by
          have hlt : (-((n + 1 : ℕ) : ℤ)) < 0 := by omega
          have hyval : y (-((n + 1 : ℕ) : ℤ)) = v (-((n + 1 : ℕ) : ℤ)) := by
            dsimp only [y]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
          rw [hyval, abs_sub_comm, hv_dist, div_eq_mul_inv, ← inv_pow, ← one_div]
        simp_rw [hall]
        rw [(summable_int_iff_nat.mp summable_two_pow_neg_natAbs).2.tsum_mul_left,
          tsum_two_pow_neg_natAbs_neg, mul_one]
      linarith
    calc ε = dist x y := hdist.symm
      _ ≤ Metric.diam (hilbertCubeStableCube ε x) :=
        Metric.dist_le_diam_of_mem (isCompact_hilbertCubeStableCube ε x).isBounded
          (self_mem_hilbertCubeStableCube hε0.le x) hy
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz ↦ ?_
    have h0 := dist_zpow_stableCube_le x 0 hy hz
    simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply, pow_zero, div_one] at h0
    linarith

/-- Diameter bounds $\varepsilon \le \mathrm{diam}(D^u_\varepsilon(x)) \le 4\varepsilon$ for every
$\varepsilon \in (0, 1/4)$ and $x \in [0, 1]^{\mathbb{Z}}$. -/
theorem diam_hilbertCubeUnstableCube_mem_Icc {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (x : HilbertCube) :
    Metric.diam (hilbertCubeUnstableCube ε x) ∈ Set.Icc ε (4 * ε) := by
  refine ⟨?_, ?_⟩
  · choose v hv_mem hv_dist using fun i : ℤ ↦ exists_unitInterval_step hε0 (by linarith) (x i)
    let y : HilbertCube := fun i ↦ if 0 ≤ i then v i else x i
    have hy : y ∈ hilbertCubeUnstableCube ε x := by
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · dsimp only [y]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      · dsimp only [y]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
        exact hv_mem i
    have hdist : dist x y = 2 * ε := by
      rw [dist_hilbertCube_eq, tsum_int_eq_nat_add_neg (summable_hilbertCubeDist_term x y)]
      have hneg_zero :
          (∑' n : ℕ, |(x (-((n + 1 : ℕ) : ℤ)) : ℝ) - (y (-((n + 1 : ℕ) : ℤ)) : ℝ)| /
            (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)).natAbs) = 0 := by
        have hall : ∀ n : ℕ,
            |(x (-((n + 1 : ℕ) : ℤ)) : ℝ) - (y (-((n + 1 : ℕ) : ℤ)) : ℝ)| /
              (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)).natAbs = 0 := fun n ↦ by
          rw [hy.1 (-((n + 1 : ℕ) : ℤ)) (by omega), sub_self, abs_zero, zero_div]
        simp only [hall, tsum_zero]
      have hpos_eq :
          (∑' n : ℕ, |(x (n : ℤ) : ℝ) - (y (n : ℤ) : ℝ)| / (2 : ℝ) ^ ((n : ℤ)).natAbs) =
            2 * ε := by
        have hall : ∀ n : ℕ,
            |(x (n : ℤ) : ℝ) - (y (n : ℤ) : ℝ)| / (2 : ℝ) ^ ((n : ℤ)).natAbs =
              ε * (1 / 2 : ℝ) ^ ((n : ℤ)).natAbs := fun n ↦ by
          have hge : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
          have hyval : y (n : ℤ) = v (n : ℤ) := by
            dsimp only [y]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hge h)]
          rw [hyval, abs_sub_comm, hv_dist, div_eq_mul_inv, ← inv_pow, ← one_div]
        simp_rw [hall]
        rw [(summable_int_iff_nat.mp summable_two_pow_neg_natAbs).1.tsum_mul_left,
          tsum_two_pow_neg_natAbs_nonneg]
        ring
      linarith
    calc ε ≤ 2 * ε := by linarith
      _ = dist x y := hdist.symm
      _ ≤ Metric.diam (hilbertCubeUnstableCube ε x) :=
        Metric.dist_le_diam_of_mem (isCompact_hilbertCubeUnstableCube ε x).isBounded
          (self_mem_hilbertCubeUnstableCube hε0.le x) hy
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz ↦ ?_
    have h0 := dist_neg_zpow_unstableCube_le x 0 hy hz
    simpa only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply, pow_zero,
      div_one] using h0

end LocalCubes

/-! ### Proposition 3.15: Uniform contraction of $D^s_\varepsilon(x)$ and $D^u_\varepsilon(x)$ -/

section Prop315

private noncomputable def uniformCubeContractionTime (ε r : ℝ) : ℕ :=
  Nat.ceil (4 * ε / r) + 1

private lemma four_mul_div_two_pow_le {ε r : ℝ} (hr0 : 0 < r) {n : ℕ}
    (hn : uniformCubeContractionTime ε r ≤ n) :
    (4 * ε) / (2 : ℝ) ^ n ≤ r := by
  have hceil : 4 * ε / r ≤ (Nat.ceil (4 * ε / r) : ℝ) := Nat.le_ceil _
  have hn_cast : (Nat.ceil (4 * ε / r) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h4e_le : 4 * ε ≤ r * (2 : ℝ) ^ n := by
    have h1 : 4 * ε ≤ (Nat.ceil (4 * ε / r) : ℝ) * r := (div_le_iff₀ hr0).mp hceil
    nlinarith
  exact (div_le_iff₀ (by positivity)).mpr h4e_le

private lemma tendsto_uniformCubeContractionTime {ε : ℝ} (hε0 : 0 < ε) :
    Tendsto (uniformCubeContractionTime ε) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  rw [tendsto_atTop]
  intro N
  have hb_pos : (0 : ℝ) < (4 * ε) / (N + 1 : ℝ) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hb_pos] with r hr
  have h1 : (N + 1 : ℝ) < 4 * ε / r := by
    rw [lt_div_iff₀ hr.1]
    have h2 : r * (N + 1 : ℝ) < 4 * ε := (lt_div_iff₀ (by positivity : (0 : ℝ) < N + 1)).mp hr.2
    linarith
  have hceil : (N + 1 : ℝ) < (Nat.ceil (4 * ε / r) : ℝ) := h1.trans_le (Nat.le_ceil _)
  have hnat : N + 1 ≤ Nat.ceil (4 * ε / r) := by
    by_contra hlt
    push Not at hlt
    have hcast : (Nat.ceil (4 * ε / r) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil _ ≤ N)
    linarith
  dsimp only [uniformCubeContractionTime]
  omega

/-- **Proposition 3.15 (`\label{sigmaunif}`, `arXiv:2512.08677v1`)**: For each
$\varepsilon \in (0, 1/4)$ and $r \in (0, \varepsilon)$, there exists $k_r \in \mathbb{N}$ such that
$\mathrm{diam}(\sigma^n(D^s_\varepsilon(x))) \le r$ and
$\mathrm{diam}(\sigma^{-n}(D^u_\varepsilon(x))) \le r$ for every $x \in [0, 1]^{\mathbb{Z}}$ and
$n \ge k_r$. -/
theorem hilbertCubeShift_uniform_cube_contraction {ε r : ℝ} (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (hr0 : 0 < r) (_hrε : r < ε) :
    ∃ k : ℕ, ∀ x : HilbertCube, ∀ n ≥ k,
      Metric.diam ((hilbertCubeShift ^ (n : ℤ)) '' hilbertCubeStableCube ε x) ≤ r ∧
        Metric.diam ((hilbertCubeShift ^ (-(n : ℤ))) '' hilbertCubeUnstableCube ε x) ≤ r := by
  refine ⟨uniformCubeContractionTime ε r, fun x n hn ↦ ⟨?_, ?_⟩⟩
  · refine Metric.diam_le_of_forall_dist_le hr0.le ?_
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    have h1 := dist_zpow_stableCube_le x n hy hz
    have h2 : (2 * ε) / (2 : ℝ) ^ n ≤ (4 * ε) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans (h2.trans (four_mul_div_two_pow_le hr0 hn))
  · refine Metric.diam_le_of_forall_dist_le hr0.le ?_
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact (dist_neg_zpow_unstableCube_le x n hy hz).trans (four_mul_div_two_pow_le hr0 hn)

end Prop315

/-! ### Proposition 3.16: Erratum counterexample and sharp repaired statements -/

section Prop316

/-- The spliced sequence $z_{(x, y)} \in [0, 1]^{\mathbb{Z}}$ agreeing with $x$ on $i \ge 0$
and with $y$ on $i < 0$. -/
def hilbertCubeSplice (x y : HilbertCube) : HilbertCube :=
  fun i ↦ if 0 ≤ i then x i else y i

/-- Definitional unfolding of `hilbertCubeSplice`. -/
lemma hilbertCubeSplice_def (x y : HilbertCube) :
    hilbertCubeSplice x y = fun i ↦ if 0 ≤ i then x i else y i := rfl

/-- Evaluation of `hilbertCubeSplice` at nonnegative indices $i \ge 0$. -/
@[simp, grind =]
lemma hilbertCubeSplice_of_nonneg (x y : HilbertCube) {i : ℤ} (hi : 0 ≤ i) :
    hilbertCubeSplice x y i = x i := by
  dsimp only [hilbertCubeSplice]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]

/-- Evaluation of `hilbertCubeSplice` at negative indices $i < 0$. -/
@[simp, grind =]
lemma hilbertCubeSplice_of_neg (x y : HilbertCube) {i : ℤ} (hi : i < 0) :
    hilbertCubeSplice x y i = y i := by
  dsimp only [hilbertCubeSplice]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

/-- A point $z \in [0, 1]^{\mathbb{Z}}$ lies in $D^s_\varepsilon(x) \cap D^u_\varepsilon(y)$ if and
only if $z = z_{(x, y)}$ and $|x_i - y_i| \le \varepsilon$ for every $i \in \mathbb{Z}$. -/
theorem mem_hilbertCubeStableCube_inter_hilbertCubeUnstableCube_iff {ε : ℝ}
    {x y z : HilbertCube} :
    z ∈ hilbertCubeStableCube ε x ∩ hilbertCubeUnstableCube ε y ↔
      z = hilbertCubeSplice x y ∧ ∀ i : ℤ, |(x i : ℝ) - (y i : ℝ)| ≤ ε := by
  constructor
  · rintro ⟨hzs, hzu⟩
    have hzeq : z = hilbertCubeSplice x y := by
      ext i
      by_cases hi : 0 ≤ i
      · rw [hzs.2 i hi, hilbertCubeSplice_of_nonneg x y hi]
      · rw [hzu.1 i (by omega), hilbertCubeSplice_of_neg x y (by omega)]
    refine ⟨hzeq, fun i ↦ ?_⟩
    rw [abs_le]
    by_cases hi : 0 ≤ i
    · have hxi := hzu.2 i hi
      rw [hzs.2 i hi] at hxi
      constructor <;> linarith [hxi.1, hxi.2]
    · have hyi := hzs.1 i (by omega)
      rw [hzu.1 i (by omega)] at hyi
      constructor <;> linarith [hyi.1, hyi.2]
  · rintro ⟨rfl, hsup⟩
    refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ hilbertCubeSplice_of_nonneg x y hi⟩,
      ⟨fun i hi ↦ hilbertCubeSplice_of_neg x y hi, fun i hi ↦ ?_⟩⟩
    · rw [hilbertCubeSplice_of_neg x y hi]
      have habs := abs_le.mp (hsup i)
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    · rw [hilbertCubeSplice_of_nonneg x y hi]
      have habs := abs_le.mp (hsup i)
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- The intersection $D^s_\varepsilon(x) \cap D^u_\varepsilon(y)$ is nonempty if and only if
$|x_i - y_i| \le \varepsilon$ for every $i \in \mathbb{Z}$. -/
theorem hilbertCubeStableCube_inter_hilbertCubeUnstableCube_nonempty_iff {ε : ℝ}
    {x y : HilbertCube} :
    (hilbertCubeStableCube ε x ∩ hilbertCubeUnstableCube ε y).Nonempty ↔
      ∀ i : ℤ, |(x i : ℝ) - (y i : ℝ)| ≤ ε := by
  refine ⟨fun ⟨z, hz⟩ ↦ (mem_hilbertCubeStableCube_inter_hilbertCubeUnstableCube_iff.mp hz).2,
    fun hsup ↦ ⟨hilbertCubeSplice x y,
      mem_hilbertCubeStableCube_inter_hilbertCubeUnstableCube_iff.mpr ⟨rfl, hsup⟩⟩⟩

/-- **Source erratum counterexample (Proposition 3.16, `arXiv:2512.08677v1`)**: For any
$\varepsilon \in (0, 1/4)$ and any $\delta > 0$, there exist $x, y \in [0, 1]^{\mathbb{Z}}$ with
$d(x, y) < \delta$ such that $D^s_\varepsilon(x) \cap D^u_\varepsilon(y) = \emptyset$. -/
theorem not_hilbertCubeShift_cube_lps :
    ¬ ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), ∃ δ ∈ Set.Ioo (0 : ℝ) ε,
      ∀ x y : HilbertCube, dist x y < δ →
        (hilbertCubeStableCube ε x ∩ hilbertCubeUnstableCube ε y).Nonempty := by
  intro hall
  obtain ⟨δ, hδ, hxy⟩ := hall (1 / 8) ⟨by norm_num, by norm_num⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < δ := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).eventually (gt_mem_nhds hδ.1))
    exact ⟨N, hN N le_rfl⟩
  let y : HilbertCube := fun i ↦
    if i = (N : ℤ) then ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
    else ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hdist : dist hilbertCubeZero y = (1 / 2 : ℝ) ^ N := by
    rw [dist_hilbertCube_eq]
    have hsupp : ∀ i : ℤ, i ∉ ({(N : ℤ)} : Finset ℤ) →
        |(hilbertCubeZero i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ i.natAbs = 0 := by
      intro i hi
      rw [Finset.mem_singleton] at hi
      dsimp only [y]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      change |(0 : ℝ) - 0| / (2 : ℝ) ^ i.natAbs = 0
      simp
    rw [tsum_eq_sum hsupp, Finset.sum_singleton]
    dsimp only [y]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Int.natAbs_natCast]
    change |(0 : ℝ) - 1| / (2 : ℝ) ^ N = (1 / 2 : ℝ) ^ N
    rw [zero_sub, abs_neg, abs_one, one_div_pow]
  have hne := hxy hilbertCubeZero y (hdist.trans_lt hN)
  have hsup := hilbertCubeStableCube_inter_hilbertCubeUnstableCube_nonempty_iff.mp hne (N : ℤ)
  dsimp only [y] at hsup
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hsup
  change |(0 : ℝ) - 1| ≤ 1 / 8 at hsup
  rw [zero_sub, abs_neg, abs_one] at hsup
  linarith

private lemma hilbertCubeShift_pos_zpow_comp (k n : ℕ) (w : HilbertCube) :
    (hilbertCubeShift ^ (n : ℤ)) ((hilbertCubeShift ^ (k : ℤ)) w) =
      (hilbertCubeShift ^ ((k + n : ℕ) : ℤ)) w := by
  rw [Nat.cast_add, add_comm, homeomorph_zpow_add_apply]

private lemma hilbertCubeShift_neg_zpow_comp (k n : ℕ) (w : HilbertCube) :
    (hilbertCubeShift ^ (-(n : ℤ))) ((hilbertCubeShift ^ (-(k : ℤ))) w) =
      (hilbertCubeShift ^ (-((k + n : ℕ) : ℤ))) w := by
  rw [Nat.cast_add, neg_add, add_comm, homeomorph_zpow_add_apply]

/-- **Repaired Proposition 3.16, Part I (`arXiv:2512.08677v1`)**: For each
$\varepsilon \in (0, 1/4)$, with $\underline{k} = (k_r)_{r > 0}$ satisfying $k_r \to +\infty$ as
$r \to 0^+$, the inclusion
$D^s_\varepsilon(x) \cap D^u_\varepsilon(y) \subseteq \Gamma_{2\varepsilon, \underline{k}}(x, y)$
holds for all $x, y \in [0, 1]^{\mathbb{Z}}$, and $D^s_\varepsilon(x) \cap D^u_\varepsilon(y)$ is
nonempty whenever $\sup_{i \in \mathbb{Z}} |x_i - y_i| \le \varepsilon$. -/
theorem hilbertCubeShift_cube_lps_of_sup_dist_le_and_subset_jet {ε : ℝ} (hε0 : 0 < ε)
    (_hε4 : ε < 1 / 4) :
    ∃ k : ℝ → ℕ, Tendsto k (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      ∀ x y : HilbertCube,
        hilbertCubeStableCube ε x ∩ hilbertCubeUnstableCube ε y ⊆
          uniformAsympLPSJet hilbertCubeShift (2 * ε) k x y ∧
        ((∀ i : ℤ, |(x i : ℝ) - (y i : ℝ)| ≤ ε) →
          (hilbertCubeStableCube ε x ∩ hilbertCubeUnstableCube ε y).Nonempty) := by
  refine ⟨uniformCubeContractionTime ε, tendsto_uniformCubeContractionTime hε0,
    fun x y ↦ ⟨fun z ⟨hzs, hzu⟩ ↦ ?_,
      hilbertCubeStableCube_inter_hilbertCubeUnstableCube_nonempty_iff.mpr⟩⟩
  rw [mem_uniformAsympLPSJet_iff]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun r hr0 ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rw [mem_stableSet_iff]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_zpow_stableCube_le x n (self_mem_hilbertCubeStableCube hε0.le x) hzs) ?_
    simpa only [zero_add] using tendsto_const_div_two_pow_add (2 * ε) 0
  · rw [mem_localStableSet_iff]
    intro n
    have h1 := dist_zpow_stableCube_le x n (self_mem_hilbertCubeStableCube hε0.le x) hzs
    have h2 : (2 * ε) / (2 : ℝ) ^ n ≤ 2 * ε :=
      div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    linarith
  · rw [mem_unstableSet_iff]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_neg_zpow_unstableCube_le y n (self_mem_hilbertCubeUnstableCube hε0.le y) hzu)
      ?_
    simpa only [zero_add] using tendsto_const_div_two_pow_add (4 * ε) 0
  · rw [mem_localUnstableSet_iff]
    intro n
    rw [dist_hilbertCubeShift_zpow_eq,
      tsum_int_eq_nat_add_neg (summable_hilbertCubeShift_zpow_term (-(n : ℤ)) y z)]
    have hneg0 : (∑' m : ℕ,
        |(y (-((m + 1 : ℕ) : ℤ)) : ℝ) - (z (-((m + 1 : ℕ) : ℤ)) : ℝ)| /
          (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - -(n : ℤ)).natAbs) = 0 := by
      have hall : ∀ m : ℕ,
          |(y (-((m + 1 : ℕ) : ℤ)) : ℝ) - (z (-((m + 1 : ℕ) : ℤ)) : ℝ)| /
            (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - -(n : ℤ)).natAbs = 0 := fun m ↦ by
        rw [hzu.1 (-((m + 1 : ℕ) : ℤ)) (by omega), sub_self, abs_zero, zero_div]
      simp only [hall, tsum_zero]
    have hpos2 : (∑' m : ℕ,
        |(y (m : ℤ) : ℝ) - (z (m : ℤ) : ℝ)| / (2 : ℝ) ^ ((m : ℤ) - -(n : ℤ)).natAbs) ≤
        2 * ε := by
      have hs : Summable (fun m : ℕ ↦ ε * (1 / 2 : ℝ) ^ m) := summable_geometric_two.mul_left _
      have hlem : ∀ m : ℕ,
          |(y (m : ℤ) : ℝ) - (z (m : ℤ) : ℝ)| / (2 : ℝ) ^ ((m : ℤ) - -(n : ℤ)).natAbs ≤
          ε * (1 / 2 : ℝ) ^ m := fun m ↦ by
        have hmi := hzu.2 (m : ℤ) (Int.natCast_nonneg m)
        have habs : |(y (m : ℤ) : ℝ) - (z (m : ℤ) : ℝ)| ≤ ε := by
          rw [abs_le]; constructor <;> linarith [hmi.1, hmi.2]
        calc |(y (m : ℤ) : ℝ) - (z (m : ℤ) : ℝ)| / (2 : ℝ) ^ ((m : ℤ) - -(n : ℤ)).natAbs
            ≤ ε / (2 : ℝ) ^ m := by
              refine div_le_div₀ hε0.le habs (by positivity) ?_
              exact pow_le_pow_right₀ (by norm_num) (by omega)
          _ = ε * (1 / 2 : ℝ) ^ m := by rw [div_eq_mul_inv, ← inv_pow, ← one_div]
      calc ∑' m : ℕ,
            |(y (m : ℤ) : ℝ) - (z (m : ℤ) : ℝ)| / (2 : ℝ) ^ ((m : ℤ) - -(n : ℤ)).natAbs
          ≤ ∑' m : ℕ, ε * (1 / 2 : ℝ) ^ m :=
            (summable_int_iff_nat.mp
              (summable_hilbertCubeShift_zpow_term (-(n : ℤ)) y z)).1.tsum_le_tsum hlem hs
        _ = ε * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := summable_geometric_two.tsum_mul_left _
        _ = 2 * ε := by rw [tsum_geometric_two]; ring
    linarith
  · rw [mem_stableSet_iff]
    simp_rw [hilbertCubeShift_pos_zpow_comp]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_zpow_stableCube_le x (uniformCubeContractionTime ε r + n)
        (self_mem_hilbertCubeStableCube hε0.le x) hzs)
      (tendsto_const_div_two_pow_add (2 * ε) (uniformCubeContractionTime ε r))
  · rw [mem_localStableSet_iff]
    intro n
    rw [hilbertCubeShift_pos_zpow_comp, hilbertCubeShift_pos_zpow_comp]
    have h1 := dist_zpow_stableCube_le x (uniformCubeContractionTime ε r + n)
      (self_mem_hilbertCubeStableCube hε0.le x) hzs
    have h2 : (2 * ε) / (2 : ℝ) ^ (uniformCubeContractionTime ε r + n) ≤
        (4 * ε) / (2 : ℝ) ^ (uniformCubeContractionTime ε r) := by
      have hp : (2 : ℝ) ^ (uniformCubeContractionTime ε r) ≤
          (2 : ℝ) ^ (uniformCubeContractionTime ε r + n) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
      calc (2 * ε) / (2 : ℝ) ^ (uniformCubeContractionTime ε r + n)
          ≤ (4 * ε) / (2 : ℝ) ^ (uniformCubeContractionTime ε r + n) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (4 * ε) / (2 : ℝ) ^ (uniformCubeContractionTime ε r) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hp
    exact h1.trans (h2.trans (four_mul_div_two_pow_le hr0 le_rfl))
  · rw [mem_unstableSet_iff]
    simp_rw [hilbertCubeShift_neg_zpow_comp]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_neg_zpow_unstableCube_le y (uniformCubeContractionTime ε r + n)
        (self_mem_hilbertCubeUnstableCube hε0.le y) hzu)
      (tendsto_const_div_two_pow_add (4 * ε) (uniformCubeContractionTime ε r))
  · rw [mem_localUnstableSet_iff]
    intro n
    rw [hilbertCubeShift_neg_zpow_comp, hilbertCubeShift_neg_zpow_comp]
    have h1 := dist_neg_zpow_unstableCube_le y (uniformCubeContractionTime ε r + n)
      (self_mem_hilbertCubeUnstableCube hε0.le y) hzu
    have h2 : (4 * ε) / (2 : ℝ) ^ (uniformCubeContractionTime ε r + n) ≤
        (4 * ε) / (2 : ℝ) ^ (uniformCubeContractionTime ε r) := by
      have hp : (2 : ℝ) ^ (uniformCubeContractionTime ε r) ≤
          (2 : ℝ) ^ (uniformCubeContractionTime ε r + n) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hp
    exact h1.trans (h2.trans (four_mul_div_two_pow_le hr0 le_rfl))

private lemma dist_zpow_splice_left_le (x y : HilbertCube) (n : ℕ) :
    dist ((hilbertCubeShift ^ (n : ℤ)) x) ((hilbertCubeShift ^ (n : ℤ)) (hilbertCubeSplice x y)) ≤
      dist x y / (2 : ℝ) ^ n := by
  rw [dist_hilbertCubeShift_zpow_eq,
    tsum_int_eq_nat_add_neg (summable_hilbertCubeShift_zpow_term (n : ℤ) x (hilbertCubeSplice x y)),
    dist_hilbertCube_eq, tsum_int_eq_nat_add_neg (summable_hilbertCubeDist_term x y)]
  have hpos_zero : (∑' m : ℕ,
      |(x (m : ℤ) : ℝ) - (hilbertCubeSplice x y (m : ℤ) : ℝ)| /
        (2 : ℝ) ^ ((m : ℤ) - (n : ℤ)).natAbs) = 0 := by
    have hall : ∀ m : ℕ,
        |(x (m : ℤ) : ℝ) - (hilbertCubeSplice x y (m : ℤ) : ℝ)| /
          (2 : ℝ) ^ ((m : ℤ) - (n : ℤ)).natAbs = 0 := fun m ↦ by
      rw [hilbertCubeSplice_of_nonneg x y (Int.natCast_nonneg m), sub_self, abs_zero, zero_div]
    simp only [hall, tsum_zero]
  have hneg_eq : (∑' m : ℕ,
      |(x (-((m + 1 : ℕ) : ℤ)) : ℝ) - (hilbertCubeSplice x y (-((m + 1 : ℕ) : ℤ)) : ℝ)| /
        (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - (n : ℤ)).natAbs) =
      (∑' m : ℕ, |(x (-((m + 1 : ℕ) : ℤ)) : ℝ) - (y (-((m + 1 : ℕ) : ℤ)) : ℝ)| /
        (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)).natAbs) / (2 : ℝ) ^ n := by
    have hall : ∀ m : ℕ,
        |(x (-((m + 1 : ℕ) : ℤ)) : ℝ) - (hilbertCubeSplice x y (-((m + 1 : ℕ) : ℤ)) : ℝ)| /
          (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - (n : ℤ)).natAbs =
        (|(x (-((m + 1 : ℕ) : ℤ)) : ℝ) - (y (-((m + 1 : ℕ) : ℤ)) : ℝ)| /
          (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)).natAbs) * ((1 / 2 : ℝ) ^ n) := fun m ↦ by
      have hsub : (-((m + 1 : ℕ) : ℤ) - (n : ℤ)).natAbs =
          (-((m + 1 : ℕ) : ℤ)).natAbs + n := by omega
      rw [hilbertCubeSplice_of_neg x y (by omega), hsub, pow_add, ← div_div, div_eq_mul_inv,
        ← inv_pow, ← one_div]
    simp_rw [hall]
    rw [(summable_int_iff_nat.mp (summable_hilbertCubeDist_term x y)).2.tsum_mul_right,
      one_div_pow, one_div, ← div_eq_mul_inv]
  have hnonneg_sum : 0 ≤ ∑' m : ℕ,
      |(x (m : ℤ) : ℝ) - (y (m : ℤ) : ℝ)| / (2 : ℝ) ^ ((m : ℤ)).natAbs :=
    tsum_nonneg (fun _ ↦ div_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) _))
  rw [hpos_zero, hneg_eq, zero_add, add_div]
  exact le_add_of_nonneg_of_le (div_nonneg hnonneg_sum (pow_nonneg (by norm_num) n)) le_rfl

private lemma dist_neg_zpow_splice_right_le (x y : HilbertCube) (n : ℕ) :
    dist ((hilbertCubeShift ^ (-(n : ℤ))) y)
        ((hilbertCubeShift ^ (-(n : ℤ))) (hilbertCubeSplice x y)) ≤
      dist x y / (2 : ℝ) ^ n := by
  rw [dist_hilbertCubeShift_zpow_eq,
    tsum_int_eq_nat_add_neg
      (summable_hilbertCubeShift_zpow_term (-(n : ℤ)) y (hilbertCubeSplice x y)),
    dist_hilbertCube_eq, tsum_int_eq_nat_add_neg (summable_hilbertCubeDist_term x y)]
  have hneg_zero : (∑' m : ℕ,
      |(y (-((m + 1 : ℕ) : ℤ)) : ℝ) - (hilbertCubeSplice x y (-((m + 1 : ℕ) : ℤ)) : ℝ)| /
        (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - -(n : ℤ)).natAbs) = 0 := by
    have hall : ∀ m : ℕ,
        |(y (-((m + 1 : ℕ) : ℤ)) : ℝ) - (hilbertCubeSplice x y (-((m + 1 : ℕ) : ℤ)) : ℝ)| /
          (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - -(n : ℤ)).natAbs = 0 := fun m ↦ by
      rw [hilbertCubeSplice_of_neg x y (by omega), sub_self, abs_zero, zero_div]
    simp only [hall, tsum_zero]
  have hpos_eq : (∑' m : ℕ,
      |(y (m : ℤ) : ℝ) - (hilbertCubeSplice x y (m : ℤ) : ℝ)| /
        (2 : ℝ) ^ ((m : ℤ) - -(n : ℤ)).natAbs) =
      (∑' m : ℕ, |(x (m : ℤ) : ℝ) - (y (m : ℤ) : ℝ)| /
        (2 : ℝ) ^ ((m : ℤ)).natAbs) / (2 : ℝ) ^ n := by
    have hall : ∀ m : ℕ,
        |(y (m : ℤ) : ℝ) - (hilbertCubeSplice x y (m : ℤ) : ℝ)| /
          (2 : ℝ) ^ ((m : ℤ) - -(n : ℤ)).natAbs =
        (|(x (m : ℤ) : ℝ) - (y (m : ℤ) : ℝ)| /
          (2 : ℝ) ^ ((m : ℤ)).natAbs) * ((1 / 2 : ℝ) ^ n) := fun m ↦ by
      have hadd : ((m : ℤ) - -(n : ℤ)).natAbs = ((m : ℤ)).natAbs + n := by omega
      rw [hilbertCubeSplice_of_nonneg x y (Int.natCast_nonneg m), abs_sub_comm, hadd, pow_add,
        ← div_div, div_eq_mul_inv, ← inv_pow, ← one_div]
    simp_rw [hall]
    rw [(summable_int_iff_nat.mp (summable_hilbertCubeDist_term x y)).1.tsum_mul_right,
      one_div_pow, one_div, ← div_eq_mul_inv]
  have hneg_sum : 0 ≤ ∑' m : ℕ,
      |(x (-((m + 1 : ℕ) : ℤ)) : ℝ) - (y (-((m + 1 : ℕ) : ℤ)) : ℝ)| /
        (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)).natAbs :=
    tsum_nonneg (fun _ ↦ div_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) _))
  rw [hneg_zero, hpos_eq, add_zero, add_div]
  exact le_add_of_le_of_nonneg le_rfl (div_nonneg hneg_sum (pow_nonneg (by norm_num) n))

/-- **Repaired Proposition 3.16, Part II (`arXiv:2512.08677v1`)**: For each $\varepsilon > 0$,
taking $\delta = \varepsilon / 4 \in (0, \varepsilon)$ and
$k_r = \lceil 4\varepsilon / r \rceil + 1$ ($k_r \to +\infty$ as $r \to 0^+$), whenever
$d(x, y) < \delta$ the spliced sequence $z_{(x, y)}$ belongs directly to
$\Gamma_{\varepsilon, \underline{k}}(x, y)$. -/
theorem hilbertCubeShift_splice_lps {ε : ℝ} (hε0 : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ε, ∃ k : ℝ → ℕ, Tendsto k (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      ∀ x y : HilbertCube, dist x y < δ →
        hilbertCubeSplice x y ∈ uniformAsympLPSJet hilbertCubeShift ε k x y := by
  refine ⟨ε / 4, ⟨by positivity, by linarith⟩, uniformCubeContractionTime ε,
    tendsto_uniformCubeContractionTime hε0, fun x y hxy ↦ ?_⟩
  rw [mem_uniformAsympLPSJet_iff]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun r hr0 ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rw [mem_stableSet_iff]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (dist_zpow_splice_left_le x y) ?_
    simpa only [zero_add] using tendsto_const_div_two_pow_add (dist x y) 0
  · rw [mem_localStableSet_iff]
    intro n
    have h1 := dist_zpow_splice_left_le x y n
    have h2 : dist x y / (2 : ℝ) ^ n ≤ dist x y :=
      div_le_self dist_nonneg (one_le_pow₀ (by norm_num))
    linarith
  · rw [mem_unstableSet_iff]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (dist_neg_zpow_splice_right_le x y) ?_
    simpa only [zero_add] using tendsto_const_div_two_pow_add (dist x y) 0
  · rw [mem_localUnstableSet_iff]
    intro n
    have h1 := dist_neg_zpow_splice_right_le x y n
    have h2 : dist x y / (2 : ℝ) ^ n ≤ dist x y :=
      div_le_self dist_nonneg (one_le_pow₀ (by norm_num))
    linarith
  · rw [mem_stableSet_iff]
    simp_rw [hilbertCubeShift_pos_zpow_comp]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_zpow_splice_left_le x y (uniformCubeContractionTime ε r + n))
      (tendsto_const_div_two_pow_add (dist x y) (uniformCubeContractionTime ε r))
  · rw [mem_localStableSet_iff]
    intro n
    rw [hilbertCubeShift_pos_zpow_comp, hilbertCubeShift_pos_zpow_comp]
    have h1 := dist_zpow_splice_left_le x y (uniformCubeContractionTime ε r + n)
    have h2 : dist x y / (2 : ℝ) ^ (uniformCubeContractionTime ε r + n) ≤
        (4 * ε) / (2 : ℝ) ^ (uniformCubeContractionTime ε r) := by
      have hp : (2 : ℝ) ^ (uniformCubeContractionTime ε r) ≤
          (2 : ℝ) ^ (uniformCubeContractionTime ε r + n) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
      calc dist x y / (2 : ℝ) ^ (uniformCubeContractionTime ε r + n)
          ≤ (4 * ε) / (2 : ℝ) ^ (uniformCubeContractionTime ε r + n) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (4 * ε) / (2 : ℝ) ^ (uniformCubeContractionTime ε r) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hp
    exact h1.trans (h2.trans (four_mul_div_two_pow_le hr0 le_rfl))
  · rw [mem_unstableSet_iff]
    simp_rw [hilbertCubeShift_neg_zpow_comp]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_neg_zpow_splice_right_le x y (uniformCubeContractionTime ε r + n))
      (tendsto_const_div_two_pow_add (dist x y) (uniformCubeContractionTime ε r))
  · rw [mem_localUnstableSet_iff]
    intro n
    rw [hilbertCubeShift_neg_zpow_comp, hilbertCubeShift_neg_zpow_comp]
    have h1 := dist_neg_zpow_splice_right_le x y (uniformCubeContractionTime ε r + n)
    have h2 : dist x y / (2 : ℝ) ^ (uniformCubeContractionTime ε r + n) ≤
        (4 * ε) / (2 : ℝ) ^ (uniformCubeContractionTime ε r) := by
      have hp : (2 : ℝ) ^ (uniformCubeContractionTime ε r) ≤
          (2 : ℝ) ^ (uniformCubeContractionTime ε r + n) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
      calc dist x y / (2 : ℝ) ^ (uniformCubeContractionTime ε r + n)
          ≤ (4 * ε) / (2 : ℝ) ^ (uniformCubeContractionTime ε r + n) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (4 * ε) / (2 : ℝ) ^ (uniformCubeContractionTime ε r) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hp
    exact h1.trans (h2.trans (four_mul_div_two_pow_le hr0 le_rfl))

end Prop316

end Papers.arxiv_2512_08677
