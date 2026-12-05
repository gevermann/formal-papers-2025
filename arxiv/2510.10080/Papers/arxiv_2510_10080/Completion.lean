module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghan Kim, "Metric Topologies on Multiset
   Spaces as Topological Monoids and Their Group Completion", arXiv:2510.10080 (v1),
   https://arxiv.org/abs/2510.10080v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10080.SymmetricPowerTopology
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Completion

import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Topological Properties and $\ell^1$-Multiset Completion of $\mathbb{N}[X]$

Formalization of Section 4 of Donghan Kim, *Metric Topologies on Multiset Spaces as Topological
Monoids and Their Group Completion* (`arXiv:2510.10080v1`), proved under standard Lean axioms:

- Proposition 4.1: `isConnected_range_ofSym`,
  `connectedSpace_multisetSpace`, `isPathConnected_range_ofSym`, `pathConnectedSpace_multisetSpace`.
- Example 4.2: `incompleteSeq`, `cauchySeq_incompleteSeq`,
  `not_completeSpace_multisetSpace_real`.
- Definition 4.3 & Lemma 4.4:
  `L1Seq`, `summable_dist_perm`, `tsum_dist_perm_le`, `l1PseudoDist`, `l1PseudoDist_nonneg`,
  `l1PseudoDist_self`, `l1PseudoDist_comm`, `l1PseudoDist_triangle`, `instPseudoMetricSpaceL1Seq`.
- Definition 4.5: `l1SeqSetoid`, `L1MultisetSpace`, `l1Dist`,
  `instMetricSpaceL1MultisetSpace`, `erratum2_xSeq`, `erratum2_ySeq`,
  `l1PseudoDist_erratum2_eq_zero`, `erratum2_not_finite_base_diff`,
  `l1PseudoDist_eq_zero_iff_offBaseCount`.
- Remark 4.6 & Lemma 4.7: `L1MultisetSpace.ofMultisetSpace`,
  `isometry_ofMultisetSpace`.
- Proposition 4.8: `completeSpace_l1MultisetSpace`.
- Proposition 4.9: `denseRange_ofMultisetSpace`.
- Theorem 4.10: `completionIsometryEquiv`,
  `completionIsometryEquiv_coe`.

## Formalization Notes

In `arXiv:2510.10080v1`, Definition 4.5 (`\label{def:complete_criterion}`, lines 1180–1182)
claims $\tilde d_\ell(\mathbf{x}, \mathbf{y}) = 0$ iff $\mathbf{x}$ and $\mathbf{y}$ differ by a
bijection of $\mathbb{N}$ and inserting/removing *finitely* many copies of $e$. This fails for
infinitely many basepoints: on $(\mathbb{R}, 0)$, $\mathbf{x} = (2^{-(k+1)})$ and
$\mathbf{y} = (0, 2^{-1}, 0, 2^{-2}, \dots)$ have $\tilde d_\ell(\mathbf{x}, \mathbf{y}) = 0$
(`l1PseudoDist_erratum2_eq_zero`), yet $\mathbf{x}$ has no $0$s while $\mathbf{y}$ has infinitely
many (`erratum2_not_finite_base_diff`). Over a metric space `X`, the exact criterion is equality of
off-basepoint fiber cardinalities `{i | f i = z}.encard = {i | g i = z}.encard` for all `z ≠ e`
(`l1PseudoDist_eq_zero_iff_offBaseCount`).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2510_10080

/-! ### Connectedness and path-connectedness of $\mathbb{N}[X]$ -/

section Connectedness

private lemma base_mem_range_ofSym {X : Type*} (e : X) (n : ℕ) :
    (0 : MultisetSpace X e) ∈ Set.range (MultisetSpace.ofSym e n) :=
  ⟨Sym.replicate n e, MultisetSpace.ext (inclSym_replicate_base e n)⟩

/-- Each symmetric-power image `Set.range (MultisetSpace.ofSym e n)` is connected when `X` is
connected. -/
theorem isConnected_range_ofSym {X : Type*} [MetricSpace X] [ConnectedSpace X] (e : X) (n : ℕ) :
    IsConnected (Set.range (MultisetSpace.ofSym e n)) := by
  have hSym : ConnectedSpace (Sym X n) := Sym.ofFn_surjective.connectedSpace Sym.continuous_ofFn
  exact isConnected_range (continuous_multisetSpace_ofSym e n)

/-- If `X` is connected, then `MultisetSpace X e` is connected (`prop:SPX_connectedness_family`,
item `(i)`). -/
theorem connectedSpace_multisetSpace (X : Type*) [MetricSpace X] [ConnectedSpace X] (e : X) :
    ConnectedSpace (MultisetSpace X e) := by
  refine connectedSpace_iff_connectedComponent.mpr ⟨(0 : MultisetSpace X e), ?_⟩
  refine Set.eq_univ_of_forall fun u ↦ ?_
  obtain ⟨n, s, rfl⟩ := u.exists_ofSym
  exact (isConnected_range_ofSym e (n + 1)).subset_connectedComponent
    (base_mem_range_ofSym e (n + 1)) ⟨symPad e s, MultisetSpace.ofSym_cons_base e n s⟩

/-- Each symmetric-power image `Set.range (MultisetSpace.ofSym e n)` is path-connected when `X`
is path-connected. -/
theorem isPathConnected_range_ofSym {X : Type*} [MetricSpace X] [PathConnectedSpace X]
    (e : X) (n : ℕ) : IsPathConnected (Set.range (MultisetSpace.ofSym e n)) := by
  have hSym : PathConnectedSpace (Sym X n) :=
    Sym.ofFn_surjective.pathConnectedSpace Sym.continuous_ofFn
  exact isPathConnected_range (continuous_multisetSpace_ofSym e n)

/-- If `X` is path-connected, then `MultisetSpace X e` is path-connected
(`prop:SPX_connectedness_family`, item `(ii)`). -/
theorem pathConnectedSpace_multisetSpace (X : Type*) [MetricSpace X] [PathConnectedSpace X]
    (e : X) : PathConnectedSpace (MultisetSpace X e) := by
  refine pathConnectedSpace_iff_eq.mpr ⟨(0 : MultisetSpace X e), ?_⟩
  refine Set.eq_univ_of_forall fun u ↦ ?_
  obtain ⟨n, s, rfl⟩ := u.exists_ofSym
  exact (isPathConnected_range_ofSym e (n + 1)).subset_pathComponent
    (base_mem_range_ofSym e (n + 1)) ⟨symPad e s, MultisetSpace.ofSym_cons_base e n s⟩

end Connectedness

/-! ### Incompleteness of $\mathbb{N}[\mathbb{R}]$ -/

section Incompleteness

private lemma sum_range_half_pow_succ (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma summable_half_pow_succ : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) := by
  refine summable_of_sum_range_le (c := 1) (fun _ ↦ by positivity) fun N ↦ ?_
  rw [sum_range_half_pow_succ]
  have := (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N); linarith

private lemma tsum_half_pow_succ_le_one : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  rw [sum_range_half_pow_succ]
  have := (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N); linarith

/-- The finite multiset $[2^{-1}, 2^{-2}, \dots, 2^{-n}] \in \mathbb{N}[\mathbb{R}]$ with
basepoint `0` (`example:incomplete`). -/
noncomputable def incompleteSeq (n : ℕ) : MultisetSpace ℝ (0 : ℝ) :=
  MultisetSpace.ofSym 0 n (Sym.ofFn fun i : Fin n ↦ (1 / 2 : ℝ) ^ ((i : ℕ) + 1))

private lemma incompleteSeq_succ (n : ℕ) :
    incompleteSeq (n + 1) = incompleteSeq n + MultisetSpace.ofPoint 0 ((1 / 2 : ℝ) ^ (n + 1)) := by
  apply MultisetSpace.ext; apply PointedMultiset.ext_multiplicity; intro x hx
  simp only [incompleteSeq, MultisetSpace.val_ofSym, MultisetSpace.val_add,
    MultisetSpace.val_ofPoint, ofPoint_def, inclSym_add, multiplicity_inclSym_of_ne hx,
    Sym.coe_append, Sym.coe_ofFn, Sym.coe_replicate, Multiset.count_add]
  rw [List.ofFn_succ', List.concat_eq_append, ← Multiset.coe_add, Multiset.count_add,
    Multiset.replicate_one]
  simp [Multiset.count_singleton, add_comm]

private lemma dist_incompleteSeq_succ (n : ℕ) :
    dist (incompleteSeq n) (incompleteSeq (n + 1)) = (1 / 2 : ℝ) ^ (n + 1) := by
  have h1 : dist (incompleteSeq n) (incompleteSeq (n + 1)) =
      dist 0 (MultisetSpace.ofPoint 0 ((1 / 2 : ℝ) ^ (n + 1))) := by
    conv_lhs => rw [← add_zero (incompleteSeq n), incompleteSeq_succ]
    exact MultisetSpace.dist_add_left _ _ _
  rw [h1, dist_comm, MultisetSpace.dist_ofPoint_zero, Real.dist_eq, sub_zero,
    abs_of_pos (by positivity)]

/-- The sequence `incompleteSeq` is Cauchy in `MultisetSpace ℝ 0` (`example:incomplete`). -/
theorem cauchySeq_incompleteSeq : CauchySeq incompleteSeq :=
  cauchySeq_of_dist_le_of_summable (fun n ↦ (1 / 2 : ℝ) ^ (n + 1))
    (fun n ↦ (dist_incompleteSeq_succ n).le) summable_half_pow_succ

private lemma dist_incompleteSeq_ge_of_ofSym (m : ℕ) (g : Fin m → ℝ) {k : ℕ} (hk : m + 1 ≤ k) :
    (1 / 2 : ℝ) ^ (m + 1) ≤
      dist (incompleteSeq k) (MultisetSpace.ofSym 0 m (Sym.ofFn g)) := by
  let f : Fin k → ℝ := fun i ↦ (1 / 2 : ℝ) ^ ((i : ℕ) + 1)
  let gpad : Fin k → ℝ := fun j ↦ if hj : (j : ℕ) < m then g ⟨j, hj⟩ else 0
  have hpad : symPadIter (0 : ℝ) (by omega : m ≤ k) (Sym.ofFn g) = Sym.ofFn gpad :=
    symPadIter_ofFn 0 (by omega) g
  change (1 / 2 : ℝ) ^ (m + 1) ≤
    dist (MultisetSpace.ofSym 0 k (Sym.ofFn f)) (MultisetSpace.ofSym 0 m (Sym.ofFn g))
  rw [MultisetSpace.dist_ofSym_eq_symDist 0 (le_refl k) (by omega), symPadIter_rfl, hpad]
  obtain ⟨σ, hσ⟩ := exists_perm_eq_symDist f gpad
  rw [← hσ]
  have hex : ∃ a : Fin (m + 1), m ≤ (σ (Fin.castLE hk a) : ℕ) := by
    by_contra hall; push Not at hall
    let r : Fin (m + 1) → Fin m := fun a ↦ ⟨(σ (Fin.castLE hk a) : ℕ), hall a⟩
    have hinj : Function.Injective r := fun a b hab ↦
      Fin.castLE_injective hk (σ.injective (Fin.ext (congrArg Fin.val hab : (r a).1 = (r b).1)))
    have hcard := Fintype.card_le_of_injective r hinj; simp at hcard
  obtain ⟨a, ha⟩ := hex
  let i₀ : Fin k := Fin.castLE hk a
  have hg₀ : gpad (σ i₀) = 0 := dite_eq_right (not_lt.mpr ha)
  have hsingle : dist (f i₀) (gpad (σ i₀)) ≤ ∑ i : Fin k, dist (f i) (gpad (σ i)) :=
    Finset.single_le_sum (f := fun i ↦ dist (f i) (gpad (σ i)))
      (fun _ _ ↦ dist_nonneg) (Finset.mem_univ i₀)
  rw [hg₀, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hsingle
  exact (pow_le_pow_of_le_one (by positivity) (by norm_num)
    (Nat.succ_le_succ (Nat.le_of_lt_succ a.2))).trans hsingle

/-- `MultisetSpace ℝ 0` is not complete (`example:incomplete`), even though `ℝ` is complete. -/
theorem not_completeSpace_multisetSpace_real :
    ¬ CompleteSpace (MultisetSpace ℝ (0 : ℝ)) := by
  intro _
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete cauchySeq_incompleteSeq
  obtain ⟨m, t, rfl⟩ := L.exists_ofSym; obtain ⟨g, rfl⟩ := Sym.ofFn_surjective t
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨N, hN⟩ := hL ((1 / 2 : ℝ) ^ (m + 1)) (by positivity)
  have hlt := hN (max N (m + 1)) (le_max_left N (m + 1))
  have hge := dist_incompleteSeq_ge_of_ofSym m g (le_max_right N (m + 1))
  linarith

end Incompleteness

/-! ### $\ell^1$ sequences and the extended matching pseudometric $\tilde d_\ell$ -/

section L1Sequences

/-- The set $X^\ast$ of sequences `f : ℕ → X` with finite $\ell^1$ distance to the basepoint `e`
(`def:l1_pseudometric`). -/
def L1Seq (X : Type*) [PseudoMetricSpace X] (e : X) : Type _ :=
  { f : ℕ → X // Summable fun i : ℕ ↦ dist (f i) e }

namespace L1Seq

/-- Extensionality for `L1Seq X e`. -/
@[ext]
theorem ext {X : Type*} [PseudoMetricSpace X] {e : X} {f g : L1Seq X e}
    (h : ∀ i : ℕ, f.1 i = g.1 i) : f = g := Subtype.ext (funext h)

/-- Constant basepoint sequence `(e, e, …)` in `L1Seq X e`. -/
def base (X : Type*) [PseudoMetricSpace X] (e : X) : L1Seq X e := ⟨fun _ ↦ e, by simp⟩

@[simp, grind =]
theorem base_apply {X : Type*} [PseudoMetricSpace X] (e : X) (i : ℕ) : (base X e).1 i = e := rfl

/-- Pullback of an `L1Seq X e` along a permutation `σ : Equiv.Perm ℕ`. -/
def permute {X : Type*} [PseudoMetricSpace X] {e : X} (f : L1Seq X e) (σ : Equiv.Perm ℕ) :
    L1Seq X e := ⟨fun i ↦ f.1 (σ i), σ.summable_iff.mpr f.2⟩

@[simp, grind =]
theorem permute_apply {X : Type*} [PseudoMetricSpace X] {e : X}
    (f : L1Seq X e) (σ : Equiv.Perm ℕ) (i : ℕ) : (f.permute σ).1 i = f.1 (σ i) := rfl

end L1Seq

/-- For any two sequences `f, g : L1Seq X e` and any bijection `σ : Equiv.Perm ℕ`, the coordinate
distances `dist (f.1 i) (g.1 (σ i))` are summable (`def:l1_pseudometric`). -/
theorem summable_dist_perm {X : Type*} [PseudoMetricSpace X] {e : X}
    (f g : L1Seq X e) (σ : Equiv.Perm ℕ) :
    Summable fun i : ℕ ↦ dist (f.1 i) (g.1 (σ i)) := by
  have hgσ : Summable fun i : ℕ ↦ dist (g.1 (σ i)) e := σ.summable_iff.mpr g.2
  exact Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
    (fun i ↦ (dist_triangle (f.1 i) e (g.1 (σ i))).trans_eq (by rw [dist_comm e]))
    (f.2.add hgσ)

/-- Upper bound on the permuted coordinate distance sum by the sum of individual $\ell^1$ norms
(`def:l1_pseudometric`). -/
theorem tsum_dist_perm_le {X : Type*} [PseudoMetricSpace X] {e : X}
    (f g : L1Seq X e) (σ : Equiv.Perm ℕ) :
    (∑' i : ℕ, dist (f.1 i) (g.1 (σ i))) ≤
      (∑' i : ℕ, dist (f.1 i) e) + ∑' i : ℕ, dist (g.1 i) e := by
  have hgσ : Summable fun i : ℕ ↦ dist (g.1 (σ i)) e := σ.summable_iff.mpr g.2
  exact ((summable_dist_perm f g σ).tsum_le_tsum
    (fun i ↦ (dist_triangle (f.1 i) e (g.1 (σ i))).trans_eq (by rw [dist_comm e]))
    (f.2.add hgσ)).trans_eq
    ((f.2.tsum_add hgσ).trans (congrArg _ (σ.tsum_eq fun j ↦ dist (g.1 j) e)))

/-- The extended matching pseudometric $\tilde d_\ell(\mathbf{x}, \mathbf{y}) =
\inf_{\sigma \in S_\infty} \sum_{i=0}^\infty d(x_i, y_{\sigma(i)})$ (`def:l1_pseudometric`). -/
noncomputable def l1PseudoDist {X : Type*} [PseudoMetricSpace X] {e : X}
    (f g : L1Seq X e) : ℝ :=
  sInf (Set.range fun σ : Equiv.Perm ℕ ↦ ∑' i : ℕ, dist (f.1 i) (g.1 (σ i)))

/-- Definitional unfolding of `l1PseudoDist`. -/
theorem l1PseudoDist_def {X : Type*} [PseudoMetricSpace X] {e : X} (f g : L1Seq X e) :
    l1PseudoDist f g =
      sInf (Set.range fun σ : Equiv.Perm ℕ ↦ ∑' i : ℕ, dist (f.1 i) (g.1 (σ i))) := rfl

private lemma l1PseudoDist_bddBelow {X : Type*} [PseudoMetricSpace X] {e : X}
    (f g : L1Seq X e) :
    BddBelow (Set.range fun σ : Equiv.Perm ℕ ↦ ∑' i : ℕ, dist (f.1 i) (g.1 (σ i))) :=
  ⟨0, Set.forall_mem_range.mpr fun _ ↦ tsum_nonneg fun _ ↦ dist_nonneg⟩

/-- `l1PseudoDist f g` is bounded above by the permuted series for every `σ : Equiv.Perm ℕ`. -/
theorem l1PseudoDist_le {X : Type*} [PseudoMetricSpace X] {e : X}
    (f g : L1Seq X e) (σ : Equiv.Perm ℕ) :
    l1PseudoDist f g ≤ ∑' i : ℕ, dist (f.1 i) (g.1 (σ i)) :=
  csInf_le (l1PseudoDist_bddBelow f g) ⟨σ, rfl⟩

/-- Lower bound characterization of `l1PseudoDist f g`. -/
theorem le_l1PseudoDist {X : Type*} [PseudoMetricSpace X] {e : X}
    {f g : L1Seq X e} {r : ℝ}
    (hr : ∀ σ : Equiv.Perm ℕ, r ≤ ∑' i : ℕ, dist (f.1 i) (g.1 (σ i))) :
    r ≤ l1PseudoDist f g := le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr hr)

/-- `l1PseudoDist` is nonnegative (`lem:l1_pseudometric`). -/
theorem l1PseudoDist_nonneg {X : Type*} [PseudoMetricSpace X] {e : X} (f g : L1Seq X e) :
    0 ≤ l1PseudoDist f g := le_l1PseudoDist fun _ ↦ tsum_nonneg fun _ ↦ dist_nonneg

/-- `l1PseudoDist f f = 0` (`lem:l1_pseudometric`). -/
@[simp, grind =]
theorem l1PseudoDist_self {X : Type*} [PseudoMetricSpace X] {e : X} (f : L1Seq X e) :
    l1PseudoDist f f = 0 :=
  le_antisymm ((l1PseudoDist_le f f 1).trans_eq (by simp)) (l1PseudoDist_nonneg f f)

/-- `l1PseudoDist` is symmetric (`lem:l1_pseudometric`). -/
theorem l1PseudoDist_comm {X : Type*} [PseudoMetricSpace X] {e : X} (f g : L1Seq X e) :
    l1PseudoDist f g = l1PseudoDist g f := by
  have hle : ∀ u v : L1Seq X e, l1PseudoDist u v ≤ l1PseudoDist v u := fun u v ↦
    le_l1PseudoDist fun σ ↦ (l1PseudoDist_le u v σ⁻¹).trans_eq
      ((σ.tsum_eq fun i ↦ dist (u.1 i) (v.1 (σ⁻¹ i))).symm.trans
        (tsum_congr fun j ↦ by simp [dist_comm]))
  exact le_antisymm (hle f g) (hle g f)

/-- Reindexing an `L1Seq` by a permutation yields `l1PseudoDist`-distance `0`. -/
theorem l1PseudoDist_permute {X : Type*} [PseudoMetricSpace X] {e : X}
    (f : L1Seq X e) (σ : Equiv.Perm ℕ) :
    l1PseudoDist (f.permute σ) f = 0 := by
  refine le_antisymm ?_ (l1PseudoDist_nonneg _ _)
  have h0 : (∑' i : ℕ, dist ((f.permute σ).1 i) (f.1 (σ i))) = ∑' _i : ℕ, (0 : ℝ) :=
    tsum_congr fun i ↦ by simp [L1Seq.permute_apply]
  exact (l1PseudoDist_le (f.permute σ) f σ).trans_eq (h0.trans tsum_zero)

/-- `l1PseudoDist` satisfies the triangle inequality (`lem:l1_pseudometric`). -/
theorem l1PseudoDist_triangle {X : Type*} [PseudoMetricSpace X] {e : X} (f g h : L1Seq X e) :
    l1PseudoDist f h ≤ l1PseudoDist f g + l1PseudoDist g h := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨σ, rfl⟩, hσ⟩ := (csInf_lt_iff (l1PseudoDist_bddBelow f g)
    (Set.range_nonempty _)).mp (by linarith : l1PseudoDist f g < l1PseudoDist f g + ε / 2)
  obtain ⟨_, ⟨τ, rfl⟩, hτ⟩ := (csInf_lt_iff (l1PseudoDist_bddBelow g h)
    (Set.range_nonempty _)).mp (by linarith : l1PseudoDist g h < l1PseudoDist g h + ε / 2)
  let π : Equiv.Perm ℕ := σ.trans τ
  have hsum1 := summable_dist_perm f g σ
  have hsum2 : Summable fun i : ℕ ↦ dist (g.1 (σ i)) (h.1 (τ (σ i))) :=
    σ.summable_iff.mpr (summable_dist_perm g h τ)
  have htri : (∑' i : ℕ, dist (f.1 i) (h.1 (π i))) ≤
      (∑' i : ℕ, dist (f.1 i) (g.1 (σ i))) + ∑' j : ℕ, dist (g.1 j) (h.1 (τ j)) :=
    ((summable_dist_perm f h π).tsum_le_tsum
      (fun i ↦ dist_triangle (f.1 i) (g.1 (σ i)) (h.1 (τ (σ i)))) (hsum1.add hsum2)).trans_eq
      ((hsum1.tsum_add hsum2).trans
        (congrArg _ (σ.tsum_eq fun j ↦ dist (g.1 j) (h.1 (τ j)))))
  have hle := (l1PseudoDist_le f h π).trans htri
  linarith

/-- Pseudometric space instance on `L1Seq X e` (`lem:l1_pseudometric`). -/
noncomputable instance instPseudoMetricSpaceL1Seq {X : Type*} [PseudoMetricSpace X] {e : X} :
    PseudoMetricSpace (L1Seq X e) where
  dist := l1PseudoDist
  dist_self := l1PseudoDist_self
  dist_comm := l1PseudoDist_comm
  dist_triangle := l1PseudoDist_triangle

/-- Evaluation of `dist` on `L1Seq X e`. -/
theorem l1Seq_dist_def {X : Type*} [PseudoMetricSpace X] {e : X} (f g : L1Seq X e) :
    dist f g = l1PseudoDist f g := rfl

end L1Sequences

/-! ### $\ell^1$-multiset quotient $\overline{\mathbb{N}}[X]$ and zero-distance criterion -/

section L1Quotient

/-- Equivalence relation `l1PseudoDist f g = 0` on `L1Seq X e` (`def:complete_criterion`). -/
def l1SeqSetoid (X : Type*) [PseudoMetricSpace X] (e : X) : Setoid (L1Seq X e) where
  r f g := l1PseudoDist f g = 0
  iseqv :=
    { refl := l1PseudoDist_self
      symm := fun h ↦ (l1PseudoDist_comm _ _).trans h
      trans := fun {f g k} hfg hgk ↦ le_antisymm
        ((l1PseudoDist_triangle f g k).trans_eq (by rw [hfg, hgk, add_zero]))
        (l1PseudoDist_nonneg f k) }

/-- Equivalence in `l1SeqSetoid X e` holds iff `l1PseudoDist f g = 0`. -/
@[simp, grind =]
theorem l1SeqSetoid_r_iff {X : Type*} [PseudoMetricSpace X] {e : X} (f g : L1Seq X e) :
    (l1SeqSetoid X e).r f g ↔ l1PseudoDist f g = 0 := Iff.rfl

/-- The $\ell^1$-multiset space $\overline{\mathbb{N}}[X] = X^\ast / {\sim}$
(`def:complete_criterion`). -/
def L1MultisetSpace (X : Type*) [PseudoMetricSpace X] (e : X) : Type _ :=
  Quotient (l1SeqSetoid X e)

namespace L1MultisetSpace

/-- Quotient projection `L1Seq X e → L1MultisetSpace X e`. -/
def mk {X : Type*} [PseudoMetricSpace X] {e : X} (f : L1Seq X e) : L1MultisetSpace X e :=
  Quotient.mk (l1SeqSetoid X e) f

/-- Soundness for `L1MultisetSpace.mk`. -/
theorem sound {X : Type*} [PseudoMetricSpace X] {e : X} {f g : L1Seq X e}
    (h : l1PseudoDist f g = 0) : mk f = mk g := Quotient.sound h

/-- Exactness for `L1MultisetSpace.mk`. -/
theorem exact {X : Type*} [PseudoMetricSpace X] {e : X} {f g : L1Seq X e}
    (h : mk f = mk g) : l1PseudoDist f g = 0 := Quotient.exact h

/-- Induction principle for `L1MultisetSpace X e`. -/
@[elab_as_elim]
theorem ind {X : Type*} [PseudoMetricSpace X] {e : X}
    {motive : L1MultisetSpace X e → Prop} (h : ∀ f : L1Seq X e, motive (mk f))
    (u : L1MultisetSpace X e) : motive u := Quotient.ind h u

end L1MultisetSpace

/-- Congruence of `l1PseudoDist` under `l1PseudoDist = 0` equivalence. -/
theorem l1PseudoDist_congr {X : Type*} [PseudoMetricSpace X] {e : X}
    {f₁ f₂ g₁ g₂ : L1Seq X e} (hf : l1PseudoDist f₁ f₂ = 0) (hg : l1PseudoDist g₁ g₂ = 0) :
    l1PseudoDist f₁ g₁ = l1PseudoDist f₂ g₂ := by
  have hle : ∀ a₁ a₂ b₁ b₂ : L1Seq X e,
      l1PseudoDist a₁ a₂ = 0 → l1PseudoDist b₁ b₂ = 0 → l1PseudoDist a₁ b₁ ≤ l1PseudoDist a₂ b₂ :=
    fun a₁ a₂ b₁ b₂ ha hb ↦
      ((l1PseudoDist_triangle a₁ a₂ b₁).trans
        (add_le_add_right (l1PseudoDist_triangle a₂ b₂ b₁) _)).trans_eq
        (by rw [ha, l1PseudoDist_comm b₂ b₁, hb]; ring)
  exact le_antisymm (hle f₁ f₂ g₁ g₂ hf hg)
    (hle f₂ f₁ g₂ g₁ ((l1PseudoDist_comm f₂ f₁).trans hf) ((l1PseudoDist_comm g₂ g₁).trans hg))

/-- The extended matching distance $d_\ell$ on `L1MultisetSpace X e` (`def:complete_criterion`). -/
noncomputable def l1Dist {X : Type*} [PseudoMetricSpace X] {e : X} :
    L1MultisetSpace X e → L1MultisetSpace X e → ℝ :=
  Quotient.lift₂ l1PseudoDist fun _ _ _ _ hf hg ↦ l1PseudoDist_congr hf hg

/-- Evaluation of `l1Dist` on quotient representatives. -/
@[simp, grind =]
theorem l1Dist_mk {X : Type*} [PseudoMetricSpace X] {e : X} (f g : L1Seq X e) :
    l1Dist (L1MultisetSpace.mk f) (L1MultisetSpace.mk g) = l1PseudoDist f g := rfl

/-- Metric space instance on `L1MultisetSpace X e` induced by `l1Dist` (`def:complete_criterion`).
-/
noncomputable instance instMetricSpaceL1MultisetSpace {X : Type*} [PseudoMetricSpace X] {e : X} :
    MetricSpace (L1MultisetSpace X e) where
  dist := l1Dist
  dist_self u := L1MultisetSpace.ind l1PseudoDist_self u
  dist_comm u v := Quotient.inductionOn₂ u v l1PseudoDist_comm
  dist_triangle u v w := Quotient.inductionOn₃ u v w l1PseudoDist_triangle
  eq_of_dist_eq_zero {u v} := Quotient.inductionOn₂ u v fun _ _ h ↦ L1MultisetSpace.sound h

/-- Evaluation of `dist` on `L1MultisetSpace X e`. -/
theorem l1MultisetSpace_dist_def {X : Type*} [PseudoMetricSpace X] {e : X}
    (u v : L1MultisetSpace X e) : dist u v = l1Dist u v := rfl

/-! #### Erratum 2 counterexample and sharp zero-distance criterion -/

private lemma sum_range_two_mul_erratum2 (N : ℕ) :
    ∑ n ∈ Finset.range (2 * N), dist (if Even n then (0 : ℝ) else (1 / 2 : ℝ) ^ (n / 2 + 1)) 0 =
      ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [even_two_mul m, show ¬ Even (2 * m + 1) by simp, show (2 * m + 1) / 2 = m by omega,
      ↓reduceIte, dist_self, Real.dist_eq, sub_zero,
      abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1))]
    ring

private lemma sum_range_two_mul_half_pow (N M : ℕ) :
    ∑ j ∈ Finset.range (2 * M), (1 / 2 : ℝ) ^ (N + j / 2 + 1) =
      2 * ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ (N + m + 1) := by
  induction M with
  | zero => simp
  | succ r ih =>
    have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      show (2 * r) / 2 = r by omega, show (2 * r + 1) / 2 = r by omega]
    ring

/-- Counterexample sequence $\mathbf{x} = (2^{-(k+1)})_{k \in \mathbb{N}} \in \mathbb{R}^\ast$
with basepoint `0` (`def:complete_criterion`). -/
noncomputable def erratum2_xSeq : L1Seq ℝ (0 : ℝ) :=
  ⟨fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1), by
    simpa [Real.dist_eq, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (_ + 1))] using
      summable_half_pow_succ⟩

/-- Interleaved sequence $\mathbf{y} = (0, 2^{-1}, 0, 2^{-2}, \dots) \in \mathbb{R}^\ast$ with
infinitely many copies of the basepoint `0` (`def:complete_criterion`). -/
noncomputable def erratum2_ySeq : L1Seq ℝ (0 : ℝ) :=
  ⟨fun n : ℕ ↦ if Even n then 0 else (1 / 2 : ℝ) ^ (n / 2 + 1), by
    refine summable_of_sum_range_le (c := 1) (fun _ ↦ dist_nonneg) fun N ↦ ?_
    have hsub : ∑ n ∈ Finset.range N,
        dist (if Even n then (0 : ℝ) else (1 / 2 : ℝ) ^ (n / 2 + 1)) 0 ≤
        ∑ n ∈ Finset.range (2 * N),
          dist (if Even n then (0 : ℝ) else (1 / 2 : ℝ) ^ (n / 2 + 1)) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (fun _ _ _ ↦ dist_nonneg)
    rw [sum_range_two_mul_erratum2, sum_range_half_pow_succ] at hsub
    have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    linarith⟩

private def prefixInterleavePerm (N : ℕ) : Equiv.Perm ℕ where
  toFun k :=
    if k < N then 2 * k + 1
    else if k < 2 * N then 2 * (k - N)
    else k
  invFun m :=
    if m < 2 * N then
      if Even m then N + m / 2 else m / 2
    else m
  left_inv k := by
    dsimp only
    by_cases hk1 : k < N
    · simp only [hk1, show 2 * k + 1 < 2 * N by omega, show ¬ Even (2 * k + 1) by simp,
        ↓reduceIte]; omega
    · by_cases hk2 : k < 2 * N
      · simp only [hk1, hk2, show 2 * (k - N) < 2 * N by omega, even_two_mul (k - N),
          ↓reduceIte]; omega
      · simp only [hk1, hk2, ↓reduceIte]
  right_inv m := by
    dsimp only
    by_cases hm : m < 2 * N
    · have hdiv_lt : m / 2 < N := by omega
      by_cases hev : Even m
      · obtain ⟨j, rfl⟩ := hev
        simp only [hm, show Even (j + j) from ⟨j, rfl⟩, ↓reduceIte, show (j + j) / 2 = j by omega,
          show ¬ (N + j < N) by omega, show N + j < 2 * N by omega]
        omega
      · have hmod : m % 2 = 1 := Nat.not_even_iff.mp hev
        simp only [hm, hev, hdiv_lt, ↓reduceIte]; omega
    · simp only [hm, show ¬ (m < N) by omega, ↓reduceIte]

private lemma erratum2_ySeq_bound (n : ℕ) :
    dist (erratum2_ySeq.1 n) 0 ≤ (1 / 2 : ℝ) ^ (n / 2 + 1) := by
  change dist (if Even n then (0 : ℝ) else (1 / 2 : ℝ) ^ (n / 2 + 1)) 0 ≤ _
  split_ifs
  · simp
  · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]

private lemma summable_tail_shift {f : ℕ → ℝ} (hf : Summable f) (N : ℕ) :
    Summable fun k : ℕ ↦ f (N + k) :=
  hf.comp_injective (add_right_injective N)

private lemma tsum_half_pow_shift (N : ℕ) :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (N + k + 1)) ≤ (1 / 2 : ℝ) ^ N := by
  have hrewrite : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (N + k + 1)) =
      fun k : ℕ ↦ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1) := by
    funext k; rw [← pow_add]; ring_nf
  rw [hrewrite, tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left tsum_half_pow_succ_le_one (by positivity)).trans_eq (mul_one _)

private lemma sum_range_shifted_half_step_le (N M : ℕ) :
    ∑ k ∈ Finset.range M,
      (if k < N then (0 : ℝ) else (1 / 2 : ℝ) ^ (N + (k - N) / 2 + 1)) ≤
      2 * (1 / 2 : ℝ) ^ N := by
  have hleM : ∑ k ∈ Finset.range M,
      (if k < N then (0 : ℝ) else (1 / 2 : ℝ) ^ (N + (k - N) / 2 + 1)) ≤
      ∑ k ∈ Finset.range (N + 2 * M),
        (if k < N then (0 : ℝ) else (1 / 2 : ℝ) ^ (N + (k - N) / 2 + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ ↦ by split_ifs <;> positivity)
  have hsplit : ∑ k ∈ Finset.range (N + 2 * M),
      (if k < N then (0 : ℝ) else (1 / 2 : ℝ) ^ (N + (k - N) / 2 + 1)) =
      ∑ j ∈ Finset.range (2 * M), (1 / 2 : ℝ) ^ (N + j / 2 + 1) := by
    rw [Finset.sum_range_add,
      Finset.sum_eq_zero fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk), zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [ite_eq_right (show ¬ (N + j < N) by omega), Nat.add_sub_cancel_left]
  rw [hsplit, sum_range_two_mul_half_pow] at hleM
  have hgeom : ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ (N + m + 1) ≤ (1 / 2 : ℝ) ^ N :=
    (Summable.sum_le_tsum (Finset.range M) (fun _ _ ↦ by positivity)
      (summable_tail_shift summable_half_pow_succ N)).trans (tsum_half_pow_shift N)
  linarith

/-- Erratum 2 witness: `erratum2_xSeq` and `erratum2_ySeq` have `l1PseudoDist = 0`. -/
theorem l1PseudoDist_erratum2_eq_zero :
    l1PseudoDist erratum2_xSeq erratum2_ySeq = 0 := by
  refine le_antisymm ?_ (l1PseudoDist_nonneg _ _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 4))
    (by norm_num : (1 / 2 : ℝ) < 1)
  let σ := prefixInterleavePerm N
  have hsum := summable_dist_perm erratum2_xSeq erratum2_ySeq σ
  have hshift : (∑' i : ℕ, dist (erratum2_xSeq.1 i) (erratum2_ySeq.1 (σ i))) =
      (∑ i ∈ Finset.range N, dist (erratum2_xSeq.1 i) (erratum2_ySeq.1 (σ i))) +
        ∑' k : ℕ, dist (erratum2_xSeq.1 (N + k)) (erratum2_ySeq.1 (σ (N + k))) := by
    simpa [Nat.add_comm] using (hsum.sum_add_tsum_nat_add N).symm
  have hfin : (∑ i ∈ Finset.range N, dist (erratum2_xSeq.1 i) (erratum2_ySeq.1 (σ i))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hσi : σ i = 2 * i + 1 := ite_eq_left (Finset.mem_range.mp hi)
    simp [erratum2_xSeq, erratum2_ySeq, hσi, show ¬ Even (2 * i + 1) by simp,
      show (2 * i + 1) / 2 = i by omega]
  have hterm : ∀ k : ℕ,
      dist (erratum2_xSeq.1 (N + k)) (erratum2_ySeq.1 (σ (N + k))) ≤
        (1 / 2 : ℝ) ^ (N + k + 1) +
          (if k < N then 0 else (1 / 2 : ℝ) ^ (N + (k - N) / 2 + 1)) := by
    intro k
    refine ((dist_triangle _ 0 _).trans_eq (by rw [dist_comm 0])).trans (add_le_add ?_ ?_)
    · simp [erratum2_xSeq, Real.dist_eq]
    · split_ifs with hkN
      · have hσk : σ (N + k) = 2 * k := by
          simp [σ, prefixInterleavePerm, Nat.not_lt.mpr (Nat.le_add_right N k),
            show N + k < 2 * N by omega]
        simp [erratum2_ySeq, hσk]
      · have hσk : σ (N + k) = N + k := by
          simp [σ, prefixInterleavePerm, Nat.not_lt.mpr (Nat.le_add_right N k),
            show ¬ (N + k < 2 * N) by omega]
        rw [hσk]
        exact (erratum2_ySeq_bound (N + k)).trans
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
  have hdom1 := summable_tail_shift summable_half_pow_succ N
  have hdom2 : Summable fun k : ℕ ↦
      if k < N then (0 : ℝ) else (1 / 2 : ℝ) ^ (N + (k - N) / 2 + 1) :=
    summable_of_sum_range_le (c := 2 * (1 / 2 : ℝ) ^ N)
      (fun _ ↦ by split_ifs <;> positivity) (sum_range_shifted_half_step_le N)
  have hdom2_tsum :
      (∑' k : ℕ, if k < N then (0 : ℝ) else (1 / 2 : ℝ) ^ (N + (k - N) / 2 + 1)) ≤
        2 * (1 / 2 : ℝ) ^ N :=
    Real.tsum_le_of_sum_range_le (fun _ ↦ by split_ifs <;> positivity)
      (sum_range_shifted_half_step_le N)
  have h1 := ((summable_tail_shift hsum N).tsum_le_tsum hterm (hdom1.add hdom2)).trans_eq
    (hdom1.tsum_add hdom2)
  have hle := (l1PseudoDist_le erratum2_xSeq erratum2_ySeq σ).trans_eq hshift
  have := tsum_half_pow_shift N
  linarith

/-- Erratum 2 refutation: `erratum2_xSeq` has zero occurrences of `0` while `erratum2_ySeq` has
infinitely many occurrences of `0`, so no bijection of `ℕ` plus finitely many insertions/removals
of `0` relates them (`def:complete_criterion`). -/
theorem erratum2_not_finite_base_diff :
    (∀ i : ℕ, erratum2_xSeq.1 i ≠ 0) ∧
      {j : ℕ | erratum2_ySeq.1 j = 0}.Infinite ∧
      ∀ σ : Equiv.Perm ℕ, {i : ℕ | erratum2_ySeq.1 (σ i) ≠ erratum2_xSeq.1 i}.Infinite := by
  have hx : ∀ i : ℕ, erratum2_xSeq.1 i ≠ 0 := fun i ↦ by
    simp only [erratum2_xSeq, ne_eq]; positivity
  have hy : {j : ℕ | erratum2_ySeq.1 j = 0}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
      (fun _ _ h ↦ by dsimp only at h; omega) fun k ↦ by simp [erratum2_ySeq]
  refine ⟨hx, hy, fun σ ↦ ?_⟩
  have hsub : {j : ℕ | erratum2_ySeq.1 j = 0} ⊆ Set.range σ := by
    rw [(Equiv.bijective σ).surjective.range_eq]; exact Set.subset_univ _
  refine (hy.preimage hsub).mono fun i hi ↦ ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hi ⊢
  rw [hi]; exact (hx i).symm

/-- For every `f : L1Seq X e` and every point `z ≠ e`, the fiber `{i : ℕ | f.1 i = z}` is
finite. -/
theorem finite_fiber_of_ne_base {X : Type*} [PseudoMetricSpace X] {e : X}
    (f : L1Seq X e) {z : X} (hz : dist z e > 0) :
    {i : ℕ | f.1 i = z}.Finite := by
  by_contra hinf; rw [Set.not_finite] at hinf
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑' i : ℕ, dist (f.1 i) e) / dist z e)
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq N
  have hsum_eq : ∑ i ∈ s, dist (f.1 i) e = (N : ℝ) * dist z e := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hs_sub hi]]; simp [hs_card]
  have hle := f.2.sum_le_tsum s (fun _ _ ↦ dist_nonneg)
  have hlt : ∑' i : ℕ, dist (f.1 i) e < (N : ℝ) * dist z e := (div_lt_iff₀ hz).mp hN
  linarith

private lemma finite_dist_lt_of_ne_base {X : Type*} [PseudoMetricSpace X] {e : X}
    (g : L1Seq X e) {z : X} (hz : dist z e > 0) :
    {j : ℕ | dist z (g.1 j) < dist z e / 2}.Finite := by
  by_contra hinf; rw [Set.not_finite] at hinf
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑' j : ℕ, dist (g.1 j) e) / (dist z e / 2))
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq N
  have hge : (N : ℝ) * (dist z e / 2) ≤ ∑ j ∈ s, dist (g.1 j) e :=
    (by simp [hs_card] : (N : ℝ) * (dist z e / 2) = ∑ _j ∈ s, (dist z e / 2)).trans_le
      (Finset.sum_le_sum fun j hj ↦ by
        have hlt : dist z (g.1 j) < dist z e / 2 := hs_sub hj
        have htri : dist z e ≤ dist z (g.1 j) + dist (g.1 j) e := dist_triangle z (g.1 j) e
        linarith)
  have hle := g.2.sum_le_tsum s (fun _ _ ↦ dist_nonneg)
  have hlt : ∑' j : ℕ, dist (g.1 j) e < (N : ℝ) * (dist z e / 2) :=
    (div_lt_iff₀ (half_pos hz)).mp hN
  linarith

private lemma l1PseudoDist_pos_of_fiber_card_lt {X : Type*} [MetricSpace X] {e : X}
    (f g : L1Seq X e) {z : X} (hz : z ≠ e)
    (hcard : {j : ℕ | g.1 j = z}.encard < {i : ℕ | f.1 i = z}.encard) :
    0 < l1PseudoDist f g := by
  have hdist : 0 < dist z e := dist_pos.mpr hz
  have hA := finite_fiber_of_ne_base f hdist; have hB := finite_fiber_of_ne_base g hdist
  have hC := finite_dist_lt_of_ne_base g hdist
  let finA := hA.toFinset; let finB := hB.toFinset; let D := hC.toFinset \ finB
  have hBA : finB.card < finA.card := by
    rw [hA.encard_eq_coe_toFinset_card, hB.encard_eq_coe_toFinset_card] at hcard
    exact Nat.cast_lt.mp hcard
  let r : ℝ :=
    if hD : D.Nonempty then min (dist z e / 2) (D.inf' hD fun j ↦ dist z (g.1 j))
    else dist z e / 2
  have hr_pos : 0 < r := by
    dsimp [r]; split_ifs with hD
    · refine lt_min (half_pos hdist) ((Finset.lt_inf'_iff _).mpr fun j hj ↦ ?_)
      exact dist_pos.mpr (by simpa [finB] using (Finset.mem_sdiff.mp hj).2 : g.1 j ≠ z).symm
    · exact half_pos hdist
  have hr_le : ∀ j : ℕ, g.1 j ≠ z → r ≤ dist z (g.1 j) := fun j hj ↦ by
    by_cases hjC : dist z (g.1 j) < dist z e / 2
    · have hjD : j ∈ D := Finset.mem_sdiff.mpr ⟨hC.mem_toFinset.mpr hjC, by simpa [finB] using hj⟩
      dsimp [r]; rw [dite_eq_left ⟨j, hjD⟩]
      exact (min_le_right _ _).trans (Finset.inf'_le (fun k ↦ dist z (g.1 k)) hjD)
    · push Not at hjC; dsimp [r]; split_ifs
      · exact (min_le_left _ _).trans hjC
      · exact hjC
  refine lt_of_lt_of_le hr_pos (le_l1PseudoDist fun σ ↦ ?_)
  have hsdiff : (finA.image σ \ finB).Nonempty := by
    rw [Finset.sdiff_nonempty]; intro hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ σ.injective] at hle
    exact not_lt_of_ge hle hBA
  obtain ⟨j₀, hj₀⟩ := hsdiff; obtain ⟨hj₀_img, hj₀B⟩ := Finset.mem_sdiff.mp hj₀
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hj₀_img
  have hle_sum := (summable_dist_perm f g σ).le_tsum i₀ (fun _ _ ↦ dist_nonneg)
  rw [(by simpa [finA] using hi₀ : f.1 i₀ = z)] at hle_sum
  exact (hr_le (σ i₀) (by simpa [finB] using hj₀B)).trans hle_sum

private lemma exists_perm_extending_finset_equiv {S T : Finset ℕ} (φ : S ≃ T) :
    ∃ σ : Equiv.Perm ℕ, ∀ i : S, (σ i.1 : ℕ) = (φ i).1 := by
  let M : ℕ := (S ∪ T).sup id + 1
  have hSM : S ⊆ Finset.range M := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left _ hi)))
  have hTM : T ⊆ Finset.range M := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right _ hj)))
  have hcardST : S.card = T.card := by simpa using Fintype.card_congr φ
  have hcard_diff : (Finset.range M \ S).card = (Finset.range M \ T).card := by
    rw [Finset.card_sdiff_of_subset hSM, Finset.card_sdiff_of_subset hTM, hcardST]
  let ψ : ↥(Finset.range M \ S) ≃ ↥(Finset.range M \ T) :=
    Fintype.equivOfCardEq (by simpa using hcard_diff)
  classical
  let mkS (n : ℕ) (hnS : n ∉ S) (hnM : n < M) : ↥(Finset.range M \ S) :=
    ⟨n, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hnM, hnS⟩⟩
  let mkT (m : ℕ) (hmT : m ∉ T) (hmM : m < M) : ↥(Finset.range M \ T) :=
    ⟨m, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hmM, hmT⟩⟩
  refine ⟨
    { toFun := fun n ↦
        if hnS : n ∈ S then (φ ⟨n, hnS⟩).1
        else if hnM : n < M then (ψ (mkS n hnS hnM)).1 else n
      invFun := fun m ↦
        if hmT : m ∈ T then (φ.symm ⟨m, hmT⟩).1
        else if hmM : m < M then (ψ.symm (mkT m hmT hmM)).1 else m
      left_inv := fun n ↦ by
        dsimp only; by_cases hnS : n ∈ S
        · simp only [hnS, (φ ⟨n, hnS⟩).2, ↓reduceDIte]
          exact congrArg Subtype.val (φ.symm_apply_apply ⟨n, hnS⟩)
        · by_cases hnM : n < M
          · have hm := (ψ (mkS n hnS hnM)).2
            simp only [hnS, hnM, (Finset.mem_sdiff.mp hm).2,
              Finset.mem_range.mp (Finset.mem_sdiff.mp hm).1, ↓reduceDIte]
            exact congrArg Subtype.val (ψ.symm_apply_apply (mkS n hnS hnM))
          · simp only [hnS, hnM, show n ∉ T from fun h ↦ hnM (Finset.mem_range.mp (hTM h)),
              ↓reduceDIte]
      right_inv := fun m ↦ by
        dsimp only; by_cases hmT : m ∈ T
        · simp only [hmT, (φ.symm ⟨m, hmT⟩).2, ↓reduceDIte]
          exact congrArg Subtype.val (φ.apply_symm_apply ⟨m, hmT⟩)
        · by_cases hmM : m < M
          · have hn := (ψ.symm (mkT m hmT hmM)).2
            simp only [hmT, hmM, (Finset.mem_sdiff.mp hn).2,
              Finset.mem_range.mp (Finset.mem_sdiff.mp hn).1, ↓reduceDIte]
            exact congrArg Subtype.val (ψ.apply_symm_apply (mkT m hmT hmM))
          · simp only [hmT, hmM, show m ∉ S from fun h ↦ hmM (Finset.mem_range.mp (hSM h)),
              ↓reduceDIte] },
    fun i ↦ dite_eq_left i.2⟩

private lemma exists_tail_lt {f : ℕ → ℝ} (hf : Summable f) (hnonneg : ∀ n, 0 ≤ f n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (∑' k : ℕ, f (n + k)) < ε := by
  have ht := hf.hasSum.tendsto_sum_nat; rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht ε hε; refine ⟨N, fun n hn ↦ ?_⟩
  have hsum : (∑ i ∈ Finset.range n, f i) + ∑' k : ℕ, f (n + k) = ∑' i : ℕ, f i := by
    simpa [Nat.add_comm] using hf.sum_add_tsum_nat_add n
  have hdist := hN n hn
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hf.sum_le_tsum (Finset.range n)
    (fun _ _ ↦ hnonneg _))), neg_sub] at hdist
  linarith

private lemma tsum_ite_ge_eq_shift {f : ℕ → ℝ} (hf : Summable f) (hnonneg : ∀ n, 0 ≤ f n) (N : ℕ) :
    (∑' i : ℕ, if i < N then (0 : ℝ) else f i) = ∑' k : ℕ, f (N + k) := by
  have hsum : Summable fun i : ℕ ↦ if i < N then (0 : ℝ) else f i :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact le_rfl; exact hnonneg _])
      (fun i ↦ by split_ifs <;> [exact hnonneg i; exact le_rfl]) hf
  have h := (hsum.sum_add_tsum_nat_add N).symm
  rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi), zero_add] at h
  rw [h]; exact tsum_congr fun k ↦ by
    rw [Nat.add_comm k N, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right N k))]

private noncomputable def fiberSigmaEquiv {X : Type*} {V : Finset X} (F : V → Finset ℕ)
    (hmem : ∀ i ∈ Finset.univ.biUnion F, ∃ z : V, i ∈ F z)
    (huniq : ∀ (z₁ z₂ : V) (i : ℕ), i ∈ F z₁ → i ∈ F z₂ → z₁ = z₂) :
    (Σ z : V, F z) ≃ ↥(Finset.univ.biUnion F) where
  toFun p := ⟨p.2.1, Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ p.1, p.2.2⟩⟩
  invFun i := ⟨(hmem i.1 i.2).choose, ⟨i.1, (hmem i.1 i.2).choose_spec⟩⟩
  left_inv := fun ⟨z, ⟨val, prop⟩⟩ ↦ by
    dsimp only
    have ha_mem : val ∈ Finset.univ.biUnion F :=
      Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z, prop⟩
    have hz : (hmem val ha_mem).choose = z := huniq _ z val (hmem val ha_mem).choose_spec prop
    exact Sigma.ext hz ((Subtype.heq_iff_coe_eq fun _ ↦ by simp only [hz]).mpr rfl)
  right_inv _ := rfl

/-- Sharp zero-distance criterion (`def:complete_criterion` corrected): over a metric space `X`,
`l1PseudoDist f g = 0` holds if and only if for every off-basepoint `z ≠ e`, `f` and `g` take
the value `z` the same (finite) number of times. -/
theorem l1PseudoDist_eq_zero_iff_offBaseCount {X : Type*} [MetricSpace X] {e : X}
    (f g : L1Seq X e) :
    l1PseudoDist f g = 0 ↔
      ∀ z : X, z ≠ e → {i : ℕ | f.1 i = z}.encard = {i : ℕ | g.1 i = z}.encard := by
  constructor
  · intro h0 z hz; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (l1PseudoDist_pos_of_fiber_card_lt g f hz hlt).ne' ((l1PseudoDist_comm g f).trans h0)
    · exact (l1PseudoDist_pos_of_fiber_card_lt f g hz hgt).ne' h0
  · intro henc
    refine le_antisymm ?_ (l1PseudoDist_nonneg f g)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    obtain ⟨Nf, hNf⟩ := exists_tail_lt f.2 (fun _ ↦ dist_nonneg) (half_pos hε)
    obtain ⟨Ng, hNg⟩ := exists_tail_lt g.2 (fun _ ↦ dist_nonneg) (half_pos hε)
    let N : ℕ := max Nf Ng; classical
    let V : Finset X := ((Finset.range N).image f.1 ∪ (Finset.range N).image g.1).erase e
    have hV_ne : ∀ z ∈ V, z ≠ e := fun z hz ↦ (Finset.mem_erase.mp hz).1
    have hA_fin : ∀ z ∈ V, {i : ℕ | f.1 i = z}.Finite := fun z hz ↦
      finite_fiber_of_ne_base f (dist_pos.mpr (hV_ne z hz))
    have hB_fin : ∀ z ∈ V, {j : ℕ | g.1 j = z}.Finite := fun z hz ↦
      finite_fiber_of_ne_base g (dist_pos.mpr (hV_ne z hz))
    let Aset : V → Finset ℕ := fun z ↦ (hA_fin z.1 z.2).toFinset
    let Bset : V → Finset ℕ := fun z ↦ (hB_fin z.1 z.2).toFinset
    have hcard : ∀ z : V, (Aset z).card = (Bset z).card := fun z ↦ by
      have h1 := henc z.1 (hV_ne z.1 z.2)
      rw [(hA_fin z.1 z.2).encard_eq_coe_toFinset_card,
        (hB_fin z.1 z.2).encard_eq_coe_toFinset_card] at h1
      exact Nat.cast_injective h1
    let φz : ∀ z : V, Aset z ≃ Bset z := fun z ↦ Fintype.equivOfCardEq (by simpa using hcard z)
    let eqA := fiberSigmaEquiv Aset
      (fun i hi ↦ by obtain ⟨z, _, hiz⟩ := Finset.mem_biUnion.mp hi; exact ⟨z, hiz⟩)
      (fun z₁ z₂ i hi₁ hi₂ ↦ Subtype.ext (((hA_fin z₁.1 z₁.2).mem_toFinset.mp hi₁).symm.trans
        ((hA_fin z₂.1 z₂.2).mem_toFinset.mp hi₂)))
    let eqB := fiberSigmaEquiv Bset
      (fun j hj ↦ by obtain ⟨z, _, hjz⟩ := Finset.mem_biUnion.mp hj; exact ⟨z, hjz⟩)
      (fun z₁ z₂ j hj₁ hj₂ ↦ Subtype.ext (((hB_fin z₁.1 z₁.2).mem_toFinset.mp hj₁).symm.trans
        ((hB_fin z₂.1 z₂.2).mem_toFinset.mp hj₂)))
    let S : Finset ℕ := Finset.univ.biUnion Aset; let T : Finset ℕ := Finset.univ.biUnion Bset
    let φ : S ≃ T := eqA.symm.trans ((Equiv.sigmaCongrRight φz).trans eqB)
    have hφ_eq : ∀ i : S, g.1 (φ i).1 = f.1 i.1 := fun i ↦ by
      let z := (eqA.symm i).1; let a := (eqA.symm i).2
      have ha_eq : a.1 = i.1 := congrArg Subtype.val (eqA.apply_symm_apply i)
      exact ((hB_fin z.1 z.2).mem_toFinset.mp (φz z a).2).trans
        (ha_eq ▸ (hA_fin z.1 z.2).mem_toFinset.mp a.2).symm
    obtain ⟨σ, hσ⟩ := exists_perm_extending_finset_equiv φ
    have hσ_eq : ∀ i ∈ S, g.1 (σ i) = f.1 i := fun i hi ↦
      (congrArg g.1 (hσ ⟨i, hi⟩)).trans (hφ_eq ⟨i, hi⟩)
    have hmemS : ∀ i < N, f.1 i ≠ e → i ∈ S := fun i hi hne ↦ by
      have hzV : f.1 i ∈ V := Finset.mem_erase.mpr
        ⟨hne, Finset.mem_union_left _ (Finset.mem_image_of_mem f.1 (Finset.mem_range.mpr hi))⟩
      exact Finset.mem_biUnion.mpr ⟨⟨f.1 i, hzV⟩, Finset.mem_univ _,
        (hA_fin _ hzV).mem_toFinset.mpr rfl⟩
    have hmemT : ∀ j < N, g.1 j ≠ e → j ∈ T := fun j hj hne ↦ by
      have hzV : g.1 j ∈ V := Finset.mem_erase.mpr
        ⟨hne, Finset.mem_union_right _ (Finset.mem_image_of_mem g.1 (Finset.mem_range.mpr hj))⟩
      exact Finset.mem_biUnion.mpr ⟨⟨g.1 j, hzV⟩, Finset.mem_univ _,
        (hB_fin _ hzV).mem_toFinset.mpr rfl⟩
    have hinvT : ∀ i : ℕ, σ i < N → g.1 (σ i) ≠ e → i ∈ S := fun i hσN hgσ ↦ by
      obtain ⟨s, hs⟩ := φ.surjective ⟨σ i, hmemT (σ i) hσN hgσ⟩
      exact σ.injective ((hσ s).trans (congrArg Subtype.val hs)) ▸ s.2
    have hpoint : ∀ i : ℕ, dist (f.1 i) (g.1 (σ i)) ≤
        (if i < N then 0 else dist (f.1 i) e) +
          (if σ i < N then 0 else dist (g.1 (σ i)) e) := by
      intro i; by_cases hiN : i < N <;> by_cases hσN : σ i < N
      · simp only [hiN, hσN, ↓reduceIte, add_zero]
        by_cases hfi : f.1 i = e
        · by_cases hgσ : g.1 (σ i) = e
          · rw [hfi, hgσ, dist_self]
          · rw [hσ_eq i (hinvT i hσN hgσ), dist_self]
        · rw [hσ_eq i (hmemS i hiN hfi), dist_self]
      · simp only [hiN, hσN, ↓reduceIte, zero_add]
        by_cases hfi : f.1 i = e
        · rw [hfi, dist_comm]
        · rw [hσ_eq i (hmemS i hiN hfi), dist_self]; exact dist_nonneg
      · simp only [hiN, hσN, ↓reduceIte, add_zero]
        by_cases hgσ : g.1 (σ i) = e
        · rw [hgσ]
        · rw [hσ_eq i (hinvT i hσN hgσ), dist_self]; exact dist_nonneg
      · simp only [hiN, hσN, ↓reduceIte]
        exact (dist_triangle (f.1 i) e (g.1 (σ i))).trans_eq (by rw [dist_comm e])
    have hsum1 : Summable fun i : ℕ ↦ if i < N then (0 : ℝ) else dist (f.1 i) e :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun i ↦ by split_ifs <;> [exact dist_nonneg; exact le_rfl]) f.2
    have hsum2_base : Summable fun j : ℕ ↦ if j < N then (0 : ℝ) else dist (g.1 j) e :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun j ↦ by split_ifs <;> [exact dist_nonneg; exact le_rfl]) g.2
    have hsum2 := σ.summable_iff.mpr hsum2_base
    have htsum : (∑' i : ℕ, dist (f.1 i) (g.1 (σ i))) ≤
        (∑' k : ℕ, dist (f.1 (N + k)) e) + ∑' k : ℕ, dist (g.1 (N + k)) e := by
      refine (((summable_dist_perm f g σ).tsum_le_tsum hpoint (hsum1.add hsum2)).trans_eq
        (hsum1.tsum_add hsum2)).trans_eq ?_
      rw [σ.tsum_eq fun j ↦ if j < N then (0 : ℝ) else dist (g.1 j) e,
        tsum_ite_ge_eq_shift f.2 (fun _ ↦ dist_nonneg) N,
        tsum_ite_ge_eq_shift g.2 (fun _ ↦ dist_nonneg) N]
    have hle := (l1PseudoDist_le f g σ).trans htsum
    have := hNf N (le_max_left Nf Ng); have := hNg N (le_max_right Nf Ng)
    linarith

end L1Quotient

/-! ### Isometric embedding $\mathbb{N}[X] \hookrightarrow \overline{\mathbb{N}}[X]$ -/

section IsometricEmbedding

/-- Pad a finite `n`-tuple `f : Fin n → X` by `e` for `i ≥ n` to obtain an element of `L1Seq X e`.
-/
def L1Seq.ofTuple {X : Type*} [PseudoMetricSpace X] (e : X) {n : ℕ} (f : Fin n → X) :
    L1Seq X e :=
  ⟨fun i : ℕ ↦ if hi : i < n then f ⟨i, hi⟩ else e,
    summable_of_ne_finset_zero (s := Finset.range n) fun i hi ↦ by
      have hge : ¬ i < n := by simpa [Finset.mem_range] using hi
      simp [hge]⟩

@[simp, grind =]
theorem L1Seq.ofTuple_apply_lt {X : Type*} [PseudoMetricSpace X] (e : X) {n : ℕ}
    (f : Fin n → X) {i : ℕ} (hi : i < n) : (L1Seq.ofTuple e f).1 i = f ⟨i, hi⟩ :=
  dite_eq_left hi

@[simp, grind =]
theorem L1Seq.ofTuple_apply_ge {X : Type*} [PseudoMetricSpace X] (e : X) {n : ℕ}
    (f : Fin n → X) {i : ℕ} (hi : n ≤ i) : (L1Seq.ofTuple e f).1 i = e :=
  dite_eq_right (not_lt.mpr hi)

private def extendFinPerm {N : ℕ} (τ : Equiv.Perm (Fin N)) : Equiv.Perm ℕ where
  toFun i := if hi : i < N then (τ ⟨i, hi⟩).1 else i
  invFun i := if hi : i < N then (τ.symm ⟨i, hi⟩).1 else i
  left_inv i := by
    dsimp only; by_cases hi : i < N
    · simp only [hi, (τ ⟨i, hi⟩).2, ↓reduceDIte]
      exact congrArg Fin.val (τ.symm_apply_apply ⟨i, hi⟩)
    · simp only [hi, ↓reduceDIte]
  right_inv i := by
    dsimp only; by_cases hi : i < N
    · simp only [hi, (τ.symm ⟨i, hi⟩).2, ↓reduceDIte]
      exact congrArg Fin.val (τ.apply_symm_apply ⟨i, hi⟩)
    · simp only [hi, ↓reduceDIte]

private lemma l1PseudoDist_ofTuple_le_symTupleDist {X : Type*} [PseudoMetricSpace X] (e : X)
    {N : ℕ} (f g : Fin N → X) :
    l1PseudoDist (L1Seq.ofTuple e f) (L1Seq.ofTuple e g) ≤ symTupleDist f g := by
  obtain ⟨τ, hτ⟩ := exists_perm_eq_symTupleDist f g; rw [← hτ]
  let σ := extendFinPerm τ
  have hsum := summable_dist_perm (L1Seq.ofTuple e f) (L1Seq.ofTuple e g) σ
  have hfin : (∑ i ∈ Finset.range N,
      dist ((L1Seq.ofTuple e f).1 i) ((L1Seq.ofTuple e g).1 (σ i))) =
      ∑ i : Fin N, dist (f i) (g (τ i)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hσi : σ i.1 = (τ i).1 := dite_eq_left i.2
    rw [L1Seq.ofTuple_apply_lt e f i.2, hσi, L1Seq.ofTuple_apply_lt e g (τ i).2]
  have htail : (∑' k : ℕ,
      dist ((L1Seq.ofTuple e f).1 (k + N)) ((L1Seq.ofTuple e g).1 (σ (k + N)))) = 0 :=
    (tsum_congr fun k ↦ by
      have hge : N ≤ k + N := Nat.le_add_left N k
      have hσk : σ (k + N) = k + N := dite_eq_right (not_lt.mpr hge)
      rw [L1Seq.ofTuple_apply_ge e f hge, hσk, L1Seq.ofTuple_apply_ge e g hge, dist_self]).trans
      tsum_zero
  exact (l1PseudoDist_le _ _ σ).trans_eq
    (by rw [← hsum.sum_add_tsum_nat_add N, hfin, htail, add_zero])

private def ReturnsFin {N : ℕ} (σ : Equiv.Perm ℕ) (i : Fin N) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (σ^[k]) i.1 < N

private noncomputable def returnSteps {N : ℕ} (σ : Equiv.Perm ℕ) (i : Fin N)
    (hi : ReturnsFin σ i) : ℕ := by classical exact Nat.find hi
private lemma returnSteps_pos {N : ℕ} (σ : Equiv.Perm ℕ) (i : Fin N) (hi : ReturnsFin σ i) :
    0 < returnSteps σ i hi := by classical exact (Nat.find_spec hi).1
private lemma returnSteps_lt {N : ℕ} (σ : Equiv.Perm ℕ) (i : Fin N) (hi : ReturnsFin σ i) :
    (σ^[returnSteps σ i hi]) i.1 < N := by classical exact (Nat.find_spec hi).2
private lemma not_lt_of_lt_returnSteps {N : ℕ} (σ : Equiv.Perm ℕ) (i : Fin N)
    (hi : ReturnsFin σ i) {m : ℕ} (hm0 : 0 < m) (hmk : m < returnSteps σ i hi) :
    N ≤ (σ^[m]) i.1 := by classical exact not_lt.mp fun hlt ↦ Nat.find_min hi hmk ⟨hm0, hlt⟩
private noncomputable def returnFin {N : ℕ} (σ : Equiv.Perm ℕ) (i : Fin N)
    (hi : ReturnsFin σ i) : Fin N := ⟨(σ^[returnSteps σ i hi]) i.1, returnSteps_lt σ i hi⟩
private lemma returnFin_eq_of_lt {N : ℕ} (σ : Equiv.Perm ℕ) (i : Fin N) (hσ : σ i.1 < N) :
    ∃ hi : ReturnsFin σ i, returnFin σ i hi = ⟨σ i.1, hσ⟩ := by
  have hi : ReturnsFin σ i := ⟨1, zero_lt_one, by simpa using hσ⟩
  refine ⟨hi, Fin.ext ?_⟩
  have hk1 : returnSteps σ i hi = 1 := le_antisymm
    (by classical exact Nat.find_min' hi ⟨zero_lt_one, by simpa using hσ⟩)
    (returnSteps_pos σ i hi)
  dsimp [returnFin]; rw [hk1, Function.iterate_one]

private lemma iterate_orbit_eq {N : ℕ} (σ : Equiv.Perm ℕ) (i₁ i₂ : Fin N)
    (hi₂ : ReturnsFin σ i₂) (m₁ m₂ d : ℕ) (hd : m₂ = m₁ + d)
    (hd_lt : d < returnSteps σ i₂ hi₂) (heq : (σ^[m₁]) i₁.1 = (σ^[m₂]) i₂.1) :
    i₁ = i₂ ∧ m₁ = m₂ := by
  rw [hd, Function.iterate_add_apply] at heq
  have hi1_eq : i₁.1 = (σ^[d]) i₂.1 := (σ.bijective.iterate m₁).injective heq
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · exact ⟨Fin.ext hi1_eq, by omega⟩
  · exfalso
    have hN_le := not_lt_of_lt_returnSteps σ i₂ hi₂ hdpos hd_lt
    rw [← hi1_eq] at hN_le
    exact not_lt_of_ge hN_le i₁.2

private lemma returnFin_injective {N : ℕ} (σ : Equiv.Perm ℕ)
    (i₁ : Fin N) (hi₁ : ReturnsFin σ i₁) (i₂ : Fin N) (hi₂ : ReturnsFin σ i₂)
    (heq : returnFin σ i₁ hi₁ = returnFin σ i₂ hi₂) : i₁ = i₂ := by
  have hval := congrArg Fin.val heq
  rcases le_total (returnSteps σ i₁ hi₁) (returnSteps σ i₂ hi₂) with h12 | h21
  · have hpos := returnSteps_pos σ i₁ hi₁
    have hlt : returnSteps σ i₂ hi₂ - returnSteps σ i₁ hi₁ < returnSteps σ i₂ hi₂ := by omega
    exact (iterate_orbit_eq σ i₁ i₂ hi₂ (returnSteps σ i₁ hi₁) (returnSteps σ i₂ hi₂)
      (returnSteps σ i₂ hi₂ - returnSteps σ i₁ hi₁) (by omega) hlt hval).1
  · have hpos := returnSteps_pos σ i₂ hi₂
    have hlt : returnSteps σ i₁ hi₁ - returnSteps σ i₂ hi₂ < returnSteps σ i₁ hi₁ := by omega
    exact (iterate_orbit_eq σ i₂ i₁ hi₁ (returnSteps σ i₂ hi₂) (returnSteps σ i₁ hi₁)
      (returnSteps σ i₁ hi₁ - returnSteps σ i₂ hi₂) (by omega) hlt hval.symm).1.symm
private noncomputable def returnChain {N : ℕ} (σ : Equiv.Perm ℕ) (i : Fin N)
    (hi : ReturnsFin σ i) : Finset ℕ :=
  (Finset.range (returnSteps σ i hi)).image fun m ↦ (σ^[m]) i.1
private lemma returnChain_pairwiseDisjoint {N : ℕ} (σ : Equiv.Perm ℕ)
    (i₁ : Fin N) (hi₁ : ReturnsFin σ i₁) (i₂ : Fin N) (hi₂ : ReturnsFin σ i₂)
    (hne : i₁ ≠ i₂) : Disjoint (returnChain σ i₁ hi₁) (returnChain σ i₂ hi₂) := by
  rw [Finset.disjoint_left]; intro n hn₁ hn₂
  obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hn₁
  obtain ⟨m₂, hm₂, heq⟩ := Finset.mem_image.mp hn₂
  rw [Finset.mem_range] at hm₁ hm₂
  rcases le_total m₁ m₂ with h12 | h21
  · exact hne (iterate_orbit_eq σ i₁ i₂ hi₂ m₁ m₂ (m₂ - m₁) (by omega) (by omega) heq.symm).1
  · exact hne (iterate_orbit_eq σ i₂ i₁ hi₁ m₂ m₁ (m₁ - m₂) (by omega) (by omega) heq).1.symm
private lemma dist_returnFin_le_sum_chain {X : Type*} [PseudoMetricSpace X] (e : X)
    {N : ℕ} (f g : Fin N → X) (σ : Equiv.Perm ℕ) (i : Fin N) (hi : ReturnsFin σ i) :
    dist (f i) (g (returnFin σ i hi)) ≤
      ∑ n ∈ returnChain σ i hi,
        dist ((L1Seq.ofTuple e f).1 n) ((L1Seq.ofTuple e g).1 (σ n)) := by
  have hinj : Set.InjOn (fun m ↦ (σ^[m]) i.1) (Finset.range (returnSteps σ i hi)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
    rcases le_total m₁ m₂ with h12 | h21
    · exact (iterate_orbit_eq σ i i hi m₁ m₂ (m₂ - m₁) (by omega) (by omega) heq).2
    · exact (iterate_orbit_eq σ i i hi m₂ m₁ (m₁ - m₂) (by omega) (by omega) heq.symm).2.symm
  rw [returnChain, Finset.sum_image hinj]
  have hchain : ∀ k : ℕ, 0 < k → k ≤ returnSteps σ i hi →
      dist (f i) ((L1Seq.ofTuple e g).1 ((σ^[k]) i.1)) ≤
        ∑ m ∈ Finset.range k,
          dist ((L1Seq.ofTuple e f).1 ((σ^[m]) i.1))
            ((L1Seq.ofTuple e g).1 (σ ((σ^[m]) i.1))) := by
    intro k hk0 hkle
    induction k, hk0 using Nat.le_induction with
    | base =>
      simp only [Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq,
        Function.iterate_one, L1Seq.ofTuple_apply_lt e f i.2, le_rfl]
    | succ r hr ih =>
      rw [Finset.sum_range_succ, Function.iterate_succ_apply']
      have hr_ge : N ≤ (σ^[r]) i.1 :=
        not_lt_of_lt_returnSteps σ i hi hr (Nat.lt_of_succ_le hkle)
      have hg_eq : (L1Seq.ofTuple e g).1 ((σ^[r]) i.1) = e := L1Seq.ofTuple_apply_ge e g hr_ge
      have hf_eq : (L1Seq.ofTuple e f).1 ((σ^[r]) i.1) = e := L1Seq.ofTuple_apply_ge e f hr_ge
      have htri := dist_triangle (f i) ((L1Seq.ofTuple e g).1 ((σ^[r]) i.1))
        ((L1Seq.ofTuple e g).1 (σ ((σ^[r]) i.1)))
      have heq_step := congrArg (fun x ↦ dist (f i) ((L1Seq.ofTuple e g).1 ((σ^[r]) i.1)) +
        dist x ((L1Seq.ofTuple e g).1 (σ ((σ^[r]) i.1)))) (hg_eq.trans hf_eq.symm)
      linarith [ih (Nat.le_of_succ_le hkle)]
  have hfinal := hchain (returnSteps σ i hi) (returnSteps_pos σ i hi) (le_refl _)
  rwa [L1Seq.ofTuple_apply_lt e g (returnSteps_lt σ i hi)] at hfinal

private lemma symTupleDist_le_l1PseudoDist_ofTuple {X : Type*} [PseudoMetricSpace X] (e : X)
    {N : ℕ} (f g : Fin N → X) :
    symTupleDist f g ≤ l1PseudoDist (L1Seq.ofTuple e f) (L1Seq.ofTuple e g) := by
  refine le_l1PseudoDist fun σ ↦ ?_; classical
  let D : Finset (Fin N) := Finset.univ.filter (ReturnsFin σ)
  have hD_spec : ∀ i ∈ D, ReturnsFin σ i := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  let retD : D → Fin N := fun i ↦ returnFin σ i.1 (hD_spec i.1 i.2)
  have hretD_inj : Function.Injective retD := fun i₁ i₂ h ↦
    Subtype.ext (returnFin_injective σ i₁.1 (hD_spec i₁.1 i₁.2) i₂.1 (hD_spec i₂.1 i₂.2) h)
  let R : Finset (Fin N) := Finset.univ.image retD
  have hcard_eq : D.card = R.card := by
    rw [Finset.card_image_of_injective _ hretD_inj, Finset.card_univ, Fintype.card_coe]
  have hcard_compl : (Finset.univ \ D).card = (Finset.univ \ R).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_sdiff_of_subset (Finset.subset_univ R), hcard_eq]
  let ψ : ↥(Finset.univ \ D) ≃ ↥(Finset.univ \ R) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard_compl)
  let τFun : Fin N → Fin N := fun i ↦
    if hiD : i ∈ D then retD ⟨i, hiD⟩
    else (ψ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiD⟩⟩).1
  have hτ_inj : Function.Injective τFun := by
    intro i₁ i₂ h; dsimp only [τFun] at h; split_ifs at h with h1 h2 h2
    · exact congrArg Subtype.val (hretD_inj h)
    · exfalso; exact (Finset.mem_sdiff.mp (ψ _).2).2
        (h ▸ Finset.mem_image_of_mem retD (Finset.mem_univ (⟨i₁, h1⟩ : D)))
    · exfalso; exact (Finset.mem_sdiff.mp (ψ _).2).2
        (h.symm ▸ Finset.mem_image_of_mem retD (Finset.mem_univ (⟨i₂, h2⟩ : D)))
    · exact congrArg Subtype.val (ψ.injective (Subtype.ext h))
  let τ : Equiv.Perm (Fin N) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
  let c : ℕ → ℝ := fun n ↦ dist ((L1Seq.ofTuple e f).1 n) ((L1Seq.ofTuple e g).1 (σ n))
  let S_ret : Finset ℕ := D.attach.biUnion fun i ↦ returnChain σ i.1 (hD_spec i.1 i.2)
  let S_esc : Finset ℕ := (Finset.univ \ D).image Fin.val
  let S_arr : Finset ℕ := (Finset.univ \ R).image fun j : Fin N ↦ σ.symm j.1
  have hnot_mem_R : ∀ (i : Fin N) (hσi : σ i.1 < N) (j : Fin N), σ i.1 = j.1 → j ∈ R := by
    intro i hσi j hj_eq; obtain ⟨hret, hret_eq⟩ := returnFin_eq_of_lt σ i hσi
    exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hret⟩⟩,
      Finset.mem_univ _, hret_eq.trans (Fin.ext hj_eq)⟩
  have hdisj_ret_esc : Disjoint S_ret S_esc := by
    rw [Finset.disjoint_left]; intro n hn_ret hn_esc
    obtain ⟨i, _, hn_ch⟩ := Finset.mem_biUnion.mp hn_ret
    obtain ⟨m, hm_lt, rfl⟩ := Finset.mem_image.mp hn_ch
    obtain ⟨i', hi'D, hi'_eq⟩ := Finset.mem_image.mp hn_esc
    rw [Finset.mem_range] at hm_lt
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Function.iterate_zero, id_eq] at hi'_eq
      exact (Finset.mem_sdiff.mp hi'D).2 ((Fin.ext hi'_eq.symm : i.1 = i') ▸ i.2)
    · have hN_le := not_lt_of_lt_returnSteps σ i.1 (hD_spec i.1 i.2) hm_pos hm_lt
      rw [← hi'_eq] at hN_le; exact not_lt_of_ge hN_le i'.2
  have hdisj_ret_arr : Disjoint S_ret S_arr := by
    rw [Finset.disjoint_left]; intro n hn_ret hn_arr
    obtain ⟨i, _, hn_ch⟩ := Finset.mem_biUnion.mp hn_ret
    obtain ⟨m, hm_lt, rfl⟩ := Finset.mem_image.mp hn_ch
    obtain ⟨j, hjR, hj_eq⟩ := Finset.mem_image.mp hn_arr
    rw [Finset.mem_range] at hm_lt
    have hj_step : (σ^[m + 1]) i.1 = j.1 := by
      rw [Function.iterate_succ_apply', ← hj_eq, σ.apply_symm_apply]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm_lt) with hlt | heq_k
    · have hN_le := not_lt_of_lt_returnSteps σ i.1 (hD_spec i.1 i.2) (Nat.succ_pos m) hlt
      rw [hj_step] at hN_le; exact not_lt_of_ge hN_le j.2
    · exact (Finset.mem_sdiff.mp hjR).2 (Finset.mem_image.mpr
        ⟨i, Finset.mem_univ i, Fin.ext (by dsimp [retD, returnFin]; rw [← heq_k]; exact hj_step)⟩)
  have hdisj_esc_arr : Disjoint S_esc S_arr := by
    rw [Finset.disjoint_left]; intro n hn_esc hn_arr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn_esc
    obtain ⟨j, hjR, hj_eq⟩ := Finset.mem_image.mp hn_arr
    have hσi : σ i.1 = j.1 := by rw [← hj_eq, σ.apply_symm_apply]
    exact (Finset.mem_sdiff.mp hjR).2 (hnot_mem_R i (hσi ▸ j.2) j hσi)
  have hesc_bound : ∀ i ∈ Finset.univ \ D, dist (f i) e ≤ c i.1 := fun i hiD ↦ by
    have hσ_ge : N ≤ σ i.1 := not_lt.mp fun hlt ↦
      (Finset.mem_sdiff.mp hiD).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, ⟨1, zero_lt_one, by simpa using hlt⟩⟩)
    simp only [c, L1Seq.ofTuple_apply_lt e f i.2, L1Seq.ofTuple_apply_ge e g hσ_ge, le_rfl]
  have harr_bound : ∀ j ∈ Finset.univ \ R, dist e (g j) ≤ c (σ.symm j.1) := fun j hjR ↦ by
    have hsymm_ge : N ≤ σ.symm j.1 := by
      by_contra hlt; push Not at hlt
      exact (Finset.mem_sdiff.mp hjR).2 (hnot_mem_R ⟨σ.symm j.1, hlt⟩
        (by change σ (σ.symm j.1) < N; rw [σ.apply_symm_apply]; exact j.2) j
        (by change σ (σ.symm j.1) = j.1; rw [σ.apply_symm_apply]))
    simp only [c, L1Seq.ofTuple_apply_ge e f hsymm_ge, σ.apply_symm_apply,
      L1Seq.ofTuple_apply_lt e g j.2, le_rfl]
  have hbij_ψ : ∑ i ∈ Finset.univ \ D, dist e (g (τ i)) =
      ∑ j ∈ Finset.univ \ R, dist e (g j) := by
    have hrew : ∑ i ∈ Finset.univ \ D, dist e (g (τ i)) =
        ∑ i : ↥(Finset.univ \ D), dist e (g (ψ i).1) := by
      rw [← Finset.sum_coe_sort (Finset.univ \ D)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change dist e (g (τFun i.1)) = _; simp [τFun, (Finset.mem_sdiff.mp i.2).2]
    rw [hrew, Equiv.sum_comp ψ fun j : ↥(Finset.univ \ R) ↦ dist e (g j.1),
      Finset.sum_coe_sort (Finset.univ \ R) (fun j ↦ dist e (g j))]
  have hD_sum : ∑ i ∈ D, dist (f i) (g (τ i)) ≤ ∑ n ∈ S_ret, c n := by
    rw [Finset.sum_biUnion (fun i₁ _ i₂ _ hne ↦
      returnChain_pairwiseDisjoint σ i₁.1 (hD_spec i₁.1 i₁.2) i₂.1 (hD_spec i₂.1 i₂.2)
        (fun h ↦ hne (Subtype.ext h))), ← Finset.sum_coe_sort D]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hτi : τ i.1 = retD i := dite_eq_left i.2
    rw [hτi]; exact dist_returnFin_le_sum_chain e f g σ i.1 (hD_spec i.1 i.2)
  have hcompl_sum : ∑ i ∈ Finset.univ \ D, dist (f i) (g (τ i)) ≤
      (∑ n ∈ S_esc, c n) + ∑ n ∈ S_arr, c n := by
    have h1 : ∑ i ∈ Finset.univ \ D, dist (f i) (g (τ i)) ≤
        (∑ i ∈ Finset.univ \ D, dist (f i) e) + ∑ j ∈ Finset.univ \ R, dist e (g j) :=
      (Finset.sum_le_sum fun i _ ↦ dist_triangle (f i) e (g (τ i))).trans_eq
        (by rw [Finset.sum_add_distrib, hbij_ψ])
    have h2 : (∑ i ∈ Finset.univ \ D, c i.1) + ∑ j ∈ Finset.univ \ R, c (σ.symm j.1) =
        (∑ n ∈ S_esc, c n) + ∑ n ∈ S_arr, c n := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h),
        Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (σ.symm.injective h))]
    linarith [Finset.sum_le_sum hesc_bound, Finset.sum_le_sum harr_bound]
  have htot : symTupleDist f g ≤ ∑ n ∈ (S_ret ∪ S_esc) ∪ S_arr, c n := by
    have hsplit : ∑ i : Fin N, dist (f i) (g (τ i)) =
        (∑ i ∈ D, dist (f i) (g (τ i))) + ∑ i ∈ Finset.univ \ D, dist (f i) (g (τ i)) :=
      (Finset.sum_sdiff (Finset.subset_univ D)).symm.trans (add_comm _ _)
    have hunion : ∑ n ∈ (S_ret ∪ S_esc) ∪ S_arr, c n =
        (∑ n ∈ S_ret, c n) + ((∑ n ∈ S_esc, c n) + ∑ n ∈ S_arr, c n) := by
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_ret_arr, hdisj_esc_arr⟩),
        Finset.sum_union hdisj_ret_esc]; ring
    linarith [symTupleDist_le f g τ]
  exact htot.trans ((summable_dist_perm (L1Seq.ofTuple e f) (L1Seq.ofTuple e g) σ).sum_le_tsum _
    (fun _ _ ↦ dist_nonneg))

private theorem l1PseudoDist_ofTuple_eq_symTupleDist {X : Type*} [PseudoMetricSpace X] (e : X)
    {N : ℕ} (f g : Fin N → X) :
    l1PseudoDist (L1Seq.ofTuple e f) (L1Seq.ofTuple e g) = symTupleDist f g :=
  le_antisymm (l1PseudoDist_ofTuple_le_symTupleDist e f g)
    (symTupleDist_le_l1PseudoDist_ofTuple e f g)

namespace L1MultisetSpace

/-- Canonical image of `Sym X n` in `L1MultisetSpace X e` obtained by padding tuples with `e`. -/
noncomputable def ofSym {X : Type*} [PseudoMetricSpace X] (e : X) (n : ℕ) (s : Sym X n) :
    L1MultisetSpace X e :=
  mk (L1Seq.ofTuple e (Sym.ofFn_surjective s).choose)

/-- On `Sym.ofFn f`, `L1MultisetSpace.ofSym` equals `mk (L1Seq.ofTuple e f)`. -/
@[simp, grind =]
theorem ofSym_ofFn {X : Type*} [PseudoMetricSpace X] (e : X) {n : ℕ} (f : Fin n → X) :
    ofSym e n (Sym.ofFn f) = mk (L1Seq.ofTuple e f) := by
  apply sound
  have hspec : Sym.ofFn (Sym.ofFn_surjective (Sym.ofFn f)).choose = Sym.ofFn f :=
    (Sym.ofFn_surjective (Sym.ofFn f)).choose_spec
  rw [l1PseudoDist_ofTuple_eq_symTupleDist, ← symDist_ofFn, hspec, symDist_self]

/-- Iterated basepoint padding leaves `L1MultisetSpace.ofSym` unchanged. -/
@[simp, grind =]
theorem ofSym_symPadIter {X : Type*} [PseudoMetricSpace X] (e : X) {m N : ℕ}
    (h : m ≤ N) (s : Sym X m) :
    ofSym e N (symPadIter e h s) = ofSym e m s := by
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
  rw [symPadIter_ofFn, ofSym_ofFn, ofSym_ofFn]; congr 1; ext i
  by_cases hiN : i < N
  · rw [L1Seq.ofTuple_apply_lt e _ hiN]
    by_cases him : i < m
    · rw [dite_eq_left him, L1Seq.ofTuple_apply_lt e f him]
    · rw [dite_eq_right him, L1Seq.ofTuple_apply_ge e f (not_lt.mp him)]
  · rw [L1Seq.ofTuple_apply_ge e _ (not_lt.mp hiN), L1Seq.ofTuple_apply_ge e f (by omega)]

/-- Canonical embedding $\iota : \mathbb{N}[X] \hookrightarrow \overline{\mathbb{N}}[X]$
sending `[x_1, …, x_m]` to `[x_1, …, x_m, e, e, …]` (Remark 4.6). -/
noncomputable def ofMultisetSpace {X : Type*} [PseudoMetricSpace X] (e : X)
    (u : MultisetSpace X e) : L1MultisetSpace X e :=
  ofSym e u.exists_ofSym.choose u.exists_ofSym.choose_spec.choose

/-- On `MultisetSpace.ofSym e n s`, `ofMultisetSpace e` evaluates to `L1MultisetSpace.ofSym e n s`.
-/
@[simp, grind =]
theorem ofMultisetSpace_ofSym {X : Type*} [PseudoMetricSpace X] (e : X) (n : ℕ) (s : Sym X n) :
    ofMultisetSpace e (MultisetSpace.ofSym e n s) = ofSym e n s := by
  let u := MultisetSpace.ofSym e n s
  let m := u.exists_ofSym.choose; let t := u.exists_ofSym.choose_spec.choose
  have hpad_eq : MultisetSpace.ofSym e (max m n) (symPadIter e (le_max_left m n) t) =
      MultisetSpace.ofSym e (max m n) (symPadIter e (le_max_right m n) s) := by
    rw [MultisetSpace.ofSym_symPadIter, MultisetSpace.ofSym_symPadIter,
      u.exists_ofSym.choose_spec.choose_spec]
  change ofSym e m t = ofSym e n s
  rw [← ofSym_symPadIter e (le_max_left m n) t,
    MultisetSpace.ofSym_injective e (max m n) hpad_eq, ofSym_symPadIter]

end L1MultisetSpace

/-- The canonical embedding $\iota : \mathbb{N}[X] \hookrightarrow \overline{\mathbb{N}}[X]$ is
an isometry (`lem:d1_metric`). -/
theorem isometry_ofMultisetSpace {X : Type*} [PseudoMetricSpace X] (e : X) :
    Isometry (L1MultisetSpace.ofMultisetSpace e) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  obtain ⟨m, s, rfl⟩ := u.exists_ofSym; obtain ⟨n, t, rfl⟩ := v.exists_ofSym
  rw [← MultisetSpace.ofSym_symPadIter e (le_max_left m n) s,
    ← MultisetSpace.ofSym_symPadIter e (le_max_right m n) t,
    L1MultisetSpace.ofMultisetSpace_ofSym, L1MultisetSpace.ofMultisetSpace_ofSym]
  obtain ⟨f, hf⟩ := Sym.ofFn_surjective (symPadIter e (le_max_left m n) s)
  obtain ⟨g, hg⟩ := Sym.ofFn_surjective (symPadIter e (le_max_right m n) t)
  rw [← hf, ← hg, L1MultisetSpace.ofSym_ofFn, L1MultisetSpace.ofSym_ofFn,
    l1MultisetSpace_dist_def, l1Dist_mk, l1PseudoDist_ofTuple_eq_symTupleDist,
    MultisetSpace.dist_ofSym_self_len, symDist_ofFn]

end IsometricEmbedding

/-! ### Completeness of $\overline{\mathbb{N}}[X]$, density of $\mathbb{N}[X]$, and completion -/

section CompletenessAndCompletion

private lemma summable_coord_dist {X : Type*} [PseudoMetricSpace X] {e : X}
    (f g : L1Seq X e) : Summable fun i : ℕ ↦ dist (f.1 i) (g.1 i) := by
  simpa using summable_dist_perm f g 1

private lemma tsum_coord_dist_triangle {X : Type*} [PseudoMetricSpace X] {e : X}
    (f g h : L1Seq X e) :
    (∑' i : ℕ, dist (f.1 i) (h.1 i)) ≤
      (∑' i : ℕ, dist (f.1 i) (g.1 i)) + ∑' i : ℕ, dist (g.1 i) (h.1 i) := by
  have h1 := summable_coord_dist f g; have h2 := summable_coord_dist g h
  exact ((summable_coord_dist f h).tsum_le_tsum
    (fun i ↦ dist_triangle (f.1 i) (g.1 i) (h.1 i)) (h1.add h2)).trans_eq (h1.tsum_add h2)

private noncomputable def alignNextSeq {X : Type*} [PseudoMetricSpace X] {e : X}
    (prev next : L1Seq X e) {r : ℝ} (hr : l1PseudoDist prev next < r) : L1Seq X e :=
  next.permute ((csInf_lt_iff (l1PseudoDist_bddBelow prev next)
    (Set.range_nonempty _)).mp hr).choose_spec.1.choose

private lemma alignNextSeq_mk {X : Type*} [PseudoMetricSpace X] {e : X}
    (prev next : L1Seq X e) {r : ℝ} (hr : l1PseudoDist prev next < r) :
    L1MultisetSpace.mk (alignNextSeq prev next hr) = L1MultisetSpace.mk next :=
  L1MultisetSpace.sound (l1PseudoDist_permute next _)

private lemma tsum_dist_alignNextSeq_lt {X : Type*} [PseudoMetricSpace X] {e : X}
    (prev next : L1Seq X e) {r : ℝ} (hr : l1PseudoDist prev next < r) :
    (∑' i : ℕ, dist (prev.1 i) ((alignNextSeq prev next hr).1 i)) < r := by
  have hex := (csInf_lt_iff (l1PseudoDist_bddBelow prev next) (Set.range_nonempty _)).mp hr
  exact hex.choose_spec.1.choose_spec.trans_lt hex.choose_spec.2

private lemma sum_Ico_half_pow_eq (k d : ℕ) :
    ∑ r ∈ Finset.Ico k (k + d), (1 / 2 : ℝ) ^ (r + 1) =
      (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + d) := by
  induction d with
  | zero => simp
  | succ r ih => rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih, pow_succ]; ring

private lemma sum_Ico_half_pow_le {k m : ℕ} (hkm : k ≤ m) :
    ∑ r ∈ Finset.Ico k m, (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [sum_Ico_half_pow_eq]; have := (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + d)); linarith

private lemma tendsto_finset_sum_of_tendsto {α : Type*} (S : Finset α) {g : α → ℕ → ℝ}
    {l : α → ℝ} (hg : ∀ i ∈ S, Filter.Tendsto (g i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun k : ℕ ↦ ∑ i ∈ S, g i k) Filter.atTop (nhds (∑ i ∈ S, l i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- If `(X, d)` is complete, then `L1MultisetSpace X e` is complete (`prop:barSP_complete`). -/
theorem completeSpace_l1MultisetSpace (X : Type*) [MetricSpace X] [CompleteSpace X] (e : X) :
    CompleteSpace (L1MultisetSpace X e) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy := Metric.cauchySeq_iff.mp hu
  let modulus : ℕ → ℕ := fun k ↦ (hcauchy ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)).choose
  have hmod_spec : ∀ (k m : ℕ), modulus k ≤ m → ∀ (n : ℕ), modulus k ≤ n →
      dist (u m) (u n) < (1 / 2 : ℝ) ^ (k + 1) := fun k m hm n hn ↦
    (hcauchy ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)).choose_spec m hm n hn
  let φ : ℕ → ℕ := Nat.rec (modulus 0) fun k prev ↦ max (prev + 1) (modulus (k + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hmod_le_φ : ∀ k : ℕ, modulus k ≤ φ k := fun k ↦ by
    cases k with | zero => exact le_rfl | succ _ => exact le_max_right _ _
  have hφ_step : ∀ k : ℕ, dist (u (φ k)) (u (φ (k + 1))) < (1 / 2 : ℝ) ^ (k + 1) := fun k ↦
    hmod_spec k (φ k) (hmod_le_φ k) (φ (k + 1))
      ((hmod_le_φ k).trans (hφ_mono (Nat.lt_succ_self k)).le)
  let rep : ℕ → L1Seq X e := fun k ↦ (Quotient.exists_rep (u (φ k))).choose
  have hrep_mk : ∀ k : ℕ, L1MultisetSpace.mk (rep k) = u (φ k) := fun k ↦
    (Quotient.exists_rep (u (φ k))).choose_spec
  let yData : ∀ k : ℕ, { s : L1Seq X e // L1MultisetSpace.mk s = u (φ k) } :=
    Nat.rec ⟨rep 0, hrep_mk 0⟩ fun k prev ↦
      have hdist : l1PseudoDist prev.1 (rep (k + 1)) < (1 / 2 : ℝ) ^ (k + 1) := by
        rw [← l1Dist_mk, prev.2, hrep_mk (k + 1)]; exact hφ_step k
      ⟨alignNextSeq prev.1 (rep (k + 1)) hdist,
        (alignNextSeq_mk prev.1 (rep (k + 1)) hdist).trans (hrep_mk (k + 1))⟩
  let y : ℕ → L1Seq X e := fun k ↦ (yData k).1
  have hy_mk : ∀ k : ℕ, L1MultisetSpace.mk (y k) = u (φ k) := fun k ↦ (yData k).2
  have hy_step : ∀ k : ℕ,
      (∑' i : ℕ, dist ((y k).1 i) ((y (k + 1)).1 i)) < (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    have hdist : l1PseudoDist (y k) (rep (k + 1)) < (1 / 2 : ℝ) ^ (k + 1) := by
      rw [← l1Dist_mk, hy_mk k, hrep_mk (k + 1)]; exact hφ_step k
    exact tsum_dist_alignNextSeq_lt (y k) (rep (k + 1)) hdist
  have hcoord_cauchy : ∀ i : ℕ, CauchySeq fun k : ℕ ↦ (y k).1 i := fun i ↦
    cauchySeq_of_dist_le_of_summable (fun k ↦ (1 / 2 : ℝ) ^ (k + 1))
      (fun k ↦ ((summable_coord_dist (y k) (y (k + 1))).le_tsum i
        (fun _ _ ↦ dist_nonneg)).trans (hy_step k).le)
      summable_half_pow_succ
  have hex_lim : ∀ i : ℕ, ∃ x : X, Filter.Tendsto (fun k : ℕ ↦ (y k).1 i) Filter.atTop (nhds x) :=
    fun i ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy i)
  let xLim : ℕ → X := fun i ↦ (hex_lim i).choose
  have hxLim_tendsto : ∀ i : ℕ,
      Filter.Tendsto (fun k : ℕ ↦ (y k).1 i) Filter.atTop (nhds (xLim i)) :=
    fun i ↦ (hex_lim i).choose_spec
  have hy_norm_le : ∀ k : ℕ,
      (∑' i : ℕ, dist ((y k).1 i) e) ≤ (∑' i : ℕ, dist ((y 0).1 i) e) + 1 := by
    have hrec : ∀ k : ℕ,
        (∑' i : ℕ, dist ((y k).1 i) e) ≤
          (∑' i : ℕ, dist ((y 0).1 i) e) + ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ (r + 1) := by
      intro k; induction k with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ]; have h1 := summable_coord_dist (y r) (y (r + 1))
        have htri : (∑' i : ℕ, dist ((y (r + 1)).1 i) e) ≤
            (∑' i : ℕ, dist ((y r).1 i) ((y (r + 1)).1 i)) + ∑' i : ℕ, dist ((y r).1 i) e :=
          ((y (r + 1)).2.tsum_le_tsum (fun i ↦
            (dist_triangle ((y (r + 1)).1 i) ((y r).1 i) e).trans_eq
              (by rw [dist_comm ((y (r + 1)).1 i) ((y r).1 i)]))
            (h1.add (y r).2)).trans_eq (h1.tsum_add (y r).2)
        linarith [hy_step r]
    intro k; have hrec_k := hrec k; rw [sum_range_half_pow_succ] at hrec_k
    have := (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k); linarith
  have hxLim_summable : Summable fun i : ℕ ↦ dist (xLim i) e :=
    summable_of_sum_le (c := (∑' i : ℕ, dist ((y 0).1 i) e) + 1)
      (fun _ ↦ dist_nonneg) fun S ↦ le_of_tendsto
        (tendsto_finset_sum_of_tendsto S fun i _ ↦ (hxLim_tendsto i).dist tendsto_const_nhds)
        (Filter.Eventually.of_forall fun k ↦
          ((y k).2.sum_le_tsum S (fun _ _ ↦ dist_nonneg)).trans (hy_norm_le k))
  let xSeq : L1Seq X e := ⟨xLim, hxLim_summable⟩
  have hy_pair_le : ∀ {k m : ℕ}, k ≤ m →
      (∑' i : ℕ, dist ((y k).1 i) ((y m).1 i)) ≤ (1 / 2 : ℝ) ^ k := by
    intro k m hkm
    have hico : (∑' i : ℕ, dist ((y k).1 i) ((y m).1 i)) ≤
        ∑ r ∈ Finset.Ico k m, (1 / 2 : ℝ) ^ (r + 1) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
      induction d with
      | zero => simp
      | succ r ih =>
        rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega)]
        have htri := tsum_coord_dist_triangle (y k) (y (k + r)) (y (k + r + 1))
        linarith [ih (by omega), hy_step (k + r)]
    exact hico.trans (sum_Ico_half_pow_le hkm)
  refine ⟨L1MultisetSpace.mk xSeq,
    tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 4))
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨Kx, hKx⟩ :=
    exists_tail_lt xSeq.2 (fun _ ↦ dist_nonneg) (div_pos hε (by norm_num : (0 : ℝ) < 4))
  obtain ⟨Ky, hKy⟩ :=
    exists_tail_lt (y N₀).2 (fun _ ↦ dist_nonneg) (div_pos hε (by norm_num : (0 : ℝ) < 4))
  let K : ℕ := max Kx Ky
  have hfin_tendsto : Filter.Tendsto
      (fun k : ℕ ↦ ∑ i ∈ Finset.range K, dist ((y k).1 i) (xSeq.1 i))
      Filter.atTop (nhds 0) := by
    rw [← (by simp : (∑ _i ∈ Finset.range K, (0 : ℝ)) = 0)]
    exact tendsto_finset_sum_of_tendsto (Finset.range K)
      (g := fun i k ↦ dist ((y k).1 i) (xSeq.1 i)) (l := fun _ ↦ 0) fun i _ ↦ by
        simpa [xSeq, dist_self] using (hxLim_tendsto i).dist
          (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ xLim i) Filter.atTop (nhds (xLim i)))
  rw [Metric.tendsto_atTop] at hfin_tendsto
  obtain ⟨N₁, hN₁⟩ := hfin_tendsto (ε / 4) (by positivity)
  refine ⟨max N₀ N₁, fun k hk ↦ ?_⟩
  have hfin_lt : ∑ i ∈ Finset.range K, dist ((y k).1 i) (xSeq.1 i) < ε / 4 := by
    have hd := hN₁ k ((le_max_right N₀ N₁).trans hk)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)] at hd
  have htail_yk : (∑' j : ℕ, dist ((y k).1 (K + j)) e) ≤ ε / 2 := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ dist_nonneg) fun M ↦ ?_
    have htri : ∑ j ∈ Finset.range M, dist ((y k).1 (K + j)) e ≤
        (∑ j ∈ Finset.range M, dist ((y k).1 (K + j)) ((y N₀).1 (K + j))) +
          ∑ j ∈ Finset.range M, dist ((y N₀).1 (K + j)) e := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ ↦ dist_triangle _ _ _
    have h1 : ∑ j ∈ Finset.range M, dist ((y k).1 (K + j)) ((y N₀).1 (K + j)) ≤
        ∑' i : ℕ, dist ((y N₀).1 i) ((y k).1 i) :=
      ((by rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_injective K h)]
           exact Finset.sum_congr rfl fun _ _ ↦ dist_comm _ _) :
        ∑ j ∈ Finset.range M, dist ((y k).1 (K + j)) ((y N₀).1 (K + j)) =
          ∑ i ∈ (Finset.range M).image (fun j ↦ K + j), dist ((y N₀).1 i) ((y k).1 i)).trans_le
        ((summable_coord_dist (y N₀) (y k)).sum_le_tsum _ (fun _ _ ↦ dist_nonneg))
    have h2 := ((summable_tail_shift (y N₀).2 K).sum_le_tsum (Finset.range M)
      (fun _ _ ↦ dist_nonneg)).trans (hKy K (le_max_right Kx Ky)).le
    have h1' := hy_pair_le ((le_max_left N₀ N₁).trans hk)
    linarith
  have htail_pair : (∑' j : ℕ, dist ((y k).1 (K + j)) (xSeq.1 (K + j))) ≤
      (∑' j : ℕ, dist ((y k).1 (K + j)) e) + ∑' j : ℕ, dist (xSeq.1 (K + j)) e := by
    have h1 := summable_tail_shift (y k).2 K; have h2 := summable_tail_shift xSeq.2 K
    exact ((summable_tail_shift (summable_coord_dist (y k) xSeq) K).tsum_le_tsum
      (fun j ↦ (dist_triangle ((y k).1 (K + j)) e (xSeq.1 (K + j))).trans_eq
        (by rw [dist_comm e]))
      (h1.add h2)).trans_eq (h1.tsum_add h2)
  have hsplit : (∑' i : ℕ, dist ((y k).1 i) (xSeq.1 i)) =
      (∑ i ∈ Finset.range K, dist ((y k).1 i) (xSeq.1 i)) +
        ∑' j : ℕ, dist ((y k).1 (K + j)) (xSeq.1 (K + j)) := by
    simpa [Nat.add_comm] using ((summable_coord_dist (y k) xSeq).sum_add_tsum_nat_add K).symm
  have hx_tail := hKx K (le_max_left Kx Ky)
  have hdist_eq : dist ((u ∘ φ) k) (L1MultisetSpace.mk xSeq) = l1PseudoDist (y k) xSeq := by
    change dist (u (φ k)) (L1MultisetSpace.mk xSeq) = _; rw [← hy_mk k]; rfl
  have hle_sum : l1PseudoDist (y k) xSeq ≤ ∑' i : ℕ, dist ((y k).1 i) (xSeq.1 i) := by
    simpa using l1PseudoDist_le (y k) xSeq 1
  linarith

/-- The image of `MultisetSpace X e` is dense in `L1MultisetSpace X e` (`prop:finite_dense`). -/
theorem denseRange_ofMultisetSpace {X : Type*} [PseudoMetricSpace X] (e : X) :
    DenseRange (L1MultisetSpace.ofMultisetSpace e) := by
  rw [Metric.denseRange_iff]; intro w ε hε
  obtain ⟨f, rfl⟩ := Quotient.exists_rep w
  obtain ⟨N, hN⟩ := exists_tail_lt f.2 (fun _ ↦ dist_nonneg) hε
  let g : Fin N → X := fun i ↦ f.1 i.1
  refine ⟨MultisetSpace.ofSym e N (Sym.ofFn g), ?_⟩
  change dist (L1MultisetSpace.mk f)
    (L1MultisetSpace.ofMultisetSpace e (MultisetSpace.ofSym e N (Sym.ofFn g))) < ε
  rw [dist_comm, L1MultisetSpace.ofMultisetSpace_ofSym, L1MultisetSpace.ofSym_ofFn,
    l1MultisetSpace_dist_def, l1Dist_mk]
  have hfin : (∑ i ∈ Finset.range N, dist ((L1Seq.ofTuple e g).1 i) (f.1 i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [L1Seq.ofTuple_apply_lt e g (Finset.mem_range.mp hi)]; simp [g]
  have htail : (∑' j : ℕ, dist ((L1Seq.ofTuple e g).1 (j + N)) (f.1 (j + N))) =
      ∑' j : ℕ, dist (f.1 (N + j)) e :=
    tsum_congr fun j ↦ by
      rw [L1Seq.ofTuple_apply_ge e g (Nat.le_add_left N j), Nat.add_comm j N, dist_comm]
  have hle1 : l1PseudoDist (L1Seq.ofTuple e g) f ≤
      ∑' i : ℕ, dist ((L1Seq.ofTuple e g).1 i) (f.1 i) := by
    simpa using l1PseudoDist_le (L1Seq.ofTuple e g) f 1
  exact (hle1.trans_eq
    (by simp only [← (summable_coord_dist (L1Seq.ofTuple e g) f).sum_add_tsum_nat_add N,
      hfin, zero_add, htail])).trans_lt (hN N (le_refl N))

/-- If `(X, d)` is complete, the metric completion of `(MultisetSpace X e, d_{\mathbb{N}[X]})` is
isometrically isomorphic to `(L1MultisetSpace X e, d_\ell)` (`thm:completion_NX`). -/
noncomputable def completionIsometryEquiv (X : Type*) [MetricSpace X] [CompleteSpace X]
    (e : X) : UniformSpace.Completion (MultisetSpace X e) ≃ᵢ L1MultisetSpace X e :=
  have : CompleteSpace (L1MultisetSpace X e) := completeSpace_l1MultisetSpace X e
  let ι : MultisetSpace X e → L1MultisetSpace X e := L1MultisetSpace.ofMultisetSpace e
  let extι : UniformSpace.Completion (MultisetSpace X e) → L1MultisetSpace X e :=
    UniformSpace.Completion.extension ι
  have hext : Isometry extι := (isometry_ofMultisetSpace e).completion_extension
  have hsurj : Function.Surjective extι := by
    rw [← Set.range_eq_univ]
    have hclosed : IsClosed (Set.range extι) := hext.isClosedEmbedding.isClosed_range
    have hsub : Set.range ι ⊆ Set.range extι := by
      rintro _ ⟨u, rfl⟩
      exact ⟨(u : UniformSpace.Completion (MultisetSpace X e)),
        UniformSpace.Completion.extension_coe (isometry_ofMultisetSpace e).uniformContinuous u⟩
    have huniv : (Set.univ : Set (L1MultisetSpace X e)) ⊆ Set.range extι := by
      rw [← (denseRange_ofMultisetSpace e).closure_eq, ← hclosed.closure_eq]
      exact closure_mono hsub
    exact Set.eq_univ_of_univ_subset huniv
  { toEquiv := Equiv.ofBijective extι ⟨hext.injective, hsurj⟩
    isometry_toFun := hext }

/-- `completionIsometryEquiv X e` restricts on `MultisetSpace X e` to
`L1MultisetSpace.ofMultisetSpace e` (`thm:completion_NX`). -/
@[simp]
theorem completionIsometryEquiv_coe {X : Type*} [MetricSpace X] [CompleteSpace X]
    (e : X) (u : MultisetSpace X e) :
    completionIsometryEquiv X e (u : UniformSpace.Completion (MultisetSpace X e)) =
      L1MultisetSpace.ofMultisetSpace e u :=
  UniformSpace.Completion.extension_coe (isometry_ofMultisetSpace e).uniformContinuous u

end CompletenessAndCompletion

end Papers.arxiv_2510_10080
