module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoni López-Martínez, "Frequently
   hypercyclic composition operators on the little Lipschitz space of a rooted tree",
   arXiv:2505.02397, https://arxiv.org/abs/2505.02397, DOI:
   https://doi.org/10.1007/s00009-026-03075-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02397.CompositionOperators

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Order.LiminfLimsup

/-!
# Accumulative Backward Shifts and Frequent Hypercyclicity on `(SimpleGraph.hasse ℕ, 0)`

Formalized under standard Lean axioms for `arXiv:2505.02397` (Section 3, lines 550–701):

1. General-tree hypercyclicity obstructions (`[ColonnaMar2025, Propositions 5.1 & 5.4]`): fixed
   points and bounded iterated dilation products preclude hypercyclicity of `λ C_φ`.
2. Theorem 3.1: five-way equivalence on `(SimpleGraph.hasse ℕ, 0)` for
   strictly increasing `φ : ℕ → ℕ` with `0 < φ 0`, linking the Frequent Hypercyclicity Criterion,
   hypercyclicity, `limsup`, `Tendsto`, and step-expansion `2 ≤ dist (φ^[n] j) (φ^[n] (j - 1))`,
   together with frequent hypercyclicity, Devaney chaos, and topological mixing.
3. Remark 3.2 (`\label{Rem:NN_0}` (b)–(e)): necessity of `0 < φ 0`, equivalence of boundedness
   on `LittleLipschitzSpace` with `IsTreeLipschitzMap`, infinite-matrix representation
   `accumShiftMatrix`, bounded extensions `accumShiftLpCLM` on `ℓ^p(ℕ, ℂ)` (`1 ≤ p < ∞`), and
   `‖Ĉ_φ‖₁ = 1` precluding hypercyclicity on `ℓ¹(ℕ, ℂ)`.

## Source correspondence

Corresponds to `2026_03_25_arXiv_Lipschitz_rooted_trees.tex`:
- Section 3 (`\label{Sec_3:existence}`, lines 550–701): Theorem 3.1 (`\label{The:NN_0}`,
  `\eqref{eq:C}`, `\eqref{eq:C^n}`, `\eqref{eq:B}`, `\eqref{eq:supp}`, `\eqref{eq:dist}`,
  `\eqref{eq:norm->0}`), and Remark 3.2 (`\label{Rem:NN_0}` (b)–(e)).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2505_02397

open Filter LittleLipschitzSpace SimpleGraph Topology
open scoped ENNReal ZeroAtInfty

section GeneralTreeObstructions

variable {V : Type*} {G : SimpleGraph V}

private lemma norm_sub_le_mul_walk_of_support {hG : G.IsTree} {o : V} (f : LipschitzSpace hG o)
    {δ : ℝ} {a b : V} (p : G.Walk a b)
    (hp : ∀ z ∈ p.support, ‖f z - f (hG.treeParent o z)‖ ≤ δ) :
    ‖f a - f b‖ ≤ δ * (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons x y z hxy tail ih =>
    have hstep : ‖f x - f y‖ ≤ δ := by
      rcases adj_imp_treeParent_eq hG o hxy with ⟨_, hpar⟩ | ⟨_, hpar⟩
      · simpa only [hpar] using hp x (Walk.start_mem_support _)
      · rw [norm_sub_rev]; simpa only [hpar] using hp y
          (by rw [Walk.support_cons]; exact List.mem_cons_of_mem x (Walk.start_mem_support tail))
    have htail := ih fun w hw ↦ hp w (by rw [Walk.support_cons]; exact List.mem_cons_of_mem x hw)
    calc ‖f x - f z‖ = ‖(f x - f y) + (f y - f z)‖ := by ring_nf
      _ ≤ ‖f x - f y‖ + ‖f y - f z‖ := norm_add_le _ _
      _ ≤ δ + δ * (tail.length : ℝ) := add_le_add hstep htail
      _ = δ * ((Walk.cons hxy tail).length : ℝ) := by
        rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]; ring

private lemma norm_sub_le_norm_mul_dist {hG : G.IsTree} {o : V} (f : LipschitzSpace hG o)
    (a b : V) : ‖f a - f b‖ ≤ ‖f‖ * (G.dist a b : ℝ) := by
  simpa only [hG.uniquePath_length_eq_dist a b] using
    norm_sub_le_mul_walk_of_support f (hG.uniquePath a b) fun z _ ↦ f.norm_diff_parent_le_of_all z

private lemma smul_compLittle_pow_apply (hG : G.IsTree) (o : V) (lam : ℂ) (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
    (n : ℕ) (f : LittleLipschitzSpace hG o) :
    ∀ v : V, ((lam • compLittleCLMOfMapsTo hG o φ hmap) ^ n) f v = lam ^ n * f (φ^[n] v) := by
  induction n with
  | zero => intro v; simp
  | succ n ih =>
    intro v
    rw [pow_succ', mul_apply_eq_comp, _root_.smul_apply, LittleLipschitzSpace.smul_apply,
      compLittleCLMOfMapsTo_apply, smul_eq_mul, ih (φ v), ← Function.iterate_succ_apply,
      pow_succ', mul_assoc]

/-- Fixed-point obstruction (`[ColonnaMar2025, Proposition 5.1]`): if `φ` has a fixed point
`v₀`, then `lam • compLittleCLMOfMapsTo hG o φ hmap` cannot be hypercyclic. -/
theorem not_isHypercyclic_smul_compLittle_of_fixed_pt (hG : G.IsTree) (o : V) (lam : ℂ)
    (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
    (hfix : ∃ v₀ : V, φ v₀ = v₀) :
    ¬ Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hfix
  intro hT
  obtain ⟨f, hf⟩ := Dynamics.isHypercyclic_iff.mp hT
  rw [Dynamics.isHypercyclicVector_iff] at hf
  let T := lam • compLittleCLMOfMapsTo hG o φ hmap
  let K : ℝ := (G.vertexLength o v₀ : ℝ) + 1
  have hK : 0 < K := by positivity
  have happrox : ∀ (c : ℂ) (ε : ℝ), 0 < ε → ∃ n : ℕ, ‖lam ^ n * f v₀ - c‖ < ε := by
    intro c ε hε
    obtain ⟨_, hmem, n, rfl⟩ := hf.inter_open_nonempty
      (Metric.ball (c • singletonIndicatorLip hG o v₀) (ε / K)) Metric.isOpen_ball
      ⟨c • singletonIndicatorLip hG o v₀, Metric.mem_ball_self (div_pos hε hK)⟩
    refine ⟨n, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    have hdiff := ((T ^ n) f - c • singletonIndicatorLip hG o v₀).toLipFun
      |>.norm_apply_le_vertexLength_add_one_mul v₀
    have heval : ((T ^ n) f - c • singletonIndicatorLip hG o v₀) v₀ = lam ^ n * f v₀ - c := by
      simp [T, smul_compLittle_pow_apply, Function.iterate_fixed hv₀,
        singletonIndicatorLip_apply, singletonIndicatorFun_apply]
    rw [LittleLipschitzSpace.toLipFun_apply, LittleLipschitzSpace.norm_toLipFun, heval] at hdiff
    exact hdiff.trans_lt ((mul_lt_mul_of_pos_left hmem hK).trans_eq (mul_div_cancel₀ ε hK.ne'))
  by_cases hlam : ‖lam‖ ≤ 1
  · obtain ⟨n, hn⟩ := happrox ((‖f v₀‖ + 2 : ℝ) : ℂ) 1 zero_lt_one
    have hbound : ‖lam ^ n * f v₀‖ ≤ ‖f v₀‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hlam)
    have htri : ‖((‖f v₀‖ + 2 : ℝ) : ℂ)‖ ≤ ‖lam ^ n * f v₀‖ +
        ‖lam ^ n * f v₀ - ((‖f v₀‖ + 2 : ℝ) : ℂ)‖ := by
      rw [norm_sub_rev (lam ^ n * f v₀)]
      exact norm_le_insert' ((‖f v₀‖ + 2 : ℝ) : ℂ) (lam ^ n * f v₀)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at htri
    linarith
  · push Not at hlam
    by_cases hfv : f v₀ = 0
    · obtain ⟨n, hn⟩ := happrox 2 1 zero_lt_one; simp [hfv] at hn
    · have htend : Tendsto (fun n : ℕ ↦ ‖lam ^ n * f v₀‖) atTop atTop := by
        simp_rw [norm_mul, norm_pow]
        exact (tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const (norm_pos_iff.mpr hfv)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop 1)
      let S : Finset ℂ := (Finset.range N).image fun n : ℕ ↦ lam ^ n * f v₀
      let g : ℕ → ℂ := fun k ↦ (((k + 2 : ℝ)⁻¹ : ℝ) : ℂ)
      have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
        have h1 : (k₁ + 2 : ℝ)⁻¹ = (k₂ + 2 : ℝ)⁻¹ := by
          simpa only [g, Complex.ofReal_inj] using h
        have h2 : (k₁ : ℝ) + 2 = (k₂ : ℝ) + 2 := by
          simpa only [inv_inv] using congrArg Inv.inv h1
        have h3 : (k₁ : ℝ) = k₂ := by linarith
        exact Nat.cast_injective h3
      have hcard : S.card < ((Finset.range (N + 1)).image g).card := by
        rw [Finset.card_image_of_injective _ hg_inj, Finset.card_range]
        exact (Finset.card_image_le.trans (Finset.card_range N).le).trans_lt (Nat.lt_succ_self N)
      obtain ⟨c, hc_img, hcS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc_img
      have hc_lt : ‖g k‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact inv_lt_one_of_one_lt₀ (by linarith [show (0 : ℝ) ≤ k by positivity])
      have hc_ne : ∀ n < N, lam ^ n * f v₀ ≠ g k := fun n hn heq ↦
        hcS (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, heq⟩)
      let δ : ℝ := if h : (Finset.range N).Nonempty then
        min (1 - ‖g k‖) ((Finset.range N).inf' h fun n ↦ ‖lam ^ n * f v₀ - g k‖) else 1 - ‖g k‖
      have hδ : 0 < δ := by
        dsimp only [δ]; split_ifs with hne
        · exact lt_min (sub_pos.mpr hc_lt) ((Finset.lt_inf'_iff hne).mpr fun n hn ↦
            norm_sub_pos_iff.mpr (hc_ne n (Finset.mem_range.mp hn)))
        · exact sub_pos.mpr hc_lt
      obtain ⟨n, hn⟩ := happrox (g k) δ hδ
      have hn_ge : N ≤ n := by
        by_contra hlt
        have hn_mem : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_le hlt)
        have hle : δ ≤ ‖lam ^ n * f v₀ - g k‖ := by
          dsimp only [δ]; split_ifs with hne
          · exact min_le_of_right_le (Finset.inf'_le _ hn_mem)
          · exact absurd ⟨n, hn_mem⟩ hne
        linarith
      have h2 : ‖lam ^ n * f v₀ - g k‖ < 1 - ‖g k‖ := hn.trans_le (by
        dsimp only [δ]; split_ifs; exacts [min_le_left _ _, le_rfl])
      linarith [hN n hn_ge, norm_le_insert' (lam ^ n * f v₀) (g k)]

/-- Iterated dilation obstruction (`[ColonnaMar2025, Proposition 5.4]`): if
`lam • compLittleCLMOfMapsTo hG o φ hmap` is hypercyclic and `v ≠ o`, then
`n ↦ ‖lam‖ ^ n * G.dist (φ^[n] v) (φ^[n] (hG.treeParent o v))` is unbounded. -/
theorem not_bddAbove_norm_pow_mul_dist_of_isHypercyclic (hG : G.IsTree) (o : V) (lam : ℂ)
    (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
    (hT : Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap))
    {v : V} (hv : v ≠ o) :
    ¬ BddAbove (Set.range fun n : ℕ ↦
      ‖lam‖ ^ n * (G.dist (φ^[n] v) (φ^[n] (hG.treeParent o v)) : ℝ)) := by
  rintro ⟨M, hM⟩
  obtain ⟨f, hf⟩ := Dynamics.isHypercyclic_iff.mp hT
  rw [Dynamics.isHypercyclicVector_iff] at hf
  have hM_nonneg : 0 ≤ M := by
    have h0 : 0 ≤ ‖lam‖ ^ 0 * (G.dist (φ^[0] v) (φ^[0] (hG.treeParent o v)) : ℝ) := by positivity
    exact h0.trans (hM ⟨0, rfl⟩)
  let R : ℝ := ‖f‖ * M + 2
  have hR_pos : 0 < R := by positivity
  obtain ⟨_, hmem, n, rfl⟩ := hf.inter_open_nonempty
    (Metric.ball ((R : ℂ) • sectorIndicatorLip hG o v) 1) Metric.isOpen_ball
    ⟨(R : ℂ) • sectorIndicatorLip hG o v, Metric.mem_ball_self zero_lt_one⟩
  rw [Metric.mem_ball, dist_eq_norm] at hmem
  let g := ((lam • compLittleCLMOfMapsTo hG o φ hmap) ^ n) f
  have hdiff_lt : ‖(g v - g (hG.treeParent o v)) - (R : ℂ)‖ < 1 := by
    have h1 : (g - (R : ℂ) • sectorIndicatorLip hG o v) v -
        (g - (R : ℂ) • sectorIndicatorLip hG o v) (hG.treeParent o v) =
        (g v - g (hG.treeParent o v)) - (R : ℂ) := by
      simp only [LittleLipschitzSpace.sub_apply, LittleLipschitzSpace.smul_apply,
        sectorIndicatorLip_apply, sectorIndicatorFun_apply, smul_eq_mul]
      have hind := indicator_sector_sub_treeParent (R := ℂ) hG hv v
      rw [Set.indicator_of_mem (Set.mem_singleton v)] at hind
      have hR : (R : ℂ) = (R : ℂ) * ((hG.sector o v).indicator (fun _ ↦ 1) v -
          (hG.sector o v).indicator (fun _ ↦ 1) (hG.treeParent o v)) := by rw [hind, mul_one]
      conv_rhs => rw [hR]
      ring
    rw [← h1]
    exact ((g - (R : ℂ) • sectorIndicatorLip hG o v).toLipFun.norm_diff_parent_le hv).trans_lt
      hmem
  have hdiff_le : ‖g v - g (hG.treeParent o v)‖ ≤ ‖f‖ * M := by
    have hgv : g v - g (hG.treeParent o v) =
        lam ^ n * (f (φ^[n] v) - f (φ^[n] (hG.treeParent o v))) := by
      dsimp only [g]
      rw [smul_compLittle_pow_apply, smul_compLittle_pow_apply, mul_sub]
    rw [hgv, norm_mul, norm_pow]
    calc ‖lam‖ ^ n * ‖f (φ^[n] v) - f (φ^[n] (hG.treeParent o v))‖
        ≤ ‖lam‖ ^ n * (‖f‖ * (G.dist (φ^[n] v) (φ^[n] (hG.treeParent o v)) : ℝ)) :=
          mul_le_mul_of_nonneg_left (norm_sub_le_norm_mul_dist f.toLipFun _ _) (by positivity)
      _ = ‖f‖ * (‖lam‖ ^ n * (G.dist (φ^[n] v) (φ^[n] (hG.treeParent o v)) : ℝ)) := by ring
      _ ≤ ‖f‖ * M := mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) (norm_nonneg f)
  have htri : R ≤ ‖g v - g (hG.treeParent o v)‖ +
      ‖(g v - g (hG.treeParent o v)) - (R : ℂ)‖ := by
    calc R = ‖(R : ℂ)‖ := (Real.norm_of_nonneg hR_pos.le).symm.trans (Complex.norm_real R).symm
      _ = ‖(g v - g (hG.treeParent o v)) - ((g v - g (hG.treeParent o v)) - (R : ℂ))‖ :=
          congrArg norm (sub_sub_cancel _ _).symm
      _ ≤ ‖g v - g (hG.treeParent o v)‖ + ‖(g v - g (hG.treeParent o v)) - (R : ℂ)‖ :=
          norm_sub_le _ _
  linarith

end GeneralTreeObstructions

section AccumulativeShiftBlocksAndPowers

/-- Starting index of the `j`-th block summed by the conjugated shift iterate `n`: `0` for
`j = 0` and `φ^[n] (j - 1) + 1` for `j ≥ 1`. -/
def accumBlockStart (φ : ℕ → ℕ) (n j : ℕ) : ℕ :=
  if j = 0 then 0 else φ^[n] (j - 1) + 1

/-- Unfolding identity for `accumBlockStart`. -/
theorem accumBlockStart_def (φ : ℕ → ℕ) (n j : ℕ) :
    accumBlockStart φ n j = if j = 0 then 0 else φ^[n] (j - 1) + 1 := (rfl)

@[simp]
theorem accumBlockStart_zero (φ : ℕ → ℕ) (n : ℕ) : accumBlockStart φ n 0 = 0 := by
  simp [accumBlockStart_def]

@[simp]
theorem accumBlockStart_succ (φ : ℕ → ℕ) (n j : ℕ) :
    accumBlockStart φ n (j + 1) = φ^[n] j + 1 := by
  simp [accumBlockStart_def]

/-- Positive-index formula for `accumBlockStart`. -/
theorem accumBlockStart_of_pos (φ : ℕ → ℕ) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    accumBlockStart φ n j = φ^[n] (j - 1) + 1 := by
  rw [accumBlockStart_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]

private lemma strictMono_le_sub {φ : ℕ → ℕ} (hφ : StrictMono φ) {u v : ℕ} (huv : u ≤ v) :
    v - u ≤ φ v - φ u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le huv
  rw [Nat.add_sub_cancel_left]
  suffices h : φ u + k ≤ φ (u + k) by
    have := hφ.monotone (Nat.le_add_right u k); omega
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt := hφ (Nat.lt_add_one (u + k))
    rw [← Nat.add_assoc u k 1]
    omega

private lemma accumBlockStart_le_iterate {φ : ℕ → ℕ} (hφ : StrictMono φ) (n j : ℕ) :
    accumBlockStart φ n j ≤ φ^[n] j := by
  rcases j with _ | j
  · simp
  · rw [accumBlockStart_succ]; exact (hφ.iterate n) (Nat.lt_succ_self j)

private lemma accumBlock_disjoint_of_lt {φ : ℕ → ℕ} (hφ : StrictMono φ) (n : ℕ)
    {i j : ℕ} (hlt : i < j) :
    Disjoint (Finset.Icc (accumBlockStart φ n i) (φ^[n] i))
      (Finset.Icc (accumBlockStart φ n j) (φ^[n] j)) := by
  refine Finset.disjoint_left.mpr fun k hki hkj ↦ ?_
  rw [Finset.mem_Icc] at hki hkj
  rw [accumBlockStart_of_pos φ n (by omega)] at hkj
  have hle : φ^[n] i ≤ φ^[n] (j - 1) := (hφ.iterate n).monotone (by omega)
  omega

private lemma accumBlock_pairwiseDisjoint {φ : ℕ → ℕ} (hφ : StrictMono φ) (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) fun j ↦
      Finset.Icc (accumBlockStart φ n j) (φ^[n] j) := fun _ _ _ _ hij ↦
  (Nat.lt_or_gt_of_ne hij).elim (accumBlock_disjoint_of_lt hφ n)
    fun hgt ↦ (accumBlock_disjoint_of_lt hφ n hgt).symm

private lemma compLittle_pow_hasse_nat_apply (φ : ℕ → ℕ)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0))
    (n : ℕ) (f : LittleLipschitzSpace isTree_hasse_nat 0) :
    ∀ v : ℕ, ((compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap ^ n) f) v = f (φ^[n] v) := by
  induction n with
  | zero => intro v; simp
  | succ n ih =>
    intro v
    rw [pow_succ', mul_apply_eq_comp, compLittleCLMOfMapsTo_apply, ih (φ v),
      ← Function.iterate_succ_apply]

private lemma compConjC0_pow_apply (φ : ℕ → ℕ)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0))
    (n : ℕ) (x : C₀(ℕ, ℂ)) :
    ((compConjC0 isTree_hasse_nat 0 φ hmap ^ n) x) =
      LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0
        ((compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap ^ n)
          ((LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0).symm x)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, compConjC0_apply, ih]
    simp only [LinearIsometryEquiv.symm_apply_apply]
    rw [pow_succ', mul_apply_eq_comp]

/-- Iterated block-sum formula: for strictly increasing `φ : ℕ → ℕ`,
`((compConjC0 isTree_hasse_nat 0 φ hmap ^ n) x) j =`
`∑ k ∈ Finset.Icc (accumBlockStart φ n j) (φ^[n] j), x k`. -/
theorem compConjC0_hasse_nat_pow_apply {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0))
    (n : ℕ) (x : C₀(ℕ, ℂ)) (j : ℕ) :
    ((compConjC0 isTree_hasse_nat 0 φ hmap ^ n) x) j =
      ∑ k ∈ Finset.Icc (accumBlockStart φ n j) (φ^[n] j), x k := by
  rw [compConjC0_pow_apply, LittleLipschitzSpace.littleLipschitzEquivC0_apply]
  rcases j with _ | j
  · rw [diffMap_root, compLittle_pow_hasse_nat_apply, littleLipschitzEquivC0_symm_hasse_nat_apply,
      accumBlockStart_zero, ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
      Finset.range_eq_Ico]
  · have hj0 : j + 1 ≠ 0 := Nat.add_one_ne_zero j
    rw [diffMap_ne_root isTree_hasse_nat 0 _ hj0, treeParent_hasse_nat hj0, Nat.add_sub_cancel,
      compLittle_pow_hasse_nat_apply, compLittle_pow_hasse_nat_apply,
      littleLipschitzEquivC0_symm_hasse_nat_apply, littleLipschitzEquivC0_symm_hasse_nat_apply,
      accumBlockStart_succ, ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one]
    have hle : φ^[n] j + 1 ≤ φ^[n] (j + 1) + 1 :=
      Nat.add_le_add_right ((hφ_mono.iterate n).monotone (Nat.le_succ j)) 1
    exact (eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico (fun k ↦ x k) hle)).symm

/-- Block-sum formula: for strictly increasing `φ : ℕ → ℕ`,
`compConjC0 isTree_hasse_nat 0 φ hmap x j = ∑ k ∈ Finset.Icc (accumBlockStart φ 1 j) (φ j), x k`.
-/
theorem compConjC0_hasse_nat_apply {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0))
    (x : C₀(ℕ, ℂ)) (j : ℕ) :
    compConjC0 isTree_hasse_nat 0 φ hmap x j =
      ∑ k ∈ Finset.Icc (accumBlockStart φ 1 j) (φ j), x k := by
  simpa only [pow_one, Function.iterate_one] using
    compConjC0_hasse_nat_pow_apply hφ_mono hmap 1 x j

end AccumulativeShiftBlocksAndPowers

section AccumulativeRightInverseAndTheorem31

private lemma lt_apply_of_strictMono_of_pos {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0) (j : ℕ) : j < φ j := by
  induction j with
  | zero => exact hφ_pos
  | succ j ih => exact lt_of_le_of_lt ih (hφ_mono (Nat.lt_succ_self j))

/-- Coordinate formula for the right inverse on sequences `ℕ → ℂ`. -/
def accumRightInvFun (φ : ℕ → ℕ) (x : ℕ → ℂ) (k : ℕ) : ℂ := by
  classical
  exact if k = 0 then 0
    else if k ≤ φ 0 then x 0 / (φ 0 : ℂ)
    else if h : ∃ j : ℕ, k ≤ φ j then
      let j := Nat.find h
      x j / ((φ j - φ (j - 1) : ℕ) : ℂ)
    else 0

/-- Unfolding identity for `accumRightInvFun`. -/
theorem accumRightInvFun_def (φ : ℕ → ℕ) (x : ℕ → ℂ) (k : ℕ) :
    accumRightInvFun φ x k = by
      classical
      exact if k = 0 then 0
        else if k ≤ φ 0 then x 0 / (φ 0 : ℂ)
        else if h : ∃ j : ℕ, k ≤ φ j then
          let j := Nat.find h
          x j / ((φ j - φ (j - 1) : ℕ) : ℂ)
        else 0 := (rfl)

@[simp]
theorem accumRightInvFun_zero (φ : ℕ → ℕ) (x : ℕ → ℂ) : accumRightInvFun φ x 0 = 0 := by
  classical simp [accumRightInvFun_def]

/-- Initial-block value of `accumRightInvFun` for `1 ≤ k ≤ φ 0`. -/
theorem accumRightInvFun_le (φ : ℕ → ℕ) (x : ℕ → ℂ) {k : ℕ} (hk0 : 1 ≤ k) (hkφ : k ≤ φ 0) :
    accumRightInvFun φ x k = x 0 / (φ 0 : ℂ) := by
  classical
  rw [accumRightInvFun_def]; split_ifs <;> first | rfl | omega

/-- Block value of `accumRightInvFun` for `φ (j - 1) < k ≤ φ j` (`1 ≤ j`). -/
theorem accumRightInvFun_of_mem_Ioc {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (x : ℕ → ℂ) {j k : ℕ}
    (hj : 1 ≤ j) (hk1 : φ (j - 1) < k) (hk2 : k ≤ φ j) :
    accumRightInvFun φ x k = x j / ((φ j - φ (j - 1) : ℕ) : ℂ) := by
  classical
  have hnot0 : ¬ k ≤ φ 0 := not_le.mpr (lt_of_le_of_lt (hφ_mono.monotone (Nat.zero_le _)) hk1)
  have hex : ∃ i : ℕ, k ≤ φ i := ⟨j, hk2⟩
  have hfind : Nat.find hex = j := by
    refine le_antisymm (Nat.find_min' hex hk2) ?_
    by_contra hlt
    have hle : φ (Nat.find hex) ≤ φ (j - 1) := hφ_mono.monotone (by omega)
    have hspec := Nat.find_spec hex
    omega
  rw [accumRightInvFun_def]; split_ifs with h1
  · omega
  · dsimp only; congr 1
    · exact congrArg x hfind
    · rw [hfind]

private lemma exists_block_of_gt {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) {k : ℕ} (hk : φ 0 < k) :
    ∃ j : ℕ, 1 ≤ j ∧ φ (j - 1) < k ∧ k ≤ φ j := by
  classical
  have hex : ∃ i : ℕ, k ≤ φ i := ⟨k, hφ_mono.id_le k⟩
  let j := Nat.find hex
  have hj_spec : k ≤ φ j := Nat.find_spec hex
  have hj_pos : 1 ≤ j := by by_contra h0; rw [show j = 0 by omega] at hj_spec; omega
  exact ⟨j, hj_pos, Nat.lt_of_not_le (Nat.find_min hex (by omega)), hj_spec⟩

private lemma norm_accumRightInvFun_le {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0) (x : C₀(ℕ, ℂ)) (k : ℕ) : ‖accumRightInvFun φ x k‖ ≤ ‖x‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [norm_nonneg]
  · by_cases hkφ : k ≤ φ 0
    · rw [accumRightInvFun_le φ x hk0 hkφ, norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) (by exact_mod_cast hφ_pos)).trans
        (ZeroAtInftyContinuousMap.norm_coe_le_norm x 0)
    · obtain ⟨j, hj, hk1, hk2⟩ := exists_block_of_gt hφ_mono (Nat.lt_of_not_ge hkφ)
      rw [accumRightInvFun_of_mem_Ioc hφ_mono x hj hk1 hk2, norm_div, Complex.norm_natCast]
      have hlt : φ (j - 1) < φ j := hφ_mono (by omega)
      have hden : (1 : ℝ) ≤ ((φ j - φ (j - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ φ j - φ (j - 1))
      exact (div_le_self (norm_nonneg _) hden).trans
        (ZeroAtInftyContinuousMap.norm_coe_le_norm x j)

private lemma tendsto_accumRightInvFun_cofinite {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (x : C₀(ℕ, ℂ)) : Tendsto (accumRightInvFun φ x) Filter.cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp (Nat.cofinite_eq_atTop ▸ x.tendsto_cofinite) ε hε)
  refine Filter.eventually_atTop.mpr ⟨φ N + 1, fun k hk ↦ ?_⟩
  have hle0 : φ 0 ≤ φ N := hφ_mono.monotone (Nat.zero_le N)
  obtain ⟨j, hj, hk1, hk2⟩ := exists_block_of_gt hφ_mono (by omega : φ 0 < k)
  have hjN : N ≤ j := by
    by_contra hlt; have := hφ_mono.monotone (by omega : j ≤ N); omega
  rw [accumRightInvFun_of_mem_Ioc hφ_mono x hj hk1 hk2, dist_zero_right, norm_div,
    Complex.norm_natCast]
  have hlt : φ (j - 1) < φ j := hφ_mono (by omega)
  have hxj : ‖x j‖ < ε := by simpa only [dist_zero_right] using hN j hjN
  exact (div_le_self (norm_nonneg _)
    (by exact_mod_cast (by omega : 1 ≤ φ j - φ (j - 1)))).trans_lt hxj

/-- Bounded linear right inverse on `C₀(ℕ, ℂ)` for `compConjC0` when `φ` is strictly
increasing with `0 < φ 0`. -/
def accumRightInv (φ : ℕ → ℕ) (hφ_mono : StrictMono φ) (hφ_pos : 0 < φ 0) :
    C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
  let L : C₀(ℕ, ℂ) →ₗ[ℂ] C₀(ℕ, ℂ) :=
    { toFun := fun x ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (accumRightInvFun φ x)
        (tendsto_accumRightInvFun_cofinite hφ_mono x)
      map_add' := fun x y ↦ by
        classical
        ext k; simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, _root_.add_apply]
        simp only [accumRightInvFun_def]; split_ifs <;> simp [add_div]
      map_smul' := fun c x ↦ by
        classical
        ext k; simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, _root_.smul_apply,
          RingHom.id_apply]
        simp only [accumRightInvFun_def, smul_eq_mul]; split_ifs <;> simp [mul_div_assoc] }
  LinearMap.mkContinuous L 1 fun x ↦ by
    rw [one_mul]
    exact (ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)).mpr fun k ↦ by
      simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
        using norm_accumRightInvFun_le hφ_mono hφ_pos x k

@[simp]
theorem accumRightInv_apply (φ : ℕ → ℕ) (hφ_mono : StrictMono φ) (hφ_pos : 0 < φ 0)
    (x : C₀(ℕ, ℂ)) (k : ℕ) :
    accumRightInv φ hφ_mono hφ_pos x k = accumRightInvFun φ x k := by
  simp [accumRightInv]

/-- Contraction estimate `‖accumRightInv ... x‖ ≤ ‖x‖` on `C₀(ℕ, ℂ)`. -/
theorem norm_accumRightInv_le (φ : ℕ → ℕ) (hφ_mono : StrictMono φ) (hφ_pos : 0 < φ 0)
    (x : C₀(ℕ, ℂ)) : ‖accumRightInv φ hφ_mono hφ_pos x‖ ≤ ‖x‖ :=
  (ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)).mpr fun k ↦ by
    rw [accumRightInv_apply]; exact norm_accumRightInvFun_le hφ_mono hφ_pos x k

private lemma norm_accumRightInv_iterate_le (φ : ℕ → ℕ) (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0) (n : ℕ) (x : C₀(ℕ, ℂ)) :
    ‖(accumRightInv φ hφ_mono hφ_pos)^[n] x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; exact (norm_accumRightInv_le _ _ _ _).trans ih

private lemma clm_iterate_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (n : ℕ) (c : ℂ) (x : X) : T^[n] (c • x) = c • T^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

private lemma clm_iterate_sum {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (n : ℕ) (s : Finset ι) (g : ι → X) :
    T^[n] (∑ i ∈ s, g i) = ∑ i ∈ s, T^[n] (g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Function.iterate_succ_apply' T n (g i)).symm

private lemma c0_norm_sum_le_of_disjoint {α : Type*} (I : Finset α) (F : α → C₀(ℕ, ℂ))
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ a ∈ I, ‖F a‖ ≤ M)
    (hdisj : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ r, F a r ≠ 0 → F b r = 0) :
    ‖∑ a ∈ I, F a‖ ≤ M := by
  refine (ZeroAtInftyContinuousMap.norm_le hM).mpr fun r ↦ ?_
  rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
  by_cases hex : ∃ a ∈ I, F a r ≠ 0
  · obtain ⟨a, ha, har⟩ := hex
    rw [Finset.sum_eq_single a (fun b hb hba ↦ hdisj a ha b hb hba.symm r har)
      (fun h ↦ absurd ha h)]
    exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (F a) r).trans (hnorm a ha)
  · push Not at hex
    rw [Finset.sum_eq_zero fun a ha ↦ by simpa using hex a ha]
    simpa using hM

/-- Right-inverse identity on `C₀(ℕ, ℂ)`: `compConjC0 ... (accumRightInv ... x) = x`. -/
theorem compConjC0_accumRightInv {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hφ_pos : 0 < φ 0)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0))
    (x : C₀(ℕ, ℂ)) :
    compConjC0 isTree_hasse_nat 0 φ hmap (accumRightInv φ hφ_mono hφ_pos x) = x := by
  ext j
  rw [compConjC0_hasse_nat_apply hφ_mono hmap]
  rcases j with _ | j
  · rw [accumBlockStart_zero, show Finset.Icc 0 (φ 0) = insert 0 (Finset.Icc 1 (φ 0)) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), accumRightInv_apply, accumRightInvFun_zero, zero_add]
    have hcongr : (∑ k ∈ Finset.Icc 1 (φ 0), accumRightInv φ hφ_mono hφ_pos x k) =
        ∑ _k ∈ Finset.Icc 1 (φ 0), x 0 / (φ 0 : ℂ) := Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; rw [accumRightInv_apply, accumRightInvFun_le φ x hk.1 hk.2]
    rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hφ_pos.ne')
  · rw [accumBlockStart_succ, Function.iterate_one]
    have hcongr : (∑ k ∈ Finset.Icc (φ j + 1) (φ (j + 1)),
        accumRightInv φ hφ_mono hφ_pos x k) =
        ∑ _k ∈ Finset.Icc (φ j + 1) (φ (j + 1)),
          x (j + 1) / ((φ (j + 1) - φ j : ℕ) : ℂ) := Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; rw [accumRightInv_apply]
      exact accumRightInvFun_of_mem_Ioc hφ_mono x (by omega : 1 ≤ j + 1)
        (by rw [Nat.add_sub_cancel]; exact hk.1) hk.2
    rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hlt : φ j < φ (j + 1) := hφ_mono (Nat.lt_succ_self j)
    rw [show φ (j + 1) + 1 - (φ j + 1) = φ (j + 1) - φ j by omega]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))

/-- `accumRightInv` preserves the finitely supported subspace `c00Submodule ℕ`. -/
theorem accumRightInv_mem_c00Submodule {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0) {x : C₀(ℕ, ℂ)} (hx : x ∈ c00Submodule ℕ) :
    accumRightInv φ hφ_mono hφ_pos x ∈ c00Submodule ℕ := by
  have hbdd := (mem_c00Submodule_iff_bddAbove isTree_hasse_nat 0 x).mp hx
  rw [mem_c00Submodule_iff_bddAbove isTree_hasse_nat 0]
  refine ⟨φ (suppHeight (hasse ℕ) 0 x), fun k ⟨k', hk', hk_eq⟩ ↦ ?_⟩
  rw [← hk_eq, vertexLength_hasse_nat]; by_contra hgt
  have hle0 : φ 0 ≤ φ (suppHeight (hasse ℕ) 0 x) := hφ_mono.monotone (Nat.zero_le _)
  obtain ⟨j, hj, hk1, hk2⟩ := exists_block_of_gt hφ_mono (by omega : φ 0 < k')
  have hj_gt : suppHeight (hasse ℕ) 0 x < j := by
    by_contra hj_le; have := hφ_mono.monotone (by omega : j ≤ suppHeight (hasse ℕ) 0 x); omega
  have hxj : x j = 0 :=
    eq_zero_of_suppHeight_lt hbdd (by rw [vertexLength_hasse_nat]; exact hj_gt)
  apply hk'
  rw [accumRightInv_apply, accumRightInvFun_of_mem_Ioc hφ_mono x hj hk1 hk2, hxj, zero_div]

private lemma sum_range_block_eq {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (y : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (φ N + 1), y k =
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.Icc (accumBlockStart φ 1 j) (φ j), y k := by
  rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ by
    simpa only [Function.iterate_one] using
      accumBlock_pairwiseDisjoint hφ_mono 1 trivial trivial hij)]
  congr 1; ext k; simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · intro hk
    by_cases hk0 : k ≤ φ 0
    · exact ⟨0, Nat.succ_pos N, by simp, hk0⟩
    · obtain ⟨j, hj, hk1, hk2⟩ := exists_block_of_gt hφ_mono (Nat.lt_of_not_ge hk0)
      have hj_le : j ≤ N := by
        by_contra hgt; have := hφ_mono.monotone (by omega : N ≤ j - 1); omega
      exact ⟨j, Nat.lt_succ_of_le hj_le, by rw [accumBlockStart_of_pos φ 1 hj]; exact hk1, hk2⟩
  · rintro ⟨j, hjN, _, hk2⟩
    exact Nat.lt_succ_of_le (hk2.trans (hφ_mono.monotone (by omega)))

/-- `accumRightInv` preserves `sigma00Submodule isTree_hasse_nat 0`. -/
theorem accumRightInv_mem_sigma00Submodule {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0))
    {x : C₀(ℕ, ℂ)} (hx : x ∈ sigma00Submodule isTree_hasse_nat 0) :
    accumRightInv φ hφ_mono hφ_pos x ∈ sigma00Submodule isTree_hasse_nat 0 := by
  have hx_c00 : x ∈ c00Submodule ℕ := sigma00Submodule_le_c00Submodule isTree_hasse_nat 0 hx
  have hy_c00 : accumRightInv φ hφ_mono hφ_pos x ∈ c00Submodule ℕ :=
    accumRightInv_mem_c00Submodule hφ_mono hφ_pos hx_c00
  rw [mem_sigma00Submodule_hasse_nat_iff_tsum] at hx ⊢
  refine ⟨hy_c00, ?_⟩
  let N := suppHeight (hasse ℕ) 0 x
  have hbdd_x := (mem_c00Submodule_iff_bddAbove isTree_hasse_nat 0 x).mp hx_c00
  have hy_zero : ∀ k, φ N + 1 ≤ k → accumRightInv φ hφ_mono hφ_pos x k = 0 := fun k hk ↦ by
    have hle0 : φ 0 ≤ φ N := hφ_mono.monotone (Nat.zero_le N)
    obtain ⟨j, hj, hk1, hk2⟩ := exists_block_of_gt hφ_mono (by omega : φ 0 < k)
    have hj_gt : N < j := by by_contra hj_le; have := hφ_mono.monotone (by omega : j ≤ N); omega
    have hxj : x j = 0 :=
      eq_zero_of_suppHeight_lt hbdd_x (by rw [vertexLength_hasse_nat]; exact hj_gt)
    rw [accumRightInv_apply, accumRightInvFun_of_mem_Ioc hφ_mono x hj hk1 hk2, hxj, zero_div]
  rw [tsum_eq_sum fun k hk ↦ hy_zero k (by rw [Finset.mem_range, not_lt] at hk; exact hk),
    sum_range_block_eq hφ_mono]
  have hcongr : (∑ j ∈ Finset.range (N + 1),
      ∑ k ∈ Finset.Icc (accumBlockStart φ 1 j) (φ j), accumRightInv φ hφ_mono hφ_pos x k) =
      ∑ j ∈ Finset.range (N + 1), x j := Finset.sum_congr rfl fun j _ ↦ by
    rw [← compConjC0_hasse_nat_apply hφ_mono hmap, compConjC0_accumRightInv hφ_mono hφ_pos hmap]
  rw [hcongr, ← tsum_eq_sum_range_suppHeight hx_c00, hx.2]

/-- Eventual nilpotency on `sigma00Submodule isTree_hasse_nat 0`: for `x` in the zero-sum
finitely supported subspace, `(compConjC0 isTree_hasse_nat 0 φ hmap ^ n) x = 0` for all
`n ≥ suppHeight (hasse ℕ) 0 x`. -/
theorem compConjC0_pow_eq_zero_of_suppHeight_le {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0))
    {x : C₀(ℕ, ℂ)} (hx : x ∈ sigma00Submodule isTree_hasse_nat 0) {n : ℕ}
    (hn : suppHeight (hasse ℕ) 0 x ≤ n) :
    (compConjC0 isTree_hasse_nat 0 φ hmap ^ n) x = 0 := by
  have hmem := (mem_sigma00Submodule_hasse_nat_iff x).mp hx
  have hbdd := (mem_c00Submodule_iff_bddAbove isTree_hasse_nat 0 x).mp hmem.1
  have hiter0 : ∀ m : ℕ, m ≤ φ^[m] 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact lt_of_le_of_lt ih (lt_apply_of_strictMono_of_pos hφ_mono hφ_pos (φ^[m] 0))
  have hsupp_le : suppHeight (hasse ℕ) 0 x ≤ φ^[n] 0 := hn.trans (hiter0 n)
  ext j
  rw [compConjC0_hasse_nat_pow_apply hφ_mono hmap, _root_.zero_apply]
  rcases j with _ | j
  · rw [accumBlockStart_zero]
    have hsplit := Finset.sum_Ico_consecutive (fun k ↦ x k)
      (Nat.zero_le (suppHeight (hasse ℕ) 0 x + 1)) (Nat.succ_le_succ hsupp_le)
    rw [Nat.Ico_zero_eq_range, hmem.2, zero_add, Nat.Ico_zero_eq_range,
      Nat.succ_eq_add_one] at hsplit
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Nat.Ico_zero_eq_range, ← hsplit]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      exact eq_zero_of_suppHeight_lt hbdd (by rw [vertexLength_hasse_nat]; omega)
  · rw [accumBlockStart_succ]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have h0j : φ^[n] 0 ≤ φ^[n] j := (hφ_mono.iterate n).monotone (Nat.zero_le j)
    exact eq_zero_of_suppHeight_lt hbdd (by rw [vertexLength_hasse_nat]; omega)

/-- Unconditional summability of forward orbits for `x ∈ sigma00Submodule isTree_hasse_nat 0`. -/
theorem summable_compConjC0_pow_of_mem_sigma00Submodule {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0))
    {x : C₀(ℕ, ℂ)} (hx : x ∈ sigma00Submodule isTree_hasse_nat 0) :
    Summable fun n : ℕ ↦ (compConjC0 isTree_hasse_nat 0 φ hmap ^ n) x :=
  summable_of_ne_finset_zero (s := Finset.range (suppHeight (hasse ℕ) 0 x)) fun n hn ↦
    compConjC0_pow_eq_zero_of_suppHeight_le hφ_mono hφ_pos hmap hx
      (by rw [Finset.mem_range, not_lt] at hn; exact hn)

private lemma sum_smul_single_apply (I : Finset ℕ) (c : ℕ → ℂ) (r : ℕ) :
    (∑ k ∈ I, c k • ZeroAtInftyContinuousMap.single k (1 : ℂ)) r =
      if r ∈ I then c r else 0 := by
  rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
  have hcongr : (∑ k ∈ I, (c k • ZeroAtInftyContinuousMap.single k (1 : ℂ)) r) =
      ∑ k ∈ I, if r = k then c k else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp only [_root_.smul_apply, smul_eq_mul, ZeroAtInftyContinuousMap.single_apply,
        mul_ite, mul_one, mul_zero]
  rw [hcongr, Finset.sum_ite_eq]

private lemma accumRightInv_single {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hφ_pos : 0 < φ 0)
    {l : ℕ} (hl : 1 ≤ l) :
    accumRightInv φ hφ_mono hφ_pos (ZeroAtInftyContinuousMap.single l (1 : ℂ)) =
      ∑ k ∈ Finset.Icc (φ (l - 1) + 1) (φ l),
        ((1 : ℂ) / ((φ l - φ (l - 1) : ℕ) : ℂ)) • ZeroAtInftyContinuousMap.single k (1 : ℂ) := by
  ext r; rw [accumRightInv_apply, sum_smul_single_apply]
  split_ifs with hr
  · rw [Finset.mem_Icc] at hr
    rw [accumRightInvFun_of_mem_Ioc hφ_mono _ hl (by omega) hr.2,
      ZeroAtInftyContinuousMap.single_eq_same]
  · rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact accumRightInvFun_zero _ _
    · by_cases hrφ : r ≤ φ 0
      · rw [accumRightInvFun_le _ _ hr0 hrφ,
          ZeroAtInftyContinuousMap.single_eq_of_ne (by omega : (0 : ℕ) ≠ l), zero_div]
      · obtain ⟨j, hj, hk1, hk2⟩ := exists_block_of_gt hφ_mono (Nat.lt_of_not_ge hrφ)
        have hjl : j ≠ l := by rintro rfl; exact hr (Finset.mem_Icc.mpr ⟨by omega, hk2⟩)
        rw [accumRightInvFun_of_mem_Ioc hφ_mono _ hj hk1 hk2,
          ZeroAtInftyContinuousMap.single_eq_of_ne hjl, zero_div]

private lemma accumRightInv_single_zero {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hφ_pos : 0 < φ 0) :
    accumRightInv φ hφ_mono hφ_pos (ZeroAtInftyContinuousMap.single 0 (1 : ℂ)) =
      ∑ k ∈ Finset.Icc 1 (φ 0),
        ((1 : ℂ) / (φ 0 : ℂ)) • ZeroAtInftyContinuousMap.single k (1 : ℂ) := by
  ext r; rw [accumRightInv_apply, sum_smul_single_apply]
  split_ifs with hr
  · rw [Finset.mem_Icc] at hr
    rw [accumRightInvFun_le _ _ hr.1 hr.2, ZeroAtInftyContinuousMap.single_eq_same]
  · rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact accumRightInvFun_zero _ _
    · have hrφ : ¬ r ≤ φ 0 := fun h ↦ hr (Finset.mem_Icc.mpr ⟨hr0, h⟩)
      obtain ⟨j, hj, hk1, hk2⟩ := exists_block_of_gt hφ_mono (Nat.lt_of_not_ge hrφ)
      rw [accumRightInvFun_of_mem_Ioc hφ_mono _ hj hk1 hk2,
        ZeroAtInftyContinuousMap.single_eq_of_ne (by omega : j ≠ 0), zero_div]

private lemma support_accumRightInv_iterate_single {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0) {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    Function.support ((accumRightInv φ hφ_mono hφ_pos)^[n]
        (ZeroAtInftyContinuousMap.single l (1 : ℂ))) =
      (Finset.Icc (accumBlockStart φ n l) (φ^[n] l) : Set ℕ) := by
  induction n with
  | zero =>
    ext k; simp only [Function.iterate_zero_apply, Function.mem_support, ne_eq, Finset.mem_coe,
      Finset.mem_Icc, accumBlockStart_of_pos φ 0 hl, Nat.sub_add_cancel hl,
      ZeroAtInftyContinuousMap.single_apply]
    constructor
    · intro hk; have hkl : k = l := by by_contra hne; simp [hne] at hk
      subst hkl; exact ⟨le_rfl, le_rfl⟩
    · rintro ⟨h1, h2⟩; obtain rfl : k = l := le_antisymm h2 h1; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']; ext k
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_Icc,
      accumBlockStart_of_pos φ (n + 1) hl, accumRightInv_apply]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [accumRightInvFun_zero]; simp
    · by_cases hkφ : k ≤ φ 0
      · rw [accumRightInvFun_le _ _ hk0 hkφ]
        have h0 : (accumRightInv φ hφ_mono hφ_pos)^[n]
            (ZeroAtInftyContinuousMap.single l (1 : ℂ)) 0 = 0 := by
          by_contra hne; change (0 : ℕ) ∈ Function.support _ at hne
          rw [ih, Finset.mem_coe, Finset.mem_Icc, accumBlockStart_of_pos φ n hl] at hne; omega
        have hle : φ 0 ≤ φ^[n + 1] (l - 1) := by
          rw [Function.iterate_succ_apply']; exact hφ_mono.monotone (Nat.zero_le _)
        rw [h0, zero_div, eq_self_iff_true, not_true_eq_false, false_iff, not_and]; intro; omega
      · obtain ⟨j, hj, hk1, hk2⟩ := exists_block_of_gt hφ_mono (Nat.lt_of_not_ge hkφ)
        rw [accumRightInvFun_of_mem_Ioc hφ_mono _ hj hk1 hk2]
        have hden : ((φ j - φ (j - 1) : ℕ) : ℂ) ≠ 0 := by
          have := hφ_mono (by omega : j - 1 < j); exact Nat.cast_ne_zero.mpr (by omega)
        rw [← ne_eq, div_ne_zero_iff, and_iff_left hden]
        change j ∈ Function.support _ ↔ _
        rw [ih, Finset.mem_coe, Finset.mem_Icc, accumBlockStart_of_pos φ n hl,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by have := hφ_mono.monotone (by omega : φ^[n] (l - 1) ≤ j - 1); omega,
            hk2.trans (hφ_mono.monotone h2)⟩
        · rintro ⟨h1, h2⟩
          have hj1 := hφ_mono.lt_iff_lt.mp (by omega : φ (φ^[n] (l - 1)) < φ j)
          have hj2 := hφ_mono.lt_iff_lt.mp (by omega : φ (j - 1) < φ (φ^[n] l))
          omega

private lemma accumBlock_disjoint_across_iter {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0) {l : ℕ} (hl : 1 ≤ l) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (Finset.Icc (accumBlockStart φ m l) (φ^[m] l))
      (Finset.Icc (accumBlockStart φ n l) (φ^[n] l)) := by
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  refine Finset.disjoint_left.mpr fun k hkm hkn ↦ ?_
  rw [Finset.mem_Icc, accumBlockStart_of_pos φ m hl] at hkm
  rw [Finset.mem_Icc, accumBlockStart_of_pos φ n hl] at hkn
  have h1 : l ≤ φ (l - 1) := by
    have := lt_apply_of_strictMono_of_pos hφ_mono hφ_pos (l - 1); omega
  have h2 : φ^[m] l ≤ φ^[m + 1] (l - 1) := by
    rw [Function.iterate_succ_apply]; exact (hφ_mono.iterate m).monotone h1
  have h3 : φ^[m + 1] (l - 1) ≤ φ^[n] (l - 1) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ n by omega); rw [hd]
    clear hd hlt hmn hkm hkn; induction d with
    | zero => simp
    | succ d ih =>
      conv_rhs => rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact ih.trans (lt_apply_of_strictMono_of_pos hφ_mono hφ_pos _).le
  omega

private lemma norm_accumRightInv_iterate_single_le_half {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0) :
    ∀ (m l : ℕ), 1 ≤ l → 2 ≤ φ^[m] l - φ^[m] (l - 1) →
      ‖(accumRightInv φ hφ_mono hφ_pos)^[m] (ZeroAtInftyContinuousMap.single l (1 : ℂ))‖ ≤
        (1 / 2 : ℝ) := by
  intro m; induction m with
  | zero => intro l hl hdist; simp only [Function.iterate_zero_apply] at hdist; omega
  | succ m ih =>
    intro l hl hdist
    rw [Function.iterate_succ_apply, accumRightInv_single hφ_mono hφ_pos hl,
      clm_iterate_sum _ m _ _]
    simp_rw [clm_iterate_smul]
    refine c0_norm_sum_le_of_disjoint _ _ (by norm_num) (fun s hs ↦ ?_)
      (fun s hs s' hs' hne r hr ↦ ?_)
    · rw [Finset.mem_Icc] at hs
      have hs1 : 1 ≤ s := by omega
      rw [norm_smul, one_div, norm_inv, Complex.norm_natCast]
      have hlt_φ : φ (l - 1) < φ l := hφ_mono (by omega)
      by_cases h2 : 2 ≤ φ l - φ (l - 1)
      · have hinv : ((φ l - φ (l - 1) : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [one_div, inv_le_inv₀ (by exact_mod_cast (by omega : 0 < φ l - φ (l - 1)))
            (by norm_num)]
          exact_mod_cast h2
        have hns := (norm_accumRightInv_iterate_le φ hφ_mono hφ_pos m _).trans_eq
          (ZeroAtInftyContinuousMap.norm_single s (1 : ℂ) |>.trans norm_one)
        exact (mul_le_mul hinv hns (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
      · have h1 : φ l - φ (l - 1) = 1 := by omega
        have hs_eq : s = φ l := by omega
        have hsm1_eq : s - 1 = φ (l - 1) := by omega
        have hdist_s : 2 ≤ φ^[m] s - φ^[m] (s - 1) := by
          rw [hsm1_eq, hs_eq, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
          exact hdist
        rw [h1, Nat.cast_one, inv_one, one_mul]
        exact ih s hs1 hdist_s
    · rw [_root_.smul_apply, smul_eq_mul] at hr ⊢
      have hrs : (accumRightInv φ hφ_mono hφ_pos)^[m]
          (ZeroAtInftyContinuousMap.single s 1) r ≠ 0 := right_ne_zero_of_mul hr
      rw [Finset.mem_Icc] at hs hs'
      by_contra hne0
      have hne' : (accumRightInv φ hφ_mono hφ_pos)^[m]
          (ZeroAtInftyContinuousMap.single s' 1) r ≠ 0 := right_ne_zero_of_mul hne0
      have hr_s : r ∈ Finset.Icc (accumBlockStart φ m s) (φ^[m] s) := by
        rw [← Finset.mem_coe, ← support_accumRightInv_iterate_single hφ_mono hφ_pos (by omega) m]
        exact hrs
      have hr_s' : r ∈ Finset.Icc (accumBlockStart φ m s') (φ^[m] s') := by
        rw [← Finset.mem_coe, ← support_accumRightInv_iterate_single hφ_mono hφ_pos (by omega) m]
        exact hne'
      exact Finset.disjoint_left.mp
        (accumBlock_pairwiseDisjoint hφ_mono m trivial trivial hne) hr_s hr_s'

private lemma summable_accumRightInv_iterate_of_pos {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0)
    (h4 : ∀ j : ℕ, 1 ≤ j →
      Tendsto (fun n : ℕ ↦ (hasse ℕ).dist (φ^[n] j) (φ^[n] (j - 1))) atTop atTop)
    {l : ℕ} (hl : 1 ≤ l) :
    Summable fun n : ℕ ↦
      (accumRightInv φ hφ_mono hφ_pos)^[n] (ZeroAtInftyContinuousMap.single l (1 : ℂ)) := by
  classical
  have hdist_ev : ∀ k : ℕ, 1 ≤ k → ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M, 2 ≤ φ^[m] k - φ^[m] (k - 1) := by
    intro k hk; have ht := h4 k hk; simp_rw [dist_hasse_nat] at ht
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop 2)
    refine ⟨max M 1, le_max_right _ _, fun m hm ↦ ?_⟩
    have hm' := hM m ((le_max_left M 1).trans hm)
    rwa [Nat.dist_eq_sub_of_le_right ((hφ_mono.iterate m).monotone (Nat.sub_le k 1))] at hm'
  let nextS : ℕ → ℕ := fun s ↦ s + max 1
    ((Finset.Icc (accumBlockStart φ s l) (φ^[s] l)).sup fun k ↦
      if hk : 1 ≤ k then Classical.choose (hdist_ev k hk) else 0)
  let S : ℕ → ℕ := fun j ↦ nextS^[j] 0
  have hS0 : S 0 = 0 := rfl
  have hS_step : ∀ j, S (j + 1) = nextS (S j) := fun j ↦ Function.iterate_succ_apply' nextS j 0
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun j ↦ by
    rw [hS_step]; dsimp only [nextS]; omega
  have hS_dist : ∀ j : ℕ, ∀ k ∈ Finset.Icc (accumBlockStart φ (S j) l) (φ^[S j] l),
      1 ≤ k ∧ 2 ≤ φ^[S (j + 1) - S j] k - φ^[S (j + 1) - S j] (k - 1) := by
    intro j k hk
    have hk1 : 1 ≤ k := by rw [Finset.mem_Icc, accumBlockStart_of_pos φ (S j) hl] at hk; omega
    refine ⟨hk1, (Classical.choose_spec (hdist_ev k hk1)).2 _ ?_⟩
    have hle_sup := Finset.le_sup (f := fun k' ↦
      if hk' : 1 ≤ k' then Classical.choose (hdist_ev k' hk') else 0) hk
    simp only [hk1, ↓reduceDIte] at hle_sup; rw [hS_step]; dsimp only [nextS]; omega
  have hnorm_S : ∀ j : ℕ,
      ‖(accumRightInv φ hφ_mono hφ_pos)^[S j] (ZeroAtInftyContinuousMap.single l (1 : ℂ))‖ ≤
        (1 / 2 : ℝ) ^ j := by
    intro j; induction j with
    | zero => simp [hS0]
    | succ j ih =>
      let m := S (j + 1) - S j
      have hm : S (j + 1) = m + S j := (Nat.sub_add_cancel (hS_mono (Nat.le_succ j))).symm
      let y := (accumRightInv φ hφ_mono hφ_pos)^[S j] (ZeroAtInftyContinuousMap.single l (1 : ℂ))
      let I := Finset.Icc (accumBlockStart φ (S j) l) (φ^[S j] l)
      have hy_eq : y = ∑ k ∈ I, (y k) • ZeroAtInftyContinuousMap.single k (1 : ℂ) := by
        ext r; rw [sum_smul_single_apply]
        split_ifs with hr
        · rfl
        · by_contra hyr; change r ∈ Function.support y at hyr
          rw [support_accumRightInv_iterate_single hφ_mono hφ_pos hl] at hyr; exact hr hyr
      rw [hm, Function.iterate_add_apply]
      change ‖(accumRightInv φ hφ_mono hφ_pos)^[m] y‖ ≤ (1 / 2 : ℝ) ^ (j + 1)
      conv_lhs => rw [hy_eq, clm_iterate_sum _ m _ _]
      simp_rw [clm_iterate_smul]
      refine c0_norm_sum_le_of_disjoint _ _ (by positivity) (fun k hk ↦ ?_)
        (fun k hk k' hk' hne r hr ↦ ?_)
      · rw [norm_smul, pow_succ]
        exact mul_le_mul ((ZeroAtInftyContinuousMap.norm_coe_le_norm y k).trans ih)
          (norm_accumRightInv_iterate_single_le_half hφ_mono hφ_pos m k
            (hS_dist j k hk).1 (hS_dist j k hk).2)
          (norm_nonneg _) (by positivity)
      · rw [_root_.smul_apply, smul_eq_mul] at hr ⊢
        have hrk := right_ne_zero_of_mul hr
        by_contra hne0
        have hrk' := right_ne_zero_of_mul hne0
        have hr_k : r ∈ Finset.Icc (accumBlockStart φ m k) (φ^[m] k) := by
          rw [← Finset.mem_coe, ← support_accumRightInv_iterate_single hφ_mono hφ_pos
            (hS_dist j k hk).1 m]
          exact hrk
        have hr_k' : r ∈ Finset.Icc (accumBlockStart φ m k') (φ^[m] k') := by
          rw [← Finset.mem_coe, ← support_accumRightInv_iterate_single hφ_mono hφ_pos
            (hS_dist j k' hk').1 m]
          exact hrk'
        exact Finset.disjoint_left.mp
          (accumBlock_pairwiseDisjoint hφ_mono m trivial trivial hne) hr_k hr_k'
  have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖(accumRightInv φ hφ_mono hφ_pos)^[n]
      (ZeroAtInftyContinuousMap.single l (1 : ℂ))‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine Filter.eventually_atTop.mpr ⟨S j, fun n hn ↦ ?_⟩
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
    have hn_eq : n = (n - S j) + S j := by omega
    calc ‖(accumRightInv φ hφ_mono hφ_pos)^[n] (ZeroAtInftyContinuousMap.single l (1 : ℂ))‖
        = ‖(accumRightInv φ hφ_mono hφ_pos)^[n - S j]
            ((accumRightInv φ hφ_mono hφ_pos)^[S j]
              (ZeroAtInftyContinuousMap.single l (1 : ℂ)))‖ := by
          conv_lhs => rw [hn_eq, Function.iterate_add_apply]
      _ ≤ ‖(accumRightInv φ hφ_mono hφ_pos)^[S j]
            (ZeroAtInftyContinuousMap.single l (1 : ℂ))‖ :=
          norm_accumRightInv_iterate_le φ hφ_mono hφ_pos _ _
      _ ≤ (1 / 2 : ℝ) ^ j := hnorm_S j
      _ < ε := hj
  rw [summable_iff_vanishing_norm]; intro ε hε
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hnorm_tend (ε / 2) (half_pos hε))
  refine ⟨Finset.range N, fun F hF ↦ ?_⟩
  refine (c0_norm_sum_le_of_disjoint F _ (half_pos hε).le (fun n hn ↦ ?_)
    (fun m hm n hn hmn r hr ↦ ?_)).trans_lt (half_lt_self hε)
  · have hnN : N ≤ n := by
      by_contra hlt
      exact Finset.disjoint_left.mp hF hn (Finset.mem_range.mpr (Nat.lt_of_not_le hlt))
    simpa only [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] using (hN n hnN).le
  · by_contra hnr
    have hrm : r ∈ Finset.Icc (accumBlockStart φ m l) (φ^[m] l) := by
      rw [← Finset.mem_coe, ← support_accumRightInv_iterate_single hφ_mono hφ_pos hl m]; exact hr
    have hrn : r ∈ Finset.Icc (accumBlockStart φ n l) (φ^[n] l) := by
      rw [← Finset.mem_coe, ← support_accumRightInv_iterate_single hφ_mono hφ_pos hl n]; exact hnr
    exact Finset.disjoint_left.mp (accumBlock_disjoint_across_iter hφ_mono hφ_pos hl hmn) hrm hrn

/-- Unconditional summability of right-inverse orbits: when iterated step distances diverge,
`∑' n, accumRightInv^[n] x` converges unconditionally for every `x ∈ c00Submodule ℕ`. -/
theorem summable_accumRightInv_iterate_of_mem_c00Submodule {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0)
    (h4 : ∀ j : ℕ, 1 ≤ j →
      Tendsto (fun n : ℕ ↦ (hasse ℕ).dist (φ^[n] j) (φ^[n] (j - 1))) atTop atTop)
    {x : C₀(ℕ, ℂ)} (hx : x ∈ c00Submodule ℕ) :
    Summable fun n : ℕ ↦ (accumRightInv φ hφ_mono hφ_pos)^[n] x := by
  classical
  have hsingle : ∀ l : ℕ, Summable fun n : ℕ ↦
      (accumRightInv φ hφ_mono hφ_pos)^[n] (ZeroAtInftyContinuousMap.single l (1 : ℂ)) := by
    intro l; rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [← summable_nat_add_iff 1]
      have heq : (fun n : ℕ ↦ (accumRightInv φ hφ_mono hφ_pos)^[n + 1]
          (ZeroAtInftyContinuousMap.single 0 (1 : ℂ))) =
          fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (φ 0), ((1 : ℂ) / (φ 0 : ℂ)) •
            (accumRightInv φ hφ_mono hφ_pos)^[n] (ZeroAtInftyContinuousMap.single k (1 : ℂ)) := by
        ext n r
        rw [Function.iterate_succ_apply, accumRightInv_single_zero hφ_mono hφ_pos,
          clm_iterate_sum _ n _ _]
        simp_rw [clm_iterate_smul]
      rw [heq]
      exact summable_sum fun k hk ↦
        (summable_accumRightInv_iterate_of_pos hφ_mono hφ_pos h4
          (Finset.mem_Icc.mp hk).1).const_smul _
    · exact summable_accumRightInv_iterate_of_pos hφ_mono hφ_pos h4 hl
  have hfin := (mem_c00Submodule_iff x).mp hx
  have hx_eq : x = ∑ l ∈ hfin.toFinset, x l • ZeroAtInftyContinuousMap.single l (1 : ℂ) := by
    ext r; simp only [ZeroAtInftyContinuousMap.smul_single_one,
      ZeroAtInftyContinuousMap.sum_single_apply, Set.Finite.mem_toFinset, Function.mem_support]
    split_ifs with hr <;> [rfl; exact not_not.mp hr]
  have hiter_eq : (fun n : ℕ ↦ (accumRightInv φ hφ_mono hφ_pos)^[n] x) =
      fun n : ℕ ↦ ∑ l ∈ hfin.toFinset, x l •
        (accumRightInv φ hφ_mono hφ_pos)^[n] (ZeroAtInftyContinuousMap.single l (1 : ℂ)) := by
    ext n r; conv_lhs => rw [hx_eq, clm_iterate_sum _ n _ _]
    simp_rw [clm_iterate_smul]
  rw [hiter_eq]
  exact summable_sum fun l _ ↦ (hsingle l).const_smul _

/-- Divergence of the iterated step distances `dist (φ^[n] j) (φ^[n] (j - 1))` implies the
Frequent Hypercyclicity Criterion for `compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap`. -/
theorem satisfiesFrequentHypercyclicityCriterion_compLittle_of_tendsto_dist {φ : ℕ → ℕ}
    (hφ_mono : StrictMono φ) (hφ_pos : 0 < φ 0)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0))
    (h4 : ∀ j : ℕ, 1 ≤ j →
      Tendsto (fun n : ℕ ↦ (hasse ℕ).dist (φ^[n] j) (φ^[n] (j - 1))) atTop atTop) :
    Dynamics.SatisfiesFrequentHypercyclicityCriterion
      (compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap) := by
  rw [← satisfiesFrequentHypercyclicityCriterion_compConjC0_iff]
  let _ : DecidableEq ℕ := inferInstance
  exact Dynamics.satisfiesFrequentHypercyclicityCriterion_of_mapsTo
    (X₀ := (sigma00Submodule isTree_hasse_nat 0 : Set C₀(ℕ, ℂ)))
    (B := accumRightInv φ hφ_mono hφ_pos)
    (fun _ hx ↦ accumRightInv_mem_sigma00Submodule hφ_mono hφ_pos hmap hx)
    (dense_sigma00Submodule isTree_hasse_nat 0)
    (fun _ hx ↦ summable_compConjC0_pow_of_mem_sigma00Submodule hφ_mono hφ_pos hmap hx)
    (fun _ hx ↦ summable_accumRightInv_iterate_of_mem_c00Submodule hφ_mono hφ_pos h4
      (sigma00Submodule_le_c00Submodule isTree_hasse_nat 0 hx))
    (fun _ _ ↦ compConjC0_accumRightInv hφ_mono hφ_pos hmap _)

private lemma monotone_dist_iterate_hasse_nat {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (j : ℕ) :
    Monotone fun n : ℕ ↦ (hasse ℕ).dist (φ^[n] j) (φ^[n] (j - 1)) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [dist_hasse_nat, dist_hasse_nat,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hle : φ^[n] (j - 1) ≤ φ^[n] j := (hφ_mono.iterate n).monotone (Nat.sub_le j 1)
    have hle' : φ (φ^[n] (j - 1)) ≤ φ (φ^[n] j) := hφ_mono.monotone hle
    rw [Nat.dist_eq_sub_of_le_right hle, Nat.dist_eq_sub_of_le_right hle']
    exact strictMono_le_sub hφ_mono hle

/-- Five-way dynamical characterization for a strictly increasing self-map `φ : ℕ → ℕ` with
`0 < φ 0` inducing a bounded composition operator on `LittleLipschitzSpace isTree_hasse_nat 0`:
the Frequent Hypercyclicity Criterion, hypercyclicity, `limsup` divergence, divergence to `⊤`, and
attainment of `2 ≤ dist (φ^[n] j) (φ^[n] (j - 1))` are equivalent. -/
theorem strictMono_compLittle_hasse_nat_tfae {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0)) :
    let T₀ := compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap
    List.TFAE
      [Dynamics.SatisfiesFrequentHypercyclicityCriterion T₀,
       Dynamics.IsHypercyclic T₀,
       ∀ j : ℕ, 1 ≤ j →
         Filter.limsup (fun n : ℕ ↦ ((hasse ℕ).dist (φ^[n] j) (φ^[n] (j - 1)) : ℕ∞))
           Filter.atTop = ⊤,
       ∀ j : ℕ, 1 ≤ j →
         Tendsto (fun n : ℕ ↦ (hasse ℕ).dist (φ^[n] j) (φ^[n] (j - 1))) atTop atTop,
       ∀ j : ℕ, 1 ≤ j →
         ∃ n : ℕ, 1 ≤ n ∧ 2 ≤ (hasse ℕ).dist (φ^[n] j) (φ^[n] (j - 1))] := by
  intro T₀
  tfae_have 1 → 2 := fun hFHC ↦ by
    have _ : TopologicalSpace.SeparableSpace (LittleLipschitzSpace isTree_hasse_nat 0) :=
      LittleLipschitzSpace.separableSpace_littleLipschitzSpace isTree_hasse_nat 0
    exact hFHC.isHypercyclic
  tfae_have 2 → 3 := fun hHC j hj ↦ by
    have hub := not_bddAbove_norm_pow_mul_dist_of_isHypercyclic isTree_hasse_nat 0 1 φ hmap
      (by simpa only [one_smul] using hHC) (v := j) (by omega)
    simp only [norm_one, one_pow, one_mul, treeParent_hasse_nat (by omega : j ≠ 0)] at hub
    rw [← top_le_iff, Filter.le_limsup_iff]; intro y hy
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℕ∞) = y :=
      ⟨y.toNat, ENat.natCast_toNat (lt_top_iff_ne_top.mp hy)⟩
    rw [Filter.frequently_atTop]; intro N
    let S : ℕ := (Finset.range N).sup fun k ↦ (hasse ℕ).dist (φ^[k] j) (φ^[k] (j - 1))
    let M : ℝ := max (m : ℝ) (S : ℝ)
    have hnot : ¬ ∀ n : ℕ, ((hasse ℕ).dist (φ^[n] j) (φ^[n] (j - 1)) : ℝ) ≤ M :=
      fun h ↦ hub ⟨M, by rintro _ ⟨n, rfl⟩; exact h n⟩
    push Not at hnot; obtain ⟨n, hn⟩ := hnot
    have hn_ge : N ≤ n := by
      by_contra hlt
      have hsup : ((hasse ℕ).dist (φ^[n] j) (φ^[n] (j - 1)) : ℝ) ≤ (S : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun k ↦ (hasse ℕ).dist (φ^[k] j) (φ^[k] (j - 1)))
          (Finset.mem_range.mpr (Nat.lt_of_not_le hlt))
      linarith [le_max_right (m : ℝ) (S : ℝ)]
    have hm_lt : m < (hasse ℕ).dist (φ^[n] j) (φ^[n] (j - 1)) := by
      exact_mod_cast (le_max_left (m : ℝ) (S : ℝ)).trans_lt hn
    exact ⟨n, hn_ge, Nat.cast_lt.mpr hm_lt⟩
  tfae_have 3 → 4 := fun hlim j hj ↦ by
    have htop := hlim j hj; rw [← top_le_iff, Filter.le_limsup_iff] at htop
    rw [Filter.tendsto_atTop_atTop]; intro b
    obtain ⟨n, _, hn⟩ := (Filter.frequently_atTop.mp (htop (b : ℕ∞) (WithTop.coe_lt_top b))) 0
    exact ⟨n, fun m hm ↦ (le_of_lt (Nat.cast_lt.mp hn)).trans
      (monotone_dist_iterate_hasse_nat hφ_mono j hm)⟩
  tfae_have 4 → 5 := fun htend j hj ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((htend j hj).eventually_ge_atTop 2)
    exact ⟨max N 1, le_max_right _ _, hN _ (le_max_left _ _)⟩
  tfae_have 5 → 3 := fun h5 j hj ↦ by
    have hgrow : ∀ k j₀ : ℕ, 1 ≤ j₀ →
        ∃ n : ℕ, 1 ≤ n ∧ k + 2 ≤ (hasse ℕ).dist (φ^[n] j₀) (φ^[n] (j₀ - 1)) := fun k ↦ by
      induction k with
      | zero => exact h5
      | succ k ih =>
        intro j₀ hj₀; obtain ⟨m, _, hm_dist⟩ := ih j₀ hj₀
        let j₁ := φ^[m] j₀
        have hlt_m : φ^[m] (j₀ - 1) < j₁ := (hφ_mono.iterate m) (by omega)
        obtain ⟨n₁, _, hn₁_dist⟩ := h5 j₁ (by omega)
        refine ⟨n₁ + m, by omega, ?_⟩
        rw [dist_hasse_nat] at hm_dist hn₁_dist ⊢
        have hle_m : φ^[m] (j₀ - 1) ≤ j₁ - 1 := by omega
        rw [Nat.dist_eq_sub_of_le_right hlt_m.le] at hm_dist
        rw [Nat.dist_eq_sub_of_le_right
          ((hφ_mono.iterate n₁).monotone (Nat.sub_le j₁ 1))] at hn₁_dist
        rw [Nat.dist_eq_sub_of_le_right ((hφ_mono.iterate (n₁ + m)).monotone (Nat.sub_le j₀ 1)),
          Function.iterate_add_apply, Function.iterate_add_apply]
        have hsub := strictMono_le_sub (hφ_mono.iterate n₁) hle_m
        have hle_n1_1 := (hφ_mono.iterate n₁).monotone (Nat.sub_le j₁ 1)
        have hle_n1_2 := (hφ_mono.iterate n₁).monotone hle_m
        dsimp only [j₁] at hle_n1_1 hle_n1_2 hsub hn₁_dist ⊢; omega
    rw [← top_le_iff, Filter.le_limsup_iff]; intro y hy
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℕ∞) = y :=
      ⟨y.toNat, ENat.natCast_toNat (lt_top_iff_ne_top.mp hy)⟩
    rw [Filter.frequently_atTop]; intro N
    obtain ⟨n, _, hn⟩ := hgrow m j hj
    refine ⟨max n N, le_max_right _ _, Nat.cast_lt.mpr ?_⟩
    have hle := hn.trans (monotone_dist_iterate_hasse_nat hφ_mono j (le_max_left n N))
    dsimp only at hle; omega
  tfae_have 4 → 1 := fun htend ↦
    satisfiesFrequentHypercyclicityCriterion_compLittle_of_tendsto_dist hφ_mono hφ_pos hmap htend
  tfae_finish

/-- Dynamical consequences of satisfying the Frequent Hypercyclicity Criterion for `C_φ` on
`LittleLipschitzSpace isTree_hasse_nat 0`: frequent hypercyclicity, Devaney chaos, and
topological mixing. -/
theorem dynamical_properties_of_satisfiesFrequentHypercyclicityCriterion_compLittle (φ : ℕ → ℕ)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0))
    (hFHC : Dynamics.SatisfiesFrequentHypercyclicityCriterion
      (compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap)) :
    Dynamics.IsFrequentlyHypercyclic (compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap) ∧
      Dynamics.IsDevaneyChaotic ⇑(compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap) ∧
      Dynamics.IsTopologicallyMixing ⇑(compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap) := by
  have _ : TopologicalSpace.SeparableSpace (LittleLipschitzSpace isTree_hasse_nat 0) :=
    LittleLipschitzSpace.separableSpace_littleLipschitzSpace isTree_hasse_nat 0
  exact ⟨hFHC.isFrequentlyHypercyclic, hFHC.isDevaneyChaotic, hFHC.isTopologicallyMixing⟩

end AccumulativeRightInverseAndTheorem31

section Remark32AndAccumulativeShiftLp

/-- Necessity of `0 < φ 0`: if `StrictMono φ` and `φ 0 = 0`, then `C_φ` is not hypercyclic on
`LittleLipschitzSpace isTree_hasse_nat 0`. -/
theorem not_isHypercyclic_of_strictMono_root_fixed {φ : ℕ → ℕ} (_hφ_mono : StrictMono φ)
    (hφ0 : φ 0 = 0)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0)) :
    ¬ Dynamics.IsHypercyclic (compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap) := by
  simpa only [one_smul] using
    not_isHypercyclic_smul_compLittle_of_fixed_pt isTree_hasse_nat 0 1 φ hmap ⟨0, hφ0⟩

/-- For strictly increasing `φ : ℕ → ℕ` with `0 < φ 0`, `C_φ` maps
`LittleLipschitzSpace isTree_hasse_nat 0` into itself iff `φ` is tree-Lipschitz. -/
theorem mapsTo_little_iff_isTreeLipschitzMap_of_strictMono {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0) :
    (∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0)) ↔
      IsTreeLipschitzMap (hasse ℕ) φ := by
  constructor
  · exact isTreeLipschitzMap_of_mapsTo_little isTree_hasse_nat 0 φ
  · intro hφ
    refine mapsTo_little_of_isTreeLipschitzMap isTree_hasse_nat 0 hφ ?_
    have hv : (hasse ℕ).vertexLength 0 = id := funext vertexLength_hasse_nat
    rw [hv, Filter.comap_id, Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨b, fun n hn ↦ hn.trans (lt_apply_of_strictMono_of_pos hφ_mono hφ_pos n).le⟩

/-- Infinite matrix `A_φ = (a_{i,j})_{i,j ∈ ℕ}` representing the conjugated shift on `C₀(ℕ, ℂ)`:
entry `(i, j)` is `1` when `accumBlockStart φ 1 i ≤ j ≤ φ i` and `0` otherwise. -/
def accumShiftMatrix (φ : ℕ → ℕ) (i j : ℕ) : ℂ :=
  if accumBlockStart φ 1 i ≤ j ∧ j ≤ φ i then 1 else 0

/-- Unfolding identity for `accumShiftMatrix`. -/
theorem accumShiftMatrix_def (φ : ℕ → ℕ) (i j : ℕ) :
    accumShiftMatrix φ i j = if accumBlockStart φ 1 i ≤ j ∧ j ≤ φ i then 1 else 0 := (rfl)

@[simp]
theorem accumShiftMatrix_apply (φ : ℕ → ℕ) (i j : ℕ) :
    accumShiftMatrix φ i j = if accumBlockStart φ 1 i ≤ j ∧ j ≤ φ i then 1 else 0 := (rfl)

/-- Infinite-matrix representation of `compConjC0` on `C₀(ℕ, ℂ)` for strictly increasing `φ`. -/
theorem compConjC0_hasse_nat_apply_eq_tsum {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0))
    (x : C₀(ℕ, ℂ)) (i : ℕ) :
    compConjC0 isTree_hasse_nat 0 φ hmap x i = ∑' j : ℕ, accumShiftMatrix φ i j * x j := by
  rw [compConjC0_hasse_nat_apply hφ_mono hmap,
    tsum_eq_sum (s := Finset.Icc (accumBlockStart φ 1 i) (φ i)) fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; simp [accumShiftMatrix_apply, hj]]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; simp [accumShiftMatrix_apply, hj]

private lemma card_accumBlock_le {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lip : IsTreeLipschitzMap (hasse ℕ) φ) (i : ℕ) :
    ((Finset.Icc (accumBlockStart φ 1 i) (φ i)).card : ℝ) ≤
      max ((φ 0 : ℝ) + 1) (treeLipschitzConst (hasse ℕ) φ) := by
  rcases i with _ | i
  · rw [accumBlockStart_zero, Nat.card_Icc, tsub_zero, Nat.cast_add, Nat.cast_one]
    exact le_max_left _ _
  · rw [accumBlockStart_succ, Function.iterate_one, Nat.card_Icc]
    have hlt : φ i < φ (i + 1) := hφ_mono (Nat.lt_succ_self i)
    rw [show φ (i + 1) + 1 - (φ i + 1) = φ (i + 1) - φ i by omega,
      show ((φ (i + 1) - φ i : ℕ) : ℝ) = ((hasse ℕ).dist (φ (i + 1)) (φ i) : ℝ) by
        rw [dist_hasse_nat, Nat.dist_eq_sub_of_le_right hlt.le]]
    have h1 : ((hasse ℕ).dist (i + 1) i : ℝ) = 1 := by
      rw [dist_hasse_nat, Nat.dist_eq_sub_of_le_right (by omega : i ≤ i + 1)]; simp
    calc ((hasse ℕ).dist (φ (i + 1)) (φ i) : ℝ)
        ≤ treeLipschitzConst (hasse ℕ) φ * ((hasse ℕ).dist (i + 1) i : ℝ) :=
          dist_map_le_treeLipschitzConst_mul isTree_hasse_nat hφ_lip (i + 1) i
      _ = treeLipschitzConst (hasse ℕ) φ := by rw [h1, mul_one]
      _ ≤ max ((φ 0 : ℝ) + 1) (treeLipschitzConst (hasse ℕ) φ) := le_max_right _ _

private lemma norm_sum_accumBlock_rpow_le {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lip : IsTreeLipschitzMap (hasse ℕ) φ) {r : ℝ} (hr : 1 ≤ r) (x : ℕ → ℂ) (i : ℕ) :
    ‖∑ k ∈ Finset.Icc (accumBlockStart φ 1 i) (φ i), x k‖ ^ r ≤
      max ((φ 0 : ℝ) + 1) (treeLipschitzConst (hasse ℕ) φ) ^ (r - 1) *
        ∑ k ∈ Finset.Icc (accumBlockStart φ 1 i) (φ i), ‖x k‖ ^ r := by
  let s := Finset.Icc (accumBlockStart φ 1 i) (φ i)
  have hs_le : accumBlockStart φ 1 i ≤ φ i := by
    simpa only [Function.iterate_one] using accumBlockStart_le_iterate hφ_mono 1 i
  have hs_ne : s.Nonempty := ⟨φ i, Finset.mem_Icc.mpr ⟨hs_le, le_rfl⟩⟩
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow s (fun _ ↦ (1 : ℝ) / (s.card : ℝ))
    (fun k ↦ ‖x k‖) (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hc_pos.ne'])
    (fun _ _ ↦ norm_nonneg _) hr
  rw [← Finset.mul_sum, ← Finset.mul_sum, Real.mul_rpow (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), one_div] at hjensen
  have hmul : (s.card : ℝ) ^ r * ((s.card : ℝ)⁻¹ ^ r * (∑ k ∈ s, ‖x k‖) ^ r) ≤
      (s.card : ℝ) ^ r * ((s.card : ℝ)⁻¹ * ∑ k ∈ s, ‖x k‖ ^ r) :=
    mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hc_pos.le r)
  have hcancel : (s.card : ℝ) ^ r * (s.card : ℝ)⁻¹ ^ r = 1 := by
    rw [← Real.mul_rpow hc_pos.le (inv_nonneg.mpr hc_pos.le), mul_inv_cancel₀ hc_pos.ne',
      Real.one_rpow]
  have hpow : (s.card : ℝ) ^ r * (s.card : ℝ)⁻¹ = (s.card : ℝ) ^ (r - 1) := by
    rw [← Real.rpow_neg_one (s.card : ℝ), ← Real.rpow_add hc_pos, sub_eq_add_neg]
  rw [← mul_assoc, hcancel, one_mul, ← mul_assoc, hpow] at hmul
  have hnorm_le := Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le s x) (by positivity : 0 ≤ r)
  have hM_le := Real.rpow_le_rpow hc_pos.le (card_accumBlock_le hφ_mono hφ_lip i)
    (sub_nonneg.mpr hr)
  exact hnorm_le.trans (hmul.trans (mul_le_mul_of_nonneg_right hM_le
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r)))

private lemma accumShiftLp_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hφ_lip : IsTreeLipschitzMap (hasse ℕ) φ)
    (x : lp (fun _ : ℕ ↦ ℂ) p) :
    Memℓp (fun i : ℕ ↦ ∑ k ∈ Finset.Icc (accumBlockStart φ 1 i) (φ i), x k) p ∧
      ∀ F : Finset ℕ,
        ∑ i ∈ F, ‖∑ k ∈ Finset.Icc (accumBlockStart φ 1 i) (φ i), x k‖ ^ p.toReal ≤
          max ((φ 0 : ℝ) + 1) (treeLipschitzConst (hasse ℕ) φ) ^ (p.toReal - 1) *
            ‖x‖ ^ p.toReal := by
  have hp1 : (1 : ℝ) ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out; simpa using ENNReal.toReal_mono hp h1
  have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
  have hF : ∀ F : Finset ℕ,
      ∑ i ∈ F, ‖∑ k ∈ Finset.Icc (accumBlockStart φ 1 i) (φ i), x k‖ ^ p.toReal ≤
        max ((φ 0 : ℝ) + 1) (treeLipschitzConst (hasse ℕ) φ) ^ (p.toReal - 1) *
          ‖x‖ ^ p.toReal := fun F ↦ by
    calc ∑ i ∈ F, ‖∑ k ∈ Finset.Icc (accumBlockStart φ 1 i) (φ i), x k‖ ^ p.toReal
        ≤ ∑ i ∈ F, (max ((φ 0 : ℝ) + 1) (treeLipschitzConst (hasse ℕ) φ) ^ (p.toReal - 1) *
            ∑ k ∈ Finset.Icc (accumBlockStart φ 1 i) (φ i), ‖x k‖ ^ p.toReal) :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_accumBlock_rpow_le hφ_mono hφ_lip hp1 x i
      _ = max ((φ 0 : ℝ) + 1) (treeLipschitzConst (hasse ℕ) φ) ^ (p.toReal - 1) *
            ∑ k ∈ F.biUnion (fun i ↦ Finset.Icc (accumBlockStart φ 1 i) (φ i)),
              ‖x k‖ ^ p.toReal := by
          rw [← Finset.mul_sum, Finset.sum_biUnion fun i _ j _ hij ↦ by
            simpa only [Function.iterate_one] using
              accumBlock_pairwiseDisjoint hφ_mono 1 trivial trivial hij]
      _ ≤ max ((φ 0 : ℝ) + 1) (treeLipschitzConst (hasse ℕ) φ) ^ (p.toReal - 1) *
            ∑' k : ℕ, ‖x k‖ ^ p.toReal := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
          exact ((lp.memℓp x).summable hp_pos).sum_le_tsum _ (fun _ _ ↦ by positivity)
      _ = max ((φ 0 : ℝ) + 1) (treeLipschitzConst (hasse ℕ) φ) ^ (p.toReal - 1) *
            ‖x‖ ^ p.toReal := by rw [lp.norm_rpow_eq_tsum hp_pos x]
  exact ⟨_root_.memℓp_gen' hF, hF⟩

private lemma norm_accumShiftLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hφ_lip : IsTreeLipschitzMap (hasse ℕ) φ)
    (x y : lp (fun _ : ℕ ↦ ℂ) p)
    (hy : ∀ i : ℕ, y i = ∑ k ∈ Finset.Icc (accumBlockStart φ 1 i) (φ i), x k) :
    ‖y‖ ≤ max ((φ 0 : ℝ) + 1) (treeLipschitzConst (hasse ℕ) φ) ^
      ((p.toReal - 1) / p.toReal) * ‖x‖ := by
  have hp1 : (1 : ℝ) ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out; simpa using ENNReal.toReal_mono hp h1
  have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
  let M : ℝ := max ((φ 0 : ℝ) + 1) (treeLipschitzConst (hasse ℕ) φ)
  have hM_nonneg : 0 ≤ M := by positivity
  have htsum_le : ∑' i : ℕ, ‖y i‖ ^ p.toReal ≤ M ^ (p.toReal - 1) * ‖x‖ ^ p.toReal :=
    ((lp.memℓp y).summable hp_pos).tsum_le_of_sum_le fun F ↦ by
      simpa only [hy] using (accumShiftLp_bound hp hφ_mono hφ_lip x).2 F
  calc ‖y‖ = (∑' i : ℕ, ‖y i‖ ^ p.toReal) ^ (1 / p.toReal) := lp.norm_eq_tsum_rpow hp_pos y
    _ ≤ (M ^ (p.toReal - 1) * ‖x‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) htsum_le (by positivity)
    _ = M ^ ((p.toReal - 1) / p.toReal) * ‖x‖ := by
        rw [Real.mul_rpow (Real.rpow_nonneg hM_nonneg _) (Real.rpow_nonneg (norm_nonneg x) _),
          ← Real.rpow_mul hM_nonneg, mul_one_div, ← Real.rpow_mul (norm_nonneg x),
          mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- The accumulative backward shift defines a bounded linear operator on `ℓ^p(ℕ, ℂ)` for
`1 ≤ p < ∞`. -/
def accumShiftLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (φ : ℕ → ℕ)
    (hφ_mono : StrictMono φ) (_hφ_pos : 0 < φ 0) (hφ_lip : IsTreeLipschitzMap (hasse ℕ) φ) :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  let M : ℝ := max ((φ 0 : ℝ) + 1) (treeLipschitzConst (hasse ℕ) φ)
  let L : lp (fun _ : ℕ ↦ ℂ) p →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
    { toFun := fun x ↦ ⟨fun i ↦ ∑ k ∈ Finset.Icc (accumBlockStart φ 1 i) (φ i), x k,
        (accumShiftLp_bound hp hφ_mono hφ_lip x).1⟩
      map_add' := fun x y ↦ by
        ext i; simp only [lp.coeFn_add, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply] }
  LinearMap.mkContinuous L (M ^ ((p.toReal - 1) / p.toReal)) fun x ↦
    norm_accumShiftLp_le hp hφ_mono hφ_lip x (L x) fun _ ↦ rfl

@[simp]
theorem accumShiftLpCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (φ : ℕ → ℕ)
    (hφ_mono : StrictMono φ) (hφ_pos : 0 < φ 0) (hφ_lip : IsTreeLipschitzMap (hasse ℕ) φ)
    (x : lp (fun _ : ℕ ↦ ℂ) p) (i : ℕ) :
    accumShiftLpCLM p hp φ hφ_mono hφ_pos hφ_lip x i =
      ∑ k ∈ Finset.Icc (accumBlockStart φ 1 i) (φ i), x k := by
  simp [accumShiftLpCLM]

/-- On `ℓ¹(ℕ, ℂ)`, the operator norm of `accumShiftLpCLM` equals `1`. -/
theorem opNorm_accumShiftL1CLM_eq_one (φ : ℕ → ℕ) (hφ_mono : StrictMono φ) (hφ_pos : 0 < φ 0)
    (hφ_lip : IsTreeLipschitzMap (hasse ℕ) φ) :
    ‖accumShiftLpCLM 1 ENNReal.one_ne_top φ hφ_mono hφ_pos hφ_lip‖ = 1 := by
  let T := accumShiftLpCLM 1 ENNReal.one_ne_top φ hφ_mono hφ_pos hφ_lip
  have hle : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun x ↦ ?_
    simpa using norm_accumShiftLp_le ENNReal.one_ne_top hφ_mono hφ_lip x (T x)
      (accumShiftLpCLM_apply 1 ENNReal.one_ne_top φ hφ_mono hφ_pos hφ_lip x)
  have hge : 1 ≤ ‖T‖ := by
    let e0 : lp (fun _ : ℕ ↦ ℂ) 1 := lp.single 1 0 (1 : ℂ)
    have he0_norm : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
    have hTe0 : T e0 = e0 := by
      ext i; rw [accumShiftLpCLM_apply]
      rcases i with _ | i
      · rw [accumBlockStart_zero, Finset.sum_eq_single 0 (fun k _ hk0 ↦ by
          simp [e0, Pi.single_eq_of_ne hk0]) (fun h ↦ by simp at h)]
      · rw [accumBlockStart_succ, Finset.sum_eq_zero fun k hk ↦ ?_]
        · simp [e0]
        · rw [Finset.mem_Icc] at hk; simp [e0, Pi.single_eq_of_ne (by omega : k ≠ 0)]
    have h1 := T.le_opNorm e0
    rwa [hTe0, he0_norm, mul_one] at h1
  exact le_antisymm hle hge

/-- The accumulative backward shift on `ℓ¹(ℕ, ℂ)` is never hypercyclic since its operator norm
equals `1`. -/
theorem not_isHypercyclic_accumShiftL1CLM (φ : ℕ → ℕ) (hφ_mono : StrictMono φ) (hφ_pos : 0 < φ 0)
    (hφ_lip : IsTreeLipschitzMap (hasse ℕ) φ) :
    ¬ Dynamics.IsHypercyclic (accumShiftLpCLM 1 ENNReal.one_ne_top φ hφ_mono hφ_pos hφ_lip) := by
  have _ : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 1) := ⟨⟨lp.single 1 0 (1 : ℂ), 0, fun h ↦ by
    have := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 1 ↦ z 0) h; simp at this⟩⟩
  exact Dynamics.not_isHypercyclic_of_opNorm_le_one
    (opNorm_accumShiftL1CLM_eq_one φ hφ_mono hφ_pos hφ_lip).le

end Remark32AndAccumulativeShiftLp

end Papers.arxiv_2505_02397
