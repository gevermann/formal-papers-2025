module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Li, Xinsheng Wang, Jianjie Zhao, "Mean
   Li-Yorke chaos for a sequence of operators on Banach spaces", arXiv:2511.06207,
   https://arxiv.org/abs/2511.06207v1, DOI: https://doi.org/10.1007/s10473-026-0308-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_2511_06207.Defs

import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Papers.arxiv_2511_06207.MeanEquicontinuity
import Papers.arxiv_2511_06207.MeanLiYorke

/-!
# Dense Absolutely Mean Irregular Manifolds and Weighted Shifts on $\ell^1(\mathbb{N})$

This file formalizes the existence criterion for dense absolutely mean irregular manifolds on
separable Banach spaces and its application to multiples of iterates of the backward shift on
$\ell^1(\mathbb{N}, \mathbb{R})$ from Section 3 of *Mean Li-Yorke chaos for a sequence of
operators on Banach spaces* (`main.tex`, `arXiv:2511.06207v1`)
under standard Lean axioms:

- Subsequential lower-limit zero sets `subseqLiminfZeroSet T s` and proof that they are dense
  $G_\delta$ (hence residual) subsets whenever `MAsym T` is dense and `s` tends to infinity.
- Inductive construction of a dense linear subspace (`IsAbsMeanIrregularManifold`) on any
  separable Banach space when `MAsym T` is dense and `T` is mean sensitive, built via a coherent
  stage tower (`Nat.rec`) preserving prior generators and subsequential Cesàro norm limits.
- Equivalence of mean Li-Yorke chaos, existence of a dense absolutely mean irregular manifold, and
  unboundedness of Cesàro averages $\frac{1}{n} \sum_{i=1}^n |\lambda_i|$ for the weighted
  backward shift sequence $T_i = \lambda_i B^i$ on $\ell^1(\mathbb{N}, \mathbb{R})$.

## Main declarations

- `Papers.arxiv_2511_06207.subseqLiminfZeroSet`,
  `Papers.arxiv_2511_06207.isGδ_subseqLiminfZeroSet`,
  `Papers.arxiv_2511_06207.dense_subseqLiminfZeroSet_of_tendsto`,
  `Papers.arxiv_2511_06207.dense_subseqLiminfZeroSet`,
  `Papers.arxiv_2511_06207.mem_residual_subseqLiminfZeroSet`
- `Papers.arxiv_2511_06207.exists_dense_isAbsMeanIrregularManifold`
- `Papers.arxiv_2511_06207.l1BackwardShift`,
  `Papers.arxiv_2511_06207.l1WeightedBackwardShift`,
  `Papers.arxiv_2511_06207.l1WeightedBackwardShift_tfae`,
  `Papers.arxiv_2511_06207.isMeanLiYorkeChaotic_l1WeightedBackwardShift_iff_manifold`,
  `Papers.arxiv_2511_06207.isMeanLiYorkeChaotic_l1WeightedBackwardShift_iff`,
  `Papers.arxiv_2511_06207.exists_dense_isAbsMeanIrregularManifold_l1WeightedBackwardShift_iff`

## Source correspondence

Corresponds to Section 3 (lines 799–965) of `main.tex`
(`arXiv:2511.06207v1`):
- Claim (`\label{$P(s_k)$ is residual}`, lines 816–832):
  `Papers.arxiv_2511_06207.subseqLiminfZeroSet`,
  `Papers.arxiv_2511_06207.isGδ_subseqLiminfZeroSet`,
  `Papers.arxiv_2511_06207.dense_subseqLiminfZeroSet_of_tendsto`,
  `Papers.arxiv_2511_06207.dense_subseqLiminfZeroSet`,
  `Papers.arxiv_2511_06207.mem_residual_subseqLiminfZeroSet`.
- Theorem (`\label{thm:dense-mean-irregular-manifold}`, lines 805–899):
  `Papers.arxiv_2511_06207.exists_dense_isAbsMeanIrregularManifold`.
- Proposition (lines 903–965):
  `Papers.arxiv_2511_06207.l1BackwardShift`,
  `Papers.arxiv_2511_06207.l1WeightedBackwardShift`,
  `Papers.arxiv_2511_06207.l1WeightedBackwardShift_tfae`,
  `Papers.arxiv_2511_06207.isMeanLiYorkeChaotic_l1WeightedBackwardShift_iff_manifold`,
  `Papers.arxiv_2511_06207.isMeanLiYorkeChaotic_l1WeightedBackwardShift_iff`,
  `Papers.arxiv_2511_06207.exists_dense_isAbsMeanIrregularManifold_l1WeightedBackwardShift_iff`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2511_06207

/-! ### Subsequential lower-limit zero sets -/

section SubseqLiminfZeroSet

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- For an index sequence `s : ℕ → ℕ+`, `subseqLiminfZeroSet T s` is the set of vectors `x : X`
whose Cesàro norm averages along `s` have lower limit `0`. -/
def subseqLiminfZeroSet (T : ℕ+ → X →L[𝕜] Y) (s : ℕ → ℕ+) : Set X :=
  {x : X | Filter.liminf (fun k : ℕ ↦ cesaroNormAvgENN T (s k) x) Filter.atTop = 0}

/-- Definitional unfolding of `subseqLiminfZeroSet`. -/
theorem subseqLiminfZeroSet_def (T : ℕ+ → X →L[𝕜] Y) (s : ℕ → ℕ+) :
    subseqLiminfZeroSet T s =
      {x : X | Filter.liminf (fun k : ℕ ↦ cesaroNormAvgENN T (s k) x) Filter.atTop = 0} := by
  unfold subseqLiminfZeroSet; rfl

@[simp, grind =]
theorem mem_subseqLiminfZeroSet_iff (T : ℕ+ → X →L[𝕜] Y) (s : ℕ → ℕ+) (x : X) :
    x ∈ subseqLiminfZeroSet T s ↔
      Filter.liminf (fun k : ℕ ↦ cesaroNormAvgENN T (s k) x) Filter.atTop = 0 := by
  rw [subseqLiminfZeroSet_def, Set.mem_ofPred_eq]

private lemma mem_subseqLiminfZeroSet_iff_forall (T : ℕ+ → X →L[𝕜] Y) (s : ℕ → ℕ+) (x : X) :
    x ∈ subseqLiminfZeroSet T s ↔ ∀ ε > 0, ∀ N : ℕ, ∃ k > N, cesaroNormAvg T (s k) x < ε := by
  rw [mem_subseqLiminfZeroSet_iff, ← le_zero_iff, Filter.liminf_le_iff]
  refine ⟨fun h ε hε N ↦ ?_, fun h b hb ↦ Filter.frequently_atTop.mpr fun N ↦ ?_⟩
  · obtain ⟨k, hk, hlt⟩ :=
      Filter.frequently_atTop.mp (h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)) (N + 1)
    exact ⟨k, Nat.lt_of_succ_le hk, (cesaroNormAvgENN_lt_ofReal_iff T (s k) x hε).mp hlt⟩
  · obtain ⟨r, hr0, hrb⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ b := by
      rcases eq_or_ne b ⊤ with rfl | htop
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨b.toReal, ENNReal.toReal_pos hb.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
    obtain ⟨k, hk, hlt⟩ := h r hr0 N
    exact ⟨k, hk.le, ((cesaroNormAvgENN_lt_ofReal_iff T (s k) x hr0).mpr hlt).trans_le hrb⟩

private lemma exists_strictMono_tendsto_of_mem_subseqLiminfZeroSet
    {T : ℕ+ → X →L[𝕜] Y} {s : ℕ → ℕ+} {x : X} (hx : x ∈ subseqLiminfZeroSet T s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (fun k : ℕ ↦ cesaroNormAvg T (s (φ k)) x) Filter.atTop (nhds 0) := by
  rw [mem_subseqLiminfZeroSet_iff_forall] at hx
  choose next hnext_gt hnext_lt using fun N k : ℕ ↦ hx (1 / ((k : ℝ) + 1)) (by positivity) N
  obtain ⟨m₀, _, hm₀⟩ := hx 1 one_pos 0
  let φ : ℕ → ℕ := Nat.rec m₀ fun k prev ↦ next prev (k + 1)
  have hφ_lt : ∀ k : ℕ, cesaroNormAvg T (s (φ k)) x < 1 / ((k : ℝ) + 1) := fun k ↦ by
    cases k with
    | zero => simpa [φ] using hm₀
    | succ k => simpa [φ] using hnext_lt (φ k) (k + 1)
  exact ⟨φ, strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k) (k + 1),
    squeeze_zero (fun k ↦ cesaroNormAvg_nonneg T (s (φ k)) x)
      (fun k ↦ (hφ_lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- For every operator sequence `T` and index sequence `s : ℕ → ℕ+`, `subseqLiminfZeroSet T s`
is a $G_\delta$ subset of `X`. -/
theorem isGδ_subseqLiminfZeroSet (T : ℕ+ → X →L[𝕜] Y) (s : ℕ → ℕ+) :
    IsGδ (subseqLiminfZeroSet T s) := by
  have heq : subseqLiminfZeroSet T s = ⋂ n : ℕ+, ⋃ k : ℕ, ⋃ (_ : (n : ℕ) < k),
      {x : X | cesaroNormAvg T (s k) x < 1 / ((n : ℕ) : ℝ)} := by
    ext x
    simp only [mem_subseqLiminfZeroSet_iff_forall, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    refine ⟨fun h n ↦ ?_, fun h ε hε N ↦ ?_⟩
    · obtain ⟨k, hnk, hlt⟩ := h (1 / ((n : ℕ) : ℝ)) (by positivity) (n : ℕ)
      exact ⟨k, hnk, hlt⟩
    · obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      let n : ℕ+ := ⟨max N m + 1, Nat.succ_pos _⟩
      obtain ⟨k, hnk, hlt⟩ := h n
      have hn_gt : (m : ℝ) < ((n : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_of_le (le_max_right N m)
      have hinv : 1 / ((n : ℕ) : ℝ) < ε := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr n.pos), mul_comm, ← div_lt_iff₀ hε]
        exact hm.trans hn_gt
      exact ⟨k, (Nat.lt_succ_of_le (le_max_left N m)).trans hnk, hlt.trans hinv⟩
  rw [heq]
  exact IsGδ.iInter_of_isOpen fun _ ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦
    isOpen_lt (continuous_cesaroNormAvg T (s k)) continuous_const

/-- If `s : ℕ → ℕ+` tends to infinity and the mean asymptotic relation `MAsym T` is dense in
`X × X`, then `subseqLiminfZeroSet T s` is dense in `X`. -/
theorem dense_subseqLiminfZeroSet_of_tendsto {T : ℕ+ → X →L[𝕜] Y} {s : ℕ → ℕ+}
    (hs : Filter.Tendsto s Filter.atTop Filter.atTop) (hd : Dense (MAsym T)) :
    Dense (subseqLiminfZeroSet T s) := by
  refine ((dense_MAsymCell_zero_iff_dense_MAsym T).mpr hd).mono fun x hx ↦ ?_
  rw [mem_MAsymCell_iff, isMeanAsymptoticPair_iff] at hx
  have hx0 : Filter.Tendsto (fun n : ℕ+ ↦ cesaroNormAvg T n x) Filter.atTop (nhds 0) := by
    simpa [zero_sub, cesaroNormAvg_neg] using hx
  refine (mem_subseqLiminfZeroSet_iff_forall T s x).mpr fun ε hε N ↦ ?_
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp (hx0.comp hs)).2 ε hε)
  exact ⟨max K (N + 1), Nat.lt_of_succ_le (le_max_right K (N + 1)),
    hK (max K (N + 1)) (le_max_left K (N + 1))⟩

/-- If `s : ℕ → ℕ+` is strictly increasing and `MAsym T` is dense in `X × X`, then
`subseqLiminfZeroSet T s` is dense in `X`. -/
theorem dense_subseqLiminfZeroSet {T : ℕ+ → X →L[𝕜] Y} {s : ℕ → ℕ+}
    (hs : StrictMono s) (hd : Dense (MAsym T)) :
    Dense (subseqLiminfZeroSet T s) := by
  refine dense_subseqLiminfZeroSet_of_tendsto (Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_) hd
  have hnat : StrictMono (fun k : ℕ ↦ (s k : ℕ)) := fun _ _ hab ↦ hs hab
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hnat.tendsto_atTop.eventually (Filter.eventually_ge_atTop (M : ℕ)))
  exact ⟨K, fun k hk ↦ hK k hk⟩

/-- If `s : ℕ → ℕ+` is strictly increasing and `MAsym T` is dense in `X × X`, then
`subseqLiminfZeroSet T s` is residual in `X`. -/
theorem mem_residual_subseqLiminfZeroSet {T : ℕ+ → X →L[𝕜] Y} {s : ℕ → ℕ+}
    (hs : StrictMono s) (hd : Dense (MAsym T)) :
    subseqLiminfZeroSet T s ∈ residual X :=
  residual_of_dense_Gδ (isGδ_subseqLiminfZeroSet T s) (dense_subseqLiminfZeroSet hs hd)

end SubseqLiminfZeroSet

/-! ### Dense absolutely mean irregular manifolds on separable Banach spaces -/

section IrregularManifold

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma tendsto_cesaroNormAvg_sum_zero {ι : Type*} (T : ℕ+ → X →L[𝕜] Y) (u : ℕ → ℕ+)
    (A : Finset ι) (f : ι → X)
    (hf : ∀ i ∈ A,
      Filter.Tendsto (fun k : ℕ ↦ cesaroNormAvg T (u k) (f i)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k : ℕ ↦ cesaroNormAvg T (u k) (∑ i ∈ A, f i)) Filter.atTop (nhds 0) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have hsum : Filter.Tendsto
        (fun k : ℕ ↦ cesaroNormAvg T (u k) (f a) + cesaroNormAvg T (u k) (∑ i ∈ A, f i))
        Filter.atTop (nhds 0) := by
      simpa using (hf a (Finset.mem_insert_self a A)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine squeeze_zero (fun k ↦ cesaroNormAvg_nonneg T (u k) _) (fun k ↦ ?_) hsum
    rw [Finset.sum_insert ha]; exact cesaroNormAvg_add_le T (u k) (f a) (∑ i ∈ A, f i)

private structure IrregStage (T : ℕ+ → X →L[𝕜] Y) (z : ℕ → X) (n : ℕ) where
  x : Fin n → X
  dist_lt : ∀ i : Fin n, ‖x i - z i.1‖ < 1 / ((i.1 : ℝ) + 1)
  u : ℕ → ℕ+
  strictMono_u : StrictMono u
  tendsto_u_zero : ∀ i : Fin n,
    Filter.Tendsto (fun k : ℕ ↦ cesaroNormAvg T (u k) (x i)) Filter.atTop (nhds 0)
  v : Fin n → ℕ → ℕ+
  strictMono_v : ∀ i : Fin n, StrictMono (v i)
  tendsto_v_atTop : ∀ i : Fin n,
    Filter.Tendsto (fun k : ℕ ↦ cesaroNormAvg T (v i k) (x i)) Filter.atTop Filter.atTop
  tendsto_v_zero : ∀ i m : Fin n, i < m →
    Filter.Tendsto (fun k : ℕ ↦ cesaroNormAvg T (v i k) (x m)) Filter.atTop (nhds 0)

private def irregStageZero (T : ℕ+ → X →L[𝕜] Y) (z : ℕ → X) : IrregStage T z 0 where
  x := Fin.elim0
  dist_lt i := i.elim0
  u k := ⟨k + 1, Nat.succ_pos k⟩
  strictMono_u _ _ hab := Nat.succ_lt_succ hab
  tendsto_u_zero i := i.elim0
  v i := i.elim0
  strictMono_v i := i.elim0
  tendsto_v_atTop i := i.elim0
  tendsto_v_zero i := i.elim0

private lemma exists_next_irregStage [CompleteSpace X] {T : ℕ+ → X →L[𝕜] Y} {z : ℕ → X} {n : ℕ}
    (hdense : Dense (MAsym T)) (hsens : IsMeanSensitive T) (s : IrregStage T z n) :
    ∃ s' : IrregStage T z (n + 1), ∀ i : Fin n, s'.x i.castSucc = s.x i := by
  let W : Set X := subseqLiminfZeroSet T s.u ∩
    (⋂ i : Fin n, subseqLiminfZeroSet T (s.v i)) ∩ {w : X | meanLimsup T w = ⊤}
  have hres_u := mem_residual_subseqLiminfZeroSet s.strictMono_u hdense
  have hres_v : (⋂ i : Fin n, subseqLiminfZeroSet T (s.v i)) ∈ residual X :=
    Filter.iInter_mem.mpr fun i ↦ mem_residual_subseqLiminfZeroSet (s.strictMono_v i) hdense
  have hW_dense : Dense W := dense_of_mem_residual
    (Filter.inter_mem (Filter.inter_mem hres_u hres_v) hsens.mem_residual_meanLimsup_eq_top)
  obtain ⟨x_new, hx_ball, ⟨⟨hx_u, hx_v⟩, hx_top⟩⟩ :=
    Metric.dense_iff.mp hW_dense (z n) (1 / ((n : ℝ) + 1)) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm] at hx_ball
  obtain ⟨φ, hφ_mono, hφ_zero⟩ := exists_strictMono_tendsto_of_mem_subseqLiminfZeroSet hx_u
  choose ψ hψ_mono hψ_zero using fun i : Fin n ↦
    exists_strictMono_tendsto_of_mem_subseqLiminfZeroSet (Set.mem_iInter.mp hx_v i)
  obtain ⟨v_new, hv_new_mono, hv_new_top⟩ :=
    (meanLimsup_eq_top_iff_exists_strictMono T x_new).mp hx_top
  let x' : Fin (n + 1) → X := Fin.snoc s.x x_new
  let u' : ℕ → ℕ+ := fun k ↦ s.u (φ k)
  let v' : Fin (n + 1) → ℕ → ℕ+ := Fin.snoc (fun i k ↦ s.v i (ψ i k)) v_new
  refine ⟨{
    x := x'
    dist_lt := Fin.lastCases (by simpa [x'] using hx_ball) fun i ↦ by simpa [x'] using s.dist_lt i
    u := u'
    strictMono_u := s.strictMono_u.comp hφ_mono
    tendsto_u_zero := Fin.lastCases (by simpa [x', u'] using hφ_zero) fun i ↦ by
      simpa [x', u', Function.comp_def] using (s.tendsto_u_zero i).comp hφ_mono.tendsto_atTop
    v := v'
    strictMono_v := Fin.lastCases (by simpa [v'] using hv_new_mono) fun i ↦ by
      simpa [v', Function.comp_def] using (s.strictMono_v i).comp (hψ_mono i)
    tendsto_v_atTop := Fin.lastCases (by simpa [x', v'] using hv_new_top) fun i ↦ by
      simpa [x', v', Function.comp_def] using (s.tendsto_v_atTop i).comp (hψ_mono i).tendsto_atTop
    tendsto_v_zero := Fin.lastCases
      (fun j₂ hj ↦ False.elim (not_lt_of_ge (Fin.le_last j₂) hj)) fun i₁ ↦
      Fin.lastCases (fun _ ↦ by simpa [x', v'] using hψ_zero i₁) fun i₂ hj ↦ by
        simpa [x', v', Function.comp_def] using
          (s.tendsto_v_zero i₁ i₂ (Fin.castSucc_lt_castSucc_iff.mp hj)).comp
            (hψ_mono i₁).tendsto_atTop
  }, fun i ↦ by simp [x']⟩

private lemma IrregStage.isAbsMeanIrregular_sum {T : ℕ+ → X →L[𝕜] Y} {z : ℕ → X} {N : ℕ}
    (s : IrregStage T z N) (α : Fin N → 𝕜) (hw : ∑ i : Fin N, α i • s.x i ≠ 0) :
    IsAbsMeanIrregular T (∑ i : Fin N, α i • s.x i) := by
  classical
  let w : X := ∑ i : Fin N, α i • s.x i
  rw [isAbsMeanIrregular_iff]
  refine ⟨(meanLiminf_eq_zero_iff_exists_strictMono T w).mpr ⟨s.u, s.strictMono_u,
    tendsto_cesaroNormAvg_sum_zero T s.u Finset.univ (fun i ↦ α i • s.x i) fun i _ ↦ by
      simpa [cesaroNormAvg_smul] using (s.tendsto_u_zero i).const_mul ‖α i‖⟩, ?_⟩
  let S : Finset (Fin N) := Finset.univ.filter fun i ↦ α i ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine hw (Finset.sum_eq_zero fun i _ ↦ ?_)
    have hi : i ∉ S := by rw [hS]; exact Finset.notMem_empty i
    have hα0 : α i = 0 := by simpa [S] using hi
    simp [hα0]
  let l' : Fin N := S.min' hS_ne
  have hα_ne : α l' ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  let gtSet : Finset (Fin N) := Finset.univ.filter fun m ↦ l' < m
  let rem : X := ∑ m ∈ gtSet, α m • s.x m
  have hw_decomp : w = α l' • s.x l' + rem := by
    have hsplit : ∑ i : Fin N, α i • s.x i = ∑ i ∈ insert l' gtSet, α i • s.x i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, gtSet] at hi
      push Not at hi
      have hnotS : i ∉ S := fun hiS ↦
        not_lt_of_ge (Finset.min'_le S i hiS) (lt_of_le_of_ne hi.2 hi.1)
      have hα0 : α i = 0 := by simpa [S] using hnotS
      simp [hα0]
    dsimp [w, rem]; rw [hsplit, Finset.sum_insert (by simp [gtSet])]
  have hrem_zero := tendsto_cesaroNormAvg_sum_zero T (s.v l') gtSet (fun m ↦ α m • s.x m)
    fun m hm ↦ by
      simpa [cesaroNormAvg_smul] using
        (s.tendsto_v_zero l' m (Finset.mem_filter.mp hm).2).const_mul ‖α m‖
  have hlead_top := Filter.Tendsto.const_mul_atTop (norm_pos_iff.mpr hα_ne) (s.tendsto_v_atTop l')
  refine (meanLimsup_eq_top_iff_exists_strictMono T w).mpr
    ⟨s.v l', s.strictMono_v l', Filter.tendsto_atTop.mpr fun M ↦ ?_⟩
  filter_upwards [hlead_top.eventually (Filter.eventually_ge_atTop (M + 1)),
    (tendsto_order.mp hrem_zero).2 1 one_pos] with k hk1 hk2
  have hsub : α l' • s.x l' = w - rem := by rw [hw_decomp]; abel
  have htri : ‖α l'‖ * cesaroNormAvg T (s.v l' k) (s.x l') ≤
      cesaroNormAvg T (s.v l' k) w + cesaroNormAvg T (s.v l' k) rem := by
    rw [← cesaroNormAvg_smul, hsub]; exact cesaroNormAvg_sub_le T (s.v l' k) w rem
  linarith

private lemma sum_fin_extend_zero {N₀ N : ℕ} (hle : N₀ ≤ N) (seq : ℕ → X) (α : Fin N₀ → 𝕜) :
    (∑ i : Fin N, (if h : i.1 < N₀ then α ⟨i.1, h⟩ else 0) • seq i.1) =
      ∑ i : Fin N₀, α i • seq i.1 := by
  let g : ℕ → X := fun m ↦ (if h : m < N₀ then α ⟨m, h⟩ else 0) • seq m
  have hR : (∑ i : Fin N₀, α i • seq i.1) = ∑ m ∈ Finset.range N₀, g m := by
    rw [← Fin.sum_univ_eq_sum_range g N₀]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g, i.isLt]
  rw [Fin.sum_univ_eq_sum_range g N, hR]
  refine (Finset.sum_subset (Finset.range_mono hle) fun m _ hm ↦ ?_).symm
  have hnot : ¬ m < N₀ := by simpa using hm
  simp [g, hnot]

private lemma exists_fin_sum_of_mem_span_range (seq : ℕ → X) {w : X}
    (hw : w ∈ Submodule.span 𝕜 (Set.range seq)) :
    ∃ (N : ℕ) (α : Fin N → 𝕜), w = ∑ i : Fin N, α i • seq i.1 := by
  induction hw using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨m, rfl⟩ := hy
    classical
    refine ⟨m + 1, Pi.single (Fin.last m) 1, ?_⟩
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp
    · intro i _ hi; simp [hi]
    · intro hm_mem; exact False.elim (hm_mem (Finset.mem_univ _))
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨N₁, α₁, rfl⟩ := ih₁
    obtain ⟨N₂, α₂, rfl⟩ := ih₂
    refine ⟨max N₁ N₂, fun i ↦ (if h : i.1 < N₁ then α₁ ⟨i.1, h⟩ else 0) +
      (if h : i.1 < N₂ then α₂ ⟨i.1, h⟩ else 0), ?_⟩
    rw [← sum_fin_extend_zero (le_max_left N₁ N₂) seq α₁,
      ← sum_fin_extend_zero (le_max_right N₁ N₂) seq α₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (add_smul _ _ _).symm
  | smul c _ _ ih =>
    obtain ⟨N, α, rfl⟩ := ih
    exact ⟨N, fun i ↦ c * α i,
      (Finset.smul_sum).trans (Finset.sum_congr rfl fun i _ ↦ (mul_smul c (α i) (seq i.1)).symm)⟩

/-- For a sequence `T` of bounded linear operators from a separable Banach space `X` to a normed
space `Y`, if the mean asymptotic relation `MAsym T` is dense in `X × X` and `T` is mean
sensitive, then `T` admits a dense absolutely mean irregular manifold. -/
theorem exists_dense_isAbsMeanIrregularManifold
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {T : ℕ+ → X →L[𝕜] Y} (hdense : Dense (MAsym T)) (hsens : IsMeanSensitive T) :
    ∃ Z : Submodule 𝕜 X, Dense (Z : Set X) ∧ IsAbsMeanIrregularManifold T Z := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  let z : ℕ → X := fun m ↦ d (Nat.unpair m).1
  choose nextStage hnextStage using fun (n : ℕ) (s : IrregStage T z n) ↦
    exists_next_irregStage hdense hsens s
  let stages : ∀ n : ℕ, IrregStage T z n := Nat.rec (irregStageZero T z) nextStage
  have stages_coherent : ∀ {m n : ℕ} (h : m ≤ n) (i : Fin m),
      (stages n).x (Fin.castLE h i) = (stages m).x i := by
    intro m n h i
    induction h with
    | refl => rfl
    | @step k hmk ih =>
      have hcast : Fin.castLE (Nat.le_succ_of_le hmk) i = (Fin.castLE hmk i).castSucc := by
        ext; rfl
      rw [hcast, hnextStage k (stages k) (Fin.castLE hmk i), ih]
  let seq : ℕ → X := fun m ↦ (stages (m + 1)).x (Fin.last m)
  have hstages_eq_seq : ∀ (N : ℕ) (i : Fin N), (stages N).x i = seq i.1 := fun N i ↦ by
    have hcast : Fin.castLE i.isLt (Fin.last i.1) = i := by ext; rfl
    simpa [seq, hcast] using stages_coherent i.isLt (Fin.last i.1)
  have hseq_dense : Dense (Set.range seq) := by
    refine Metric.dense_iff.mpr fun p ε hε ↦ ?_
    obtain ⟨i, hi_dist⟩ := Metric.denseRange_iff.mp hd p (ε / 2) (half_pos hε)
    rw [dist_comm, dist_eq_norm] at hi_dist
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    let m : ℕ := Nat.pair i M
    have hm_ge : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.right_le_pair i M
    have hinv_lt : 1 / ((m : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left (hM.trans (by linarith : (M : ℝ) < (m : ℝ) + 1))
        (half_pos hε)
      have hcancel : ε / 2 * (2 / ε) = 1 := by field_simp [hε.ne']
      linarith
    have hstep : ‖seq m - d i‖ < 1 / ((m : ℝ) + 1) := by
      have hzm : z m = d i := by simp [z, m, Nat.unpair_pair]
      simpa [seq, hzm] using (stages (m + 1)).dist_lt (Fin.last m)
    refine ⟨seq m, ?_, ⟨m, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub (seq m) (d i) p]
  refine ⟨Submodule.span 𝕜 (Set.range seq), hseq_dense.mono Submodule.subset_span, ?_⟩
  rw [isAbsMeanIrregularManifold_iff]
  intro w hw hw_ne
  obtain ⟨N, α, rfl⟩ := exists_fin_sum_of_mem_span_range seq hw
  have hsum_eq : (∑ i : Fin N, α i • seq i.1) = ∑ i : Fin N, α i • (stages N).x i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hstages_eq_seq N i]
  rw [hsum_eq] at hw_ne ⊢
  exact (stages N).isAbsMeanIrregular_sum α hw_ne

end IrregularManifold

/-! ### Weighted backward shifts on $\ell^1(\mathbb{N}, \mathbb{R})$ -/

section WeightedBackwardShift

private abbrev l1Single (k : ℕ) (r : ℝ) : lp (fun _ : ℕ ↦ ℝ) 1 :=
  lp.single (E := fun _ : ℕ ↦ ℝ) 1 k r

private lemma tendsto_pnatCast_atTop :
    Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt b
  refine ⟨⟨m + 1, Nat.succ_pos m⟩, fun n hn ↦ hm.le.trans ?_⟩
  exact_mod_cast (Nat.le_succ m).trans hn

private lemma sum_shift_rpow_le (x : lp (fun _ : ℕ ↦ ℝ) 1) (s : Finset ℕ) :
    ∑ k ∈ s, ‖x (k + 1)‖ ^ (1 : ℝ≥0∞).toReal ≤ ‖x‖ ^ (1 : ℝ≥0∞).toReal := by
  have hinj : Set.InjOn (· + 1) (s : Set ℕ) := fun _ _ _ _ h ↦ Nat.succ.inj h
  rw [← Finset.sum_image (f := fun m : ℕ ↦ ‖x m‖ ^ (1 : ℝ≥0∞).toReal) hinj]
  exact lp.sum_rpow_le_norm_rpow (by simp) x (s.image (· + 1))

private lemma memℓp_l1_shift (x : lp (fun _ : ℕ ↦ ℝ) 1) : Memℓp (fun k : ℕ ↦ x (k + 1)) 1 :=
  memℓp_gen' (sum_shift_rpow_le x)

private lemma norm_l1_shift_le (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖(⟨fun k : ℕ ↦ x (k + 1), memℓp_l1_shift x⟩ : lp (fun _ : ℕ ↦ ℝ) 1)‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]; exact lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg x) (sum_shift_rpow_le x)

/-- The backward shift operator $B((x_k)_{k=0}^\infty) = (x_{k+1})_{k=0}^\infty$ on
$\ell^1(\mathbb{N}, \mathbb{R})$. -/
noncomputable def l1BackwardShift : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ x (k + 1), memℓp_l1_shift x⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 norm_l1_shift_le

/-- Coordinatewise specification of `l1BackwardShift`. -/
theorem l1BackwardShift_def (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    ⇑(l1BackwardShift x) = fun k : ℕ ↦ x (k + 1) := by
  unfold l1BackwardShift; rfl

@[simp, grind =]
theorem l1BackwardShift_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) (k : ℕ) :
    l1BackwardShift x k = x (k + 1) :=
  congrFun (l1BackwardShift_def x) k

@[simp, grind =]
theorem l1BackwardShift_pow_apply (m : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) (k : ℕ) :
    ((l1BackwardShift ^ m) x) k = x (k + m) := by
  induction m generalizing x k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    exact (ih (l1BackwardShift x) k).trans (by rw [l1BackwardShift_apply, Nat.add_assoc])

/-- The sequence of weighted iterates $T_i = \mu_i B^i$ of the backward shift on
$\ell^1(\mathbb{N}, \mathbb{R})$. -/
noncomputable def l1WeightedBackwardShift (μ : ℕ+ → ℝ) (i : ℕ+) :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  μ i • (l1BackwardShift ^ (i : ℕ))

/-- Definitional unfolding of `l1WeightedBackwardShift`. -/
theorem l1WeightedBackwardShift_def (μ : ℕ+ → ℝ) (i : ℕ+) :
    l1WeightedBackwardShift μ i = μ i • (l1BackwardShift ^ (i : ℕ)) := by
  unfold l1WeightedBackwardShift; rfl

@[simp, grind =]
theorem l1WeightedBackwardShift_apply (μ : ℕ+ → ℝ) (i : ℕ+)
    (x : lp (fun _ : ℕ ↦ ℝ) 1) (k : ℕ) :
    l1WeightedBackwardShift μ i x k = μ i * x (k + (i : ℕ)) := by
  simp [l1WeightedBackwardShift_def]

/-- The sequence space $\ell^1(\mathbb{N}, \mathbb{R})$ is separable. -/
theorem separableSpace_l1NatReal :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) := by
  let approx : ((n : ℕ) × (Fin n → ℚ)) → lp (fun _ : ℕ ↦ ℝ) 1 :=
    fun ⟨n, q⟩ ↦ ∑ i : Fin n, l1Single i.1 (q i : ℝ)
  refine TopologicalSpace.SeparableSpace.of_denseRange approx (Metric.denseRange_iff.mpr ?_)
  intro x ε hε
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp
    (lp.hasSum_single (by simp : (1 : ℝ≥0∞) ≠ ⊤) x).tendsto_sum_nat (ε / 2) (half_pos hε)
  have htrunc : dist (∑ i : Fin n, l1Single i.1 (x i.1)) x < ε / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ l1Single k (x k)) n]; exact hn n le_rfl
  let r : ℝ := (ε / 2) / ((n : ℝ) + 1)
  have hrat : ∀ i : Fin n, ∃ q : ℚ, |(q : ℝ) - x i.1| < r := fun i ↦ by
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (x i.1) r (by positivity)
    rw [dist_comm, Real.dist_eq] at hq; exact ⟨q, hq⟩
  choose q hq using hrat
  refine ⟨⟨n, q⟩, ?_⟩
  have hdiff : dist (approx ⟨n, q⟩) (∑ i : Fin n, l1Single i.1 (x i.1)) < ε / 2 := by
    rw [dist_eq_norm]
    have hsub : approx ⟨n, q⟩ - ∑ i : Fin n, l1Single i.1 (x i.1) =
        ∑ i : Fin n, l1Single i.1 ((q i : ℝ) - x i.1) := by
      dsimp [approx]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦
        (lp.single_sub (E := fun _ : ℕ ↦ ℝ) 1 i.1 (q i : ℝ) (x i.1)).symm
    rw [hsub]
    have hnorm_le : ‖∑ i : Fin n, l1Single i.1 ((q i : ℝ) - x i.1)‖ ≤ (n : ℝ) * r := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ : Fin n ↦ r) fun i _ ↦ ?_).trans ?_)
      · rw [lp.norm_single zero_lt_one, Real.norm_eq_abs]; exact (hq i).le
      · simp [Finset.sum_const, nsmul_eq_mul]
    have hlt_half : (n : ℝ) * r < ε / 2 := by
      dsimp [r]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith [half_pos hε]
    exact hnorm_le.trans_lt hlt_half
  rw [dist_comm]
  exact (dist_triangle (approx ⟨n, q⟩) (∑ i : Fin n, l1Single i.1 (x i.1)) x).trans_lt
    (by linarith)

private lemma tendsto_norm_l1BackwardShift_pow_zero (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Filter.Tendsto (fun m : ℕ ↦ ‖(l1BackwardShift ^ m) x‖) Filter.atTop (nhds 0) := by
  have hfn : (fun m : ℕ ↦ ‖(l1BackwardShift ^ m) x‖) = fun m : ℕ ↦ ∑' j : ℕ, |x (j + m)| := by
    funext m; simpa using lp.norm_eq_tsum_rpow (p := 1) (by simp) ((l1BackwardShift ^ m) x)
  rw [hfn]; exact tendsto_sum_nat_add fun j : ℕ ↦ |x j|

private lemma l1BackwardShift_pow_single_of_le {i m : ℕ} (him : i ≤ m) :
    (l1BackwardShift ^ i) (l1Single m 1) = l1Single (m - i) 1 := by
  ext j; rw [l1BackwardShift_pow_apply, lp.single_apply, lp.single_apply]
  by_cases hj : j + i = m
  · have hjm : j = m - i := by omega
    rw [hj, hjm]; simp
  · have hjm : j ≠ m - i := by omega
    simp [hj, hjm]

/-- For any weight sequence `μ : ℕ+ → ℝ`, the mean asymptotic relation of the weighted backward
shift sequence `l1WeightedBackwardShift μ` is dense in
`lp (fun _ : ℕ ↦ ℝ) 1 × lp (fun _ : ℕ ↦ ℝ) 1`. -/
theorem dense_MAsym_l1WeightedBackwardShift (μ : ℕ+ → ℝ) :
    Dense (MAsym (l1WeightedBackwardShift μ)) := by
  let E := lp (fun _ : ℕ ↦ ℝ) 1
  let X₀ : Set E := {x : E | ∃ M : ℕ, ∀ k ≥ M, x k = 0}
  have hX₀_dense : Dense X₀ := by
    refine Metric.dense_iff.mpr fun x ε hε ↦ ?_
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp
      (lp.hasSum_single (by simp : (1 : ℝ≥0∞) ≠ ⊤) x).tendsto_sum_nat ε hε
    refine ⟨∑ k ∈ Finset.range M, l1Single k (x k), hM M le_rfl, ⟨M, fun j hj ↦ ?_⟩⟩
    rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkM : k < M := Finset.mem_range.mp hk
    exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 k (x k) (by omega)
  have hX₀_cell : X₀ ⊆ MAsymCell (l1WeightedBackwardShift μ) 0 := by
    rintro x ⟨M, hM⟩
    rw [mem_MAsymCell_iff, isMeanAsymptoticPair_iff]
    have hzero_ge : ∀ i : ℕ+, M ≤ (i : ℕ) → l1WeightedBackwardShift μ i x = 0 := fun i hi ↦ by
      ext k
      rw [l1WeightedBackwardShift_apply, lp.coeFn_zero, Pi.zero_apply,
        hM (k + (i : ℕ)) (by omega), mul_zero]
    let Mpos : ℕ+ := ⟨M + 1, Nat.succ_pos M⟩
    let S : ℝ := ∑ i ∈ Finset.Icc (1 : ℕ+) Mpos, ‖l1WeightedBackwardShift μ i x‖
    refine squeeze_zero (fun n ↦ cesaroNormAvg_nonneg _ n (0 - x)) (fun n ↦ ?_)
      ((tendsto_const_nhds (x := S)).div_atTop tendsto_pnatCast_atTop)
    rw [zero_sub, cesaroNormAvg_neg, cesaroNormAvg_def]
    gcongr
    calc
      ∑ i ∈ Finset.Icc (1 : ℕ+) n, ‖l1WeightedBackwardShift μ i x‖
        = ∑ i ∈ (Finset.Icc (1 : ℕ+) n).filter (fun i ↦ i ≤ Mpos),
            ‖l1WeightedBackwardShift μ i x‖ := by
          refine (Finset.sum_filter_of_ne fun i _ hne ↦ ?_).symm
          by_contra hgt; push Not at hgt
          have hMi : M ≤ (i : ℕ) := by have hlt : M + 1 < (i : ℕ) := hgt; omega
          exact hne (by simp [hzero_ge i hMi])
      _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; exact ⟨hi.1.1, hi.2⟩)
          fun _ _ _ ↦ norm_nonneg _
  exact (dense_MAsymCell_zero_iff_dense_MAsym (l1WeightedBackwardShift μ)).mp
    (hX₀_dense.mono hX₀_cell)

/-- For the sequence $T_i = \mu_i B^i$ of weighted iterates of the backward shift on
$\ell^1(\mathbb{N}, \mathbb{R})$, mean Li-Yorke chaos, existence of a dense absolutely mean
irregular manifold, and unboundedness of $\frac{1}{n} \sum_{i=1}^n |\mu_i|$ are equivalent. -/
theorem l1WeightedBackwardShift_tfae (μ : ℕ+ → ℝ) :
    List.TFAE
      [IsMeanLiYorkeChaotic (l1WeightedBackwardShift μ),
        ∃ Z : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
          Dense (Z : Set (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
            IsAbsMeanIrregularManifold (l1WeightedBackwardShift μ) Z,
        Filter.limsup
          (fun n : ℕ+ ↦ ENNReal.ofReal ((∑ i ∈ Finset.Icc (1 : ℕ+) n, |μ i|) / (n : ℕ)))
          Filter.atTop = ⊤] := by
  let T := l1WeightedBackwardShift μ
  tfae_have 2 → 1 := by
    rintro ⟨Z, hZ_dense, hZ_man⟩
    obtain ⟨z, hz_ball, hzZ⟩ :=
      Metric.dense_iff.mp hZ_dense (l1Single 0 1) (1 / 2) (by positivity)
    have hz_ne : z ≠ 0 := by
      rintro rfl
      rw [Metric.mem_ball, dist_zero_left, lp.norm_single zero_lt_one, norm_one] at hz_ball
      linarith
    have h_irreg := (isAbsMeanIrregularManifold_iff T Z).mp hZ_man z hzZ hz_ne
    rw [isAbsMeanIrregular_iff] at h_irreg
    refine (isMeanLiYorkeChaotic_iff_exists_isAbsMeanSemiIrregular T).mpr ⟨z, ?_⟩
    rw [isAbsMeanSemiIrregular_iff, h_irreg.1, h_irreg.2]; exact ⟨rfl, ENNReal.zero_lt_top⟩
  tfae_have 1 → 3 := by
    intro hchaotic
    by_contra hne_top
    let μAvg : ℕ+ → ℝ := fun n ↦ (∑ i ∈ Finset.Icc (1 : ℕ+) n, |μ i|) / (n : ℕ)
    let L : ℝ≥0∞ := Filter.limsup (fun n : ℕ+ ↦ ENNReal.ofReal (μAvg n)) Filter.atTop
    have hL_lt : L < ⊤ := lt_top_iff_ne_top.mpr hne_top
    let B : ℝ := L.toReal + 1
    have hB_pos : 0 < B := by positivity
    have hμ_ev : ∀ᶠ n : ℕ+ in Filter.atTop, μAvg n < B := by
      have hlt : Filter.limsup (fun n : ℕ+ ↦ ENNReal.ofReal (μAvg n)) Filter.atTop <
          ENNReal.ofReal B := by
        change L < ENNReal.ofReal B
        conv_lhs => rw [← ENNReal.ofReal_toReal hL_lt.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr (lt_add_one L.toReal)
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with n hn
      exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mp hn
    have hall_zero : ∀ x : lp (fun _ : ℕ ↦ ℝ) 1, meanLimsup T x = 0 := fun x ↦ by
      rw [meanLimsup_eq_zero_iff_tendsto, tendsto_order]
      refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun n ↦
        ha.trans_le (cesaroNormAvg_nonneg T n x), fun η hη ↦ ?_⟩
      let δ : ℝ := η / (2 * B)
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp (tendsto_norm_l1BackwardShift_pow_zero x)).2 δ hδ_pos)
      let N₀ : ℕ+ := ⟨M + 1, Nat.succ_pos M⟩
      let S₀ : ℝ := ∑ i ∈ Finset.Icc (1 : ℕ+) N₀, ‖T i x‖
      have hS₀_ev : ∀ᶠ n : ℕ+ in Filter.atTop, S₀ / ((n : ℕ) : ℝ) < η / 2 :=
        (tendsto_order.mp ((tendsto_const_nhds (x := S₀)).div_atTop tendsto_pnatCast_atTop)).2
          (η / 2) (half_pos hη)
      filter_upwards [Filter.eventually_ge_atTop N₀, hμ_ev, hS₀_ev] with n _ hnμ hnS₀
      have hsplit : ∑ i ∈ Finset.Icc (1 : ℕ+) n, ‖T i x‖ ≤
          S₀ + (∑ i ∈ Finset.Icc (1 : ℕ+) n, |μ i|) * δ := by
        have hpt : ∀ i ∈ Finset.Icc (1 : ℕ+) n,
            ‖T i x‖ ≤ (if i ≤ N₀ then ‖T i x‖ else 0) + |μ i| * δ := fun i _ ↦ by
          split_ifs with hi
          · linarith [mul_nonneg (abs_nonneg (μ i)) hδ_pos.le]
          · push Not at hi
            have hMi : M ≤ (i : ℕ) := by have hlt : M + 1 < (i : ℕ) := hi; omega
            have hnorm_Ti : ‖T i x‖ = |μ i| * ‖(l1BackwardShift ^ (i : ℕ)) x‖ := by
              dsimp [T]; rw [l1WeightedBackwardShift_def, smul_apply, norm_smul, Real.norm_eq_abs]
            rw [zero_add, hnorm_Ti]
            exact mul_le_mul_of_nonneg_left (hM (i : ℕ) hMi).le (abs_nonneg (μ i))
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; gcongr; rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ norm_nonneg _
        simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; exact ⟨hi.1.1, hi.2⟩
      have hdiv : cesaroNormAvg T n x ≤ S₀ / ((n : ℕ) : ℝ) + μAvg n * δ := by
        rw [cesaroNormAvg_def]
        refine (div_le_div_of_nonneg_right hsplit (Nat.cast_nonneg _)).trans_eq ?_
        dsimp [μAvg]; ring
      have hBδ : B * δ = η / 2 := by dsimp [δ]; field_simp [hB_pos.ne']
      linarith [mul_lt_mul_of_pos_right hnμ hδ_pos]
    obtain ⟨x, hx⟩ := (isMeanLiYorkeChaotic_iff_exists_isAbsMeanSemiIrregular T).mp hchaotic
    rw [isAbsMeanSemiIrregular_iff, hall_zero x] at hx; exact lt_irrefl 0 hx.2
  tfae_have 3 → 2 := by
    intro htop
    have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) := separableSpace_l1NatReal
    let N : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
    let y : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun k ↦ l1Single (N k : ℕ) 1
    have hy_bdd : Bornology.IsBounded (Set.range y) := by
      refine Metric.isBounded_closedBall (x := 0) (r := 1) |>.subset fun _ ⟨k, hk⟩ ↦ ?_
      rw [← hk, Metric.mem_closedBall, dist_zero_right, lp.norm_single zero_lt_one, norm_one]
    have havg_eq : ∀ n : ℕ+, cesaroNormAvg T n (l1Single (n : ℕ) 1) =
        (∑ i ∈ Finset.Icc (1 : ℕ+) n, |μ i|) / (n : ℕ) := fun n ↦ by
      rw [cesaroNormAvg_def]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : (i : ℕ) ≤ (n : ℕ) := (Finset.mem_Icc.mp hi).2
      dsimp [T]
      rw [l1WeightedBackwardShift_def, smul_apply, l1BackwardShift_pow_single_of_le hin,
        norm_smul, Real.norm_eq_abs, lp.norm_single zero_lt_one, norm_one, mul_one]
    have hsup_top : (⨆ k : ℕ, cesaroNormAvgENN T (N k) (y k)) = ⊤ := by
      rw [eq_top_iff, ← htop]
      refine Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun n ↦ ?_)
      let k : ℕ := (n : ℕ) - 1
      have hNk : N k = n := PNat.eq (Nat.sub_add_cancel n.pos)
      have heq : ENNReal.ofReal ((∑ i ∈ Finset.Icc (1 : ℕ+) n, |μ i|) / (n : ℕ)) =
          cesaroNormAvgENN T (N k) (y k) := by
        dsimp [y]; rw [hNk, cesaroNormAvgENN_def, havg_eq n]
      rw [heq]; exact le_iSup (fun j : ℕ ↦ cesaroNormAvgENN T (N j) (y j)) k
    exact exists_dense_isAbsMeanIrregularManifold (dense_MAsym_l1WeightedBackwardShift μ)
      (isMeanSensitive_of_exists_bounded_iSup_eq_top ⟨y, N, hy_bdd, hsup_top⟩)
  tfae_finish

/-- The weighted backward shift sequence $T_i = \mu_i B^i$ on $\ell^1(\mathbb{N}, \mathbb{R})$ is
mean Li-Yorke chaotic if and only if it admits a dense absolutely mean irregular manifold. -/
theorem isMeanLiYorkeChaotic_l1WeightedBackwardShift_iff_manifold (μ : ℕ+ → ℝ) :
    IsMeanLiYorkeChaotic (l1WeightedBackwardShift μ) ↔
      ∃ Z : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
        Dense (Z : Set (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
          IsAbsMeanIrregularManifold (l1WeightedBackwardShift μ) Z :=
  (l1WeightedBackwardShift_tfae μ).out 1 2

/-- The weighted backward shift sequence $T_i = \mu_i B^i$ on $\ell^1(\mathbb{N}, \mathbb{R})$ is
mean Li-Yorke chaotic if and only if $\limsup_{n \to \infty} \frac{1}{n} \sum_{i=1}^n |\mu_i| =
\infty$. -/
theorem isMeanLiYorkeChaotic_l1WeightedBackwardShift_iff (μ : ℕ+ → ℝ) :
    IsMeanLiYorkeChaotic (l1WeightedBackwardShift μ) ↔
      Filter.limsup
        (fun n : ℕ+ ↦ ENNReal.ofReal ((∑ i ∈ Finset.Icc (1 : ℕ+) n, |μ i|) / (n : ℕ)))
        Filter.atTop = ⊤ :=
  (l1WeightedBackwardShift_tfae μ).out 1 3

/-- The weighted backward shift sequence $T_i = \mu_i B^i$ on $\ell^1(\mathbb{N}, \mathbb{R})$
admits a dense absolutely mean irregular manifold if and only if
$\limsup_{n \to \infty} \frac{1}{n} \sum_{i=1}^n |\mu_i| = \infty$. -/
theorem exists_dense_isAbsMeanIrregularManifold_l1WeightedBackwardShift_iff (μ : ℕ+ → ℝ) :
    (∃ Z : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
      Dense (Z : Set (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
        IsAbsMeanIrregularManifold (l1WeightedBackwardShift μ) Z) ↔
      Filter.limsup
        (fun n : ℕ+ ↦ ENNReal.ofReal ((∑ i ∈ Finset.Icc (1 : ℕ+) n, |μ i|) / (n : ℕ)))
        Filter.atTop = ⊤ :=
  (l1WeightedBackwardShift_tfae μ).out 2 3

end WeightedBackwardShift

end Papers.arxiv_2511_06207
