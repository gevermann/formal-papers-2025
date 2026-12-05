module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun
   Ruan, "Box dimension of the graphs of recurrent fractal interpolation functions",
   arXiv:2510.02754, https://arxiv.org/abs/2510.02754. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02754.BoxDimBasicSet

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.UniformSpace.Compact

/-!
# Upper Box Dimension Bound on SCC Basic Sets

Formalizes Section 5.2 (`L1393-L1572`) of `RFIF-JLLR-1002.tex`: the affine vector inequality
`lem:vsm-pass-tmp-2`, the row-sum matrix norm $\|A\|_\infty$ and Gelfand spectral-radius limit
`eq:4.15`, and the SCC upper box dimension bound `thm:box-dim-up-sc` (`eq:4.16`).

## Main declarations

- `GenAffineRFIF.gridOscVec_succ_le_restrictedUpperMatrix_mulVec_add_const`
- `Papers.arxiv_2510_02754.matrixRowInfNorm`,
  `Papers.arxiv_2510_02754.tendsto_matrixRowInfNorm_pow_root`
- `Papers.arxiv_2510_02754.GenAffineRFIF.upperBoxDim_graph_basicSet_one_le`

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 5.2 (`L1393-L1572`): `lem:vsm-pass-tmp-2`, `eq:4.13`, `eq:4.14`, `eq:4.15`,
    `thm:box-dim-up-sc` (`eq:4.16`)
-/

public section

namespace Papers.arxiv_2510_02754

open Filter Metric Set
open scoped ENNReal Matrix NNReal Topology

section MatrixRowInfNorm

/-- Row-sum matrix norm $\|A\|_\infty = \max_i \sum_j |A_{ij}|$ (`L1453`). -/
noncomputable def matrixRowInfNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ := by
  classical
  exact if h : Nonempty ι then
    let _ := h
    Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : ι, |A i j|
  else 0

/-- Definitional unfolding of `matrixRowInfNorm` on a nonempty index type. -/
lemma matrixRowInfNorm_def {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    matrixRowInfNorm A = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : ι, |A i j| := by
  dsimp only [matrixRowInfNorm]
  split_ifs
  rfl

/-- Nonnegativity `0 ≤ matrixRowInfNorm A`. -/
theorem matrixRowInfNorm_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    0 ≤ matrixRowInfNorm A := by
  by_cases h : Nonempty ι
  · rw [matrixRowInfNorm_def]
    exact le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.le_sup' (fun i ↦ ∑ j : ι, |A i j|) (Finset.mem_univ h.some))
  · dsimp only [matrixRowInfNorm]
    split_ifs
    exact le_rfl

/-- Entrywise row-sum bound for `A *ᵥ (fun _ ↦ 1)` (`eq:4.13`, `L1456`). -/
theorem matrixRowInfNorm_mulVec_one_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (i : ι) :
    (A *ᵥ (fun _ ↦ (1 : ℝ))) i ≤ matrixRowInfNorm A := by
  rw [matrixRowInfNorm_def, Matrix.mulVec, dotProduct]
  calc ∑ j : ι, A i j * 1
      = ∑ j : ι, A i j := by simp
    _ ≤ ∑ j : ι, |A i j| := Finset.sum_le_sum fun j _ ↦ le_abs_self (A i j)
    _ ≤ Finset.univ.sup' Finset.univ_nonempty fun i' ↦ ∑ j : ι, |A i' j| :=
        Finset.le_sup' (fun i' ↦ ∑ j : ι, |A i' j|) (Finset.mem_univ i)

/-- Submultiplicativity `matrixRowInfNorm (A * B) ≤ matrixRowInfNorm A * matrixRowInfNorm B`. -/
theorem matrixRowInfNorm_mul_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    matrixRowInfNorm (A * B) ≤ matrixRowInfNorm A * matrixRowInfNorm B := by
  by_cases h : Nonempty ι
  · have : Nonempty ι := h
    rw [matrixRowInfNorm_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hB_row : ∀ k : ι, ∑ j : ι, |B k j| ≤ matrixRowInfNorm B := fun k ↦ by
      rw [matrixRowInfNorm_def]
      exact Finset.le_sup' (fun i' ↦ ∑ j : ι, |B i' j|) (Finset.mem_univ k)
    have hA_row : ∑ k : ι, |A i k| ≤ matrixRowInfNorm A := by
      rw [matrixRowInfNorm_def]
      exact Finset.le_sup' (fun i' ↦ ∑ k : ι, |A i' k|) (Finset.mem_univ i)
    calc ∑ j : ι, |(A * B) i j|
        = ∑ j : ι, |∑ k : ι, A i k * B k j| := by simp [Matrix.mul_apply]
      _ ≤ ∑ j : ι, ∑ k : ι, |A i k| * |B k j| := Finset.sum_le_sum fun j _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
      _ = ∑ k : ι, |A i k| * ∑ j : ι, |B k j| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ k : ι, |A i k| * matrixRowInfNorm B :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hB_row k) (abs_nonneg _)
      _ = (∑ k : ι, |A i k|) * matrixRowInfNorm B := (Finset.sum_mul _ _ _).symm
      _ ≤ matrixRowInfNorm A * matrixRowInfNorm B :=
          mul_le_mul_of_nonneg_right hA_row (matrixRowInfNorm_nonneg B)
  · dsimp only [matrixRowInfNorm]
    split_ifs
    simp

/-- Power submultiplicativity `matrixRowInfNorm (A ^ q) ≤ matrixRowInfNorm A ^ q` (`eq:4.14`). -/
theorem matrixRowInfNorm_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (q : ℕ) :
    matrixRowInfNorm (A ^ q) ≤ matrixRowInfNorm A ^ q := by
  induction q with
  | zero =>
    rw [pow_zero, pow_zero, matrixRowInfNorm_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have h1 : ∑ j : ι, |(1 : Matrix ι ι ℝ) i j| = (1 : ℝ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact h1.le
  | succ q ih =>
    rw [pow_succ, pow_succ]
    exact (matrixRowInfNorm_mul_le (A ^ q) A).trans
      (mul_le_mul_of_nonneg_right ih (matrixRowInfNorm_nonneg A))

private lemma pow_entry_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) (p : ℕ) (i j : ι) : 0 ≤ (A ^ p) i j := by
  induction p generalizing i j with
  | zero => by_cases h : i = j <;> simp [h]
  | succ p ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (hA.apply k j)

/-- Gelfand spectral-radius limit $\lim_{p\to\infty} \|A^p\|_\infty^{1/p} = \rho(A)$ (`eq:4.15`). -/
theorem tendsto_matrixRowInfNorm_pow_root {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) :
    Tendsto (fun p : ℕ ↦ (matrixRowInfNorm (A ^ p)) ^ (1 / (p : ℝ)))
      atTop (𝓝 (Matrix.perronRoot A)) := by
  have hlo : ∀ p : ℕ, 1 ≤ p →
      Matrix.perronRoot A ≤ (matrixRowInfNorm (A ^ p)) ^ (1 / (p : ℝ)) := fun p hp ↦ by
    have hpow_le : Matrix.perronRoot A ^ p ≤ matrixRowInfNorm (A ^ p) := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hlt : Matrix.perronRoot A ^ p < matrixRowInfNorm (A ^ p) + δ := by
        refine Matrix.perronRoot_lt_of_pow_rowSum_lt hA.apply hp fun i ↦ ?_
        have hsum : ∑ j : ι, (A ^ p) i j ≤ matrixRowInfNorm (A ^ p) := by
          rw [matrixRowInfNorm_def]
          calc ∑ j : ι, (A ^ p) i j
              = ∑ j : ι, |(A ^ p) i j| :=
                Finset.sum_congr rfl fun j _ ↦ (abs_of_nonneg (pow_entry_nonneg hA p i j)).symm
            _ ≤ Finset.univ.sup' Finset.univ_nonempty fun i' ↦ ∑ j : ι, |(A ^ p) i' j| :=
                Finset.le_sup' (fun i' ↦ ∑ j : ι, |(A ^ p) i' j|) (Finset.mem_univ i)
        linarith
      exact hlt.le
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    calc Matrix.perronRoot A
        = (Matrix.perronRoot A ^ p) ^ (1 / (p : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast (Matrix.perronRoot_nonneg A) (by omega : p ≠ 0)]
      _ ≤ (matrixRowInfNorm (A ^ p)) ^ (1 / (p : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg (Matrix.perronRoot_nonneg A) p) hpow_le
            (one_div_nonneg.mpr hp_pos.le)
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun θ hθ ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with p hp
    exact ha.trans_le (hlo p hp)
  · obtain ⟨C, hC, ρ, ⟨hρ_pos, hρ_lt⟩, hbound⟩ :=
      Matrix.exists_norm_pow_le_of_perronRoot_lt hθ
    let M : ℝ := (Fintype.card ι : ℝ) * C
    have hM_pos : 0 < M := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hC
    have hlim_pow : Tendsto (fun p : ℕ ↦ M ^ (1 / (p : ℝ)) * ρ) atTop (𝓝 (1 * ρ)) := by
      have hdiv : Tendsto (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hrpow : Tendsto (fun p : ℕ ↦ M ^ (1 / (p : ℝ))) atTop (𝓝 (M ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hM_pos.ne').tendsto.comp hdiv
      rw [Real.rpow_zero] at hrpow
      exact hrpow.mul_const ρ
    rw [one_mul] at hlim_pow
    filter_upwards [(tendsto_order.1 hlim_pow).2 θ hρ_lt, eventually_ge_atTop 1] with p hp_lt hp1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
    have hnorm_le : matrixRowInfNorm (A ^ p) ≤ M * ρ ^ p := by
      rw [matrixRowInfNorm_def]
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      calc ∑ j : ι, |(A ^ p) i j|
          ≤ ∑ _j : ι, C * ρ ^ p := Finset.sum_le_sum fun j _ ↦ hbound p i j
        _ = M * ρ ^ p := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [M]; ring
    have hrpow_le : (matrixRowInfNorm (A ^ p)) ^ (1 / (p : ℝ)) ≤ M ^ (1 / (p : ℝ)) * ρ := by
      calc (matrixRowInfNorm (A ^ p)) ^ (1 / (p : ℝ))
          ≤ (M * ρ ^ p) ^ (1 / (p : ℝ)) :=
            Real.rpow_le_rpow (matrixRowInfNorm_nonneg _) hnorm_le (one_div_nonneg.mpr hp_pos.le)
        _ = M ^ (1 / (p : ℝ)) * (ρ ^ p) ^ (1 / (p : ℝ)) :=
            Real.mul_rpow hM_pos.le (pow_nonneg hρ_pos.le p)
        _ = M ^ (1 / (p : ℝ)) * ρ := by
            rw [one_div, Real.pow_rpow_inv_natCast hρ_pos.le (by omega : p ≠ 0)]
    exact hrpow_le.trans_lt hp_lt

end MatrixRowInfNorm

namespace GenAffineRFIF

section UpperBoxDimProof

private lemma upperBoxDim_graph_gridInterval_le_upperLambda (g : GenAffineRFIF)
    (r : Fin g.sccCount) (m : ℕ) (i : Fin (g.gridCount r m)) (c : Fin (g.period r))
    (hnot : g.gridChild r m i c ∉ g.thetaSet r (m + 1)) :
    (Metric.upperBoxDim
        (graph g.toRFIFData.rfifFun (g.gridInterval r (m + 1) (g.gridChild r m i c)))).toReal ≤
      g.upperLambda r 0 := by
  let f := g.toRFIFData.rfifFun
  let j := g.gridChild r m i c
  have hemp := g.interior_gridInterval_inter_basicSet_empty r (m + 1) hnot
  have hdense_I : g.gridInterval r (m + 1) j ⊆
      closure (g.gridInterval r (m + 1) j \ g.basicSet r (m + 2)) := by
    have hcl_int : closure (interior (g.gridInterval r (m + 1) j)) =
        g.gridInterval r (m + 1) j := by
      rw [g.gridInterval_eq_Icc, interior_Icc,
        closure_Ioo (g.gridLeft_lt_gridRight r (m + 1) j).ne]
    have h_int_sub : interior (g.gridInterval r (m + 1) j) ⊆
        closure (g.gridInterval r (m + 1) j \ g.basicSet r (m + 2)) := by
      intro z hz
      rw [_root_.mem_closure_iff]
      intro U hU hzU
      let W := U ∩ interior (g.gridInterval r (m + 1) j)
      have hW_open : IsOpen W := hU.inter isOpen_interior
      have hW_nonempty : (W \ g.basicSet r (m + 2)).Nonempty := by
        by_contra hnot_ne
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hnot_ne
        have hW_sub : W ⊆ g.gridInterval r (m + 1) j ∩ g.basicSet r (m + 2) :=
          subset_inter (inter_subset_right.trans interior_subset) hnot_ne
        have hW_int := interior_mono hW_sub
        rw [hW_open.interior_eq, hemp] at hW_int
        exact hW_int ⟨hzU, hz⟩
      obtain ⟨w, ⟨hwU, hwI⟩, hwB⟩ := hW_nonempty
      exact ⟨w, hwU, interior_subset hwI, hwB⟩
    calc g.gridInterval r (m + 1) j
        = closure (interior (g.gridInterval r (m + 1) j)) := hcl_int.symm
      _ ⊆ closure (g.gridInterval r (m + 1) j \ g.basicSet r (m + 2)) :=
          closure_minimal h_int_sub isClosed_closure
  have hsub_B1 : g.gridInterval r (m + 1) j ⊆ g.basicSet r 1 :=
    (g.gridInterval_subset_subinterval r (m + 1) j).trans (by
      rw [basicSet_one]; exact subset_biUnion_of_mem (g.gridOwner_mem_scc r (m + 1) j))
  have hgraph_sub : graph f (g.gridInterval r (m + 1) j) ⊆
      closure (graph f (g.basicSet r 1 \ g.basicSet r (m + 2))) := by
    rintro ⟨x, y⟩ ⟨hxI, hy_eq⟩
    dsimp only at hxI hy_eq; subst hy_eq
    have hmem_cl : x ∈ closure (g.gridInterval r (m + 1) j \ g.basicSet r (m + 2)) := hdense_I hxI
    have htot_sub : g.gridInterval r (m + 1) j ⊆ g.totalInterval :=
      (g.gridInterval_subset_subinterval r (m + 1) j).trans (g.subinterval_subset_total _)
    have hcont : ContinuousWithinAt (fun t ↦ (t, f t)) g.totalInterval x :=
      continuousAt_id.continuousWithinAt.prodMk (g.toRFIFData.continuousOn_rfifFun x (htot_sub hxI))
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hmap⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
    obtain ⟨w, hw, hwx⟩ := Metric.mem_closure_iff.mp hmem_cl δ hδ
    have hw_tot : w ∈ g.totalInterval := htot_sub hw.1
    refine ⟨(w, f w), ⟨⟨hsub_B1 hw.1, hw.2⟩, rfl⟩, ?_⟩
    rw [dist_comm] at hwx ⊢
    exact hmap hw_tot hwx
  have hdim_le : Metric.upperBoxDim (graph f (g.gridInterval r (m + 1) j)) ≤
      ENNReal.ofReal (g.upperLambda r 0) :=
    calc Metric.upperBoxDim (graph f (g.gridInterval r (m + 1) j))
        ≤ Metric.upperBoxDim (closure (graph f (g.basicSet r 1 \ g.basicSet r (m + 2)))) :=
          Metric.upperBoxDim_mono hgraph_sub
      _ = Metric.upperBoxDim (graph f (g.basicSet r 1 \ g.basicSet r (m + 2))) :=
          Metric.upperBoxDim_closure _
      _ ≤ ENNReal.ofReal (g.upperLambda r 0) :=
          g.upperBoxDim_graph_basicSet_one_sdiff_le r m
  have hlam0 : 0 ≤ g.upperLambda r 0 := le_trans zero_le_one (g.one_le_upperLambda r 0)
  have hfin : Metric.upperBoxDim (graph f (g.gridInterval r (m + 1) j)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdim_le
  exact (ENNReal.toReal_le_of_le_ofReal hlam0 hdim_le).trans_eq rfl

/-- **Lemma `lem:vsm-pass-tmp-2`** (`L1393`):
for all `m : ℕ` (`k = m + 1`) and `ε > 0`, there exists `C > 0` such that for all `p ≥ 1`,
$V(f, r, k, p + 1) \le (\overline{M}_{r, k}|_{\Theta_{r, k}}) V(f, r, k, p) +
C T_r^{p(\overline{\lambda}_{r, 1} - 1 + \varepsilon)} \mathbf{e}_{r, k}$. -/
theorem gridOscVec_succ_le_restrictedUpperMatrix_mulVec_add_const (g : GenAffineRFIF)
    (r : Fin g.sccCount) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ p : ℕ, 1 ≤ p →
      ∀ i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))),
        g.gridOscVec r m (p + 1) i ≤
          (g.restrictedUpperMatrix r m *ᵥ g.gridOscVec r m p) i +
            C * (g.period r : ℝ) ^ ((p : ℝ) * (g.upperLambda r 0 - 1 + ε)) := by
  classical
  let T := g.period r
  have hT2 : 2 ≤ T := g.two_le_period r
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  let f := g.toRFIFData.rfifFun
  let Pair := Σ i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))), Fin T
  have hchild_bd : ∀ ic : Pair, ∃ c > 0, ∀ p : ℕ, 1 ≤ p →
      (if g.gridChild r m ic.1.1 ic.2 ∉ g.thetaSet r (m + 1) then
        g.gridOscSum r (m + 1) p (g.gridChild r m ic.1.1 ic.2) else 0) ≤
        c * (T : ℝ) ^ ((p : ℝ) * (g.upperLambda r 0 - 1 + ε)) := fun ic ↦ by
    by_cases hnot : g.gridChild r m ic.1.1 ic.2 ∉ g.thetaSet r (m + 1)
    · let j := g.gridChild r m ic.1.1 ic.2
      have hab := g.gridLeft_lt_gridRight r (m + 1) j
      have hsub_tot : g.gridInterval r (m + 1) j ⊆ g.totalInterval :=
        (g.gridInterval_subset_subinterval r (m + 1) j).trans (g.subinterval_subset_total _)
      have hc : ContinuousOn f (Icc (g.gridLeft r (m + 1) j) (g.gridRight r (m + 1) j)) :=
        g.toRFIFData.continuousOn_rfifFun.mono (g.gridInterval_eq_Icc r (m + 1) j ▸ hsub_tot)
      obtain ⟨c, hc_pos, hbd⟩ := exists_oscSum_bounds_of_boxDim hT2 hab hc hε
      have hlam_bd := g.upperBoxDim_graph_gridInterval_le_upperLambda r m ic.1.1 ic.2 hnot
      refine ⟨c, hc_pos, fun p hp ↦ ?_⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hnot h, g.gridOscSum_def]
      have h1 := (hbd p hp).2
      have hexp : ((Metric.upperBoxDim (graph f (Icc (g.gridLeft r (m + 1) j)
            (g.gridRight r (m + 1) j)))).toReal - 1 + ε) ≤
          g.upperLambda r 0 - 1 + ε := by
        dsimp only [j] at hlam_bd ⊢
        rw [← g.gridInterval_eq_Icc]
        linarith
      have hrpow : (T : ℝ) ^ ((p : ℝ) * ((Metric.upperBoxDim
            (graph f (Icc (g.gridLeft r (m + 1) j) (g.gridRight r (m + 1) j)))).toReal - 1 + ε)) ≤
          (T : ℝ) ^ ((p : ℝ) * (g.upperLambda r 0 - 1 + ε)) :=
        Real.rpow_le_rpow_of_exponent_le hT1
          (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg p))
      calc oscSum T p f (g.gridLeft r (m + 1) j) (g.gridRight r (m + 1) j)
          ≤ oscSum T p f (g.gridLeft r (m + 1) j) (g.gridRight r (m + 1) j) + 1 :=
            le_add_of_nonneg_right zero_le_one
        _ ≤ c * (T : ℝ) ^ ((p : ℝ) * ((Metric.upperBoxDim (graph f (Icc (g.gridLeft r (m + 1) j)
              (g.gridRight r (m + 1) j)))).toReal - 1 + ε)) := h1
        _ ≤ c * (T : ℝ) ^ ((p : ℝ) * (g.upperLambda r 0 - 1 + ε)) :=
            mul_le_mul_of_nonneg_left hrpow hc_pos.le
    · refine ⟨1, zero_lt_one, fun p _ ↦ ?_⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      exact mul_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg T) _)
  choose c_ic hc_ic hbd_ic using hchild_bd
  have hPair_ne : Nonempty Pair := ⟨⟨⟨g.thetaSet_nonempty r m |>.choose,
    g.thetaSet_nonempty r m |>.choose_spec⟩, ⟨0, g.period_pos r⟩⟩⟩
  let c_comp : ℝ := (T : ℝ) * Finset.univ.sup' Finset.univ_nonempty c_ic
  have hc_comp : 0 < c_comp := by
    have hsup : 0 < Finset.univ.sup' Finset.univ_nonempty c_ic :=
      lt_of_lt_of_le (hc_ic hPair_ne.some) (Finset.le_sup' c_ic (Finset.mem_univ _))
    exact mul_pos (by positivity [g.period_pos r]) hsup
  let xi_sum : ℝ := ∑ n ∈ g.toRFIFData.scc r,
    (2 * absSupOn f (g.basicSet r (m + 1)) * (eVariationOn (g.S n) (g.domainInterval n)).toReal +
      (eVariationOn (g.q n) (g.domainInterval n)).toReal)
  have hxi_nn : 0 ≤ xi_sum := Finset.sum_nonneg fun n _ ↦
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two (absSupOn_nonneg _ _)) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  refine ⟨c_comp + xi_sum, by linarith, fun p hp i ↦ ?_⟩
  have hrec := g.gridOscVec_succ_le_restrictedUpperMatrix_mulVec r m p i
  have hcompl_le : g.complementOscVec r m p i ≤
      c_comp * (T : ℝ) ^ ((p : ℝ) * (g.upperLambda r 0 - 1 + ε)) := by
    rw [complementOscVec_apply, g.complementOscSum_eq_sum_child r m p i.1]
    calc ∑ c : Fin T, (if g.gridChild r m i.1 c ∉ g.thetaSet r (m + 1) then
            g.gridOscSum r (m + 1) p (g.gridChild r m i.1 c) else 0)
        ≤ ∑ c : Fin T,
            c_ic ⟨i, c⟩ * (T : ℝ) ^ ((p : ℝ) * (g.upperLambda r 0 - 1 + ε)) :=
          Finset.sum_le_sum fun c _ ↦ hbd_ic ⟨i, c⟩ p hp
      _ ≤ ∑ _c : Fin T, (Finset.univ.sup' Finset.univ_nonempty c_ic) *
            (T : ℝ) ^ ((p : ℝ) * (g.upperLambda r 0 - 1 + ε)) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right
            (Finset.le_sup' c_ic (Finset.mem_univ (⟨i, c⟩ : Pair)))
            (Real.rpow_nonneg (by positivity) _)
      _ = c_comp * (T : ℝ) ^ ((p : ℝ) * (g.upperLambda r 0 - 1 + ε)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [c_comp]; ring
  have hxi_i_le : g.errorVec r m i ≤ xi_sum := by
    calc g.errorVec r m i
        ≤ ∑ j : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))), g.errorVec r m j :=
          Finset.single_le_sum (fun j _ ↦ g.errorVec_nonneg r m j) (Finset.mem_univ i)
      _ ≤ xi_sum := g.sum_errorVec_le r m
  have hexp_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ ((p : ℝ) * (g.upperLambda r 0 - 1 + ε)) := by
    have hlam_pos : 0 ≤ g.upperLambda r 0 - 1 + ε := by linarith [g.one_le_upperLambda r 0]
    exact Real.one_le_rpow hT1 (mul_nonneg (Nat.cast_nonneg p) hlam_pos)
  have hxi_scale : g.errorVec r m i ≤
      xi_sum * (T : ℝ) ^ ((p : ℝ) * (g.upperLambda r 0 - 1 + ε)) :=
    hxi_i_le.trans (le_mul_of_one_le_right hxi_nn hexp_ge1)
  calc g.gridOscVec r m (p + 1) i
      ≤ (g.restrictedUpperMatrix r m *ᵥ g.gridOscVec r m p) i +
          g.complementOscVec r m p i + g.errorVec r m i := hrec
    _ ≤ (g.restrictedUpperMatrix r m *ᵥ g.gridOscVec r m p) i +
          c_comp * (T : ℝ) ^ ((p : ℝ) * (g.upperLambda r 0 - 1 + ε)) +
          xi_sum * (T : ℝ) ^ ((p : ℝ) * (g.upperLambda r 0 - 1 + ε)) := by gcongr
    _ = (g.restrictedUpperMatrix r m *ᵥ g.gridOscVec r m p) i +
          (c_comp + xi_sum) * (T : ℝ) ^ ((p : ℝ) * (g.upperLambda r 0 - 1 + ε)) := by ring

private lemma gridOscVec_mono_p (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {p₁ p₂ : ℕ} (h12 : p₁ ≤ p₂) (i : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))) :
    g.gridOscVec r m p₁ i ≤ g.gridOscVec r m p₂ i := by
  induction h12 with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    rw [gridOscVec_apply, gridOscVec_apply, gridOscSum_def, gridOscSum_def]
    exact oscSum_succ (g.period_pos r) (g.gridLeft_lt_gridRight r m i.1).le
      (g.toRFIFData.continuousOn_rfifFun.mono ((g.gridInterval_eq_Icc r m i.1) ▸
        ((g.gridInterval_subset_subinterval r m i.1).trans (g.subinterval_subset_total _))))

private lemma mulVec_mono_of_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsEntrywiseNonneg) {u v : ι → ℝ} (huv : ∀ j, u j ≤ v j) (i : ι) :
    (M *ᵥ u) i ≤ (M *ᵥ v) i :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hM.apply i j)

private lemma mulVec_pow_mono_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsEntrywiseNonneg) (k : ℕ) {u v : ι → ℝ}
    (huv : ∀ j, u j ≤ v j) (i : ι) :
    ((M ^ k) *ᵥ u) i ≤ ((M ^ k) *ᵥ v) i :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (pow_entry_nonneg hM k i j)

private lemma matrix_mulVec_add_smul_step (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {c β : ℝ}
    (hstep : ∀ t ≥ 1, ∀ i, g.gridOscVec r m (t + 1) i ≤
      (g.restrictedUpperMatrix r m *ᵥ g.gridOscVec r m t) i + c * β ^ t)
    {p : ℕ} (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q) :
    let M := g.restrictedUpperMatrix r m
    let Θ := ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))
    let e : Θ → ℝ := fun _ ↦ 1
    ∀ i : Θ, g.gridOscVec r m (q * p + p) i ≤
      ((M ^ p) *ᵥ g.gridOscVec r m (q * p)) i +
        c * β ^ (q * p) * ∑ ℓ ∈ Finset.range p, β ^ ℓ * ((M ^ (p - 1 - ℓ)) *ᵥ e) i := by
  classical
  intro M Θ e
  have hM : M.IsEntrywiseNonneg := g.isEntrywiseNonneg_restrictedUpperMatrix r m
  have hsub : ∀ s : ℕ, s ≤ p → ∀ i : Θ,
      g.gridOscVec r m (q * p + s) i ≤
        ((M ^ s) *ᵥ g.gridOscVec r m (q * p)) i +
          c * β ^ (q * p) *
            ∑ ℓ ∈ Finset.range s, β ^ ℓ * ((M ^ (s - 1 - ℓ)) *ᵥ e) i := by
    intro s hs
    induction s with
    | zero =>
      intro i; simp
    | succ s ih =>
      intro i
      have hqp_pos : 1 ≤ q * p + s := by nlinarith
      have h1 := hstep (q * p + s) hqp_pos i
      have h2 := mulVec_mono_of_nonneg hM (ih (by omega)) i
      have hsum_add : M *ᵥ (fun j ↦ ((M ^ s) *ᵥ g.gridOscVec r m (q * p)) j +
            c * β ^ (q * p) * ∑ ℓ ∈ Finset.range s, β ^ ℓ * ((M ^ (s - 1 - ℓ)) *ᵥ e) j) =
          fun j ↦ ((M ^ (s + 1)) *ᵥ g.gridOscVec r m (q * p)) j +
            c * β ^ (q * p) * ∑ ℓ ∈ Finset.range s, β ^ ℓ * ((M ^ (s - ℓ)) *ᵥ e) j := by
        ext j
        rw [Matrix.mulVec, dotProduct]
        have hlin : ∀ k : Θ, M j k * (((M ^ s) *ᵥ g.gridOscVec r m (q * p)) k +
              c * β ^ (q * p) * ∑ ℓ ∈ Finset.range s, β ^ ℓ * ((M ^ (s - 1 - ℓ)) *ᵥ e) k) =
            M j k * ((M ^ s) *ᵥ g.gridOscVec r m (q * p)) k +
              c * β ^ (q * p) * ∑ ℓ ∈ Finset.range s,
                β ^ ℓ * (M j k * ((M ^ (s - 1 - ℓ)) *ᵥ e) k) := fun k ↦ by
          rw [mul_add, mul_left_comm (M j k), Finset.mul_sum]
          congr 1
          exact congrArg (c * β ^ (q * p) * ·) (Finset.sum_congr rfl fun ℓ _ ↦ by ring)
        simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        · change (M *ᵥ ((M ^ s) *ᵥ g.gridOscVec r m (q * p))) j = _
          rw [Matrix.mulVec_mulVec, ← pow_succ']
        · rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          have hℓ_lt : ℓ < s := Finset.mem_range.mp hℓ
          have hpow_eq : s - ℓ = (s - 1 - ℓ) + 1 := by omega
          change (M *ᵥ ((M ^ (s - 1 - ℓ)) *ᵥ e)) j = ((M ^ (s - ℓ)) *ᵥ e) j
          rw [Matrix.mulVec_mulVec, ← pow_succ', hpow_eq]
      have hlast : c * β ^ (q * p + s) =
          c * β ^ (q * p) * (β ^ s * ((M ^ (s - s)) *ᵥ e) i) := by
        have he_i : ((M ^ 0) *ᵥ e) i = 1 := by simp [e]
        rw [Nat.sub_self, he_i, mul_one, pow_add]; ring
      have htail : ∑ ℓ ∈ Finset.range (s + 1), β ^ ℓ * ((M ^ (s + 1 - 1 - ℓ)) *ᵥ e) i =
          (∑ ℓ ∈ Finset.range s, β ^ ℓ * ((M ^ (s - ℓ)) *ᵥ e) i) +
            β ^ s * ((M ^ (s - s)) *ᵥ e) i := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel]
      have h3 := h1.trans (add_le_add h2 le_rfl)
      have heq_row := congrFun hsum_add i
      rw [heq_row] at h3
      calc g.gridOscVec r m (q * p + (s + 1)) i
          = g.gridOscVec r m (q * p + s + 1) i := by rw [add_assoc]
        _ ≤ ((M ^ (s + 1)) *ᵥ g.gridOscVec r m (q * p)) i +
              c * β ^ (q * p) *
                ∑ ℓ ∈ Finset.range s, β ^ ℓ * ((M ^ (s - ℓ)) *ᵥ e) i +
              c * β ^ (q * p + s) := h3
        _ = ((M ^ (s + 1)) *ᵥ g.gridOscVec r m (q * p)) i +
              c * β ^ (q * p) *
                ∑ ℓ ∈ Finset.range (s + 1), β ^ ℓ * ((M ^ (s + 1 - 1 - ℓ)) *ᵥ e) i := by
            rw [htail, hlast]; ring
  exact hsub p le_rfl

private lemma upperBoxDim_graph_basicSet_le_perronRoot_eps (g : GenAffineRFIF)
    (r : Fin g.sccCount) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))) ≤
      ENNReal.ofReal (max (1 + Real.log (Matrix.perronRoot (g.restrictedUpperMatrix r m)) /
          Real.log (g.period r)) (g.upperLambda r 0 + ε)) := by
  classical
  let T := g.period r
  have hT2 : 2 ≤ T := g.two_le_period r
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity [g.period_pos r]
  have hT1 : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 1 < T)
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos hT1
  let M := g.restrictedUpperMatrix r m
  have hM : M.IsEntrywiseNonneg := g.isEntrywiseNonneg_restrictedUpperMatrix r m
  let Θ := ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))
  have hΘ_ne : Nonempty Θ :=
    ⟨⟨(g.thetaSet_nonempty r m).choose, (g.thetaSet_nonempty r m).choose_spec⟩⟩
  let e : Θ → ℝ := fun _ ↦ 1
  let β : ℝ := (T : ℝ) ^ (g.upperLambda r 0 - 1 + ε)
  have hlam_ge : 1 ≤ g.upperLambda r 0 := g.one_le_upperLambda r 0
  have hexp_pos : 0 < g.upperLambda r 0 - 1 + ε := by linarith
  have hβ_gt1 : 1 < β := Real.one_lt_rpow hT1 hexp_pos
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt1
  obtain ⟨c, hc_pos, hstep⟩ := g.gridOscVec_succ_le_restrictedUpperMatrix_mulVec_add_const r m hε
  have hstep' : ∀ t ≥ 1, ∀ i : Θ,
      g.gridOscVec r m (t + 1) i ≤ (M *ᵥ g.gridOscVec r m t) i + c * β ^ t := fun t ht i ↦ by
    have hrpow : (g.period r : ℝ) ^ ((t : ℝ) * (g.upperLambda r 0 - 1 + ε)) = β ^ t := by
      dsimp only [β, T]
      rw [← Real.rpow_natCast ((g.period r : ℝ) ^ (g.upperLambda r 0 - 1 + ε)) t,
        ← Real.rpow_mul hTpos.le, mul_comm]
    have h1 := hstep t ht i
    rw [hrpow] at h1
    dsimp only [M]
    exact h1
  have hstep_p : ∀ p : ℕ, 1 ≤ p →
      Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))) ≤
        ENNReal.ofReal (1 + Real.log (max (matrixRowInfNorm (M ^ p)) (β ^ p)) /
          ((p : ℝ) * Real.log T)) := fun p hp ↦ by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    let err_p : ℝ := c * ∑ ℓ ∈ Finset.range p, β ^ ℓ * matrixRowInfNorm (M ^ (p - 1 - ℓ))
    have herr_nn : 0 ≤ err_p := mul_nonneg hc_pos.le
      (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (pow_nonneg hβ_pos.le ℓ) (matrixRowInfNorm_nonneg _))
    let α : ℝ := max 1 (max (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g.gridOscVec r m p i))
      err_p)
    have hα_ge1 : 1 ≤ α := le_max_left _ _
    have hα_pos : 0 < α := zero_lt_one.trans_le hα_ge1
    have hV_p : ∀ i : Θ, g.gridOscVec r m p i ≤ α := fun i ↦
      (Finset.le_sup' (fun j ↦ g.gridOscVec r m p j) (Finset.mem_univ i)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have herr_le : ∀ i : Θ,
        c * ∑ ℓ ∈ Finset.range p, β ^ ℓ * ((M ^ (p - 1 - ℓ)) *ᵥ e) i ≤ α := fun i ↦ by
      have h1 : c * ∑ ℓ ∈ Finset.range p, β ^ ℓ * ((M ^ (p - 1 - ℓ)) *ᵥ e) i ≤ err_p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
          (matrixRowInfNorm_mulVec_one_le _ i) (pow_nonneg hβ_pos.le ℓ)) hc_pos.le
      exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
    let R_p : ℝ := max (matrixRowInfNorm (M ^ p)) (β ^ p)
    have hβp_gt1 : 1 < β ^ p := one_lt_pow₀ hβ_gt1 (by omega : p ≠ 0)
    have hRp_gt1 : 1 < R_p := lt_of_lt_of_le hβp_gt1 (le_max_right _ _)
    have hRp_pos : 0 < R_p := zero_lt_one.trans hRp_gt1
    have hMp_le : matrixRowInfNorm (M ^ p) ≤ R_p := le_max_left _ _
    have hβp_le : β ^ p ≤ R_p := le_max_right _ _
    have hq_ind : ∀ q : ℕ, ∀ i : Θ, g.gridOscVec r m ((q + 1) * p) i ≤
        α * ∑ ℓ ∈ Finset.range (q + 1), (β ^ p) ^ (q - ℓ) * ((M ^ (p * ℓ)) *ᵥ e) i := by
      intro q
      induction q with
      | zero =>
        intro i; simp only [zero_add, one_mul, tsub_zero, pow_zero, Finset.range_one,
          Finset.sum_singleton, mul_zero, Matrix.one_mulVec, mul_one, e]
        exact hV_p i
      | succ q ih =>
        intro i
        have hqp : 1 ≤ q + 1 := Nat.succ_pos q
        have h_rec := matrix_mulVec_add_smul_step g r m hstep' hp (q + 1) hqp i
        have h_eq1 : (q + 1 + 1) * p = (q + 1) * p + p := by ring
        rw [h_eq1]
        have hmul_ih : ((M ^ p) *ᵥ g.gridOscVec r m ((q + 1) * p)) i ≤
            α * ∑ ℓ ∈ Finset.range (q + 1),
              (β ^ p) ^ (q - ℓ) * ((M ^ (p * (ℓ + 1))) *ᵥ e) i := by
          have h1 := mulVec_pow_mono_of_nonneg hM p ih i
          have hlin : (M ^ p) *ᵥ (fun j ↦ α * ∑ ℓ ∈ Finset.range (q + 1),
                (β ^ p) ^ (q - ℓ) * ((M ^ (p * ℓ)) *ᵥ e) j) =
              fun j ↦ α * ∑ ℓ ∈ Finset.range (q + 1),
                (β ^ p) ^ (q - ℓ) * ((M ^ (p * (ℓ + 1))) *ᵥ e) j := by
            ext j
            rw [Matrix.mulVec, dotProduct]
            have hterm : ∀ k : Θ, (M ^ p) j k * (α * ∑ ℓ ∈ Finset.range (q + 1),
                  (β ^ p) ^ (q - ℓ) * ((M ^ (p * ℓ)) *ᵥ e) k) =
                α * ∑ ℓ ∈ Finset.range (q + 1),
                  (β ^ p) ^ (q - ℓ) * ((M ^ p) j k * ((M ^ (p * ℓ)) *ᵥ e) k) := fun k ↦ by
              rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
            simp_rw [hterm, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ)]
            congr 1
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            rw [← Finset.mul_sum]
            congr 1
            change ((M ^ p) *ᵥ ((M ^ (p * ℓ)) *ᵥ e)) j = ((M ^ (p * (ℓ + 1))) *ᵥ e) j
            rw [Matrix.mulVec_mulVec, ← pow_add, show p + p * ℓ = p * (ℓ + 1) by ring]
          exact h1.trans_eq (congrFun hlin i)
        have h_err := herr_le i
        have hβ_pow : β ^ ((q + 1) * p) = (β ^ p) ^ (q + 1) := by rw [← pow_mul, mul_comm]
        have h_err2 : c * β ^ ((q + 1) * p) *
              ∑ ℓ ∈ Finset.range p, β ^ ℓ * ((M ^ (p - 1 - ℓ)) *ᵥ e) i ≤
            α * (β ^ p) ^ (q + 1) := by
          calc c * β ^ ((q + 1) * p) *
                ∑ ℓ ∈ Finset.range p, β ^ ℓ * ((M ^ (p - 1 - ℓ)) *ᵥ e) i
              = (β ^ p) ^ (q + 1) *
                  (c * ∑ ℓ ∈ Finset.range p, β ^ ℓ * ((M ^ (p - 1 - ℓ)) *ᵥ e) i) := by
                rw [hβ_pow]; ring
            _ ≤ (β ^ p) ^ (q + 1) * α :=
                mul_le_mul_of_nonneg_left h_err (pow_nonneg (pow_nonneg hβ_pos.le p) _)
            _ = α * (β ^ p) ^ (q + 1) := by ring
        have hsum_all : (β ^ p) ^ (q + 1) +
              ∑ ℓ ∈ Finset.range (q + 1), (β ^ p) ^ (q - ℓ) * ((M ^ (p * (ℓ + 1))) *ᵥ e) i =
            ∑ ℓ ∈ Finset.range (q + 2),
              (β ^ p) ^ (q + 1 - ℓ) * ((M ^ (p * ℓ)) *ᵥ e) i := by
          conv_rhs => rw [Finset.sum_range_succ']
          have he : e i = 1 := rfl
          rw [tsub_zero, mul_zero, pow_zero, Matrix.one_mulVec, he, mul_one]
          have hsub_eq : ∀ ℓ : ℕ, q + 1 - (ℓ + 1) = q - ℓ := fun ℓ ↦ by omega
          have hcongr : ∑ ℓ ∈ Finset.range (q + 1),
                (β ^ p) ^ (q + 1 - (ℓ + 1)) * ((M ^ (p * (ℓ + 1))) *ᵥ e) i =
              ∑ ℓ ∈ Finset.range (q + 1),
                (β ^ p) ^ (q - ℓ) * ((M ^ (p * (ℓ + 1))) *ᵥ e) i :=
            Finset.sum_congr rfl fun ℓ _ ↦ by rw [hsub_eq ℓ]
          rw [hcongr, add_comm]
        calc g.gridOscVec r m ((q + 1) * p + p) i
            ≤ ((M ^ p) *ᵥ g.gridOscVec r m ((q + 1) * p)) i +
                c * β ^ ((q + 1) * p) *
                  ∑ ℓ ∈ Finset.range p, β ^ ℓ * ((M ^ (p - 1 - ℓ)) *ᵥ e) i := h_rec
          _ ≤ α * ∑ ℓ ∈ Finset.range (q + 1),
                (β ^ p) ^ (q - ℓ) * ((M ^ (p * (ℓ + 1))) *ᵥ e) i + α * (β ^ p) ^ (q + 1) :=
              add_le_add hmul_ih h_err2
          _ = α * ((β ^ p) ^ (q + 1) + ∑ ℓ ∈ Finset.range (q + 1),
                (β ^ p) ^ (q - ℓ) * ((M ^ (p * (ℓ + 1))) *ᵥ e) i) := by ring
          _ = α * ∑ ℓ ∈ Finset.range (q + 2),
                (β ^ p) ^ (q + 1 - ℓ) * ((M ^ (p * ℓ)) *ᵥ e) i := by rw [hsum_all]
    have hq_norm : ∀ q : ℕ, ∑ i : Θ, g.gridOscVec r m ((q + 1) * p) i ≤
        α * (Fintype.card Θ : ℝ) * ((q : ℝ) + 1) * R_p ^ q := fun q ↦ by
      have hpt : ∀ i : Θ, g.gridOscVec r m ((q + 1) * p) i ≤ α * ((q : ℝ) + 1) * R_p ^ q :=
        fun i ↦ by
          have h1 := hq_ind q i
          have hsum_le : ∑ ℓ ∈ Finset.range (q + 1),
                (β ^ p) ^ (q - ℓ) * ((M ^ (p * ℓ)) *ᵥ e) i ≤
              ((q : ℝ) + 1) * R_p ^ q := by
            calc ∑ ℓ ∈ Finset.range (q + 1), (β ^ p) ^ (q - ℓ) * ((M ^ (p * ℓ)) *ᵥ e) i
                ≤ ∑ ℓ ∈ Finset.range (q + 1),
                    (β ^ p) ^ (q - ℓ) * matrixRowInfNorm ((M ^ p) ^ ℓ) :=
                  Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
                    (by rw [← pow_mul]; exact matrixRowInfNorm_mulVec_one_le _ i)
                    (pow_nonneg (pow_nonneg hβ_pos.le p) _)
              _ ≤ ∑ ℓ ∈ Finset.range (q + 1), (β ^ p) ^ (q - ℓ) * (matrixRowInfNorm (M ^ p)) ^ ℓ :=
                  Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
                    (matrixRowInfNorm_pow_le (M ^ p) ℓ) (pow_nonneg (pow_nonneg hβ_pos.le p) _)
              _ ≤ ∑ ℓ ∈ Finset.range (q + 1), R_p ^ (q - ℓ) * R_p ^ ℓ :=
                  Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul
                    (pow_le_pow_left₀ (pow_nonneg hβ_pos.le p) hβp_le _)
                    (pow_le_pow_left₀ (matrixRowInfNorm_nonneg _) hMp_le _)
                    (pow_nonneg (matrixRowInfNorm_nonneg _) ℓ) (pow_nonneg hRp_pos.le _)
              _ = ∑ _ℓ ∈ Finset.range (q + 1), R_p ^ q :=
                  Finset.sum_congr rfl fun ℓ hℓ ↦ by
                    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))]
              _ = ((q : ℝ) + 1) * R_p ^ q := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
          calc g.gridOscVec r m ((q + 1) * p) i
              ≤ α * ∑ ℓ ∈ Finset.range (q + 1),
                  (β ^ p) ^ (q - ℓ) * ((M ^ (p * ℓ)) *ᵥ e) i := h1
            _ ≤ α * (((q : ℝ) + 1) * R_p ^ q) := mul_le_mul_of_nonneg_left hsum_le hα_pos.le
            _ = α * ((q : ℝ) + 1) * R_p ^ q := by ring
      calc ∑ i : Θ, g.gridOscVec r m ((q + 1) * p) i
          ≤ ∑ _i : Θ, α * ((q : ℝ) + 1) * R_p ^ q := Finset.sum_le_sum fun i _ ↦ hpt i
        _ = α * (Fintype.card Θ : ℝ) * ((q : ℝ) + 1) * R_p ^ q := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    let K := 2 * α * (Fintype.card Θ : ℝ)
    have hK_pos : 0 < K := by positivity [Fintype.card_pos (α := Θ)]
    have h_all_n : ∀ n : ℕ, 1 ≤ n →
        (∑ i : Θ, g.gridOscVec r m n i) + 1 ≤ K * ((n / p : ℕ) + 1 : ℝ) * R_p ^ (n / p) := by
      intro n hn
      let q := n / p
      have hn_le : n ≤ (q + 1) * p := (Nat.lt_mul_div_succ n hp).le.trans (by rw [mul_comm])
      have hV_le : ∑ i : Θ, g.gridOscVec r m n i ≤
          α * (Fintype.card Θ : ℝ) * ((q : ℝ) + 1) * R_p ^ q :=
        (Finset.sum_le_sum fun i _ ↦ g.gridOscVec_mono_p r m hn_le i).trans (hq_norm q)
      have hge1 : 1 ≤ α * (Fintype.card Θ : ℝ) * ((q : ℝ) + 1) * R_p ^ q := by
        have h1 : (1 : ℝ) ≤ (Fintype.card Θ : ℝ) := by exact_mod_cast Fintype.card_pos (α := Θ)
        have h2 : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
        have h3 : (1 : ℝ) ≤ R_p ^ q := one_le_pow₀ hRp_gt1.le
        calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
          _ ≤ α * (Fintype.card Θ : ℝ) * ((q : ℝ) + 1) * R_p ^ q := by gcongr
      calc (∑ i : Θ, g.gridOscVec r m n i) + 1
          ≤ 2 * (α * (Fintype.card Θ : ℝ) * ((q : ℝ) + 1) * R_p ^ q) := by linarith
        _ = K * ((n / p : ℕ) + 1 : ℝ) * R_p ^ (n / p) := by dsimp [K, q]; ring
    rw [g.upperBoxDim_graph_basicSet_eq r m]
    have hlogRp : 0 < Real.log R_p := Real.log_pos hRp_gt1
    let L := Real.log R_p / ((p : ℝ) * Real.log T)
    have hL_nn : 0 ≤ L := div_nonneg hlogRp.le (mul_pos hp_pos hlogT).le
    have hterm_tend : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((Real.log K + Real.log (((n / p : ℕ) : ℝ) + 1) +
          ((n / p : ℕ) : ℝ) * Real.log R_p) / ((n : ℝ) * Real.log T)))
        atTop (𝓝 (ENNReal.ofReal L)) := by
      have hq_div_n : Tendsto (fun n : ℕ ↦ ((n / p : ℕ) : ℝ) / (n : ℝ))
          atTop (𝓝 (1 / (p : ℝ))) := by
        have hlo : ∀ᶠ n : ℕ in atTop,
            (1 : ℝ) / (p : ℝ) - 1 / (n : ℝ) ≤ ((n / p : ℕ) : ℝ) / (n : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega : 0 < n)
          have hdiv_lt : (n : ℝ) - (p : ℝ) < ((n / p : ℕ) : ℝ) * (p : ℝ) := by
            have h1 : n < (n / p) * p + p := Nat.lt_div_mul_add hp
            have h1' : (n : ℝ) < ((n / p : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) := by exact_mod_cast h1
            linarith
          have h1 : (n : ℝ) / (p : ℝ) - 1 < ((n / p : ℕ) : ℝ) := by
            have := (div_lt_iff₀ hp_pos).mpr hdiv_lt
            linarith [show ((n : ℝ) - (p : ℝ)) / (p : ℝ) = (n : ℝ) / (p : ℝ) - 1 by
              field_simp [hp_pos.ne']]
          have h2 := div_le_div_of_nonneg_right h1.le hn_pos.le
          have hrew : ((n : ℝ) / (p : ℝ) - 1) / (n : ℝ) = 1 / (p : ℝ) - 1 / (n : ℝ) := by
            field_simp [hp_pos.ne', hn_pos.ne']
          exact hrew ▸ h2
        have hhi : ∀ᶠ n : ℕ in atTop, ((n / p : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (p : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega : 0 < n)
          have h1 : ((n / p : ℕ) : ℝ) * (p : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self n p
          have h2 : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := (le_div_iff₀ hp_pos).mpr h1
          have h3 := div_le_div_of_nonneg_right h2 hn_pos.le
          have hrew : (n : ℝ) / (p : ℝ) / (n : ℝ) = 1 / (p : ℝ) := by
            field_simp [hp_pos.ne', hn_pos.ne']
          exact hrew ▸ h3
        have hlim_lo : Tendsto (fun n : ℕ ↦ 1 / (p : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / (p : ℝ))) := by
          have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ) / (p : ℝ))).sub h0
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlo hhi
      have hq1_le : ∀ n : ℕ, 1 ≤ n → ((n / p : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := fun n _ ↦ by
        have h1 : (n / p : ℕ) ≤ n := Nat.div_le_self n p
        exact_mod_cast Nat.succ_le_succ h1
      have hlog_q_tend : Tendsto (fun n : ℕ ↦
          Real.log (((n / p : ℕ) : ℝ) + 1) / ((n : ℝ) * Real.log T)) atTop (𝓝 0) := by
        have h0 : ∀ᶠ n : ℕ in atTop,
            0 ≤ Real.log (((n / p : ℕ) : ℝ) + 1) / ((n : ℝ) * Real.log T) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have h1 : 0 ≤ Real.log (((n / p : ℕ) : ℝ) + 1) :=
            Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n / p)])
          exact div_nonneg h1 (mul_pos (Nat.cast_pos.mpr (by omega : 0 < n)) hlogT).le
        have hhi : ∀ᶠ n : ℕ in atTop,
            Real.log (((n / p : ℕ) : ℝ) + 1) / ((n : ℝ) * Real.log T) ≤
              (Real.log ((n : ℝ) + 1) / (n : ℝ)) / Real.log T := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have h1 : Real.log (((n / p : ℕ) : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
            Real.log_le_log (by positivity) (hq1_le n hn)
          rw [div_div, mul_comm (n : ℝ) (Real.log T), mul_comm (Real.log T) (n : ℝ)]
          exact div_le_div_of_nonneg_right h1
            (mul_pos (Nat.cast_pos.mpr (by omega : 0 < n)) hlogT).le
        have hlog_n : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
          have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
            simpa only [pow_one, one_mul, add_zero] using h1
          have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          have h4 := h2.comp h3
          have h5 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
            have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
              filter_upwards [eventually_ge_atTop 1] with n hn
              have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega : 0 < n)
              field_simp [hn_pos.ne']
            have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
            exact (tendsto_congr' hev).mpr
              (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0)
          have h6 := h4.mul h5
          rw [zero_mul] at h6
          refine h6.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          simp only [Function.comp_def]
          field_simp [hn1]
        have hhi_tend : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1) / (n : ℝ)) / Real.log T)
            atTop (𝓝 0) := by
          simpa only [zero_div] using hlog_n.div_const (Real.log T)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_tend h0 hhi
      have hK_tend : Tendsto (fun n : ℕ ↦ Real.log K / ((n : ℝ) * Real.log T)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.atTop_mul_const hlogT tendsto_natCast_atTop_atTop)
      have hRp_tend : Tendsto (fun n : ℕ ↦
          (((n / p : ℕ) : ℝ) * Real.log R_p) / ((n : ℝ) * Real.log T)) atTop (𝓝 L) := by
        have h_eq : (fun n : ℕ ↦ (((n / p : ℕ) : ℝ) * Real.log R_p) / ((n : ℝ) * Real.log T)) =
            fun n : ℕ ↦ (((n / p : ℕ) : ℝ) / (n : ℝ)) * (Real.log R_p / Real.log T) := by
          ext n; ring
        rw [h_eq]
        exact (hq_div_n.mul_const (Real.log R_p / Real.log T)).trans_eq
          (congrArg 𝓝 (by dsimp [L]; ring))
      have hsum_tend : Tendsto (fun n : ℕ ↦
          (Real.log K + Real.log (((n / p : ℕ) : ℝ) + 1) +
            ((n / p : ℕ) : ℝ) * Real.log R_p) / ((n : ℝ) * Real.log T)) atTop (𝓝 L) := by
        have hadd : (fun n : ℕ ↦ (Real.log K + Real.log (((n / p : ℕ) : ℝ) + 1) +
              ((n / p : ℕ) : ℝ) * Real.log R_p) / ((n : ℝ) * Real.log T)) =
            fun n : ℕ ↦ Real.log K / ((n : ℝ) * Real.log T) +
              Real.log (((n / p : ℕ) : ℝ) + 1) / ((n : ℝ) * Real.log T) +
              (((n / p : ℕ) : ℝ) * Real.log R_p) / ((n : ℝ) * Real.log T) := by
          ext n; ring
        rw [hadd]
        simpa only [zero_add] using (hK_tend.add hlog_q_tend).add hRp_tend
      exact (ENNReal.continuous_ofReal.tendsto L).comp hsum_tend
    have hsup_le : limsup (fun n : ℕ ↦ ENNReal.ofReal
          (Real.log ((∑ i : Θ, g.gridOscVec r m n i) + 1) / ((n : ℝ) * Real.log T))) atTop ≤
        ENNReal.ofReal L := by
      have hev : ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal
              (Real.log ((∑ i : Θ, g.gridOscVec r m n i) + 1) / ((n : ℝ) * Real.log T)) ≤
            ENNReal.ofReal ((Real.log K + Real.log (((n / p : ℕ) : ℝ) + 1) +
              ((n / p : ℕ) : ℝ) * Real.log R_p) / ((n : ℝ) * Real.log T)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_
          (mul_pos (Nat.cast_pos.mpr (by omega : 0 < n)) hlogT).le)
        have hsum_pos : 0 < (∑ i : Θ, g.gridOscVec r m n i) + 1 := by
          have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ g.gridOscVec_nonneg r m n i
          linarith
        have h1 := Real.log_le_log hsum_pos (h_all_n n hn)
        have hq1_pos : (0 : ℝ) < ((n / p : ℕ) : ℝ) + 1 := by positivity
        rw [Real.log_mul (mul_pos hK_pos hq1_pos).ne' (pow_pos hRp_pos _).ne',
          Real.log_mul hK_pos.ne' hq1_pos.ne', Real.log_pow] at h1
        exact h1
      exact (limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)).trans_eq
        hterm_tend.limsup_eq
    calc (1 : ℝ≥0∞) + limsup (fun n : ℕ ↦ ENNReal.ofReal
            (Real.log ((∑ i : Θ, g.gridOscVec r m n i) + 1) / ((n : ℝ) * Real.log T))) atTop
        ≤ 1 + ENNReal.ofReal L := add_le_add le_rfl hsup_le
      _ = ENNReal.ofReal (1 + L) := by
          rw [← ENNReal.ofReal_one, ENNReal.ofReal_add zero_le_one hL_nn]
  let a : ℕ → ℝ := fun p ↦ (matrixRowInfNorm (M ^ p)) ^ (1 / (p : ℝ))
  have ha_tend : Tendsto a atTop (𝓝 (Matrix.perronRoot M)) :=
    tendsto_matrixRowInfNorm_pow_root hM
  have hmax_tend : Tendsto (fun p : ℕ ↦ max (a p) β) atTop (𝓝 (max (Matrix.perronRoot M) β)) :=
    ha_tend.max tendsto_const_nhds
  have hmax_pos : 0 < max (Matrix.perronRoot M) β := lt_of_lt_of_le hβ_pos (le_max_right _ _)
  have hlog_tend : Tendsto (fun p : ℕ ↦
      ENNReal.ofReal (1 + Real.log (max (a p) β) / Real.log T)) atTop
      (𝓝 (ENNReal.ofReal (1 + Real.log (max (Matrix.perronRoot M) β) / Real.log T))) := by
    have h1 := ((Real.continuousAt_log hmax_pos.ne').tendsto.comp hmax_tend).div_const (Real.log T)
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add h1)
  have h_ev : ∀ᶠ p in atTop,
      Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))) ≤
        ENNReal.ofReal (1 + Real.log (max (a p) β) / Real.log T) := by
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hRp_pos : 0 < max (matrixRowInfNorm (M ^ p)) (β ^ p) :=
      lt_of_lt_of_le (pow_pos hβ_pos p) (le_max_right _ _)
    have hrpow_eq : (max (matrixRowInfNorm (M ^ p)) (β ^ p)) ^ (1 / (p : ℝ)) = max (a p) β := by
      have h1 : (β ^ p) ^ (1 / (p : ℝ)) = β := by
        rw [one_div, Real.pow_rpow_inv_natCast hβ_pos.le (by omega : p ≠ 0)]
      rcases le_total (matrixRowInfNorm (M ^ p)) (β ^ p) with hle | hge
      · rw [max_eq_right hle, h1, max_eq_right]
        calc a p ≤ (β ^ p) ^ (1 / (p : ℝ)) :=
              Real.rpow_le_rpow (matrixRowInfNorm_nonneg _) hle (one_div_nonneg.mpr hp_pos.le)
          _ = β := h1
      · rw [max_eq_left hge, max_eq_left]
        calc β = (β ^ p) ^ (1 / (p : ℝ)) := h1.symm
          _ ≤ a p := Real.rpow_le_rpow (pow_nonneg hβ_pos.le p) hge (one_div_nonneg.mpr hp_pos.le)
    have hlog_eq : Real.log (max (matrixRowInfNorm (M ^ p)) (β ^ p)) / ((p : ℝ) * Real.log T) =
        Real.log (max (a p) β) / Real.log T := by
      rw [← hrpow_eq, Real.log_rpow hRp_pos]; field_simp [hp_pos.ne', hlogT.ne']
    simpa only [hlog_eq] using hstep_p p hp
  have hdim_lim : Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))) ≤
      ENNReal.ofReal (1 + Real.log (max (Matrix.perronRoot M) β) / Real.log T) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlog_tend h_ev
  refine hdim_lim.trans (ENNReal.ofReal_le_ofReal ?_)
  have hlogβ : 1 + Real.log β / Real.log T = g.upperLambda r 0 + ε := by
    dsimp [β]; rw [Real.log_rpow hTpos]; field_simp [hlogT.ne']; ring
  rcases le_total (Matrix.perronRoot M) β with hle | hge
  · rw [max_eq_right hle, hlogβ]; exact le_max_right _ _
  · rw [max_eq_left hge]; exact le_max_left _ _

/-- **Theorem `thm:box-dim-up-sc`, `eq:4.16`** (`L1478-L1572`):
$\overline{\dim}_B(\Gamma f|_{B_{r, 1}}) \le
\max\{1 + \log(\overline{\rho}_r) / \log(T_r), \overline{\lambda}_{r, 1}\}$. -/
theorem upperBoxDim_graph_basicSet_one_le (g : GenAffineRFIF) (r : Fin g.sccCount) :
    Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r 1)) ≤
      ENNReal.ofReal
        (max (1 + Real.log (g.upperRho r) / Real.log (g.period r)) (g.upperLambda r 0)) := by
  let T := g.period r
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity [g.period_pos r]
  have hT1 : (1 : ℝ) < (T : ℝ) := by
    exact_mod_cast lt_of_lt_of_le one_lt_two (g.two_le_period r)
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos hT1
  have hm_bd : ∀ m : ℕ, Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r 1)) ≤
      ENNReal.ofReal (max (1 + Real.log (Matrix.perronRoot (g.restrictedUpperMatrix r m)) /
          Real.log T) (g.upperLambda r 0)) := fun m ↦ by
    have hsplit : Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r 1)) ≤
        max (Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))))
          (ENNReal.ofReal (g.upperLambda r 0)) := by
      cases m with
      | zero => exact le_max_left _ _
      | succ k =>
        have hcov : g.basicSet r 1 =
            g.basicSet r (k + 2) ∪ (g.basicSet r 1 \ g.basicSet r (k + 2)) :=
          (union_sdiff_cancel (g.basicSet_antitone r (by omega : 1 ≤ k + 2))).symm
        rw [hcov, graph_union, Metric.upperBoxDim_union]
        exact sup_le_sup_left (g.upperBoxDim_graph_basicSet_one_sdiff_le r k) _
    have heps : ∀ ε : ℝ, 0 < ε →
        Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))) ≤
          ENNReal.ofReal (max (1 + Real.log (Matrix.perronRoot (g.restrictedUpperMatrix r m)) /
              Real.log T) (g.upperLambda r 0 + ε)) := fun ε hε ↦
      g.upperBoxDim_graph_basicSet_le_perronRoot_eps r m hε
    have hlim_eps :
        Tendsto (fun n : ℕ ↦ ENNReal.ofReal
            (max (1 + Real.log (Matrix.perronRoot (g.restrictedUpperMatrix r m)) / Real.log T)
              (g.upperLambda r 0 + (1 / ((n : ℝ) + 1))))) atTop
          (𝓝 (ENNReal.ofReal
            (max (1 + Real.log (Matrix.perronRoot (g.restrictedUpperMatrix r m)) / Real.log T)
              (g.upperLambda r 0)))) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ g.upperLambda r 0 + (1 : ℝ) / ((n : ℝ) + 1)) atTop
          (𝓝 (g.upperLambda r 0)) := by
        simpa only [add_zero] using tendsto_const_nhds.add h0
      exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.max h1)
    have hm1 : Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r (m + 1))) ≤
        ENNReal.ofReal (max (1 + Real.log (Matrix.perronRoot (g.restrictedUpperMatrix r m)) /
            Real.log T) (g.upperLambda r 0)) :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_eps (fun n ↦ heps _ (by positivity))
    refine hsplit.trans (max_le hm1 (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  rcases eq_or_lt_of_le (g.upperRho_nonneg r) with hrho0 | hrho_pos
  · have htend := g.tendsto_perronRoot_restrictedUpperMatrix r
    rw [← hrho0] at htend
    obtain ⟨m, hm1⟩ := ((tendsto_order.1 htend).2 1 zero_lt_one).exists
    have hlog_le0 : Real.log (Matrix.perronRoot (g.restrictedUpperMatrix r m)) ≤ 0 :=
      Real.log_nonpos (Matrix.perronRoot_nonneg _) hm1.le
    have h1_le : 1 + Real.log (Matrix.perronRoot (g.restrictedUpperMatrix r m)) / Real.log T ≤
        g.upperLambda r 0 := by
      have hdiv : Real.log (Matrix.perronRoot (g.restrictedUpperMatrix r m)) / Real.log T ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hlog_le0 hlogT.le
      linarith [g.one_le_upperLambda r 0]
    have hmax_eq : max (1 + Real.log (Matrix.perronRoot (g.restrictedUpperMatrix r m)) /
          Real.log T) (g.upperLambda r 0) = g.upperLambda r 0 := max_eq_right h1_le
    have htarget : max (1 + Real.log (g.upperRho r) / Real.log T) (g.upperLambda r 0) =
        g.upperLambda r 0 := by
      rw [← hrho0, Real.log_zero, zero_div, add_zero]
      exact max_eq_right (g.one_le_upperLambda r 0)
    exact (hm_bd m).trans (by rw [hmax_eq, htarget])
  · have htend := g.tendsto_perronRoot_restrictedUpperMatrix r
    have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal
          (max (1 + Real.log (Matrix.perronRoot (g.restrictedUpperMatrix r m)) / Real.log T)
            (g.upperLambda r 0))) atTop
        (𝓝 (ENNReal.ofReal (max (1 + Real.log (g.upperRho r) / Real.log T)
          (g.upperLambda r 0)))) := by
      have h1 := ((Real.continuousAt_log hrho_pos.ne').tendsto.comp htend).div_const (Real.log T)
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_const_nhds.add h1).max tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hm_bd

end UpperBoxDimProof

end GenAffineRFIF

end Papers.arxiv_2510_02754
