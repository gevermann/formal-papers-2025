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

public import Papers.arxiv_2510_02754.BoxDimLower

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Topology.UniformSpace.Compact

/-!
# Main Box Dimension Theorems for Generalized Affine RFIFs

Formalizes Section 5.4 (`L1692-L1795`) and Section 2.3 (`L455-L473`) of `RFIF-JLLR-1002.tex`:
the position function $P(i)$, the general upper box dimension bound (`thm:box-up-final` /
`thm:Main-Results-x1`(1)), the SCC exactness indices $k_r^*$ and $d_r^*$, Lemma `lem:6.1`, and the
exact box dimension formula `thm:Main-Results-x1`(2) (in both sharp nonvanishing and literal
positivity forms).

## Main declarations

- `Papers.arxiv_2510_02754.sameSCC`, `Papers.arxiv_2510_02754.upstreamNonSCC`,
  `Papers.arxiv_2510_02754.position`
- `Papers.arxiv_2510_02754.GenAffineRFIF.globalUpperDim`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.upperBoxDim_graph_le_globalUpperDim` (`thm:box-up-final`)
- `Papers.arxiv_2510_02754.GenAffineRFIF.kStar`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.drStar`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.boxDim_graph_basicSet_one_bounds_of_ne_zero` (`lem:6.1`)
- `Papers.arxiv_2510_02754.GenAffineRFIF.thm_main_upper`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.thm_main_exact_of_ne_zero`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.thm_main_exact_of_pos` (`thm:Main-Results-x1`)

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 2.3 (`L455-L473`, `eq:def-drstar`, `thm:Main-Results-x1`)
  - Section 5.4 (`L1692-L1795`, `thm:box-up-final`, `lem:6.1`, proof of `thm:Main-Results-x1`)
-/

public section

namespace Papers.arxiv_2510_02754

open Filter Metric Set
open scoped ENNReal NNReal Topology

section PositionAndGlobalUpper

/-- Two vertices $i, j \in \mathrm{Fin}\, N$ satisfy `sameSCC d i j` ($i \sim j$) iff they belong to
a common strongly connected component $\Lambda_r$. -/
def sameSCC (d : RFIFData) (i j : Fin d.N) : Prop :=
  ∃ r : Fin d.sccCount, i ∈ d.scc r ∧ j ∈ d.scc r

/-- Definitional unfolding of `sameSCC`. -/
lemma sameSCC_def (d : RFIFData) (i j : Fin d.N) :
    sameSCC d i j = ∃ r : Fin d.sccCount, i ∈ d.scc r ∧ j ∈ d.scc r := by
  rfl

/-- Symmetry of `sameSCC`. -/
theorem sameSCC_symm {d : RFIFData} {i j : Fin d.N} (h : sameSCC d i j) : sameSCC d j i :=
  let ⟨r, hi, hj⟩ := h; ⟨r, hj, hi⟩

/-- Transitivity of `sameSCC`. -/
theorem sameSCC_trans {d : RFIFData} {i j k : Fin d.N}
    (hij : sameSCC d i j) (hjk : sameSCC d j k) : sameSCC d i k := by
  rcases hij with ⟨r₁, hi, hj₁⟩
  rcases hjk with ⟨r₂, hj₂, hk⟩
  by_cases hrr : r₁ = r₂
  · subst hrr; exact ⟨r₁, hi, hk⟩
  · exfalso
    exact (Finset.disjoint_left.mp (d.disjoint_scc hrr)) hj₁ hj₂

/-- Upstream non-equivalent vertices $\mathcal{A}(i) = \{j : j \not\sim i \text{ and }
\mathrm{HasPathIn}\, d\, \mathrm{univ}\, j\, i\}$ (`L1695`). -/
noncomputable def upstreamNonSCC (d : RFIFData) (i : Fin d.N) : Finset (Fin d.N) := by
  classical
  exact Finset.univ.filter fun j ↦ ¬ sameSCC d j i ∧ HasPathIn d Set.univ j i

/-- Membership characterization for `upstreamNonSCC`. -/
@[simp]
theorem mem_upstreamNonSCC_iff (d : RFIFData) (i j : Fin d.N) :
    j ∈ upstreamNonSCC d i ↔ ¬ sameSCC d j i ∧ HasPathIn d Set.univ j i := by
  classical
  simp [upstreamNonSCC]

private lemma sameSCC_self_of_hasPathIn_self {d : RFIFData} {j : Fin d.N}
    (hjj : HasPathIn d Set.univ j j) : sameSCC d j j := by
  obtain ⟨r, hr⟩ := d.exists_scc_eq_of_isSCC (isSCC_mutualClass hjj)
  have hjV : j ∈ {u : Fin d.N | HasPathIn d Set.univ j u ∧ HasPathIn d Set.univ u j} := ⟨hjj, hjj⟩
  rw [← hr, Finset.mem_coe] at hjV
  exact ⟨r, hjV, hjV⟩

private lemma upstreamNonSCC_ssubset {d : RFIFData} {i j : Fin d.N}
    (hj : j ∈ upstreamNonSCC d i) : upstreamNonSCC d j ⊂ upstreamNonSCC d i := by
  rw [mem_upstreamNonSCC_iff] at hj
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
  · rw [mem_upstreamNonSCC_iff] at hk ⊢
    refine ⟨fun hki ↦ ?_, hk.2.trans hj.2⟩
    rcases hki with ⟨r, hk_scc, hi_scc⟩
    have hscc := d.isSCC_scc r
    rw [isSCC_def, isStronglyConnectedSet_def] at hscc
    have hii : HasPathIn d Set.univ i i :=
      (hscc.1.2 i hi_scc i hi_scc).mono (Set.subset_univ _)
    have hik : HasPathIn d Set.univ i k :=
      (hscc.1.2 k hk_scc i hi_scc).mono (Set.subset_univ _)
    have hij : HasPathIn d Set.univ i j := hik.trans hk.2
    have hV_eq := (isSCC_mutualClass hii).eq_of_mem (d.isSCC_scc r) ⟨hii, hii⟩ hi_scc
    have hj_scc : j ∈ d.scc r := by
      rw [← Finset.mem_coe, ← hV_eq]
      exact ⟨hij, hj.2⟩
    exact hj.1 ⟨r, hj_scc, hi_scc⟩
  · have hj_mem : j ∈ upstreamNonSCC d j := heq ▸ (mem_upstreamNonSCC_iff d i j).mpr hj
    rw [mem_upstreamNonSCC_iff] at hj_mem
    exact hj_mem.1 (sameSCC_self_of_hasPathIn_self hj_mem.2)

/-- Recursive topological position $P(i)$ (`L1696`): $1$ if $\mathcal{A}(i) = \emptyset$, and
$1 + \max_{j \in \mathcal{A}(i)} P(j)$ otherwise. -/
noncomputable def position (d : RFIFData) (i : Fin d.N) : ℕ :=
  if hne : (upstreamNonSCC d i).Nonempty then
    1 + ((upstreamNonSCC d i).attach.sup' (Finset.attach_nonempty_iff.mpr hne) fun j ↦
      have _hcard_lt : (upstreamNonSCC d j.1).card < (upstreamNonSCC d i).card :=
        Finset.card_lt_card (upstreamNonSCC_ssubset j.2)
      position d j.1)
  else 1
termination_by (upstreamNonSCC d i).card

private lemma position_eq_ite (d : RFIFData) (i : Fin d.N) :
    position d i =
      if hne : (upstreamNonSCC d i).Nonempty then
        1 + (upstreamNonSCC d i).sup' hne (fun j ↦ position d j)
      else 1 := by
  conv_lhs => rw [position]
  split_ifs with hne
  · congr 1
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' (fun k ↦ position d k) j.2
    · refine Finset.sup'_le hne _ fun j hj ↦ ?_
      exact Finset.le_sup' (fun k : {x // x ∈ upstreamNonSCC d i} ↦ position d k.1)
        (Finset.mem_attach _ ⟨j, hj⟩)
  · rfl

/-- Positivity bound `1 ≤ position d i`. -/
theorem one_le_position (d : RFIFData) (i : Fin d.N) : 1 ≤ position d i := by
  rw [position_eq_ite]; split_ifs <;> omega

/-- Strict descent along `upstreamNonSCC`: if $j \in \mathcal{A}(i)$, then $P(j) < P(i)$. -/
theorem position_lt_of_mem_upstreamNonSCC {d : RFIFData} {i j : Fin d.N}
    (hj : j ∈ upstreamNonSCC d i) : position d j < position d i := by
  rw [position_eq_ite d i]
  split_ifs with hne
  · have hle := Finset.le_sup' (fun k ↦ position d k) hj
    omega
  · exact absurd ⟨j, hj⟩ hne

/-- Vertices in the same SCC have equal position (`L1697`). -/
theorem position_eq_of_sameSCC {d : RFIFData} {i j : Fin d.N} (h : sameSCC d i j) :
    position d i = position d j := by
  have heq : upstreamNonSCC d i = upstreamNonSCC d j := by
    rcases h with ⟨r, hi, hj⟩
    have hscc := d.isSCC_scc r
    rw [isSCC_def, isStronglyConnectedSet_def] at hscc
    have hij : HasPathIn d Set.univ i j :=
      (hscc.1.2 j hj i hi).mono (Set.subset_univ _)
    have hji : HasPathIn d Set.univ j i :=
      (hscc.1.2 i hi j hj).mono (Set.subset_univ _)
    ext u
    simp only [mem_upstreamNonSCC_iff]
    exact ⟨fun ⟨hnot, hui⟩ ↦ ⟨fun huj ↦ hnot (sameSCC_trans huj ⟨r, hj, hi⟩), hui.trans hij⟩,
      fun ⟨hnot, huj⟩ ↦ ⟨fun hui ↦ hnot (sameSCC_trans hui ⟨r, hi, hj⟩), huj.trans hji⟩⟩
  rw [position_eq_ite d i, position_eq_ite d j, heq]

private lemma position_eq_one_iff (d : RFIFData) (i : Fin d.N) :
    position d i = 1 ↔ upstreamNonSCC d i = ∅ := by
  rw [position_eq_ite]
  split_ifs with hne
  · constructor
    · intro h1
      have ⟨j, hj⟩ := hne
      have hpos := one_le_position d j
      have hsup : 1 ≤ (upstreamNonSCC d i).sup' hne (fun k ↦ position d k) :=
        hpos.trans (Finset.le_sup' (fun k ↦ position d k) hj)
      omega
    · intro he; exact absurd he hne.ne_empty
  · exact ⟨fun _ ↦ Finset.not_nonempty_iff_eq_empty.mp hne, fun _ ↦ rfl⟩

private lemma exists_scc_of_position_eq_one {d : RFIFData} {i : Fin d.N}
    (h1 : position d i = 1) :
    ∃ r : Fin d.sccCount, i ∈ d.scc r ∧
      ∀ n ∈ d.scc r, ∀ j : Fin d.N, d.subinterval j ⊆ d.domainInterval n → j ∈ d.scc r := by
  classical
  have hemp : upstreamNonSCC d i = ∅ := (position_eq_one_iff d i).mp h1
  obtain ⟨j₀, hj₀⟩ := exists_subinterval_subset_domainInterval d i
  have hp_j0 : HasPathIn d Set.univ j₀ i :=
    HasPathIn.single (Set.mem_univ j₀) (Set.mem_univ i) ((rfifDigraph_adj d j₀ i).mpr hj₀)
  have hnot_mem : j₀ ∉ upstreamNonSCC d i := by rw [hemp]; exact Finset.notMem_empty j₀
  rw [mem_upstreamNonSCC_iff, not_and] at hnot_mem
  have hsame : sameSCC d j₀ i := by by_contra hnot; exact hnot_mem hnot hp_j0
  rcases hsame with ⟨r, _, hi_scc⟩
  refine ⟨r, hi_scc, fun n hn j hj_sub ↦ ?_⟩
  have hscc := d.isSCC_scc r
  rw [isSCC_def, isStronglyConnectedSet_def] at hscc
  have hni : HasPathIn d Set.univ n i :=
    (hscc.1.2 i hi_scc n hn).mono (Set.subset_univ _)
  have hp_ji : HasPathIn d Set.univ j i :=
    (HasPathIn.single (Set.mem_univ j) (Set.mem_univ n)
      ((rfifDigraph_adj d j n).mpr hj_sub)).trans hni
  have hj_not : j ∉ upstreamNonSCC d i := by rw [hemp]; exact Finset.notMem_empty j
  rw [mem_upstreamNonSCC_iff, not_and] at hj_not
  have hsame_j : sameSCC d j i := by by_contra hnot; exact hj_not hnot hp_ji
  rcases hsame_j with ⟨r', hj_r', hi_r'⟩
  by_cases hrr : r = r'
  · subst hrr; exact hj_r'
  · exfalso; exact (Finset.disjoint_left.mp (d.disjoint_scc hrr)) hi_scc hi_r'

private lemma mem_domainInterval_exists_subinterval (g : GenAffineRFIF) (n : Fin g.N) {x : ℝ}
    (hx : x ∈ g.domainInterval n) :
    ∃ j : Fin g.N, g.subinterval j ⊆ g.domainInterval n ∧ x ∈ g.subinterval j := by
  rw [RFIFData.mem_domainInterval_iff, g.x_eq_add_mul_stepLen (g.l n),
    g.x_eq_add_mul_stepLen (g.r n)] at hx
  have hstep := g.stepLen_pos
  have hlt_lr : (g.l n).1 < (g.r n).1 := g.hlr n
  let k := min ⌊(x - g.x 0) / g.stepLen⌋₊ ((g.r n).1 - 1)
  have hk_ge : (g.l n).1 ≤ k := by
    have h1 : ((g.l n).1 : ℝ) ≤ (x - g.x 0) / g.stepLen := by
      rw [le_div_iff₀ hstep]; linarith [hx.1]
    exact le_min (Nat.le_floor h1) (by omega)
  have hk_lt : k < (g.r n).1 := by have : k ≤ (g.r n).1 - 1 := min_le_right _ _; omega
  have hkN : k < g.N := lt_of_lt_of_le hk_lt (Nat.le_of_lt_succ (g.r n).isLt)
  let j : Fin g.N := ⟨k, hkN⟩
  have hj_sub_D : g.subinterval j ⊆ g.domainInterval n := by
    intro y hy
    rw [RFIFData.mem_subinterval_iff, g.x_eq_add_mul_stepLen j.castSucc,
      g.x_eq_add_mul_stepLen j.succ, Fin.val_castSucc, Fin.val_succ] at hy
    rw [RFIFData.mem_domainInterval_iff, g.x_eq_add_mul_stepLen (g.l n),
      g.x_eq_add_mul_stepLen (g.r n)]
    have hj_val : (j.1 : ℝ) = k := rfl
    rw [hj_val, Nat.cast_add, Nat.cast_one] at hy
    have h1 : ((g.l n).1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have h2 : (k : ℝ) + 1 ≤ ((g.r n).1 : ℝ) := by exact_mod_cast hk_lt
    exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  have hx_sub_j : x ∈ g.subinterval j := by
    rw [RFIFData.mem_subinterval_iff, g.x_eq_add_mul_stepLen j.castSucc,
      g.x_eq_add_mul_stepLen j.succ, Fin.val_castSucc, Fin.val_succ]
    have hj_val : (j.1 : ℝ) = k := rfl
    rw [Nat.cast_add, Nat.cast_one, hj_val]
    have hnn : 0 ≤ (x - g.x 0) / g.stepLen := by
      refine div_nonneg ?_ hstep.le
      have h0 : 0 ≤ ((g.l n).1 : ℝ) * g.stepLen := mul_nonneg (Nat.cast_nonneg _) hstep.le
      linarith [hx.1, h0]
    rcases le_or_gt ((g.r n).1 - 1) ⌊(x - g.x 0) / g.stepLen⌋₊ with hge | hlt
    · have hk_eq : k = (g.r n).1 - 1 := min_eq_right hge
      have hfl : (((g.r n).1 - 1 : ℕ) : ℝ) ≤ (x - g.x 0) / g.stepLen :=
        le_trans (by exact_mod_cast hge) (Nat.floor_le hnn)
      have hlo := (le_div_iff₀ hstep).mp hfl
      have hge1 : 1 ≤ (g.r n).1 := by omega
      have hcast : (((g.r n).1 - 1 : ℕ) : ℝ) = ((g.r n).1 : ℝ) - 1 := by
        rw [Nat.cast_sub hge1, Nat.cast_one]
      rw [hcast] at hlo
      have hk1 : (k : ℝ) = ((g.r n).1 : ℝ) - 1 := by rw [hk_eq, hcast]
      rw [hk1]
      exact ⟨by linarith, by linarith [hx.2]⟩
    · have hk_eq : k = ⌊(x - g.x 0) / g.stepLen⌋₊ := min_eq_left hlt.le
      rw [hk_eq]
      exact ⟨by nlinarith [(le_div_iff₀ hstep).mp (Nat.floor_le hnn)],
        by nlinarith [(div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one ((x - g.x 0) / g.stepLen))]⟩
  exact ⟨j, hj_sub_D, hx_sub_j⟩

private lemma upperBoxDim_biUnion_finset {α : Type*} (S : Finset α) (gSet : α → Set (ℝ × ℝ)) :
    Metric.upperBoxDim (⋃ x ∈ S, gSet x) ≤ S.sup fun x ↦ Metric.upperBoxDim (gSet x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Metric.upperBoxDim_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Metric.upperBoxDim_union, Finset.sup_insert]
    exact sup_le_sup_left ih _

private lemma upperBoxDim_graph_total_le_of_basicSet (g : GenAffineRFIF) {D : ℝ} (hD : 1 ≤ D)
    (hbasic : ∀ r : Fin g.sccCount,
      Metric.upperBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r 1)) ≤
        ENNReal.ofReal (max D (g.upperLambda r 0))) :
    Metric.upperBoxDim (graph g.toRFIFData.rfifFun g.totalInterval) ≤ ENNReal.ofReal D := by
  classical
  let f := g.toRFIFData.rfifFun
  have hpos_ind : ∀ (ℓ : ℕ) (i : Fin g.N), position g.toRFIFData i ≤ ℓ →
      Metric.upperBoxDim (graph f (g.subinterval i)) ≤ ENNReal.ofReal D := fun ℓ ↦ by
    induction ℓ with
    | zero => intro i hi; exfalso; have := one_le_position g.toRFIFData i; omega
    | succ ℓ ih =>
      intro i hi
      rcases lt_or_eq_of_le hi with hlt | heq
      · exact ih i (Nat.lt_succ_iff.mp hlt)
      · by_cases hscc : ∃ r : Fin g.sccCount, i ∈ g.toRFIFData.scc r
        · obtain ⟨r, hr⟩ := hscc
          have hI_sub : g.subinterval i ⊆ g.basicSet r 1 := by
            rw [g.basicSet_one r]; exact subset_biUnion_of_mem hr
          have hI_le : Metric.upperBoxDim (graph f (g.subinterval i)) ≤
              ENNReal.ofReal (max D (g.upperLambda r 0)) :=
            (Metric.upperBoxDim_mono (graph_mono f hI_sub)).trans (hbasic r)
          have hlam_le : g.upperLambda r 0 ≤ D := by
            rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
            · obtain ⟨r', hi_r', hclosed⟩ := exists_scc_of_position_eq_one heq
              have hrr' : r = r' := by
                by_contra hne
                exact (Finset.disjoint_left.mp (g.toRFIFData.disjoint_scc hne)) hr hi_r'
              subst hrr'
              have hB_eq : g.basicSet r 0 = g.basicSet r 1 := by
                refine Subset.antisymm (fun x hx ↦ ?_) (g.basicSet_one_subset_zero r)
                rw [g.basicSet_zero r] at hx
                obtain ⟨n, hn, hxD⟩ := mem_iUnion₂.mp hx
                obtain ⟨j, hj_sub, hxj⟩ := mem_domainInterval_exists_subinterval g n hxD
                rw [g.basicSet_one r]
                exact mem_iUnion₂.mpr ⟨j, hclosed n hn j hj_sub, hxj⟩
              rw [g.upperLambda_zero_eq_one_of_basicSet_eq r hB_eq]
              exact hD
            · refine g.upperLambda_zero_le_of_forall r hD fun j hj0 hj1 ↦ ?_
              have hj_not_scc : j ∉ g.toRFIFData.scc r := fun hm ↦ hj1 (by
                rw [g.basicSet_one r]; exact subset_biUnion_of_mem hm)
              let mid := (g.x j.castSucc + g.x j.succ) / 2
              have hlt_j := g.x_castSucc_lt_succ j
              have hmid_B0 : mid ∈ g.basicSet r 0 := hj0 (by
                rw [RFIFData.mem_subinterval_iff]; dsimp [mid]; exact ⟨by linarith, by linarith⟩)
              rw [g.basicSet_zero r] at hmid_B0
              obtain ⟨n, hn_scc, hmid_D⟩ := mem_iUnion₂.mp hmid_B0
              rw [RFIFData.mem_domainInterval_iff] at hmid_D
              have hlt_x : g.x j.castSucc < mid ∧ mid < g.x j.succ := by
                dsimp [mid]; exact ⟨by linarith, by linarith⟩
              have h_l : (g.l n).1 ≤ j.1 := by
                by_contra hlt_l
                have hle : j.succ ≤ g.l n :=
                  Fin.le_def.mpr (by simpa [Fin.val_succ] using lt_of_not_ge hlt_l)
                linarith [g.hx.monotone hle, hlt_x.2, hmid_D.1]
              have h_r : j.1 + 1 ≤ (g.r n).1 := by
                by_contra hlt_r
                have hle : g.r n ≤ j.castSucc :=
                  Fin.le_def.mpr (by simpa [Fin.val_castSucc] using lt_of_not_ge hlt_r)
                linarith [g.hx.monotone hle, hlt_x.1, hmid_D.2]
              have hjD : g.subinterval j ⊆ g.domainInterval n := fun y hy ↦ by
                rw [RFIFData.mem_subinterval_iff] at hy
                rw [RFIFData.mem_domainInterval_iff]
                exact ⟨(g.hx.monotone (Fin.le_def.mpr h_l)).trans hy.1,
                  hy.2.trans (g.hx.monotone (Fin.le_def.mpr h_r))⟩
              have hscc_r := g.toRFIFData.isSCC_scc r
              rw [isSCC_def, isStronglyConnectedSet_def] at hscc_r
              have hni : HasPathIn g.toRFIFData Set.univ n i :=
                (hscc_r.1.2 i hr n hn_scc).mono (Set.subset_univ _)
              have hji : HasPathIn g.toRFIFData Set.univ j i :=
                (HasPathIn.single (Set.mem_univ j) (Set.mem_univ n)
                  ((rfifDigraph_adj g.toRFIFData j n).mpr hjD)).trans hni
              have hnot_same : ¬ sameSCC g.toRFIFData j i := by
                rintro ⟨r', hj_r', hi_r'⟩
                by_cases hrr : r = r'
                · subst hrr; exact hj_not_scc hj_r'
                · exact (Finset.disjoint_left.mp (g.toRFIFData.disjoint_scc hrr)) hr hi_r'
              have hj_up : j ∈ upstreamNonSCC g.toRFIFData i :=
                (mem_upstreamNonSCC_iff g.toRFIFData i j).mpr ⟨hnot_same, hji⟩
              have hj_pos : position g.toRFIFData j ≤ ℓ := by
                have := position_lt_of_mem_upstreamNonSCC hj_up; omega
              exact ih j hj_pos
          rwa [max_eq_left hlam_le] at hI_le
        · let S_i : Finset (Fin g.N) :=
            Finset.univ.filter fun j ↦ g.subinterval j ⊆ g.domainInterval i
          have hD_cov : g.domainInterval i ⊆ ⋃ j ∈ S_i, g.subinterval j := fun x hx ↦ by
            obtain ⟨j, hj_sub, hxj⟩ := mem_domainInterval_exists_subinterval g i hx
            exact mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_sub⟩, hxj⟩
          have hD_dim : Metric.upperBoxDim (graph f (g.domainInterval i)) ≤ ENNReal.ofReal D := by
            calc Metric.upperBoxDim (graph f (g.domainInterval i))
                ≤ Metric.upperBoxDim (⋃ j ∈ S_i, graph f (g.subinterval j)) :=
                  Metric.upperBoxDim_mono fun ⟨x, y⟩ ⟨hxD, hy⟩ ↦ by
                    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hD_cov hxD)
                    exact mem_iUnion₂.mpr ⟨j, hj, hxj, hy⟩
              _ ≤ S_i.sup fun j ↦ Metric.upperBoxDim (graph f (g.subinterval j)) :=
                  upperBoxDim_biUnion_finset S_i _
              _ ≤ ENNReal.ofReal D := Finset.sup_le fun j hj ↦ by
                  have hj_sub := (Finset.mem_filter.mp hj).2
                  have hji : HasPathIn g.toRFIFData Set.univ j i :=
                    HasPathIn.single (Set.mem_univ j) (Set.mem_univ i)
                      ((rfifDigraph_adj g.toRFIFData j i).mpr hj_sub)
                  have hnot_same : ¬ sameSCC g.toRFIFData j i := fun ⟨r, _, hi_r⟩ ↦ hscc ⟨r, hi_r⟩
                  have hj_up : j ∈ upstreamNonSCC g.toRFIFData i :=
                    (mem_upstreamNonSCC_iff g.toRFIFData i j).mpr ⟨hnot_same, hji⟩
                  have hj_pos : position g.toRFIFData j ≤ ℓ := by
                    have := position_lt_of_mem_upstreamNonSCC hj_up; omega
                  exact ih j hj_pos
          have hL_dim := g.upperBoxDim_graph_image_L_le i (g.toRFIFData.x_l_lt_r i) Subset.rfl
          rw [(g.hL_bij i).image_eq] at hL_dim
          rw [← RFIFData.subinterval_def, ← RFIFData.domainInterval_def] at hL_dim
          exact hL_dim.trans hD_dim
  have htot_eq : graph f g.totalInterval = ⋃ i ∈ Finset.univ, graph f (g.subinterval i) := by
    rw [← g.toRFIFData.iUnion_subinterval_eq_total, graph_iUnion]
    ext p; simp
  rw [htot_eq]
  refine (upperBoxDim_biUnion_finset Finset.univ _).trans (Finset.sup_le fun i _ ↦ ?_)
  exact hpos_ind (position g.toRFIFData i) i le_rfl

namespace GenAffineRFIF

/-- Global upper dimension bound
$d^* := 1 + \max\{0, \log(\overline{\rho}_1)/\log(T_1), \dots, \log(\overline{\rho}_m)/\log(T_m)\}$
(`L1707`). -/
noncomputable def globalUpperDim (g : GenAffineRFIF) : ℝ :=
  1 + max (0 : ℝ) (Finset.univ.sup' Finset.univ_nonempty fun r : Fin g.sccCount ↦
    Real.log (g.upperRho r) / Real.log (g.period r))

/-- Definitional unfolding of `globalUpperDim`. -/
lemma globalUpperDim_def (g : GenAffineRFIF) :
    g.globalUpperDim =
      1 + max (0 : ℝ) (Finset.univ.sup' Finset.univ_nonempty fun r : Fin g.sccCount ↦
        Real.log (g.upperRho r) / Real.log (g.period r)) := by
  rfl

/-- Lower bound `1 ≤ g.globalUpperDim`. -/
theorem one_le_globalUpperDim (g : GenAffineRFIF) : 1 ≤ g.globalUpperDim := by
  rw [globalUpperDim_def]; linarith [le_max_left (0 : ℝ)
    (Finset.univ.sup' Finset.univ_nonempty fun r : Fin g.sccCount ↦
      Real.log (g.upperRho r) / Real.log (g.period r))]

/-- **Theorem `thm:box-up-final`** (`L1699-L1704`):
$\overline{\dim}_B \Gamma f \le
1 + \max\{0, \log(\overline{\rho}_r) / \log(T_r) : 1 \le r \le m\}$. -/
theorem upperBoxDim_graph_le_globalUpperDim (g : GenAffineRFIF) :
    Metric.upperBoxDim (graph g.toRFIFData.rfifFun g.totalInterval) ≤
      ENNReal.ofReal g.globalUpperDim := by
  refine upperBoxDim_graph_total_le_of_basicSet g g.one_le_globalUpperDim fun r ↦ ?_
  have hle : 1 + Real.log (g.upperRho r) / Real.log (g.period r) ≤ g.globalUpperDim := by
    rw [globalUpperDim_def]
    exact add_le_add le_rfl ((Finset.le_sup' (fun r' : Fin g.sccCount ↦
      Real.log (g.upperRho r') / Real.log (g.period r')) (Finset.mem_univ r)).trans
        (le_max_right _ _))
  exact (g.upperBoxDim_graph_basicSet_one_le r).trans
    (ENNReal.ofReal_le_ofReal (max_le_max hle le_rfl))

end GenAffineRFIF

end PositionAndGlobalUpper

section MainExactTheorems

namespace GenAffineRFIF

/-- Minimal `0`-indexed level `m : ℕ` (paper level $k_r^* = m + 1 \ge 1$, `L455`) such that
$S_n \ne 0$ on $D_n \cap B_{r, m+1}$ for all $n \in \Lambda_r$. -/
noncomputable def kStar (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, g.S n x ≠ 0) : ℕ := by
  classical
  exact Nat.find (show ∃ k : ℕ, ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.basicSet r (k + 1), g.S n x ≠ 0 from by
    obtain ⟨k₁, hk₁⟩ := g.exists_level_compact_ne_zero r hS
    exact ⟨k₁, hk₁ (k₁ + 1) (by omega)⟩)

/-- Defining nonvanishing property at `g.kStar r hS`: $S_n(x) \ne 0$ on $D_n \cap B_{r, k_r^*}$ for
all $n \in \Lambda_r$. -/
theorem kStar_spec (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, g.S n x ≠ 0) :
    ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.basicSet r (g.kStar r hS + 1), g.S n x ≠ 0 := by
  classical
  exact Nat.find_spec (show ∃ k : ℕ, ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.basicSet r (k + 1), g.S n x ≠ 0 from by
    obtain ⟨k₁, hk₁⟩ := g.exists_level_compact_ne_zero r hS
    exact ⟨k₁, hk₁ (k₁ + 1) (by omega)⟩)

/-- Local exact box dimension $d_r^*$ (`eq:def-drstar`, `L456-L461`) on the $r$-th SCC:
$1 + \log(\overline{\rho}_r) / \log(T_r)$ if $\mathrm{Var}(f, E) = \infty$ for some
$E \in \mathcal{B}_{r, k_r^*}$, and $1$ otherwise. -/
noncomputable def drStar (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, g.S n x ≠ 0) : ℝ := by
  classical
  exact if ∃ E ∈ g.basicIntervalSet r (g.kStar r hS + 1),
      eVariationOn g.toRFIFData.rfifFun E = ⊤ then
    1 + Real.log (g.upperRho r) / Real.log (g.period r)
  else 1

/-- Definitional unfolding of `drStar`. -/
lemma drStar_def (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, g.S n x ≠ 0) :
    g.drStar r hS = by
      classical
      exact if ∃ E ∈ g.basicIntervalSet r (g.kStar r hS + 1),
          eVariationOn g.toRFIFData.rfifFun E = ⊤ then
        1 + Real.log (g.upperRho r) / Real.log (g.period r)
      else 1 := by
  rfl

private lemma upperBoxDim_graph_Icc_le_one_of_bv {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hh : ContinuousOn h (Icc a b)) (hbv : eVariationOn h (Icc a b) ≠ ⊤) :
    Metric.upperBoxDim (graph h (Icc a b)) ≤ 1 := by
  rw [upperBoxDim_graph_eq (T := 2) le_rfl hab hh]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  let C : ℝ := Real.log ((eVariationOn h (Icc a b)).toReal + 1)
  have hev : ∀ᶠ p : ℕ in atTop,
      ENNReal.ofReal (Real.log (oscSum 2 p h a b + 1) / ((p : ℝ) * Real.log 2)) ≤
        ENNReal.ofReal (C / ((p : ℝ) * Real.log 2)) := by
    filter_upwards [eventually_ge_atTop 1] with p hp
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_
      (mul_pos (Nat.cast_pos.mpr hp) hlog2).le)
    exact Real.log_le_log (by linarith [oscSum_nonneg 2 p h a b])
      (by linarith [oscSum_le_eVariationOn 2 p h hab.le hbv])
  have htend : Tendsto (fun p : ℕ ↦ ENNReal.ofReal (C / ((p : ℝ) * Real.log 2))) atTop (𝓝 0) := by
    have hreal : Tendsto (fun p : ℕ ↦ C / ((p : ℝ) * Real.log 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_mul_const hlog2 tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hsup : limsup (fun p : ℕ ↦
      ENNReal.ofReal (Real.log (oscSum 2 p h a b + 1) / ((p : ℝ) * Real.log 2))) atTop ≤ 0 :=
    (limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)).trans_eq htend.limsup_eq
  calc (1 : ℝ≥0∞) + limsup (fun p : ℕ ↦
        ENNReal.ofReal (Real.log (oscSum 2 p h a b + 1) / ((p : ℝ) * Real.log 2))) atTop
      ≤ 1 + 0 := add_le_add le_rfl hsup
    _ = 1 := add_zero 1

/-- **Lemma `lem:6.1`** (sharp nonvanishing form, `L1738-L1764`):
$d_r^* \le \underline{\dim}_B(\Gamma f|_{B_{r, 1}}) \le \overline{\dim}_B(\Gamma f|_{B_{r, 1}})
\le \max\{d_r^*, \overline{\lambda}_{r, 1}\}$. -/
theorem boxDim_graph_basicSet_one_bounds_of_ne_zero (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, g.S n x ≠ 0) :
    let f := g.toRFIFData.rfifFun
    ENNReal.ofReal (g.drStar r hS) ≤ Metric.lowerBoxDim (graph f (g.basicSet r 1)) ∧
      Metric.upperBoxDim (graph f (g.basicSet r 1)) ≤
        ENNReal.ofReal (max (g.drStar r hS) (g.upperLambda r 0)) := by
  classical
  intro f
  let k := g.kStar r hS
  by_cases hvar : ∃ E ∈ g.basicIntervalSet r (k + 1), eVariationOn f E = ⊤
  · obtain ⟨E, hE, hE_top⟩ := hvar
    have hdx : g.drStar r hS = 1 + Real.log (g.upperRho r) / Real.log (g.period r) := by
      rw [drStar_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨E, hE, hE_top⟩ h]
    rw [hdx]
    exact ⟨g.le_lowerBoxDim_graph_basicSet_one_of_ne_zero r k (g.kStar_spec r hS) hE hE_top,
      g.upperBoxDim_graph_basicSet_one_le r⟩
  · have hdx : g.drStar r hS = 1 := by
      rw [drStar_def, ite_eq_right_iff.mpr fun h ↦ absurd h hvar]
    rw [hdx]
    refine ⟨?_, ?_⟩
    · let n₀ := g.sccElem r ⟨0, g.sccCard_pos r⟩
      have hsub : g.subinterval n₀ ⊆ g.basicSet r 1 := by
        rw [basicSet_one]; exact subset_biUnion_of_mem (g.sccElem_mem_scc r _)
      have h1 : 1 ≤ Metric.lowerBoxDim (graph f (g.basicSet r 1)) :=
        (one_le_lowerBoxDim_graph f (g.x_castSucc_lt_succ n₀)).trans
          (Metric.lowerBoxDim_mono (graph_mono _ hsub))
      simpa only [ENNReal.ofReal_one] using h1
    · have hbv_all : ∀ E ∈ g.basicIntervalSet r (k + 1), eVariationOn f E ≠ ⊤ :=
        fun E hE htop ↦ hvar ⟨E, hE, htop⟩
      let U := ⋃ j ∈ g.thetaSet r k, g.gridInterval r k j
      let F_diff := g.basicSet r (k + 1) \ ⋃₀ g.basicIntervalSet r (k + 1)
      have hB_cov : g.basicSet r (k + 1) ⊆ U ∪ F_diff := fun x hx ↦ by
        by_cases hxU : x ∈ ⋃₀ g.basicIntervalSet r (k + 1)
        · left
          dsimp only [U]
          rwa [← g.sUnion_basicIntervalSet_succ r k]
        · right; exact ⟨hx, hxU⟩
      have hU_eq : graph f U = ⋃ j ∈ g.thetaSet r k, graph f (g.gridInterval r k j) := by
        dsimp only [U]
        ext ⟨x, y⟩
        simp only [mem_graph_iff, mem_iUnion, exists_prop]
        exact ⟨fun ⟨⟨j, hj, hxj⟩, hy⟩ ↦ ⟨j, hj, hxj, hy⟩,
          fun ⟨j, hj, hxj, hy⟩ ↦ ⟨⟨j, hj, hxj⟩, hy⟩⟩
      have hU_dim : Metric.upperBoxDim (graph f U) ≤ 1 := by
        rw [hU_eq]
        refine (upperBoxDim_biUnion_finset (g.thetaSet r k)
          (fun j ↦ graph f (g.gridInterval r k j))).trans
          (Finset.sup_le fun j hj ↦ ?_)
        have hbv_j : eVariationOn f (Icc (g.gridLeft r k j) (g.gridRight r k j)) ≠ ⊤ := by
          rw [← g.gridInterval_eq_Icc]
          exact hbv_all _ ((g.mem_thetaSet_iff r k j).mp hj)
        have hc_j : ContinuousOn f (Icc (g.gridLeft r k j) (g.gridRight r k j)) :=
          g.toRFIFData.continuousOn_rfifFun.mono (g.gridInterval_eq_Icc r k j ▸
            ((g.gridInterval_subset_subinterval r k j).trans (g.subinterval_subset_total _)))
        rw [g.gridInterval_eq_Icc]
        exact upperBoxDim_graph_Icc_le_one_of_bv (g.gridLeft_lt_gridRight r k j) hc_j hbv_j
      have hF_dim : Metric.upperBoxDim (graph f F_diff) = 0 := by
        dsimp only [F_diff]
        rw [graph_eq_image]
        exact ((g.finite_basicSet_diff_sUnion_basicIntervalSet r (k + 1)).image
          _).upperBoxDim_eq_zero
      have hBk_dim : Metric.upperBoxDim (graph f (g.basicSet r (k + 1))) ≤ 1 := by
        calc Metric.upperBoxDim (graph f (g.basicSet r (k + 1)))
            ≤ Metric.upperBoxDim (graph f U ∪ graph f F_diff) :=
              Metric.upperBoxDim_mono ((graph_mono f hB_cov).trans_eq (graph_union f U F_diff))
          _ = max (Metric.upperBoxDim (graph f U)) (Metric.upperBoxDim (graph f F_diff)) :=
              Metric.upperBoxDim_union _ _
          _ ≤ max 1 0 := sup_le_sup hU_dim hF_dim.le
          _ = 1 := by simp
      have hlam1 : 1 ≤ g.upperLambda r 0 := g.one_le_upperLambda r 0
      rw [max_eq_right hlam1]
      cases hk : k with
      | zero =>
        change k = 0 at hk
        rw [hk, zero_add] at hBk_dim
        exact hBk_dim.trans (by simpa only [ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal hlam1)
      | succ m =>
        have hcov : g.basicSet r 1 =
            g.basicSet r (m + 2) ∪ (g.basicSet r 1 \ g.basicSet r (m + 2)) :=
          (Set.union_sdiff_cancel (g.basicSet_antitone r (by omega : 1 ≤ m + 2))).symm
        rw [hcov, graph_union, Metric.upperBoxDim_union]
        have hm2 : Metric.upperBoxDim (graph f (g.basicSet r (m + 2))) ≤ 1 := by
          change k = m + 1 at hk
          have h_eq : m + 2 = k + 1 := by omega
          rw [h_eq]
          exact hBk_dim
        exact sup_le (hm2.trans (by simpa only [ENNReal.ofReal_one] using
            ENNReal.ofReal_le_ofReal hlam1)) (g.upperBoxDim_graph_basicSet_one_sdiff_le r m)

/-- **Lemma `lem:6.1`** (literal positivity corollary, `L1738`). -/
theorem boxDim_graph_basicSet_one_bounds_of_pos (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, 0 < g.S n x) :
    let hSne : ∀ n ∈ g.toRFIFData.scc r,
        ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, g.S n x ≠ 0 :=
      fun n hn x hx ↦ (hS n hn x hx).ne'
    let f := g.toRFIFData.rfifFun
    ENNReal.ofReal (g.drStar r hSne) ≤ Metric.lowerBoxDim (graph f (g.basicSet r 1)) ∧
      Metric.upperBoxDim (graph f (g.basicSet r 1)) ≤
        ENNReal.ofReal (max (g.drStar r hSne) (g.upperLambda r 0)) :=
  g.boxDim_graph_basicSet_one_bounds_of_ne_zero r _

/-- **Theorem `thm:Main-Results-x1`(1)** (`L467`):
$\overline{\dim}_B \Gamma f \le
1 + \max\{0, \log(\overline{\rho}_r)/\log(T_r) : 1 \le r \le m\}$. -/
theorem thm_main_upper (g : GenAffineRFIF) :
    Metric.upperBoxDim (graph g.toRFIFData.rfifFun g.totalInterval) ≤
      ENNReal.ofReal g.globalUpperDim :=
  g.upperBoxDim_graph_le_globalUpperDim

/-- **Theorem `thm:Main-Results-x1`(2)** (sharp nonvanishing form, `L468-L472`):
if $S_n(x) \ne 0$ on $D_n \cap K_r$ for all $r$ and $n \in \Lambda_r$, then
$\underline{\dim}_B \Gamma f = \overline{\dim}_B \Gamma f = \max\{1, d_1^*, \dots, d_m^*\}$. -/
theorem thm_main_exact_of_ne_zero (g : GenAffineRFIF)
    (hS : ∀ r : Fin g.sccCount, ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, g.S n x ≠ 0) :
    let d0 := max (1 : ℝ) (Finset.univ.sup' Finset.univ_nonempty fun r ↦ g.drStar r (hS r))
    Metric.lowerBoxDim (graph g.toRFIFData.rfifFun g.totalInterval) = ENNReal.ofReal d0 ∧
      Metric.upperBoxDim (graph g.toRFIFData.rfifFun g.totalInterval) = ENNReal.ofReal d0 := by
  intro d0
  let f := g.toRFIFData.rfifFun
  have hd0_ge1 : 1 ≤ d0 := le_max_left _ _
  have hlo_ge1 : 1 ≤ Metric.lowerBoxDim (graph f g.totalInterval) := by
    let n₀ : Fin g.N := ⟨0, g.toRFIFData.N_pos⟩
    exact (one_le_lowerBoxDim_graph f (g.toRFIFData.x_castSucc_lt_succ n₀)).trans
      (Metric.lowerBoxDim_mono (graph_mono f (g.toRFIFData.subinterval_subset_total n₀)))
  have hlo_ge : ENNReal.ofReal d0 ≤ Metric.lowerBoxDim (graph f g.totalInterval) := by
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun r : Fin g.sccCount ↦ g.drStar r (hS r))
    rcases le_total 1 (g.drStar r₀ (hS r₀)) with h1r | hr1
    · have hd0_eq : d0 = g.drStar r₀ (hS r₀) := by dsimp [d0]; rw [hr₀, max_eq_right h1r]
      rw [hd0_eq]
      exact (g.boxDim_graph_basicSet_one_bounds_of_ne_zero r₀ (hS r₀)).1.trans
        (Metric.lowerBoxDim_mono (graph_mono f (g.basicSet_subset_total r₀ 1)))
    · have hd0_eq : d0 = 1 := by dsimp [d0]; rw [hr₀, max_eq_left hr1]
      rw [hd0_eq, ENNReal.ofReal_one]
      exact hlo_ge1
  have hhi_le : Metric.upperBoxDim (graph f g.totalInterval) ≤ ENNReal.ofReal d0 := by
    refine upperBoxDim_graph_total_le_of_basicSet g hd0_ge1 fun r ↦ ?_
    have hbd := (g.boxDim_graph_basicSet_one_bounds_of_ne_zero r (hS r)).2
    have hdr_le : g.drStar r (hS r) ≤ d0 :=
      (Finset.le_sup' (fun r' ↦ g.drStar r' (hS r')) (Finset.mem_univ r)).trans (le_max_right _ _)
    exact hbd.trans (ENNReal.ofReal_le_ofReal (max_le_max hdr_le le_rfl))
  exact ⟨le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim _).trans hhi_le) hlo_ge,
    le_antisymm hhi_le (hlo_ge.trans (Metric.lowerBoxDim_le_upperBoxDim _))⟩

/-- **Theorem `thm:Main-Results-x1`(2)** (literal positivity corollary, `L468-L472`). -/
theorem thm_main_exact_of_pos (g : GenAffineRFIF)
    (hS : ∀ r : Fin g.sccCount, ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, 0 < g.S n x) :
    let hSne : ∀ r : Fin g.sccCount, ∀ n ∈ g.toRFIFData.scc r,
        ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, g.S n x ≠ 0 :=
      fun r n hn x hx ↦ (hS r n hn x hx).ne'
    let d0 := max (1 : ℝ) (Finset.univ.sup' Finset.univ_nonempty fun r ↦ g.drStar r (hSne r))
    Metric.lowerBoxDim (graph g.toRFIFData.rfifFun g.totalInterval) = ENNReal.ofReal d0 ∧
      Metric.upperBoxDim (graph g.toRFIFData.rfifFun g.totalInterval) = ENNReal.ofReal d0 :=
  g.thm_main_exact_of_ne_zero _

end GenAffineRFIF

end MainExactTheorems

end Papers.arxiv_2510_02754
