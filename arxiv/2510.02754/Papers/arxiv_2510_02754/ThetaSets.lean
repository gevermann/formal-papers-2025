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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2510_02754.GridStructure

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Restricted Grid Indices, Structural Lemmas, and Equivalence Theorem

Formalizes the restricted index sets $\Theta_{r, m+1}$ and $\widetilde{\Theta}_{r, m+1}$,
finiteness of $B_{r,k} \setminus \bigcup \mathcal{B}_{r,k}$ (repairing the boundary-point edge
case of `L349`), Lemma `lem:Theta-simple-facts`, the child-domain transport lemmas, and
Lemma `lem:equivalent-cr`.

## Main declarations

- `Papers.arxiv_2510_02754.GenAffineRFIF.thetaSet`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.thetaTilde`
- `Papers.arxiv_2510_02754.GenAffineRFIF.finite_basicSet_diff_sUnion_basicIntervalSet`
- `Papers.arxiv_2510_02754.GenAffineRFIF.interior_gridInterval_inter_basicSet_empty`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.mem_thetaSet_iff_subset_basicSet`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.exists_mem_thetaSet_subset_of_le`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.gridDomain_succ_dichotomy`
- `Papers.arxiv_2510_02754.GenAffineRFIF.mem_thetaTilde_iff_subset_basicSet`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.thetaSet_succ_subset_thetaTilde`,
  `GenAffineRFIF.exists_gridChild_image_eq_of_gridInterval_subset_gridDomain`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.equivalent_cr_tfae`

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 2.1 (`L371-L374`): `thetaSet` ($\Theta_{r,k}$)
  - Section 3.1 (`L496-L573`, `lem:Theta-simple-facts`, `eq:3-1`, `eq:3-2`, `eq:wdt-relation`,
    `lem:equivalent-cr`)
-/

public section

namespace Papers.arxiv_2510_02754

open Set

namespace GenAffineRFIF

section RestrictedIndices

/-- Equality of grid intervals forces equality of grid indices. -/
theorem eq_of_gridInterval_eq (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {i j : Fin (g.gridCount r m)} (heq : g.gridInterval r m i = g.gridInterval r m j) :
    i = j := by
  by_contra hne
  have hemp := g.gridInterval_disjoint_interior r m hne
  rw [heq, inter_self] at hemp
  obtain ⟨z, hz⟩ := g.gridInterval_interior_nonempty r m j
  rw [hemp] at hz
  exact hz

/-- Every $E \in \mathcal{B}_{r, m+1}$ equals $I_{r, i}^{m+1}$ for some
`i : Fin (g.gridCount r m)` (`L371`). -/
theorem exists_gridInterval_of_mem_basicIntervalSet (g : GenAffineRFIF) (r : Fin g.sccCount) :
    ∀ (m : ℕ) {E : Set ℝ}, E ∈ g.basicIntervalSet r (m + 1) →
      ∃ i : Fin (g.gridCount r m), E = g.gridInterval r m i
  | 0, E, hE => by
    rw [g.basicIntervalSet_one r] at hE
    rcases hE with ⟨n, hn, rfl⟩
    obtain ⟨t, rfl⟩ := g.exists_sccElem_eq_of_mem_scc r hn
    let t0 : Fin (g.gridCount r 0) := g.gridIndexEquiv r 0 (t, 0)
    refine ⟨t0, ?_⟩
    have hown : g.gridOwner r 0 t0 = g.sccElem r t :=
      g.gridOwner_gridIndexEquiv r 0 t 0
    rw [g.gridInterval_zero r t0, hown]
  | m + 1, E, hE => by
    rw [g.mem_basicIntervalSet_succ r (m + 1)] at hE
    rcases hE with ⟨n, hn, F, hF, hFD, rfl⟩
    obtain ⟨j, rfl⟩ := exists_gridInterval_of_mem_basicIntervalSet g r m hF
    rw [g.gridInterval_eq_global r m j] at hFD ⊢
    have hstep : g.stepLen = (g.period r : ℝ) ^ m * g.gridLen r m :=
      g.stepLen_eq_pow_mul_gridLen r m
    have hlen_m := g.gridLen_pos r m
    set p := g.gridGlobalPos r m j
    have h_l : g.x (g.l n) ≤ g.x 0 + (p : ℝ) * g.gridLen r m :=
      (hFD (left_mem_Icc.mpr (by linarith))).1
    have h_r : g.x 0 + ((p : ℝ) + 1) * g.gridLen r m ≤ g.x (g.r n) :=
      (hFD (right_mem_Icc.mpr (by linarith))).2
    rw [g.x_eq_add_mul_stepLen (g.l n), hstep] at h_l
    rw [g.x_eq_add_mul_stepLen (g.r n), hstep] at h_r
    have hp_lo : (g.l n).1 * g.period r ^ m ≤ p := by
      have : ((g.l n).1 : ℝ) * (g.period r : ℝ) ^ m ≤ (p : ℝ) := by nlinarith
      exact_mod_cast this
    have hp_hi : p + 1 ≤ (g.r n).1 * g.period r ^ m := by
      have : (p : ℝ) + 1 ≤ ((g.r n).1 : ℝ) * (g.period r : ℝ) ^ m := by nlinarith
      exact_mod_cast this
    obtain ⟨i', _, him⟩ := g.image_L_gridCell r m hn p hp_lo hp_hi
    exact ⟨i', him⟩

/-- The restricted index set $\Theta_{r, m+1} = \{i : I_{r, i}^{m+1} \in \mathcal{B}_{r, m+1}\}$
(`L373`, paper level $k = m + 1$). -/
noncomputable def thetaSet (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Finset (Fin (g.gridCount r m)) := by
  classical
  exact Finset.univ.filter fun i ↦ g.gridInterval r m i ∈ g.basicIntervalSet r (m + 1)

/-- Membership characterization for `thetaSet`. -/
@[simp]
theorem mem_thetaSet_iff (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    i ∈ g.thetaSet r m ↔ g.gridInterval r m i ∈ g.basicIntervalSet r (m + 1) := by
  classical
  simp [thetaSet]

/-- Nonemptiness of $\Theta_{r, m+1}$. -/
theorem thetaSet_nonempty (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    (g.thetaSet r m).Nonempty := by
  obtain ⟨E, hE⟩ := g.basicIntervalSet_nonempty r (m + 1)
  obtain ⟨i, rfl⟩ := g.exists_gridInterval_of_mem_basicIntervalSet r m hE
  exact ⟨i, (g.mem_thetaSet_iff r m i).mpr hE⟩

/-- **Lemma `lem:Theta-simple-facts`(3), second part**: $\Theta_{r, 1} = \{0, \dots, d_r - 1\}$
(`m = 0`). -/
theorem thetaSet_zero (g : GenAffineRFIF) (r : Fin g.sccCount) :
    g.thetaSet r 0 = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true, mem_thetaSet_iff, gridInterval_zero]
  rw [basicIntervalSet_one]
  exact ⟨g.gridOwner r 0 i, g.gridOwner_mem_scc r 0 i, rfl⟩

/-- Union description $\bigcup \mathcal{B}_{r, m+1} = \bigcup_{i \in \Theta_{r, m+1}}
I_{r, i}^{m+1}$. -/
theorem sUnion_basicIntervalSet_succ (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    ⋃₀ g.basicIntervalSet r (m + 1) = ⋃ i ∈ g.thetaSet r m, g.gridInterval r m i := by
  ext x
  simp only [mem_sUnion, mem_iUnion, mem_thetaSet_iff, exists_prop]
  constructor
  · rintro ⟨E, hE, hx⟩
    obtain ⟨i, rfl⟩ := g.exists_gridInterval_of_mem_basicIntervalSet r m hE
    exact ⟨i, hE, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨g.gridInterval r m i, hi, hx⟩

/-- Case-1 repair of `RFIF-JLLR-1002.tex:349`: for every $k \ge 0$, the complement
$B_{r, k} \setminus \bigcup \mathcal{B}_{r, k}$ is finite (possibly nonempty at isolated
endpoints of $D_n$ for $k \ge 2$). -/
theorem finite_basicSet_diff_sUnion_basicIntervalSet (g : GenAffineRFIF) (r : Fin g.sccCount) :
    ∀ k : ℕ, (g.basicSet r k \ ⋃₀ g.basicIntervalSet r k).Finite
  | 0 => by
    rw [g.sUnion_basicIntervalSet_zero r, sdiff_self]
    exact finite_empty
  | k + 1 => by
    have ih := finite_basicSet_diff_sUnion_basicIntervalSet g r k
    let U := ⋃₀ g.basicIntervalSet r k
    let F := g.basicSet r k \ U
    have hsplit : g.basicSet r k ⊆ U ∪ F := fun x hx ↦
      by_cases (fun hxU : x ∈ U ↦ Or.inl hxU) (fun hxU ↦ Or.inr ⟨hx, hxU⟩)
    have hUD : ∀ n ∈ g.toRFIFData.scc r,
        U ∩ g.domainInterval n ⊆
          (⋃ E ∈ {E ∈ g.basicIntervalSet r k | E ⊆ g.domainInterval n}, E) ∪
            {g.x (g.l n), g.x (g.r n)} := by
      intro n hn_scc
      rcases k with _ | m
      · intro u hu
        left
        refine mem_iUnion₂.mpr ⟨g.domainInterval n, ?_, hu.2⟩
        exact ⟨(g.mem_basicIntervalSet_zero r _).mpr ⟨n, hn_scc, rfl⟩, Subset.rfl⟩
      · intro u ⟨huU, huD⟩
        dsimp only [U] at huU
        rw [sUnion_basicIntervalSet_succ] at huU
        obtain ⟨j, hj, huj⟩ := mem_iUnion₂.mp huU
        have hlen := g.gridLen_pos r m
        have hstep : g.stepLen = (g.period r : ℝ) ^ m * g.gridLen r m :=
          g.stepLen_eq_pow_mul_gridLen r m
        set p := g.gridGlobalPos r m j
        have huj_g := huj
        rw [g.gridInterval_eq_global r m j] at huj_g
        change u ∈ Icc (g.x 0 + (p : ℝ) * g.gridLen r m)
            (g.x 0 + ((p : ℝ) + 1) * g.gridLen r m) at huj_g
        rw [RFIFData.mem_domainInterval_iff, g.x_eq_add_mul_stepLen (g.l n),
          g.x_eq_add_mul_stepLen (g.r n), hstep, ← mul_assoc, ← mul_assoc] at huD
        by_cases hsub : (g.l n).1 * g.period r ^ m ≤ p ∧ p + 1 ≤ (g.r n).1 * g.period r ^ m
        · left
          refine mem_iUnion₂.mpr ⟨g.gridInterval r m j, ⟨(g.mem_thetaSet_iff r m j).mp hj,
            fun y hy ↦ ?_⟩, huj⟩
          rw [g.gridInterval_eq_global r m j] at hy
          rw [RFIFData.mem_domainInterval_iff, g.x_eq_add_mul_stepLen (g.l n),
            g.x_eq_add_mul_stepLen (g.r n), hstep]
          have h1 : ((g.l n).1 : ℝ) * (g.period r : ℝ) ^ m ≤ (p : ℝ) := by exact_mod_cast hsub.1
          have h2 : (p : ℝ) + 1 ≤ ((g.r n).1 : ℝ) * (g.period r : ℝ) ^ m := by
            exact_mod_cast hsub.2
          refine ⟨?_, ?_⟩ <;> nlinarith [hy.1, hy.2]
        · right
          have hord : p + 1 ≤ (g.l n).1 * g.period r ^ m ∨ (g.r n).1 * g.period r ^ m ≤ p := by
            omega
          rcases hord with hp1 | hp2
          · left
            have hp_real : (p : ℝ) + 1 ≤ ((g.l n).1 : ℝ) * (g.period r : ℝ) ^ m := by
              exact_mod_cast hp1
            rw [g.x_eq_add_mul_stepLen (g.l n), hstep, ← mul_assoc]
            linarith [huj_g.2, huD.1, show ((p : ℝ) + 1) * g.gridLen r m ≤
              (((g.l n).1 : ℝ) * (g.period r : ℝ) ^ m) * g.gridLen r m by nlinarith]
          · right
            have hp_real : ((g.r n).1 : ℝ) * (g.period r : ℝ) ^ m ≤ (p : ℝ) := by
              exact_mod_cast hp2
            rw [mem_singleton_iff, g.x_eq_add_mul_stepLen (g.r n), hstep, ← mul_assoc]
            linarith [huj_g.1, huD.2, show (((g.r n).1 : ℝ) * (g.period r : ℝ) ^ m) *
              g.gridLen r m ≤ (p : ℝ) * g.gridLen r m by nlinarith]
    have hcov : g.basicSet r (k + 1) \ ⋃₀ g.basicIntervalSet r (k + 1) ⊆
        ⋃ n ∈ g.toRFIFData.scc r, g.L n '' (F ∪ {g.x (g.l n), g.x (g.r n)}) := by
      intro x ⟨hxB, hxnot⟩
      rw [basicSet_succ] at hxB
      obtain ⟨n, hn, u, ⟨huB, huD⟩, rfl⟩ := mem_iUnion₂.mp hxB
      refine mem_iUnion₂.mpr ⟨n, hn, u, ?_, rfl⟩
      rcases hsplit huB with huU | huF
      · rcases hUD n hn ⟨huU, huD⟩ with h_in | h_end
        · obtain ⟨E, hE, huE⟩ := mem_iUnion₂.mp h_in
          have hE' : E ∈ g.basicIntervalSet r k ∧ E ⊆ g.domainInterval n := hE
          have hmem_succ : g.L n '' E ∈ g.basicIntervalSet r (k + 1) :=
            (g.mem_basicIntervalSet_succ r k _).mpr ⟨n, hn, E, hE'.1, hE'.2, rfl⟩
          exact absurd (mem_sUnion.mpr ⟨g.L n '' E, hmem_succ, ⟨u, huE, rfl⟩⟩) hxnot
        · exact Or.inr h_end
      · exact Or.inl huF
    refine Set.Finite.subset ((g.toRFIFData.scc r).finite_toSet.biUnion fun n _ ↦ ?_) hcov
    exact (ih.union (finite_singleton _ |>.insert _)).image _

/-- **Lemma `lem:Theta-simple-facts`(2)**: if $i \notin \Theta_{r, m+1}$, then
$(I_{r, i}^{m+1} \cap B_{r, m+1})^\circ = \emptyset$ and hence
$(I_{r, i}^{m+1} \cap B_{r, m+2})^\circ = \emptyset$. -/
theorem interior_gridInterval_inter_basicSet_empty (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m : ℕ) {i : Fin (g.gridCount r m)} (hi : i ∉ g.thetaSet r m) :
    interior (g.gridInterval r m i ∩ g.basicSet r (m + 1)) = ∅ := by
  by_contra hne
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr hne
  rw [interior_inter] at hz
  obtain ⟨U, hU_sub, hU_open, hzU⟩ := mem_interior.mp hz.2
  obtain ⟨V, hV_sub, hV_open, hzV⟩ := mem_interior.mp hz.1
  have hW_open : IsOpen (U ∩ V) := hU_open.inter hV_open
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW_open.mem_nhds ⟨hzU, hzV⟩)
  let a : ℝ := z - ε
  let b : ℝ := z + ε
  have hab : a < b := by linarith
  have hab_sub : Ioo a b ⊆ U ∩ V := fun w hw ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  let F := g.basicSet r (m + 1) \ ⋃₀ g.basicIntervalSet r (m + 1)
  let ends : Finset ℝ := Finset.univ.biUnion fun j : Fin (g.gridCount r m) ↦
    {g.x (g.gridOwner r m j).castSucc + (g.gridOffset r m j : ℝ) * g.gridLen r m,
     g.x (g.gridOwner r m j).castSucc + ((g.gridOffset r m j : ℝ) + 1) * g.gridLen r m}
  have hS_fin : (F ∪ (ends : Set ℝ)).Finite :=
    (g.finite_basicSet_diff_sUnion_basicIntervalSet r (m + 1)).union ends.finite_toSet
  have hIoo_inf : (Ioo a b).Infinite := Ioo_infinite hab
  obtain ⟨w, hw_ab, hw_not⟩ := (hIoo_inf.sdiff hS_fin).nonempty
  have hwB : w ∈ g.basicSet r (m + 1) := hU_sub (hab_sub hw_ab).1
  have hwI : w ∈ interior (g.gridInterval r m i) :=
    interior_mono hV_sub (by rw [hV_open.interior_eq]; exact (hab_sub hw_ab).2)
  have hw_notF : w ∉ F := fun h ↦ hw_not (Or.inl h)
  have hw_notE : w ∉ (ends : Set ℝ) := fun h ↦ hw_not (Or.inr h)
  have hwU : w ∈ ⋃₀ g.basicIntervalSet r (m + 1) := by
    by_contra hnu
    exact hw_notF ⟨hwB, hnu⟩
  rw [sUnion_basicIntervalSet_succ] at hwU
  obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.mp hwU
  have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
  have hwj_int : w ∈ interior (g.gridInterval r m j) := by
    rw [gridInterval_def, interior_Icc]
    rw [gridInterval_def, mem_Icc] at hwj
    have h1 : w ≠ g.x (g.gridOwner r m j).castSucc + (g.gridOffset r m j : ℝ) * g.gridLen r m := by
      intro heq
      apply hw_notE
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [heq]⟩)
    have h2 : w ≠ g.x (g.gridOwner r m j).castSucc +
        ((g.gridOffset r m j : ℝ) + 1) * g.gridLen r m := by
      intro heq
      apply hw_notE
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [heq]⟩)
    exact ⟨lt_of_le_of_ne hwj.1 h1.symm, lt_of_le_of_ne hwj.2 h2⟩
  have hemp := g.gridInterval_disjoint_interior r m hij
  rw [interior_inter] at hemp
  exact (hemp ▸ ⟨hwI, hwj_int⟩ : w ∈ (∅ : Set ℝ))

/-- Corollary of `lem:Theta-simple-facts`(2): if $i \notin \Theta_{r, m+1}$, then
$(I_{r, i}^{m+1} \cap B_{r, m+2})^\circ = \emptyset$. -/
theorem interior_gridInterval_inter_basicSet_succ_empty (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m : ℕ) {i : Fin (g.gridCount r m)} (hi : i ∉ g.thetaSet r m) :
    interior (g.gridInterval r m i ∩ g.basicSet r (m + 2)) = ∅ := by
  refine eq_empty_of_subset
    (interior_mono (inter_subset_inter_right _ (g.basicSet_succ_subset r _))) ?_
  exact g.interior_gridInterval_inter_basicSet_empty r m hi

/-- **Lemma `lem:Theta-simple-facts`(3)** and **Equation `eq:3-2`**:
$i \in \Theta_{r, m+1} \iff I_{r, i}^{m+1} \subseteq B_{r, m+1}$. -/
theorem mem_thetaSet_iff_subset_basicSet (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r m)) :
    i ∈ g.thetaSet r m ↔ g.gridInterval r m i ⊆ g.basicSet r (m + 1) := by
  constructor
  · intro hi
    exact g.subset_basicSet_of_mem_basicIntervalSet r (m + 1) _ ((g.mem_thetaSet_iff r m i).mp hi)
  · intro hsub
    by_contra hi
    have hemp := g.interior_gridInterval_inter_basicSet_empty r m hi
    rw [inter_eq_self_of_subset_left hsub] at hemp
    obtain ⟨z, hz⟩ := g.gridInterval_interior_nonempty r m i
    rw [hemp] at hz
    exact hz

/-- For any $n \in \Lambda_r$, there exists $m \in \Lambda_r$ with $I_m \subseteq D_n$
(incoming edge in $\Lambda_r$). -/
theorem exists_mem_scc_incoming_edge (g : GenAffineRFIF) (r : Fin g.sccCount)
    {n : Fin g.N} (hn : n ∈ g.toRFIFData.scc r) :
    ∃ m ∈ g.toRFIFData.scc r, g.subinterval m ⊆ g.domainInterval n := by
  have hscc := g.toRFIFData.isSCC_scc r
  rw [isSCC_def, isStronglyConnectedSet_def] at hscc
  have hp : HasPathIn g.toRFIFData (g.toRFIFData.scc r : Set (Fin g.N)) n n :=
    hscc.1.2 n hn n hn
  obtain ⟨t, seq, ht, _, htn, hmem, hadj⟩ :=
    (hasPathIn_iff_exists_seq g.toRFIFData _ n n).mp hp
  refine ⟨seq (t - 1), hmem (t - 1) (Nat.sub_le t 1), ?_⟩
  have hadj_t := hadj t ht le_rfl
  rwa [htn, rfifDigraph_adj] at hadj_t

/-- Every $E \in \mathcal{B}_{r, k}$ ($k \ge 1$) contains some $E' \in \mathcal{B}_{r, k+1}$. -/
theorem exists_mem_basicIntervalSet_succ_subset (g : GenAffineRFIF) (r : Fin g.sccCount) :
    ∀ (k : ℕ) {E : Set ℝ}, E ∈ g.basicIntervalSet r (k + 1) →
      ∃ E' ∈ g.basicIntervalSet r (k + 2), E' ⊆ E
  | 0, E, hE => by
    rw [g.basicIntervalSet_one r] at hE
    rcases hE with ⟨n, hn, rfl⟩
    obtain ⟨m, hm, hsub⟩ := g.exists_mem_scc_incoming_edge r hn
    refine ⟨g.L n '' g.subinterval m, ?_, ?_⟩
    · refine (g.mem_basicIntervalSet_succ r 1 _).mpr ⟨n, hn, g.subinterval m,
        (g.basicIntervalSet_one r _).mpr ⟨m, hm, rfl⟩, hsub, rfl⟩
    · exact (image_mono hsub).trans (g.hL_bij n).image_eq.subset
  | k + 1, E, hE => by
    rw [g.mem_basicIntervalSet_succ r (k + 1)] at hE
    rcases hE with ⟨n, hn, F, hF, hFD, rfl⟩
    obtain ⟨F', hF', hF'F⟩ := exists_mem_basicIntervalSet_succ_subset g r k hF
    refine ⟨g.L n '' F', (g.mem_basicIntervalSet_succ r (k + 2) _).mpr
      ⟨n, hn, F', hF', hF'F.trans hFD, rfl⟩, image_mono hF'F⟩

/-- **Lemma `lem:Theta-simple-facts`(4)**: for any $i \in \Theta_{r, m+1}$ and $m \le m'$, there
exists $i' \in \Theta_{r, m'+1}$ with $I_{r, i'}^{m'+1} \subseteq I_{r, i}^{m+1}$. -/
theorem exists_mem_thetaSet_subset_of_le (g : GenAffineRFIF) (r : Fin g.sccCount) {m m' : ℕ}
    (hmm' : m ≤ m') {i : Fin (g.gridCount r m)} (hi : i ∈ g.thetaSet r m) :
    ∃ i' ∈ g.thetaSet r m', g.gridInterval r m' i' ⊆ g.gridInterval r m i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmm'
  induction d with
  | zero => exact ⟨i, hi, Subset.rfl⟩
  | succ d ih =>
    obtain ⟨i₁, hi₁, hsub₁⟩ := ih (Nat.le_add_right m d)
    have hB : g.gridInterval r (m + d) i₁ ∈ g.basicIntervalSet r (m + d + 1) :=
      (g.mem_thetaSet_iff r (m + d) i₁).mp hi₁
    obtain ⟨E', hE', hE'sub⟩ := g.exists_mem_basicIntervalSet_succ_subset r (m + d) hB
    obtain ⟨i', rfl⟩ := g.exists_gridInterval_of_mem_basicIntervalSet r (m + d + 1) hE'
    exact ⟨i', (g.mem_thetaSet_iff r (m + d + 1) i').mpr hE', hE'sub.trans hsub₁⟩

/-- **Lemma `lem:Theta-simple-facts`(5), dichotomy**: for every $i' \in \mathrm{Fin}(d_r
T_r^{m+1})$, either $D_{r, i'}^{m+2} \in \mathcal{B}_{r, m+1}$ or
$(D_{r, i'}^{m+2} \cap B_{r, m+1})^\circ = \emptyset$. -/
theorem gridDomain_succ_dichotomy (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i' : Fin (g.gridCount r (m + 1))) :
    g.gridDomain r (m + 1) i' ∈ g.basicIntervalSet r (m + 1) ∨
      interior (g.gridDomain r (m + 1) i' ∩ g.basicSet r (m + 1)) = ∅ := by
  obtain ⟨n_i, p_i, hsub_cell⟩ := g.gridDomain_succ_eq_sub_cell r m i'
  by_cases hn_scc : n_i ∈ g.toRFIFData.scc r
  · obtain ⟨t, ht⟩ := g.exists_sccElem_eq_of_mem_scc r hn_scc
    let j : Fin (g.gridCount r m) := g.gridIndexEquiv r m (t, p_i)
    have hown : g.gridOwner r m j = n_i :=
      (g.gridOwner_gridIndexEquiv r m t p_i).trans ht
    have hoff : g.gridOffset r m j = p_i.1 :=
      g.gridOffset_gridIndexEquiv r m t p_i
    have hDj : g.gridDomain r (m + 1) i' = g.gridInterval r m j := by
      rw [hsub_cell, gridInterval_def, hown, hoff]
    by_cases hj : j ∈ g.thetaSet r m
    · left; rw [hDj]; exact (g.mem_thetaSet_iff r m j).mp hj
    · right; rw [hDj]; exact g.interior_gridInterval_inter_basicSet_empty r m hj
  · right
    rw [eq_empty_iff_forall_notMem]
    intro z hz
    rw [interior_inter] at hz
    have hz_in_I : z ∈ interior (g.subinterval n_i) := by
      refine interior_mono (fun y hy ↦ ?_) hz.1
      rw [hsub_cell] at hy
      rw [RFIFData.mem_subinterval_iff]
      have hlen := g.gridLen_pos r m
      have h0 : (0 : ℝ) ≤ (p_i.1 : ℝ) * g.gridLen r m :=
        mul_nonneg (Nat.cast_nonneg _) hlen.le
      have hp_le : (p_i.1 : ℝ) + 1 ≤ (g.period r : ℝ) ^ m := by exact_mod_cast p_i.isLt
      have hmul : ((p_i.1 : ℝ) + 1) * g.gridLen r m ≤ g.stepLen := by
        calc ((p_i.1 : ℝ) + 1) * g.gridLen r m
            ≤ (g.period r : ℝ) ^ m * g.gridLen r m := mul_le_mul_of_nonneg_right hp_le hlen.le
          _ = g.stepLen := (g.stepLen_eq_pow_mul_gridLen r m).symm
      refine ⟨by linarith [hy.1], by linarith [hy.2, g.subinterval_len_eq n_i]⟩
    have hz_in_B1 : z ∈ g.basicSet r 1 :=
      (g.basicSet_antitone r (by omega : 1 ≤ m + 1)) (interior_subset hz.2)
    rw [basicSet_one] at hz_in_B1
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.mp hz_in_B1
    have hne_nq : n_i ≠ q := fun heq ↦ hn_scc (heq ▸ hq)
    rw [RFIFData.subinterval_def, interior_Icc] at hz_in_I
    rw [RFIFData.mem_subinterval_iff] at hzq
    rcases lt_or_gt_of_ne hne_nq with hlt | hgt
    · have hle := g.hx.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith [hz_in_I.2, hzq.1]
    · have hle := g.hx.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
      linarith [hz_in_I.1, hzq.2]

/-- The extended child index set $\widetilde{\Theta}_{r, m+1} \subseteq \mathrm{Fin}(d_r
T_r^{m+1})$ (`L520`). -/
noncomputable def thetaTilde (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Finset (Fin (g.gridCount r (m + 1))) :=
  (g.thetaSet r m).biUnion fun i ↦ Finset.univ.image fun c : Fin (g.period r) ↦ g.gridChild r m i c

/-- Membership characterization for `thetaTilde`. -/
theorem mem_thetaTilde_iff (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i' : Fin (g.gridCount r (m + 1))) :
    i' ∈ g.thetaTilde r m ↔
      ∃ i ∈ g.thetaSet r m, ∃ c : Fin (g.period r), i' = g.gridChild r m i c := by
  simp only [thetaTilde, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, c, hc⟩ ↦ ⟨i, hi, c, hc.symm⟩, fun ⟨i, hi, c, hc⟩ ↦ ⟨i, hi, c, hc.symm⟩⟩

/-- **Equation `eq:3-1`** (`L524`):
$i' \in \widetilde{\Theta}_{r, m+1} \iff I_{r, i'}^{m+2} \subseteq B_{r, m+1}$. -/
theorem mem_thetaTilde_iff_subset_basicSet (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i' : Fin (g.gridCount r (m + 1))) :
    i' ∈ g.thetaTilde r m ↔ g.gridInterval r (m + 1) i' ⊆ g.basicSet r (m + 1) := by
  constructor
  · intro hi'
    rw [mem_thetaTilde_iff] at hi'
    rcases hi' with ⟨i, hi, c, rfl⟩
    exact (g.gridInterval_gridChild_subset r m i c).trans
      ((g.mem_thetaSet_iff_subset_basicSet r m i).mp hi)
  · intro hsub
    obtain ⟨i, c, rfl⟩ := g.exists_gridChild_eq r m i'
    rw [mem_thetaTilde_iff]
    refine ⟨i, ?_, c, rfl⟩
    by_contra hi
    have hemp := g.interior_gridInterval_inter_basicSet_empty r m hi
    have h_sub_inter : g.gridInterval r (m + 1) (g.gridChild r m i c) ⊆
        g.gridInterval r m i ∩ g.basicSet r (m + 1) :=
      subset_inter (g.gridInterval_gridChild_subset r m i c) hsub
    obtain ⟨z, hz⟩ := g.gridInterval_interior_nonempty r (m + 1) (g.gridChild r m i c)
    exact (hemp ▸ interior_mono h_sub_inter hz : z ∈ (∅ : Set ℝ))

/-- **Equation `eq:wdt-relation`** (`L533`):
$\Theta_{r, m+2} \subseteq \widetilde{\Theta}_{r, m+1}$. -/
theorem thetaSet_succ_subset_thetaTilde (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.thetaSet r (m + 1) ⊆ g.thetaTilde r m := by
  intro i' hi'
  rw [mem_thetaTilde_iff_subset_basicSet]
  exact ((g.mem_thetaSet_iff_subset_basicSet r (m + 1) i').mp hi').trans
    (g.basicSet_succ_subset r (m + 1))

end RestrictedIndices

section ChildDomainCorrespondence

/-- Unified child-domain correspondence: if $I_{r, j}^{m+1} \subseteq D_{r, i}^{m+1}$, then
there exists a unique $c : \mathrm{Fin}\, T_r$ such that
$L_{\mathrm{owner}(i)}(I_{r, j}^{m+1}) = I_{r, \mathrm{child}(i, c)}^{m+2}$ and
$D_{r, \mathrm{child}(i, c)}^{m+2} = I_{r, j}^{m+1}$. -/
theorem exists_gridChild_image_eq_of_gridInterval_subset_gridDomain (g : GenAffineRFIF)
    (r : Fin g.sccCount) (m : ℕ) (i j : Fin (g.gridCount r m))
    (hsub : g.gridInterval r m j ⊆ g.gridDomain r m i) :
    ∃ c : Fin (g.period r),
      g.L (g.gridOwner r m i) '' g.gridInterval r m j =
        g.gridInterval r (m + 1) (g.gridChild r m i c) ∧
      g.gridDomain r (m + 1) (g.gridChild r m i c) = g.gridInterval r m j := by
  let n := g.gridOwner r m i
  have hn : n ∈ g.toRFIFData.scc r := g.gridOwner_mem_scc r m i
  have hJD : g.gridInterval r m j ⊆ g.domainInterval n :=
    hsub.trans (g.gridDomain_subset_domainInterval r m i)
  have hstep : g.stepLen = (g.period r : ℝ) ^ m * g.gridLen r m :=
    g.stepLen_eq_pow_mul_gridLen r m
  have hlen_m := g.gridLen_pos r m
  set p := g.gridGlobalPos r m j
  have hp_sub : Icc (g.x 0 + (p : ℝ) * g.gridLen r m)
      (g.x 0 + ((p : ℝ) + 1) * g.gridLen r m) ⊆ g.domainInterval n := by
    rw [← g.gridInterval_eq_global r m j]; exact hJD
  have h_l : g.x (g.l n) ≤ g.x 0 + (p : ℝ) * g.gridLen r m :=
    (hp_sub (left_mem_Icc.mpr (by linarith))).1
  have h_r : g.x 0 + ((p : ℝ) + 1) * g.gridLen r m ≤ g.x (g.r n) :=
    (hp_sub (right_mem_Icc.mpr (by linarith))).2
  rw [g.x_eq_add_mul_stepLen (g.l n), hstep] at h_l
  rw [g.x_eq_add_mul_stepLen (g.r n), hstep] at h_r
  have hp_lo : (g.l n).1 * g.period r ^ m ≤ p := by
    have : ((g.l n).1 : ℝ) * (g.period r : ℝ) ^ m ≤ (p : ℝ) := by nlinarith
    exact_mod_cast this
  have hp_hi : p + 1 ≤ (g.r n).1 * g.period r ^ m := by
    have : (p : ℝ) + 1 ≤ ((g.r n).1 : ℝ) * (g.period r : ℝ) ^ m := by nlinarith
    exact_mod_cast this
  obtain ⟨i', hown_i', him⟩ := g.image_L_gridCell r m hn p hp_lo hp_hi
  rw [← g.gridInterval_eq_global r m j] at him
  obtain ⟨i₀, c, rfl⟩ := g.exists_gridChild_eq r m i'
  have hi_eq : i₀ = i := by
    by_contra hne
    have hsub_i : g.gridInterval r (m + 1) (g.gridChild r m i₀ c) ⊆ g.gridInterval r m i := by
      rw [← him, ← g.image_L_gridDomain r m i]
      exact image_mono hsub
    have hsub_i0 : g.gridInterval r (m + 1) (g.gridChild r m i₀ c) ⊆ g.gridInterval r m i₀ :=
      g.gridInterval_gridChild_subset r m i₀ c
    obtain ⟨z, hz⟩ := g.gridInterval_interior_nonempty r (m + 1) (g.gridChild r m i₀ c)
    have hemp := g.gridInterval_disjoint_interior r m hne
    rw [interior_inter] at hemp
    exact (hemp ▸ ⟨interior_mono hsub_i0 hz, interior_mono hsub_i hz⟩ : z ∈ (∅ : Set ℝ))
  subst hi_eq
  refine ⟨c, him, ?_⟩
  rw [gridDomain_def, g.gridOwner_gridChild, ← him]
  exact g.image_domainMapInv_image_L n hJD

/-- Reverse transport: if $D_{r, \mathrm{child}(i, c)}^{m+2} = I_{r, j}^{m+1}$, then
$I_{r, j}^{m+1} \subseteq D_{r, i}^{m+1}$ and
$L_{\mathrm{owner}(i)}(I_{r, j}^{m+1}) = I_{r, \mathrm{child}(i, c)}^{m+2}$. -/
theorem gridInterval_subset_gridDomain_of_gridDomain_gridChild_eq (g : GenAffineRFIF)
    (r : Fin g.sccCount) (m : ℕ) {i j : Fin (g.gridCount r m)} {c : Fin (g.period r)}
    (heq : g.gridDomain r (m + 1) (g.gridChild r m i c) = g.gridInterval r m j) :
    g.gridInterval r m j ⊆ g.gridDomain r m i ∧
      g.L (g.gridOwner r m i) '' g.gridInterval r m j =
        g.gridInterval r (m + 1) (g.gridChild r m i c) := by
  have hsub : g.gridInterval r m j ⊆ g.gridDomain r m i := by
    rw [← heq, gridDomain_def, gridDomain_def, g.gridOwner_gridChild]
    exact image_mono (g.gridInterval_gridChild_subset r m i c)
  have him : g.L (g.gridOwner r m i) '' g.gridInterval r m j =
      g.gridInterval r (m + 1) (g.gridChild r m i c) := by
    rw [← heq, ← g.gridOwner_gridChild r m i c]
    exact g.image_L_gridDomain r (m + 1) (g.gridChild r m i c)
  exact ⟨hsub, him⟩

/-- Uniqueness of the child slot `c` realizing `D_{r, child(i, c)}^{m+2} = I_{r, j}^{m+1}`. -/
theorem gridChild_unique_of_gridDomain_eq (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {i j : Fin (g.gridCount r m)} {c₁ c₂ : Fin (g.period r)}
    (h₁ : g.gridDomain r (m + 1) (g.gridChild r m i c₁) = g.gridInterval r m j)
    (h₂ : g.gridDomain r (m + 1) (g.gridChild r m i c₂) = g.gridInterval r m j) :
    c₁ = c₂ := by
  have him₁ := (g.gridInterval_subset_gridDomain_of_gridDomain_gridChild_eq r m h₁).2
  have him₂ := (g.gridInterval_subset_gridDomain_of_gridDomain_gridChild_eq r m h₂).2
  have heqI : g.gridInterval r (m + 1) (g.gridChild r m i c₁) =
      g.gridInterval r (m + 1) (g.gridChild r m i c₂) := him₁.symm.trans him₂
  have hchild := g.eq_of_gridInterval_eq r (m + 1) heqI
  exact (Prod.mk.inj ((g.gridChild_injective r m) hchild)).2

/-- If $i \in \Theta_{r, m+1}$, $j \in \Theta_{r, m+1}$, and
$D_{r, \mathrm{child}(i, c)}^{m+2} = I_{r, j}^{m+1}$, then
$\mathrm{child}(i, c) \in \Theta_{r, m+2}$. -/
theorem mem_thetaSet_succ_of_gridDomain_eq (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {i j : Fin (g.gridCount r m)} (hj : j ∈ g.thetaSet r m) {c : Fin (g.period r)}
    (heq : g.gridDomain r (m + 1) (g.gridChild r m i c) = g.gridInterval r m j) :
    g.gridChild r m i c ∈ g.thetaSet r (m + 1) := by
  have ⟨hsub, him⟩ := g.gridInterval_subset_gridDomain_of_gridDomain_gridChild_eq r m heq
  rw [mem_thetaSet_iff, ← him]
  exact (g.mem_basicIntervalSet_succ r (m + 1) _).mpr
    ⟨g.gridOwner r m i, g.gridOwner_mem_scc r m i, g.gridInterval r m j,
      (g.mem_thetaSet_iff r m j).mp hj, hsub.trans (g.gridDomain_subset_domainInterval r m i), rfl⟩

/-- Conversely, every $i' \in \Theta_{r, m+2}$ has $i' = \mathrm{child}(i, c)$ with
$i \in \Theta_{r, m+1}$ and $D_{r, i'}^{m+2} = I_{r, j}^{m+1}$ for some $j \in \Theta_{r, m+1}$.
-/
theorem exists_mem_thetaSet_gridDomain_eq_of_mem_thetaSet_succ (g : GenAffineRFIF)
    (r : Fin g.sccCount) (m : ℕ) {i' : Fin (g.gridCount r (m + 1))}
    (hi' : i' ∈ g.thetaSet r (m + 1)) :
    ∃ (i : Fin (g.gridCount r m)) (c : Fin (g.period r)) (j : Fin (g.gridCount r m)),
      i ∈ g.thetaSet r m ∧ j ∈ g.thetaSet r m ∧
        i' = g.gridChild r m i c ∧ g.gridDomain r (m + 1) i' = g.gridInterval r m j := by
  obtain ⟨i, hi, c, rfl⟩ := (g.mem_thetaTilde_iff r m i').mp
    (g.thetaSet_succ_subset_thetaTilde r m hi')
  have hB : g.gridInterval r (m + 1) (g.gridChild r m i c) ∈ g.basicIntervalSet r (m + 2) :=
    (g.mem_thetaSet_iff r (m + 1) _).mp hi'
  rw [g.mem_basicIntervalSet_succ r (m + 1)] at hB
  rcases hB with ⟨n, _, F, hF, hFD, hLF⟩
  obtain ⟨j, rfl⟩ := g.exists_gridInterval_of_mem_basicIntervalSet r m hF
  have hsub_n : g.gridInterval r (m + 1) (g.gridChild r m i c) ⊆ g.subinterval n := by
    rw [hLF]; exact (image_mono hFD).trans (g.hL_bij n).image_eq.subset
  have hn_eq : n = g.gridOwner r (m + 1) (g.gridChild r m i c) :=
    g.eq_gridOwner_of_gridInterval_subset r (m + 1) _ hsub_n
  subst hn_eq
  refine ⟨i, c, j, hi, (g.mem_thetaSet_iff r m j).mpr hF, rfl, ?_⟩
  rw [gridDomain_def, hLF, g.image_domainMapInv_image_L _ hFD]

end ChildDomainCorrespondence

section EquivalentCrit

/-- **Lemma `lem:equivalent-cr`** (`L540-L573`): equivalence of the invariant-domain criteria on
each SCC $\Lambda_r$. -/
theorem equivalent_cr_tfae (g : GenAffineRFIF) (r : Fin g.sccCount) :
    List.TFAE
      [ (⋃ n ∈ g.toRFIFData.scc r, g.domainInterval n) =
          (⋃ n ∈ g.toRFIFData.scc r, g.subinterval n),
        g.basicSet r 1 = g.basicSet r 2,
        ∀ k ≥ 1, g.basicSet r k = g.basicSet r (k + 1),
        g.limitBasicSet r = g.basicSet r 1,
        ∀ m : ℕ, g.thetaSet r (m + 1) = g.thetaTilde r m ] := by
  tfae_have 1 → 3 := fun h1 ↦ by
    have h01 : g.basicSet r 0 = g.basicSet r 1 := by
      rw [g.basicSet_zero r, g.basicSet_one r, h1]
    have hall : ∀ k : ℕ, g.basicSet r k = g.basicSet r 0 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [basicSet_succ, ih, ← basicSet_succ, ← h01]
    intro k _
    rw [hall k, hall (k + 1)]
  tfae_have 3 → 2 := fun h3 ↦ h3 1 le_rfl
  tfae_have 2 → 1 := fun h2 ↦ by
    rw [← g.basicSet_zero r, ← g.basicSet_one r]
    refine Subset.antisymm ?_ (g.basicSet_one_subset_zero r)
    rw [basicSet_zero]
    refine iUnion₂_subset fun n hn ↦ ?_
    have hI_int_sub :
        interior (g.subinterval n) ⊆ g.L n '' (g.basicSet r 1 ∩ g.domainInterval n) := by
      have hI_sub_B2 : g.subinterval n ⊆ g.basicSet r 2 := by
        rw [← h2, basicSet_one]
        exact subset_iUnion₂_of_subset n hn Subset.rfl
      intro y hy
      have hyB2 : y ∈ g.basicSet r 2 := hI_sub_B2 (interior_subset hy)
      rw [basicSet_succ] at hyB2
      obtain ⟨q, hq, u, hu, rfl⟩ := mem_iUnion₂.mp hyB2
      by_cases hqn : q = n
      · subst hqn; exact ⟨u, hu, rfl⟩
      · exfalso
        have hLu_Iq : g.L q u ∈ g.subinterval q := (g.hL_bij q).mapsTo hu.2
        rw [RFIFData.subinterval_def, interior_Icc] at hy
        rw [RFIFData.mem_subinterval_iff] at hLu_Iq
        rcases lt_or_gt_of_ne hqn with hlt | hgt
        · have hle := g.hx.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
          linarith [hy.1, hLu_Iq.2]
        · have hle := g.hx.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
          linarith [hy.2, hLu_Iq.1]
    have hD_int_sub : interior (g.domainInterval n) ⊆ g.basicSet r 1 := by
      intro u hu
      have huD : u ∈ g.domainInterval n := interior_subset hu
      have hLu_int : g.L n u ∈ interior (g.subinterval n) := by
        rcases g.domainMap_cases n with ⟨ha, hL_form, _, hprod⟩ | ⟨ha, hL_form, _, hprod⟩
        · rw [RFIFData.domainInterval_def, interior_Icc] at hu
          rw [RFIFData.subinterval_def, interior_Icc, hL_form]
          constructor <;> nlinarith [hu.1, hu.2]
        · rw [RFIFData.domainInterval_def, interior_Icc] at hu
          rw [RFIFData.subinterval_def, interior_Icc, hL_form]
          constructor <;> nlinarith [hu.1, hu.2]
      obtain ⟨w, hw, hwL⟩ := hI_int_sub hLu_int
      have hw_eq : w = u := (g.hL_bij n).injOn hw.2 huD hwL
      exact hw_eq ▸ hw.1
    have hD_sub_B1 : g.domainInterval n ⊆ g.basicSet r 1 := by
      have hcl : closure (interior (g.domainInterval n)) = g.domainInterval n := by
        rw [RFIFData.domainInterval_def, interior_Icc,
          closure_Ioo (g.toRFIFData.x_l_lt_r n).ne]
      rw [← hcl]
      exact (g.isClosed_basicSet r 1).closure_subset_iff.mpr hD_int_sub
    exact hD_sub_B1
  tfae_have 3 → 4 := fun h3 ↦ by
    have hall : ∀ k ≥ 1, g.basicSet r k = g.basicSet r 1 := fun k hk ↦ by
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hk with h1 | hgt
        · have hk0 : k = 0 := by omega
          subst hk0; rfl
        · rw [← h3 k (by omega), ih (by omega)]
    ext x
    simp only [mem_limitBasicSet_iff]
    exact ⟨fun h ↦ h 1, fun h k ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact g.basicSet_one_subset_zero r h
      · exact (hall k hk).symm ▸ h⟩
  tfae_have 4 → 2 := fun h4 ↦ by
    refine Subset.antisymm ?_ (g.basicSet_succ_subset r 1)
    rw [← h4]
    exact g.limitBasicSet_subset_basicSet r 2
  tfae_have 3 → 5 := fun h3 m ↦ by
    ext i'
    rw [g.mem_thetaSet_iff_subset_basicSet r (m + 1) i',
      g.mem_thetaTilde_iff_subset_basicSet r m i', ← h3 (m + 1) (by omega)]
  tfae_have 5 → 2 := fun h5 ↦ by
    refine Subset.antisymm ?_ (g.basicSet_succ_subset r 1)
    rw [← g.sUnion_basicIntervalSet_one r, g.sUnion_basicIntervalSet_succ r 0]
    have h2 : ⋃ i' ∈ g.thetaTilde r 0, g.gridInterval r 1 i' =
        ⋃ i ∈ g.thetaSet r 0, g.gridInterval r 0 i := by
      ext x
      simp only [mem_iUnion, mem_thetaTilde_iff, exists_prop]
      constructor
      · rintro ⟨i', ⟨i, hi, c, rfl⟩, hx⟩
        exact ⟨i, hi, g.gridInterval_gridChild_subset r 0 i c hx⟩
      · rintro ⟨i, hi, hx⟩
        rw [← g.iUnion_gridInterval_gridChild r 0 i] at hx
        obtain ⟨c, hc⟩ := mem_iUnion.mp hx
        exact ⟨g.gridChild r 0 i c, ⟨i, hi, c, rfl⟩, hc⟩
    rw [← h2, ← h5 0, ← g.sUnion_basicIntervalSet_succ r 1]
    exact g.sUnion_basicIntervalSet_subset_basicSet r 2
  tfae_finish

end EquivalentCrit

end GenAffineRFIF

end Papers.arxiv_2510_02754
