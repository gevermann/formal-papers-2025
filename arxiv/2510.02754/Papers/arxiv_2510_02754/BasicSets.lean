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

public import Papers.arxiv_2510_02754.Existence

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Basic Sets, Basic Intervals, and Affine Endpoints for Generalized Affine RFIFs

Formalizes the ordered SCC enumeration $a_{r,0} < \dots < a_{r,d_r-1}$, endpoint-preserving and
endpoint-reversing formulas for the affine contractions $L_n$, the underlying local IFS operator
$W_{\mathrm{local}, r}$, the $k$-th basic sets $B_{r,k}$, limit sets $K_r$, and basic interval
families $\mathcal{B}_{r,k}$.

## Main declarations

- `Papers.arxiv_2510_02754.GenAffineRFIF.sccCard`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.sccElem`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.domainMap_cases`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.image_L_Icc`
- `Papers.arxiv_2510_02754.GenAffineRFIF.localHutchinson`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.basicSet`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.limitBasicSet`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.basicIntervalSet`

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 2.1 (`L330-L359`, `eq:B-rk-RecRelation`)
-/

public section

namespace Papers.arxiv_2510_02754

open Set

namespace GenAffineRFIF

section SCCOrdering

/-- Explicit step-length formula $\Delta = (x_N - x_0) / N$. -/
theorem stepLen_eq (g : GenAffineRFIF) :
    g.stepLen = (g.x (Fin.last g.N) - g.x 0) / g.N := by
  have hlast := g.x_eq_add_mul_stepLen (Fin.last g.N)
  have hN : (g.N : ℝ) ≠ 0 := (Nat.cast_pos.mpr g.toRFIFData.N_pos).ne'
  rw [Fin.val_last] at hlast
  exact (eq_div_iff hN).mpr (by linarith)

/-- Cardinality $d_r = |\Lambda_r|$ of the $r$-th strongly connected component. -/
@[expose]
noncomputable def sccCard (g : GenAffineRFIF) (r : Fin g.sccCount) : ℕ :=
  (g.toRFIFData.scc r).card

/-- Strict positivity $0 < d_r$ of the SCC cardinality. -/
theorem sccCard_pos (g : GenAffineRFIF) (r : Fin g.sccCount) : 0 < g.sccCard r := by
  have hscc := g.toRFIFData.isSCC_scc r
  rw [isSCC_def, isStronglyConnectedSet_def] at hscc
  exact Finset.card_pos.mpr hscc.1.1

instance instNeZeroSccCard (g : GenAffineRFIF) (r : Fin g.sccCount) : NeZero (g.sccCard r) :=
  ⟨(g.sccCard_pos r).ne'⟩

instance instNonemptyFinSccCard (g : GenAffineRFIF) (r : Fin g.sccCount) :
    Nonempty (Fin (g.sccCard r)) :=
  ⟨⟨0, g.sccCard_pos r⟩⟩

/-- The sorted enumeration $a_{r,0} < a_{r,1} < \dots < a_{r, d_r - 1}$ of $\Lambda_r$. -/
noncomputable def sccElem (g : GenAffineRFIF) (r : Fin g.sccCount) :
    Fin (g.sccCard r) ↪o Fin g.N :=
  (g.toRFIFData.scc r).orderEmbOfFin rfl

/-- Every `g.sccElem r t` belongs to `g.toRFIFData.scc r`. -/
theorem sccElem_mem_scc (g : GenAffineRFIF) (r : Fin g.sccCount) (t : Fin (g.sccCard r)) :
    g.sccElem r t ∈ g.toRFIFData.scc r :=
  Finset.orderEmbOfFin_mem (g.toRFIFData.scc r) rfl t

/-- Every element of $\Lambda_r$ equals `g.sccElem r t` for some `t`. -/
theorem exists_sccElem_eq_of_mem_scc (g : GenAffineRFIF) (r : Fin g.sccCount) {n : Fin g.N}
    (hn : n ∈ g.toRFIFData.scc r) : ∃ t : Fin (g.sccCard r), g.sccElem r t = n := by
  have hmem : n ∈ Set.range (g.sccElem r) := by
    unfold sccElem sccCard
    rw [Finset.range_orderEmbOfFin]
    exact hn
  exact hmem

/-- Exact length formula $|I_n| = \Delta$ for every $n \in \mathrm{Fin}\, N$. -/
theorem subinterval_len_eq (g : GenAffineRFIF) (n : Fin g.N) :
    g.x n.succ - g.x n.castSucc = g.stepLen := by
  rw [g.stepLen_eq]
  exact g.hA1 n

/-- Exact length formula $|D_n| = T_r \Delta$ for every $n \in \Lambda_r$. -/
theorem domainInterval_len_eq (g : GenAffineRFIF) (r : Fin g.sccCount) {n : Fin g.N}
    (hn : n ∈ g.toRFIFData.scc r) :
    g.x (g.r n) - g.x (g.l n) = (g.period r : ℝ) * g.stepLen := by
  have hr := g.length_ratio_eq_period r hn
  rw [g.subinterval_len_eq n] at hr
  exact (div_eq_iff g.stepLen_pos.ne').mp hr

/-- Exact index span $r(n) - \ell(n) = T_r$ for every $n \in \Lambda_r$. -/
theorem r_sub_l_eq_period (g : GenAffineRFIF) (r : Fin g.sccCount) {n : Fin g.N}
    (hn : n ∈ g.toRFIFData.scc r) : (g.r n).1 - (g.l n).1 = g.period r := by
  have hdiff : g.x (g.r n) - g.x (g.l n) =
      (((g.r n).1 - (g.l n).1 : ℕ) : ℝ) * g.stepLen := by
    have hle : (g.l n).1 ≤ (g.r n).1 := (g.hlr n).le
    rw [g.x_eq_add_mul_stepLen (g.r n), g.x_eq_add_mul_stepLen (g.l n), Nat.cast_sub hle]
    ring
  have hcast : (((g.r n).1 - (g.l n).1 : ℕ) : ℝ) * g.stepLen = (g.period r : ℝ) * g.stepLen := by
    rw [← hdiff, g.domainInterval_len_eq r hn]
  exact_mod_cast (mul_right_cancel₀ g.stepLen_pos.ne' hcast)

end SCCOrdering

section AffineEndpoints

/-- Explicit endpoint-preserving or endpoint-reversing representation of `g.L n` and
`g.toRFIFData.domainMapInv n` on `g.subinterval n`. -/
theorem domainMap_cases (g : GenAffineRFIF) (n : Fin g.N) :
    (0 < g.a n ∧
      (∀ u, g.L n u = g.x n.castSucc + g.a n * (u - g.x (g.l n))) ∧
      (∀ v ∈ g.toRFIFData.subinterval n,
        g.toRFIFData.domainMapInv n v = g.x (g.l n) + (v - g.x n.castSucc) / g.a n) ∧
      g.a n * (g.x (g.r n) - g.x (g.l n)) = g.x n.succ - g.x n.castSucc) ∨
    (g.a n < 0 ∧
      (∀ u, g.L n u = g.x n.succ + g.a n * (u - g.x (g.l n))) ∧
      (∀ v ∈ g.toRFIFData.subinterval n,
        g.toRFIFData.domainMapInv n v = g.x (g.l n) + (v - g.x n.succ) / g.a n) ∧
      (-g.a n) * (g.x (g.r n) - g.x (g.l n)) = g.x n.succ - g.x n.castSucc) := by
  have ha_ne : g.a n ≠ 0 := g.a_ne_zero n
  have hDx : 0 < g.x (g.r n) - g.x (g.l n) := sub_pos.mpr (g.toRFIFData.x_l_lt_r n)
  have hbij := g.hL_bij n
  have hl_mem : g.L n (g.x (g.l n)) ∈ g.toRFIFData.subinterval n :=
    hbij.mapsTo (left_mem_Icc.mpr (g.toRFIFData.x_l_lt_r n).le)
  have hr_mem : g.L n (g.x (g.r n)) ∈ g.toRFIFData.subinterval n :=
    hbij.mapsTo (right_mem_Icc.mpr (g.toRFIFData.x_l_lt_r n).le)
  have h_abs := g.abs_a_eq n
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · right
    have hprod : (-g.a n) * (g.x (g.r n) - g.x (g.l n)) = g.x n.succ - g.x n.castSucc := by
      rw [← abs_of_neg ha_neg, h_abs, div_mul_cancel₀ _ hDx.ne']
    have hL_diff : g.L n (g.x (g.l n)) - g.L n (g.x (g.r n)) = g.x n.succ - g.x n.castSucc := by
      rw [g.hL_eq, g.hL_eq]
      calc g.a n * g.x (g.l n) + g.b n - (g.a n * g.x (g.r n) + g.b n)
          = (-g.a n) * (g.x (g.r n) - g.x (g.l n)) := by ring
        _ = g.x n.succ - g.x n.castSucc := hprod
    have hl_eq : g.L n (g.x (g.l n)) = g.x n.succ := by
      linarith [hl_mem.1, hl_mem.2, hr_mem.1, hr_mem.2]
    have hL_form : ∀ u, g.L n u = g.x n.succ + g.a n * (u - g.x (g.l n)) := fun u ↦ by
      rw [← hl_eq, g.hL_eq, g.hL_eq]; ring
    refine ⟨ha_neg, hL_form, fun v hv ↦ ?_, hprod⟩
    have hv_eq := g.toRFIFData.domainMap_domainMapInv n hv
    rw [hL_form] at hv_eq
    have hmul : (g.toRFIFData.domainMapInv n v - g.x (g.l n)) * g.a n = v - g.x n.succ := by
      linarith [hv_eq]
    rw [← hmul, mul_div_cancel_right₀ _ ha_neg.ne, add_sub_cancel]
  · left
    have hprod : g.a n * (g.x (g.r n) - g.x (g.l n)) = g.x n.succ - g.x n.castSucc := by
      rw [← abs_of_pos ha_pos, h_abs, div_mul_cancel₀ _ hDx.ne']
    have hL_diff : g.L n (g.x (g.r n)) - g.L n (g.x (g.l n)) = g.x n.succ - g.x n.castSucc := by
      rw [g.hL_eq, g.hL_eq]
      calc g.a n * g.x (g.r n) + g.b n - (g.a n * g.x (g.l n) + g.b n)
          = g.a n * (g.x (g.r n) - g.x (g.l n)) := by ring
        _ = g.x n.succ - g.x n.castSucc := hprod
    have hl_eq : g.L n (g.x (g.l n)) = g.x n.castSucc := by
      linarith [hl_mem.1, hl_mem.2, hr_mem.1, hr_mem.2]
    have hL_form : ∀ u, g.L n u = g.x n.castSucc + g.a n * (u - g.x (g.l n)) := fun u ↦ by
      rw [← hl_eq, g.hL_eq, g.hL_eq]; ring
    refine ⟨ha_pos, hL_form, fun v hv ↦ ?_, hprod⟩
    have hv_eq := g.toRFIFData.domainMap_domainMapInv n hv
    rw [hL_form] at hv_eq
    have hmul : (g.toRFIFData.domainMapInv n v - g.x (g.l n)) * g.a n = v - g.x n.castSucc := by
      linarith [hv_eq]
    rw [← hmul, mul_div_cancel_right₀ _ ha_pos.ne', add_sub_cancel]

/-- Image of a closed interval `Icc c d` under `g.L n`. -/
theorem image_L_Icc (g : GenAffineRFIF) (n : Fin g.N) (c d : ℝ) :
    g.L n '' Icc c d =
      if 0 < g.a n then Icc (g.L n c) (g.L n d) else Icc (g.L n d) (g.L n c) := by
  have ha_ne := g.a_ne_zero n
  split_ifs with ha
  · ext y
    simp only [mem_image, mem_Icc, g.hL_eq]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨(y - g.b n) / g.a n, ⟨?_, ?_⟩, ?_⟩
      · exact (le_div_iff₀ ha).mpr (by linarith)
      · exact (div_le_iff₀ ha).mpr (by linarith)
      · field_simp [ha.ne']; ring
  · have ha_neg : g.a n < 0 := lt_of_le_of_ne (not_lt.mp ha) ha_ne
    ext y
    simp only [mem_image, mem_Icc, g.hL_eq]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨(y - g.b n) / g.a n, ⟨?_, ?_⟩, ?_⟩
      · exact (le_div_iff_of_neg ha_neg).mpr (by linarith)
      · exact (div_le_iff_of_neg ha_neg).mpr (by linarith)
      · field_simp [ha_neg.ne]; ring

/-- Image of `L_n '' J` under `L_n^{-1}` recovers `J` when `J ⊆ D_n`. -/
theorem image_domainMapInv_image_L (g : GenAffineRFIF) (n : Fin g.N) {J : Set ℝ}
    (hJ : J ⊆ g.domainInterval n) :
    g.toRFIFData.domainMapInv n '' (g.L n '' J) = J := by
  ext u
  simp only [mem_image]
  constructor
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    rwa [g.toRFIFData.domainMapInv_domainMap n (hJ hv)]
  · intro hu
    exact ⟨g.L n u, ⟨u, hu, rfl⟩, g.toRFIFData.domainMapInv_domainMap n (hJ hu)⟩

end AffineEndpoints

section BasicSetsAndIntervals

/-- Local Hutchinson–Barnsley operator $W_{\mathrm{local}, r}(A) = \bigcup_{n \in \Lambda_r}
L_n(A \cap D_n)$. -/
@[expose]
def localHutchinson (g : GenAffineRFIF) (r : Fin g.sccCount) (A : Set ℝ) : Set ℝ :=
  ⋃ n ∈ g.toRFIFData.scc r, g.L n '' (A ∩ g.domainInterval n)

/-- The $k$-th basic set $B_{r,k}$ of the local IFS $\{L_n : n \in \Lambda_r\}$
(`eq:B-rk-RecRelation`). -/
@[expose]
def basicSet (g : GenAffineRFIF) (r : Fin g.sccCount) : ℕ → Set ℝ
  | 0 => ⋃ n ∈ g.toRFIFData.scc r, g.domainInterval n
  | k + 1 => g.localHutchinson r (g.basicSet r k)

/-- Unfolding of $B_{r,0}$. -/
theorem basicSet_zero (g : GenAffineRFIF) (r : Fin g.sccCount) :
    g.basicSet r 0 = ⋃ n ∈ g.toRFIFData.scc r, g.domainInterval n :=
  rfl

/-- Unfolding of $B_{r, k+1}$. -/
theorem basicSet_succ (g : GenAffineRFIF) (r : Fin g.sccCount) (k : ℕ) :
    g.basicSet r (k + 1) =
      ⋃ n ∈ g.toRFIFData.scc r, g.L n '' (g.basicSet r k ∩ g.domainInterval n) :=
  rfl

/-- Explicit description $B_{r,1} = \bigcup_{n \in \Lambda_r} I_n$. -/
theorem basicSet_one (g : GenAffineRFIF) (r : Fin g.sccCount) :
    g.basicSet r 1 = ⋃ n ∈ g.toRFIFData.scc r, g.subinterval n := by
  simp only [basicSet_succ, basicSet_zero]
  refine iUnion₂_congr fun n hn ↦ ?_
  have hsub : g.domainInterval n ⊆ ⋃ m ∈ g.toRFIFData.scc r, g.domainInterval m :=
    subset_biUnion_of_mem hn
  rw [inter_eq_self_of_subset_right hsub]
  exact (g.hL_bij n).image_eq

/-- For every $n \in \Lambda_r$, there exists $m \in \Lambda_r$ with $I_n \subseteq D_m$. -/
theorem exists_mem_scc_subinterval_subset_domainInterval (g : GenAffineRFIF) (r : Fin g.sccCount)
    {n : Fin g.N} (hn : n ∈ g.toRFIFData.scc r) :
    ∃ m ∈ g.toRFIFData.scc r, g.subinterval n ⊆ g.domainInterval m := by
  have hscc := g.toRFIFData.isSCC_scc r
  rw [isSCC_def, isStronglyConnectedSet_def] at hscc
  have hp : HasPathIn g.toRFIFData (g.toRFIFData.scc r : Set (Fin g.N)) n n :=
    hscc.1.2 n hn n hn
  obtain ⟨t, seq, ht, h0, _, hmem, hadj⟩ :=
    (hasPathIn_iff_exists_seq g.toRFIFData _ n n).mp hp
  refine ⟨seq 1, hmem 1 ht, ?_⟩
  have hadj1 := hadj 1 le_rfl ht
  rw [Nat.sub_self, h0, rfifDigraph_adj] at hadj1
  exact hadj1

/-- $B_{r,1} \subseteq B_{r,0}$. -/
theorem basicSet_one_subset_zero (g : GenAffineRFIF) (r : Fin g.sccCount) :
    g.basicSet r 1 ⊆ g.basicSet r 0 := by
  rw [basicSet_one, basicSet_zero]
  refine iUnion₂_subset fun n hn ↦ ?_
  obtain ⟨m, hm, hsub⟩ := g.exists_mem_scc_subinterval_subset_domainInterval r hn
  exact hsub.trans (subset_biUnion_of_mem hm)

/-- Monotonicity of `localHutchinson`. -/
theorem localHutchinson_mono (g : GenAffineRFIF) (r : Fin g.sccCount) {A B : Set ℝ} (hAB : A ⊆ B) :
    g.localHutchinson r A ⊆ g.localHutchinson r B :=
  iUnion₂_mono fun _ _ ↦ image_mono (inter_subset_inter_left _ hAB)

/-- Decreasing inclusion $B_{r, k+1} \subseteq B_{r, k}$ (`L342`). -/
theorem basicSet_succ_subset (g : GenAffineRFIF) (r : Fin g.sccCount) (k : ℕ) :
    g.basicSet r (k + 1) ⊆ g.basicSet r k := by
  induction k with
  | zero => exact g.basicSet_one_subset_zero r
  | succ k ih => exact g.localHutchinson_mono r ih

/-- Decreasing inclusion $B_{r, k'} \subseteq B_{r, k}$ for $k \le k'$. -/
theorem basicSet_antitone (g : GenAffineRFIF) (r : Fin g.sccCount) :
    Antitone (g.basicSet r) :=
  antitone_nat_of_succ_le (g.basicSet_succ_subset r)

/-- Compactness of every $B_{r, k}$. -/
theorem isCompact_basicSet (g : GenAffineRFIF) (r : Fin g.sccCount) (k : ℕ) :
    IsCompact (g.basicSet r k) := by
  induction k with
  | zero =>
    rw [basicSet_zero]
    exact (g.toRFIFData.scc r).isCompact_biUnion fun _ _ ↦ isCompact_Icc
  | succ k ih =>
    rw [basicSet_succ]
    refine (g.toRFIFData.scc r).isCompact_biUnion fun n _ ↦ ?_
    exact (ih.inter_right isClosed_Icc).image_of_continuousOn
      ((g.hL_cont n).mono inter_subset_right)

/-- Closedness of every $B_{r, k}$. -/
theorem isClosed_basicSet (g : GenAffineRFIF) (r : Fin g.sccCount) (k : ℕ) :
    IsClosed (g.basicSet r k) :=
  (g.isCompact_basicSet r k).isClosed

/-- Every basic set $B_{r, k}$ is contained in $[x_0, x_N]$. -/
theorem basicSet_subset_total (g : GenAffineRFIF) (r : Fin g.sccCount) (k : ℕ) :
    g.basicSet r k ⊆ g.totalInterval := by
  refine (g.basicSet_antitone r (Nat.zero_le k)).trans ?_
  rw [basicSet_zero]
  exact iUnion₂_subset fun n _ ↦ g.domainInterval_subset_total n

/-- Family $\mathcal{B}_{r, k}$ of $k$-th level basic intervals (`L345-L348`). -/
def basicIntervalSet (g : GenAffineRFIF) (r : Fin g.sccCount) : ℕ → Set (Set ℝ)
  | 0 => {E | ∃ n ∈ g.toRFIFData.scc r, E = g.domainInterval n}
  | k + 1 => {E | ∃ n ∈ g.toRFIFData.scc r, ∃ F ∈ g.basicIntervalSet r k,
      F ⊆ g.domainInterval n ∧ E = g.L n '' F}

/-- Membership characterization for $\mathcal{B}_{r, 0}$. -/
@[simp]
theorem mem_basicIntervalSet_zero (g : GenAffineRFIF) (r : Fin g.sccCount) (E : Set ℝ) :
    E ∈ g.basicIntervalSet r 0 ↔ ∃ n ∈ g.toRFIFData.scc r, E = g.domainInterval n :=
  Iff.rfl

/-- Membership characterization for $\mathcal{B}_{r, k+1}$. -/
@[simp]
theorem mem_basicIntervalSet_succ (g : GenAffineRFIF) (r : Fin g.sccCount) (k : ℕ) (E : Set ℝ) :
    E ∈ g.basicIntervalSet r (k + 1) ↔
      ∃ n ∈ g.toRFIFData.scc r, ∃ F ∈ g.basicIntervalSet r k,
        F ⊆ g.domainInterval n ∧ E = g.L n '' F :=
  Iff.rfl

/-- Characterization $\mathcal{B}_{r, 1} = \{I_n : n \in \Lambda_r\}$ (`L349`). -/
theorem basicIntervalSet_one (g : GenAffineRFIF) (r : Fin g.sccCount) (E : Set ℝ) :
    E ∈ g.basicIntervalSet r 1 ↔ ∃ n ∈ g.toRFIFData.scc r, E = g.subinterval n := by
  unfold basicIntervalSet
  constructor
  · rintro ⟨n, hn, F, ⟨m, hm, rfl⟩, hsub, rfl⟩
    have hlen : g.x (g.r m) - g.x (g.l m) = g.x (g.r n) - g.x (g.l n) := by
      rw [g.domainInterval_len_eq r hm, g.domainInterval_len_eq r hn]
    have hDm_eq : g.domainInterval m = g.domainInterval n := by
      have h1 : g.x (g.l n) ≤ g.x (g.l m) := (hsub (left_mem_Icc.mpr (g.x_l_lt_r m).le)).1
      have h2 : g.x (g.r m) ≤ g.x (g.r n) := (hsub (right_mem_Icc.mpr (g.x_l_lt_r m).le)).2
      have hl_eq : g.x (g.l m) = g.x (g.l n) := by linarith
      have hr_eq : g.x (g.r m) = g.x (g.r n) := by linarith
      rw [RFIFData.domainInterval_def, RFIFData.domainInterval_def, hl_eq, hr_eq]
    rw [hDm_eq]
    exact ⟨n, hn, (g.hL_bij n).image_eq⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, g.domainInterval n, ⟨n, hn, rfl⟩, Subset.rfl, (g.hL_bij n).image_eq.symm⟩

/-- Every $E \in \mathcal{B}_{r, k}$ is nonempty. -/
theorem nonempty_of_mem_basicIntervalSet (g : GenAffineRFIF) (r : Fin g.sccCount) :
    ∀ k E, E ∈ g.basicIntervalSet r k → E.Nonempty
  | 0, _, h => by
    unfold basicIntervalSet at h
    rcases h with ⟨n, _, rfl⟩
    exact g.domainInterval_nonempty n
  | k + 1, _, h => by
    unfold basicIntervalSet at h
    rcases h with ⟨n, _, F, hF, _, rfl⟩
    exact (nonempty_of_mem_basicIntervalSet g r k F hF).image (g.L n)

/-- Every $E \in \mathcal{B}_{r, k}$ is contained in $B_{r, k}$. -/
theorem subset_basicSet_of_mem_basicIntervalSet (g : GenAffineRFIF) (r : Fin g.sccCount) :
    ∀ k E, E ∈ g.basicIntervalSet r k → E ⊆ g.basicSet r k
  | 0, _, h => by
    unfold basicIntervalSet at h
    rcases h with ⟨n, hn, rfl⟩
    exact subset_biUnion_of_mem hn
  | k + 1, _, h => by
    unfold basicIntervalSet at h
    rcases h with ⟨n, hn, F, hF, hFD, rfl⟩
    rw [basicSet_succ]
    refine (image_mono (subset_inter
      (subset_basicSet_of_mem_basicIntervalSet g r k F hF) hFD)).trans ?_
    exact subset_iUnion₂_of_subset n hn Subset.rfl

/-- $\bigcup \mathcal{B}_{r, k} \subseteq B_{r, k}$. -/
theorem sUnion_basicIntervalSet_subset_basicSet (g : GenAffineRFIF) (r : Fin g.sccCount) (k : ℕ) :
    ⋃₀ g.basicIntervalSet r k ⊆ g.basicSet r k :=
  sUnion_subset (g.subset_basicSet_of_mem_basicIntervalSet r k)

/-- Equality $\bigcup \mathcal{B}_{r, 0} = B_{r, 0}$. -/
theorem sUnion_basicIntervalSet_zero (g : GenAffineRFIF) (r : Fin g.sccCount) :
    ⋃₀ g.basicIntervalSet r 0 = g.basicSet r 0 := by
  ext x
  simp only [mem_sUnion, basicIntervalSet, mem_ofPred_eq, basicSet_zero, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨E, ⟨n, hn, rfl⟩, hx⟩; exact ⟨n, hn, hx⟩
  · rintro ⟨n, hn, hx⟩; exact ⟨g.domainInterval n, ⟨n, hn, rfl⟩, hx⟩

/-- Equality $\bigcup \mathcal{B}_{r, 1} = B_{r, 1}$. -/
theorem sUnion_basicIntervalSet_one (g : GenAffineRFIF) (r : Fin g.sccCount) :
    ⋃₀ g.basicIntervalSet r 1 = g.basicSet r 1 := by
  ext x
  simp only [mem_sUnion, basicIntervalSet_one, basicSet_one, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨E, ⟨n, hn, rfl⟩, hx⟩; exact ⟨n, hn, hx⟩
  · rintro ⟨n, hn, hx⟩; exact ⟨g.subinterval n, ⟨n, hn, rfl⟩, hx⟩

/-- Every $\mathcal{B}_{r, k}$ is nonempty. -/
theorem basicIntervalSet_nonempty (g : GenAffineRFIF) (r : Fin g.sccCount) (k : ℕ) :
    (g.basicIntervalSet r k).Nonempty := by
  have hscc := g.toRFIFData.isSCC_scc r
  rw [isSCC_def, isStronglyConnectedSet_def] at hscc
  induction k with
  | zero =>
    obtain ⟨n, hn⟩ := hscc.1.1
    exact ⟨g.domainInterval n, n, hn, rfl⟩
  | succ k ih =>
    rcases k with _ | k
    · obtain ⟨n, hn⟩ := hscc.1.1
      exact ⟨g.subinterval n, (g.basicIntervalSet_one r _).mpr ⟨n, hn, rfl⟩⟩
    · obtain ⟨E, hE⟩ := ih
      unfold basicIntervalSet at hE
      rcases hE with ⟨n, hn, F, hF, hFD, rfl⟩
      obtain ⟨m, hm, hnm⟩ := g.exists_mem_scc_subinterval_subset_domainInterval r hn
      have hsub : g.L n '' F ⊆ g.domainInterval m :=
        ((image_mono hFD).trans (g.hL_bij n).image_eq.subset).trans hnm
      exact ⟨g.L m '' (g.L n '' F), m, hm, g.L n '' F, ⟨n, hn, F, hF, hFD, rfl⟩, hsub, rfl⟩

/-- Every $B_{r, k}$ is nonempty. -/
theorem basicSet_nonempty (g : GenAffineRFIF) (r : Fin g.sccCount) (k : ℕ) :
    (g.basicSet r k).Nonempty := by
  obtain ⟨E, hE⟩ := g.basicIntervalSet_nonempty r k
  obtain ⟨x, hx⟩ := g.nonempty_of_mem_basicIntervalSet r k E hE
  exact ⟨x, g.subset_basicSet_of_mem_basicIntervalSet r k E hE hx⟩

/-- The limit set $K_r = \bigcap_{k=0}^\infty B_{r, k}$. -/
@[expose]
def limitBasicSet (g : GenAffineRFIF) (r : Fin g.sccCount) : Set ℝ :=
  ⋂ k : ℕ, g.basicSet r k

/-- Unfolding of $K_r$. -/
theorem limitBasicSet_def (g : GenAffineRFIF) (r : Fin g.sccCount) :
    g.limitBasicSet r = ⋂ k : ℕ, g.basicSet r k :=
  rfl

/-- Membership characterization for $K_r$. -/
@[simp]
theorem mem_limitBasicSet_iff (g : GenAffineRFIF) (r : Fin g.sccCount) (x : ℝ) :
    x ∈ g.limitBasicSet r ↔ ∀ k : ℕ, x ∈ g.basicSet r k :=
  mem_iInter

/-- $K_r \subseteq B_{r, k}$ for all $k$. -/
theorem limitBasicSet_subset_basicSet (g : GenAffineRFIF) (r : Fin g.sccCount) (k : ℕ) :
    g.limitBasicSet r ⊆ g.basicSet r k :=
  iInter_subset _ k

/-- Compactness of $K_r$. -/
theorem isCompact_limitBasicSet (g : GenAffineRFIF) (r : Fin g.sccCount) :
    IsCompact (g.limitBasicSet r) :=
  (g.isCompact_basicSet r 0).of_isClosed_subset
    (isClosed_iInter (g.isClosed_basicSet r)) (g.limitBasicSet_subset_basicSet r 0)

/-- Nonemptiness of $K_r$. -/
theorem limitBasicSet_nonempty (g : GenAffineRFIF) (r : Fin g.sccCount) :
    (g.limitBasicSet r).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (g.basicSet r) (g.basicSet_succ_subset r) (g.basicSet_nonempty r)
    (g.isCompact_basicSet r 0) (g.isClosed_basicSet r)

/-- $K_r \subseteq [x_0, x_N]$. -/
theorem limitBasicSet_subset_total (g : GenAffineRFIF) (r : Fin g.sccCount) :
    g.limitBasicSet r ⊆ g.totalInterval :=
  (g.limitBasicSet_subset_basicSet r 0).trans (g.basicSet_subset_total r 0)

end BasicSetsAndIntervals

end GenAffineRFIF

end Papers.arxiv_2510_02754
