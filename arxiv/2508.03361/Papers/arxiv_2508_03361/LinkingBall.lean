module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Baguley, Andreas Göbel, Nicolas
   Klodt, George Skretas, John Sylvester, Viktor Zamaraev, "Temporal Exploration of Random
   Spanning Tree Models", arXiv:2508.03361 (v1), https://arxiv.org/abs/2508.03361. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03361.TemporalDFS
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Linking Snapshots Around Temporal DFS Balls

Formalization of linking snapshots, the auxiliary next-vertex multisets $U$ and $W$, the
expectation bound outside the temporal DFS ball, the constant-probability linking bound for
vertices with few close vertices (with the missing $k < |V|$ hypothesis made explicit and
witnessed by a 2-vertex tree counterexample), and the Chernoff lower tail on the number of linking
snapshots for Baguley, Göbel, Klodt, Skretas, Sylvester, and Zamaraev, *Temporal Exploration of
Random Spanning Tree Models* (`arXiv:2508.03361v1`), proven under standard Lean axioms.

## Main declarations

- `IsLinking`, `isLinking_of_dfsNext_mem`, `linkingSnapshots`: $(S_1, S_2)$-linking snapshots and
  the link produced whenever `dfsNext` exits a proper vertex set containing `v` in a connected
  snapshot.
- `xU`, `wSet`, `xW`, `countU`, `countW`: the coupled next-vertex processes and vertex
  multiplicities $U_x, W_x$, with `countU_eq_zero_of_mem`, `sum_countU_eq`,
  `xW_eq_xU_of_notMem`, `countW_le_countU`, `sum_countU_sub_countW_le_card`,
  `wSet_subset_temporalDFS`, and `mem_temporalDFS_of_countW_pos`.
- `integral_countU_le_of_notMem_dfsBall`: expectation bound
  $\mathbb{E}[U_x] \le 19\,\mathbb{E}[U_x - W_x] + 2$ for every $x \notin B_t^p(v)$
  (`clm:boundnotinball`).
- `prob_linking_dfsBall_far_ge`: when $k < |V|$, $22k \le \tau$, $p \le 1/9$, and $v$ has at
  most $k$ $(\tau, p)$-close vertices, a random snapshot is $(B_{22k}^p(v), C)$-linking with
  probability at least $1/22$ (`lem:close-ball`, sharp repaired statement).
- `prob_few_linking_snapshots_le`, `prob_many_linking_snapshots_ge`: Chernoff concentration for
  the number of $(B_{22k}^p(v), C)$-linking snapshots in $r$ independent snapshots
  (`cor:many-linking`, sharp repaired statement).
- `top_fin2_isTree`, `linking_dfsBall_far_counterexample_k_ge_card`,
  `many_linking_snapshots_counterexample_k_ge_card`: counterexample on $K_2$ with $k = 2 = |V|$
  showing that the omitted hypothesis $k < |V|$ is necessary for both `lem:close-ball` and
  `cor:many-linking`.

## Source correspondence

- Section 3.3 (`arXiv:2508.03361v1`, `main.tex` L880–992):
  - $(S_1, S_2)$-linking snapshot (`main.tex` L884): `IsLinking`.
  - Multisets $U, W$ and multiplicities $U_x, W_x$ (`main.tex` L901–939): `xU`, `wSet`, `xW`,
    `countU`, `countW`, `sum_countU_eq` (`eq:sumUx`), `sum_countU_sub_countW_le_card` (`eq:Ux-Wx`).
  - Claim `clm:boundnotinball` (`main.tex` L941–968): `integral_countU_le_of_notMem_dfsBall`.
  - Lemma `lem:close-ball` (`main.tex` L888–980): `prob_linking_dfsBall_far_ge`.
  - Corollary `cor:many-linking` (`main.tex` L983–992): `prob_many_linking_snapshots_ge`.

## Formalization Notes

- `lem:close-ball` and `cor:many-linking` (`arXiv:2508.03361v1`, `main.tex` L888–893, L983–989)
  omit the hypothesis $k < |V|$ (equivalently $k < n$). When $k \ge |V|$, every vertex can be
  $(\tau, p)$-close to $v$, making the $(\tau, p)$-far set $C$ empty and the linking probability
  $0 < 1/22$. Witnessed on the unique 2-vertex tree $K_2$ with $k = 2$ in
  `linking_dfsBall_far_counterexample_k_ge_card` and
  `many_linking_snapshots_counterexample_k_ge_card`, and repaired by adding `k < Fintype.card V`
  in `prob_linking_dfsBall_far_ge` and `prob_many_linking_snapshots_ge`.
-/

public section

namespace Papers.arxiv_2508_03361

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Papers.arxiv_2508_03361

/-! ### Linking snapshots -/

section Linking

variable {V : Type*}

/-- A graph `F` is `(S₁, S₂)`-linking if it contains an edge between a vertex in `S₁` and a
vertex in `S₂`. -/
def IsLinking (S₁ S₂ : Finset V) (F : SimpleGraph V) : Prop :=
  ∃ u ∈ S₁, ∃ w ∈ S₂, F.Adj u w

theorem isLinking_def (S₁ S₂ : Finset V) (F : SimpleGraph V) :
    IsLinking S₁ S₂ F = ∃ u ∈ S₁, ∃ w ∈ S₂, F.Adj u w := by rw [IsLinking]

@[simp]
theorem isLinking_iff (S₁ S₂ : Finset V) (F : SimpleGraph V) :
    IsLinking S₁ S₂ F ↔ ∃ u ∈ S₁, ∃ w ∈ S₂, F.Adj u w := Iff.rfl

/-- Symmetry of the linking relation between vertex sets. -/
theorem isLinking_symm {S₁ S₂ : Finset V} {F : SimpleGraph V} (h : IsLinking S₁ S₂ F) :
    IsLinking S₂ S₁ F := by
  rcases h with ⟨u, hu, w, hw, hadj⟩
  exact ⟨w, hw, u, hu, hadj.symm⟩

/-- Monotonicity of the linking relation with respect to enlarging either vertex set. -/
theorem isLinking_mono {S₁ S₂ T₁ T₂ : Finset V} {F : SimpleGraph V}
    (h₁ : S₁ ⊆ T₁) (h₂ : S₂ ⊆ T₂) (h : IsLinking S₁ S₂ F) : IsLinking T₁ T₂ F := by
  rcases h with ⟨u, hu, w, hw, hadj⟩
  exact ⟨u, h₁ hu, w, h₂ hw, hadj⟩

theorem not_isLinking_empty_right (S₁ : Finset V) (F : SimpleGraph V) :
    ¬ IsLinking S₁ ∅ F := by
  rintro ⟨_, _, _, hw, _⟩
  exact Finset.notMem_empty _ hw

/-- If `F` is connected, `v ∈ B`, `B ≠ Finset.univ`, and `dfsNext v B F ∈ C`, then `F` is
`(B, C)`-linking. -/
theorem isLinking_of_dfsNext_mem [Fintype V] [LinearOrder V]
    {v : V} {B C : Finset V} {F : SimpleGraph V} (hF : F.Connected) (hv : v ∈ B)
    (hB : B ≠ Finset.univ) (hmem : dfsNext v B F ∈ C) : IsLinking B C F := by
  rcases dfsNext_adj_of_connected hF hv hB with ⟨u, hu, hadj⟩
  exact ⟨u, hu, dfsNext v B F, hmem, hadj⟩

/-- The finite set of snapshot indices `< r` at which `G` is `(S₁, S₂)`-linking. -/
noncomputable def linkingSnapshots (S₁ S₂ : Finset V) (G : TemporalGraph V) (r : ℕ) :
    Finset ℕ := by
  classical exact (Finset.range r).filter (fun i ↦ IsLinking S₁ S₂ (G i))

@[simp]
theorem mem_linkingSnapshots_iff (S₁ S₂ : Finset V) (G : TemporalGraph V) (r i : ℕ) :
    i ∈ linkingSnapshots S₁ S₂ G r ↔ i < r ∧ IsLinking S₁ S₂ (G i) := by
  classical simp [linkingSnapshots]

/-- For any decidability instance on `IsLinking S₁ S₂`, `linkingSnapshots S₁ S₂ G r` agrees with
`(Finset.range r).filter (fun i ↦ IsLinking S₁ S₂ (G i))`. -/
theorem linkingSnapshots_eq_filter (S₁ S₂ : Finset V) (G : TemporalGraph V) (r : ℕ)
    [DecidablePred (IsLinking S₁ S₂)] :
    linkingSnapshots S₁ S₂ G r = (Finset.range r).filter (fun i ↦ IsLinking S₁ S₂ (G i)) := by
  ext i
  simp [mem_linkingSnapshots_iff]

end Linking

/-! ### Coupled next-vertex processes `U` and `W` -/

section CoupledProcesses

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The `i`-th vertex discovered by temporal DFS from `v` given fixed discovered set `B`. -/
noncomputable def xU (v : V) (B : Finset V) (G : TemporalGraph V) (i : ℕ) : V :=
  dfsNext v B (G i)

theorem xU_def (v : V) (B : Finset V) (G : TemporalGraph V) (i : ℕ) :
    xU v B G i = dfsNext v B (G i) := by rw [xU]

/-- Cumulative vertex set `W^i` built by iteratively adding the next vertex outside `W^i ∩ B`. -/
noncomputable def wSet (v : V) (B : Finset V) (G : TemporalGraph V) : ℕ → Finset V
  | 0 => {v}
  | i + 1 => insert (dfsNext v (wSet v B G i ∩ B) (G i)) (wSet v B G i)

@[simp]
theorem wSet_zero (v : V) (B : Finset V) (G : TemporalGraph V) : wSet v B G 0 = {v} := by
  rw [wSet]

@[simp]
theorem wSet_succ (v : V) (B : Finset V) (G : TemporalGraph V) (i : ℕ) :
    wSet v B G (i + 1) = insert (dfsNext v (wSet v B G i ∩ B) (G i)) (wSet v B G i) := by
  rw [wSet]

/-- The `i`-th vertex chosen in the `W`-process using discovered set `W^i ∩ B`. -/
noncomputable def xW (v : V) (B : Finset V) (G : TemporalGraph V) (i : ℕ) : V :=
  dfsNext v (wSet v B G i ∩ B) (G i)

theorem xW_def (v : V) (B : Finset V) (G : TemporalGraph V) (i : ℕ) :
    xW v B G i = dfsNext v (wSet v B G i ∩ B) (G i) := by rw [xW]

theorem wSet_succ_eq_insert_xW (v : V) (B : Finset V) (G : TemporalGraph V) (i : ℕ) :
    wSet v B G (i + 1) = insert (xW v B G i) (wSet v B G i) := by
  rw [wSet_succ, xW_def]

/-- Monotonicity of `wSet` in the time index. -/
theorem wSet_mono (v : V) (B : Finset V) (G : TemporalGraph V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    wSet v B G t₁ ⊆ wSet v B G t₂ := by
  induction ht with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (Finset.subset_insert _ _)

/-- `wSet v B G t` depends only on the first `t` snapshots of `G`. -/
theorem wSet_congr (v : V) (B : Finset V) {G₁ G₂ : TemporalGraph V} {t : ℕ}
    (h : ∀ s < t, G₁ s = G₂ s) : wSet v B G₁ t = wSet v B G₂ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [wSet_succ]
    rw [ih (fun s hs ↦ h s (Nat.lt_succ_of_lt hs)), h t (Nat.lt_succ_self t)]

/-- Multiplicity `U_x` of vertex `x` among the first `t` steps of the `U`-process. -/
noncomputable def countU (v : V) (B : Finset V) (G : TemporalGraph V) (t : ℕ) (x : V) : ℕ :=
  ((Finset.range t).filter (fun i ↦ xU v B G i = x)).card

theorem countU_def (v : V) (B : Finset V) (G : TemporalGraph V) (t : ℕ) (x : V) :
    countU v B G t x = ((Finset.range t).filter (fun i ↦ xU v B G i = x)).card := by
  rw [countU]

/-- Multiplicity `W_x` of vertex `x` among the first `t` steps of the `W`-process. -/
noncomputable def countW (v : V) (B : Finset V) (G : TemporalGraph V) (t : ℕ) (x : V) : ℕ :=
  ((Finset.range t).filter (fun i ↦ xW v B G i = x)).card

theorem countW_def (v : V) (B : Finset V) (G : TemporalGraph V) (t : ℕ) (x : V) :
    countW v B G t x = ((Finset.range t).filter (fun i ↦ xW v B G i = x)).card := by
  rw [countW]

theorem countU_le (v : V) (B : Finset V) (G : TemporalGraph V) (t : ℕ) (x : V) :
    countU v B G t x ≤ t := by
  rw [countU_def]
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

theorem countW_le (v : V) (B : Finset V) (G : TemporalGraph V) (t : ℕ) (x : V) :
    countW v B G t x ≤ t := by
  rw [countW_def]
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

/-- When `B ≠ Finset.univ`, every vertex in `B` has zero multiplicity in `U`. -/
theorem countU_eq_zero_of_mem (v : V) {B : Finset V} (hB : B ≠ Finset.univ)
    (G : TemporalGraph V) (t : ℕ) {x : V} (hx : x ∈ B) : countU v B G t x = 0 := by
  rw [countU_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hEq
  rw [xU_def] at hEq
  exact dfsNext_notMem v hB (G i) (hEq ▸ hx)

/-- The multiplicities `U_x` sum to `t` over all vertices `x : V`. -/
theorem sum_countU_eq (v : V) (B : Finset V) (G : TemporalGraph V) (t : ℕ) :
    ∑ x : V, countU v B G t x = t := by
  simp_rw [countU_def]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun i ↦ xU v B G i)
      (fun _ _ ↦ Finset.mem_univ _), Finset.card_range]

/-- When `B ≠ Finset.univ`, the multiplicities `U_x` over `Finset.univ \ B` sum to `t`. -/
theorem sum_countU_sdiff_eq (v : V) {B : Finset V} (hB : B ≠ Finset.univ)
    (G : TemporalGraph V) (t : ℕ) : ∑ x ∈ Finset.univ \ B, countU v B G t x = t := by
  refine (Finset.sum_subset (M := ℕ) (Finset.sdiff_subset (s := Finset.univ) (t := B))
    fun x _ hx ↦ ?_).trans (sum_countU_eq v B G t)
  have hxB : x ∈ B := by
    by_contra hnot
    exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
  exact countU_eq_zero_of_mem v hB G t hxB

/-- Whenever `xW v B G i ∉ B`, the `W`-step agrees with the `U`-step. -/
theorem xW_eq_xU_of_notMem (v : V) {B : Finset V} (G : TemporalGraph V) (i : ℕ)
    (hnot : xW v B G i ∉ B) : xW v B G i = xU v B G i := by
  rw [xW_def] at hnot ⊢
  rw [xU_def]
  exact dfsNext_eq_of_subset Finset.inter_subset_right hnot

/-- When `B ≠ Finset.univ`, the `W`-step differs from the `U`-step if and only if `xW v B G i ∈ B`.
-/
theorem xW_ne_xU_iff_mem (v : V) {B : Finset V} (hB : B ≠ Finset.univ)
    (G : TemporalGraph V) (i : ℕ) : xW v B G i ≠ xU v B G i ↔ xW v B G i ∈ B := by
  constructor
  · intro hne
    by_contra hnot
    exact hne (xW_eq_xU_of_notMem v G i hnot)
  · intro hmem hEq
    rw [xU_def] at hEq
    exact dfsNext_notMem v hB (G i) (hEq ▸ hmem)

/-- For every vertex `x ∉ B`, its multiplicity in `W` is at most its multiplicity in `U`. -/
theorem countW_le_countU (v : V) {B : Finset V} (G : TemporalGraph V) (t : ℕ) {x : V}
    (hx : x ∉ B) : countW v B G t x ≤ countU v B G t x := by
  rw [countW_def, countU_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rcases Finset.mem_filter.mp hi with ⟨hir, hEq⟩
  refine Finset.mem_filter.mpr ⟨hir, ?_⟩
  rw [← xW_eq_xU_of_notMem v G i (hEq.symm ▸ hx), hEq]

private lemma card_wSet_inter_eq (v : V) {B : Finset V} (hB : B ≠ Finset.univ)
    (G : TemporalGraph V) (t : ℕ) :
    (wSet v B G t ∩ B).card =
      (wSet v B G 0 ∩ B).card + ((Finset.range t).filter (fun i ↦ xW v B G i ∈ B)).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnot_univ : wSet v B G t ∩ B ≠ Finset.univ := fun hEq ↦
      hB (Finset.eq_univ_iff_forall.mpr fun u ↦
        (Finset.mem_inter.mp (hEq ▸ Finset.mem_univ u)).2)
    have hxW_not : xW v B G t ∉ wSet v B G t ∩ B := by
      rw [xW_def]
      exact dfsNext_notMem v hnot_univ (G t)
    by_cases hmem : xW v B G t ∈ B
    · have hinter : wSet v B G (t + 1) ∩ B = insert (xW v B G t) (wSet v B G t ∩ B) := by
        ext u
        simp only [wSet_succ_eq_insert_xW, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hu, huB⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hu, huB⟩
        · rintro (rfl | ⟨hu, huB⟩)
          · exact ⟨Or.inl rfl, hmem⟩
          · exact ⟨Or.inr hu, huB⟩
      have ht_not : t ∉ (Finset.range t).filter (fun i ↦ xW v B G i ∈ B) := by
        simp
      simp only [hmem, ↓reduceIte]
      rw [Finset.card_insert_of_notMem ht_not, hinter,
        Finset.card_insert_of_notMem hxW_not, ih]
      omega
    · have hinter : wSet v B G (t + 1) ∩ B = wSet v B G t ∩ B := by
        ext u
        simp only [wSet_succ_eq_insert_xW, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hu, huB⟩
          · exact absurd huB hmem
          · exact ⟨hu, huB⟩
        · rintro ⟨hu, huB⟩
          exact ⟨Or.inr hu, huB⟩
      simp only [hmem, ↓reduceIte]
      rw [hinter, ih]

/-- Total excess of `U_x` over `W_x` outside `B` is bounded above by `B.card`. -/
theorem sum_countU_sub_countW_le_card (v : V) {B : Finset V} (hB : B ≠ Finset.univ)
    (G : TemporalGraph V) (t : ℕ) :
    ∑ x ∈ Finset.univ \ B, (countU v B G t x - countW v B G t x) ≤ B.card := by
  let bad := (Finset.range t).filter (fun i ↦ xW v B G i ∈ B)
  have hfiber : ∀ x ∈ Finset.univ \ B,
      countU v B G t x - countW v B G t x = (bad.filter (fun i ↦ xU v B G i = x)).card := by
    intro x hx
    have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
    let su := (Finset.range t).filter (fun i ↦ xU v B G i = x)
    let sw := (Finset.range t).filter (fun i ↦ xW v B G i = x)
    have hsub : sw ⊆ su := fun i hi ↦ by
      rcases Finset.mem_filter.mp hi with ⟨hir, hEq⟩
      exact Finset.mem_filter.mpr ⟨hir, by rw [← xW_eq_xU_of_notMem v G i (hEq.symm ▸ hxB), hEq]⟩
    have hsdiff : su \ sw = bad.filter (fun i ↦ xU v B G i = x) := by
      ext i
      simp only [su, sw, bad, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hir, hU⟩, hnotW⟩
        refine ⟨⟨hir, ?_⟩, hU⟩
        have hne : xW v B G i ≠ xU v B G i := fun hEq ↦ hnotW ⟨hir, hEq.trans hU⟩
        exact (xW_ne_xU_iff_mem v hB G i).mp hne
      · rintro ⟨⟨hir, hWB⟩, hU⟩
        refine ⟨⟨hir, hU⟩, fun ⟨_, hW⟩ ↦ hxB (hW ▸ hWB)⟩
    rw [countU_def, countW_def, ← Finset.card_sdiff_of_subset hsub, hsdiff]
  have hsum_eq :
      ∑ x ∈ Finset.univ \ B, (countU v B G t x - countW v B G t x) = bad.card := by
    rw [Finset.sum_congr rfl hfiber]
    symm
    refine Finset.card_eq_sum_card_fiberwise fun i _ ↦ ?_
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [xU_def]
    exact dfsNext_notMem v hB (G i)
  have hbad_le : bad.card ≤ (wSet v B G t ∩ B).card := by
    rw [card_wSet_inter_eq v hB G t]
    exact Nat.le_add_left _ _
  rw [hsum_eq]
  exact hbad_le.trans (Finset.card_le_card Finset.inter_subset_right)

/-- Every vertex in `wSet v B G t` is discovered by temporal DFS within `t` snapshots. -/
theorem wSet_subset_temporalDFS (v : V) (B : Finset V) (G : TemporalGraph V) (t : ℕ) :
    wSet v B G t ⊆ temporalDFS G v t := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro u hu
    rw [wSet_succ_eq_insert_xW, Finset.mem_insert] at hu
    rw [temporalDFS_succ, Finset.mem_insert]
    rcases hu with rfl | hu_prev
    · by_cases hmem : xW v B G t ∈ temporalDFS G v t
      · exact Or.inr hmem
      · left
        rw [xW_def] at hmem ⊢
        exact dfsNext_eq_of_subset (Finset.inter_subset_left.trans ih) hmem
    · exact Or.inr (ih hu_prev)

/-- If vertex `x` has positive multiplicity in `W` by time `t`, then `x ∈ temporalDFS G v t`. -/
theorem mem_temporalDFS_of_countW_pos (v : V) (B : Finset V) (G : TemporalGraph V) {t : ℕ}
    {x : V} (hpos : 0 < countW v B G t x) : x ∈ temporalDFS G v t := by
  rw [countW_def, Finset.card_pos] at hpos
  rcases hpos with ⟨i, hi⟩
  rcases Finset.mem_filter.mp hi with ⟨hir, hEq⟩
  have hx_succ : x ∈ wSet v B G (i + 1) := by
    rw [wSet_succ_eq_insert_xW, ← hEq]
    exact Finset.mem_insert_self _ _
  exact wSet_subset_temporalDFS v B G t (wSet_mono v B G (Nat.succ_le_of_lt
    (Finset.mem_range.mp hir)) hx_succ)

end CoupledProcesses

/-! ### Independent snapshot indicator helpers -/

section IndicatorHelpers

variable {V : Type*}

private lemma measureReal_compl_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) :
    P.real sᶜ = 1 - P.real s := by
  rw [measureReal_compl hs]
  simp [measureReal_def]

private lemma integral_indicator_snapshot_eq (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (P : SimpleGraph V → Prop) [DecidablePred P] (i : ℕ) :
    ∫ G, (if P (G i) then (1 : ℝ) else 0) ∂(rstMeasure μ) = μ.real {F | P F} := by
  let g : SimpleGraph V → ℝ := Set.indicator {F | P F} (fun _ ↦ (1 : ℝ))
  have hfun : (fun G : TemporalGraph V ↦ if P (G i) then (1 : ℝ) else 0) =
      fun G ↦ g (G i) := by
    funext G
    by_cases h : P (G i) <;> simp [g, h]
  rw [hfun]
  have heval : (rstMeasure μ).map (fun G : TemporalGraph V ↦ G i) = μ := by
    simpa [rstMeasure_def] using Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) (i := i)
  have hmap := integral_map (μ := rstMeasure μ) (φ := fun G : TemporalGraph V ↦ G i) (f := g)
    (measurable_pi_apply i).aemeasurable (Measurable.of_discrete.aestronglyMeasurable)
  rw [heval] at hmap
  rw [← hmap]
  exact integral_indicator_one (MeasurableSet.of_discrete)

private lemma integral_card_filter_snapshot_eq (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (P : SimpleGraph V → Prop) [DecidablePred P] (r : ℕ) :
    ∫ G, (((Finset.range r).filter (fun i ↦ P (G i))).card : ℝ) ∂(rstMeasure μ) =
      (r : ℝ) * μ.real {F | P F} := by
  let f : SimpleGraph V → ℝ := fun F ↦ if P F then 1 else 0
  let X : ℕ → TemporalGraph V → ℝ := fun i G ↦ f (G i)
  have hcast : ∀ G : TemporalGraph V,
      (((Finset.range r).filter (fun i ↦ P (G i))).card : ℝ) = ∑ i ∈ Finset.range r, X i G := by
    intro G
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, X, f]
  simp_rw [hcast]
  have hint : ∀ i ∈ Finset.range r, Integrable (X i) (rstMeasure μ) := fun i _ ↦ by
    have hm : Measurable (X i) := (Measurable.of_discrete (f := f)).comp (measurable_pi_apply i)
    refine Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun G ↦ ?_)
    by_cases h : P (G i) <;> simp [X, f, h]
  rw [integral_finsetSum _ hint]
  simp_rw [X, f, integral_indicator_snapshot_eq]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma measureReal_card_filter_snapshot_le (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (P : SimpleGraph V → Prop) [DecidablePred P] (r : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (rstMeasure μ).real
        {G | (((Finset.range r).filter (fun i ↦ P (G i))).card : ℝ) ≤
          (1 - δ) * ((r : ℝ) * μ.real {F | P F})} ≤
      Real.exp (-((r : ℝ) * μ.real {F | P F}) * δ ^ 2 / 2) := by
  let f : ℕ → SimpleGraph V → ℝ := fun _ F ↦ if P F then 1 else 0
  let X : ℕ → TemporalGraph V → ℝ := fun i G ↦ f i (G i)
  have hindep : iIndepFun X (rstMeasure μ) := by
    rw [rstMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := f) fun _ ↦ Measurable.of_discrete
  have hX : ∀ i ∈ Finset.range r, AEMeasurable (X i) (rstMeasure μ) := fun i _ ↦
    ((Measurable.of_discrete (f := f i)).comp (measurable_pi_apply i)).aemeasurable
  have h01 : ∀ i ∈ Finset.range r, ∀ᵐ G ∂(rstMeasure μ), X i G ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ Filter.Eventually.of_forall fun G ↦ by
      by_cases h : P (G i) <;> simp [X, f, h]
  have hsum_int :
      ∑ i ∈ Finset.range r, ∫ G, X i G ∂(rstMeasure μ) = (r : ℝ) * μ.real {F | P F} := by
    simp_rw [X, f, integral_indicator_snapshot_eq]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hchern := hindep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hδ
  rw [hsum_int] at hchern
  have hset : {G : TemporalGraph V |
      (((Finset.range r).filter (fun i ↦ P (G i))).card : ℝ) ≤
        (1 - δ) * ((r : ℝ) * μ.real {F | P F})} =
      {G : TemporalGraph V |
        ∑ i ∈ Finset.range r, X i G ≤ (1 - δ) * ((r : ℝ) * μ.real {F | P F})} := by
    ext G
    simp only [Set.mem_ofPred_eq, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, X, f]
  rwa [hset]

private lemma exp_neg_quarter_lt : Real.exp (-(1 : ℝ) / 4) < 78 / 100 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (Real.exp (-(1 : ℝ) / 4)) ^ 4 < ((78 : ℝ) / 100) ^ 4 := by
    rw [← Real.exp_nat_mul]
    have h4 : (4 : ℕ) * (-(1 : ℝ) / 4) = -1 := by norm_num
    rw [h4, Real.exp_neg]
    have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    rw [inv_lt_iff_one_lt_mul₀' hexp_pos]
    have hnum : (1 : ℝ) < 2.7182818283 * ((78 : ℝ) / 100) ^ 4 := by norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 78 / 100) 4]
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow

end IndicatorHelpers

/-! ### Expectation bound outside the temporal DFS ball -/

section OutsideBallBound

variable {V : Type*} [Fintype V] [LinearOrder V]

private lemma integral_countU_eq (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (v : V) (B : Finset V) (t : ℕ) (x : V) :
    ∫ G, (countU v B G t x : ℝ) ∂(rstMeasure μ) = (t : ℝ) * nextVertProb μ v B x := by
  simpa only [countU_def, xU_def, nextVertProb_def] using
    integral_card_filter_snapshot_eq μ (fun F ↦ dfsNext v B F = x) t

private lemma measurable_countU (v : V) (B : Finset V) (t : ℕ) (x : V) :
    Measurable (fun G : TemporalGraph V ↦ (countU v B G t x : ℝ)) := by
  refine measurable_of_prefix t fun G₁ G₂ h ↦ ?_
  have hflt : (Finset.range t).filter (fun i ↦ xU v B G₁ i = x) =
      (Finset.range t).filter (fun i ↦ xU v B G₂ i = x) := by
    refine Finset.filter_congr fun i hi ↦ ?_
    simp [xU_def, h i (Finset.mem_range.mp hi)]
  simp [countU_def, hflt]

private lemma measurable_countU_sub_countW (v : V) (B : Finset V) (t : ℕ) (x : V) :
    Measurable (fun G : TemporalGraph V ↦ ((countU v B G t x - countW v B G t x : ℕ) : ℝ)) := by
  refine measurable_of_prefix t fun G₁ G₂ h ↦ ?_
  have hU : (Finset.range t).filter (fun i ↦ xU v B G₁ i = x) =
      (Finset.range t).filter (fun i ↦ xU v B G₂ i = x) :=
    Finset.filter_congr fun i hi ↦ by simp [xU_def, h i (Finset.mem_range.mp hi)]
  have hW : (Finset.range t).filter (fun i ↦ xW v B G₁ i = x) =
      (Finset.range t).filter (fun i ↦ xW v B G₂ i = x) :=
    Finset.filter_congr fun i hi ↦ by
      have hit : i < t := Finset.mem_range.mp hi
      have hw : wSet v B G₁ i = wSet v B G₂ i :=
        wSet_congr v B fun s hs ↦ h s (lt_trans hs hit)
      simp [xW_def, hw, h i hit]
  simp [countU_def, countW_def, hU, hW]

private lemma integrable_countU (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (v : V) (B : Finset V) (t : ℕ) (x : V) :
    Integrable (fun G : TemporalGraph V ↦ (countU v B G t x : ℝ)) (rstMeasure μ) :=
  Integrable.of_bound (measurable_countU v B t x).aestronglyMeasurable (t : ℝ)
    (Filter.Eventually.of_forall fun G ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast countU_le v B G t x)

private lemma integrable_countU_sub_countW (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (v : V) (B : Finset V) (t : ℕ) (x : V) :
    Integrable (fun G : TemporalGraph V ↦ ((countU v B G t x - countW v B G t x : ℕ) : ℝ))
      (rstMeasure μ) :=
  Integrable.of_bound (measurable_countU_sub_countW v B t x).aestronglyMeasurable (t : ℝ)
    (Filter.Eventually.of_forall fun G ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Nat.sub_le _ _).trans (countU_le v B G t x))

/-- For any vertex `x` outside the temporal DFS ball `B := dfsBall μ t p v` with `p ≤ 1 / 9`,
the expected multiplicity of `x` in `U` satisfies
`E[U_x] ≤ 19 * E[U_x - W_x] + 2`. -/
theorem integral_countU_le_of_notMem_dfsBall {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ≤ 1 / 9) (t : ℕ) (v : V) {x : V} (hx : x ∉ dfsBall μ t p v) :
    ∫ G, (countU v (dfsBall μ t p v) G t x : ℝ) ∂(rstMeasure μ) ≤
      19 * ∫ G, ((countU v (dfsBall μ t p v) G t x -
        countW v (dfsBall μ t p v) G t x : ℕ) : ℝ) ∂(rstMeasure μ) + 2 := by
  set B : Finset V := dfsBall μ t p v
  set D : TemporalGraph V → ℝ := fun G ↦ ((countU v B G t x - countW v B G t x : ℕ) : ℝ)
  set eU : ℝ := ∫ G, (countU v B G t x : ℝ) ∂(rstMeasure μ)
  set eD : ℝ := ∫ G, D G ∂(rstMeasure μ)
  by_contra hlt
  push Not at hlt
  have heD_nn : 0 ≤ eD := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have heU_gt : 2 < eU := by linarith
  let A₁ : Set (TemporalGraph V) := {G | (countU v B G t x : ℝ) ≤ eU / 2}
  let A₂ : Set (TemporalGraph V) := {G | (19 / 2 : ℝ) * eD < D G}
  have hA₁_meas : MeasurableSet A₁ := (measurable_countU v B t x) measurableSet_Iic
  have hA₂_meas : MeasurableSet A₂ := (measurable_countU_sub_countW v B t x) measurableSet_Ioi
  have hA₁_lt : (rstMeasure μ).real A₁ < 78 / 100 := by
    have hch := measureReal_card_filter_snapshot_le μ (fun F ↦ dfsNext v B F = x) t
      (δ := 1 / 2) (by norm_num)
    have hm : (t : ℝ) * μ.real {F | dfsNext v B F = x} = eU := by
      simpa only [nextVertProb_def] using (integral_countU_eq μ v B t x).symm
    have hset : A₁ = {G : TemporalGraph V |
        (((Finset.range t).filter (fun i ↦ dfsNext v B (G i) = x)).card : ℝ) ≤
          (1 - 1 / 2) * ((t : ℝ) * μ.real {F | dfsNext v B F = x})} := by
      ext G
      simp only [A₁, Set.mem_ofPred_eq, countU_def, xU_def, hm]
      ring_nf
    rw [hset]
    have hexp_lt : Real.exp (-((t : ℝ) * μ.real {F | dfsNext v B F = x}) * (1 / 2) ^ 2 / 2) <
        Real.exp (-(1 : ℝ) / 4) := by
      rw [hm]
      exact Real.exp_lt_exp.mpr (by linarith)
    exact lt_of_le_of_lt hch (hexp_lt.trans exp_neg_quarter_lt)
  have hA₂_lt : (rstMeasure μ).real A₂ < 106 / 1000 := by
    rcases heD_nn.eq_or_lt with heD0 | heD_pos
    · have hD_int : Integrable D (rstMeasure μ) := integrable_countU_sub_countW μ v B t x
      have hD_ae0 : D =ᵐ[rstMeasure μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ Nat.cast_nonneg _) hD_int).mp heD0.symm
      have hnull : rstMeasure μ A₂ = 0 := by
        refine measure_mono_null (fun G hG ↦ ?_) (ae_iff.mp hD_ae0)
        simp only [A₂, Set.mem_ofPred_eq, ← heD0, mul_zero] at hG
        simp only [Set.mem_ofPred_eq, Pi.zero_apply]
        linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      norm_num
    · have hD_int : Integrable D (rstMeasure μ) := integrable_countU_sub_countW μ v B t x
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := rstMeasure μ)
        (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hD_int ((19 / 2 : ℝ) * eD)
      have hle_ge : (rstMeasure μ).real A₂ ≤ (rstMeasure μ).real {G | (19 / 2 : ℝ) * eD ≤ D G} :=
        measureReal_mono fun _ hG ↦ by
          simp only [A₂, Set.mem_ofPred_eq] at hG ⊢
          exact le_of_lt hG
      have hprob_le : (rstMeasure μ).real {G | (19 / 2 : ℝ) * eD ≤ D G} ≤ 2 / 19 := by
        nlinarith
      exact lt_of_le_of_lt (hle_ge.trans hprob_le) (by norm_num)
  have hgood_sub : (A₁ ∪ A₂)ᶜ ⊆ {G | x ∈ temporalDFS G v t} := by
    intro G hG
    have hnot1 : ¬ (countU v B G t x : ℝ) ≤ eU / 2 := fun h ↦ hG (Or.inl h)
    have hnot2 : ¬ (19 / 2 : ℝ) * eD < D G := fun h ↦ hG (Or.inr h)
    push Not at hnot1 hnot2
    have hsub_cast : D G = (countU v B G t x : ℝ) - (countW v B G t x : ℝ) := by
      dsimp only [D]
      exact Nat.cast_sub (countW_le_countU v G t hx)
    have hW_gt : (1 : ℝ) < (countW v B G t x : ℝ) := by linarith
    have hW_pos : 0 < countW v B G t x := by
      have : (0 : ℝ) < (countW v B G t x : ℝ) := by linarith
      exact_mod_cast this
    exact mem_temporalDFS_of_countW_pos v B G hW_pos
  have hcompl_gt : p < (rstMeasure μ).real (A₁ ∪ A₂)ᶜ := by
    rw [measureReal_compl_eq_one_sub (hA₁_meas.union hA₂_meas)]
    have hunion : (rstMeasure μ).real (A₁ ∪ A₂) ≤ (rstMeasure μ).real A₁ + (rstMeasure μ).real A₂ :=
      measureReal_union_le A₁ A₂
    linarith
  have hmem_dfs : p ≤ (rstMeasure μ).real {G | x ∈ temporalDFS G v t} :=
    le_of_lt (lt_of_lt_of_le hcompl_gt (measureReal_mono hgood_sub))
  exact hx ((mem_dfsBall_iff μ t p v x).mpr hmem_dfs)

end OutsideBallBound

/-! ### Constant-probability linking bound and concentration -/

section LinkingBound

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- If `μ` is supported on connected graphs, `p ≤ 1 / 9`, `k < Fintype.card V`, `22 * k ≤ τ`,
and vertex `v` has at most `k` `(τ, p)`-close vertices, then a random snapshot `F ~ μ` is
`(dfsBall μ (22 * k) p v, farFinset μ τ p v)`-linking with probability at least `1 / 22`. -/
theorem prob_linking_dfsBall_far_ge {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ]
    (hconn : μ {F | F.Connected}ᶜ = 0) {p : ℝ} (hp : p ≤ 1 / 9)
    {k τ : ℕ} (hk : k < Fintype.card V) (hτ : 22 * k ≤ τ) (v : V)
    (hclose : (closeFinset μ τ p v).card ≤ k) :
    (1 / 22 : ℝ) ≤
      μ.real {F | IsLinking (dfsBall μ (22 * k) p v) (farFinset μ τ p v) F} := by
  set t : ℕ := 22 * k
  set B : Finset V := dfsBall μ t p v
  set C : Finset V := farFinset μ τ p v
  set Cl : Finset V := closeFinset μ τ p v
  have hp1 : p ≤ 1 := by linarith
  have hvB : v ∈ B := self_mem_dfsBall μ t hp1 v
  have hvCl : v ∈ Cl := (mem_closeFinset_iff μ τ p v v).mpr (isClose_refl μ τ hp1 v)
  have hk_pos : 0 < k := lt_of_lt_of_le (Finset.card_pos.mpr ⟨v, hvCl⟩) hclose
  have hB_sub_Cl : B ⊆ Cl := fun w hw ↦
    (mem_closeFinset_iff μ τ p v w).mpr (isClose_mono_time hτ (mem_dfsBall_isClose hconn hw))
  have hB_card_le : B.card ≤ k := (Finset.card_le_card hB_sub_Cl).trans hclose
  have hB_ne_univ : B ≠ Finset.univ := fun hEq ↦ by
    have hcard : Fintype.card V ≤ k := by simpa [hEq] using hB_card_le
    omega
  have hdisj : Disjoint C (Cl \ B) := by
    rw [Finset.disjoint_left]
    intro x hxC hxCl
    have hfar : ¬ IsClose μ τ p v x := by
      simpa only [isFar_def] using (mem_farFinset_iff μ τ p v x).mp hxC
    exact hfar ((mem_closeFinset_iff μ τ p v x).mp (Finset.mem_sdiff.mp hxCl).1)
  have hunion : C ∪ (Cl \ B) = Finset.univ \ B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
      C, Cl, mem_farFinset_iff, mem_closeFinset_iff, isFar_def]
    constructor
    · rintro (hfar | ⟨_, hxB⟩)
      · exact fun hxB ↦ hfar ((mem_closeFinset_iff μ τ p v x).mp (hB_sub_Cl hxB))
      · exact hxB
    · intro hxB
      by_cases hc : IsClose μ τ p v x
      · exact Or.inr ⟨hc, hxB⟩
      · exact Or.inl hc
  have hsum_total :
      ∑ x ∈ Finset.univ \ B, ∫ G, (countU v B G t x : ℝ) ∂(rstMeasure μ) = (t : ℝ) := by
    rw [← integral_finsetSum _ (fun x _ ↦ integrable_countU μ v B t x)]
    have hpt : ∀ G : TemporalGraph V,
        ∑ x ∈ Finset.univ \ B, (countU v B G t x : ℝ) = (t : ℝ) := fun G ↦ by
      rw [← Nat.cast_sum, sum_countU_sdiff_eq v hB_ne_univ G t]
    simp_rw [hpt]
    simp
  have hsum_diff_le :
      ∑ x ∈ Finset.univ \ B,
        ∫ G, ((countU v B G t x - countW v B G t x : ℕ) : ℝ) ∂(rstMeasure μ) ≤ (k : ℝ) := by
    rw [← integral_finsetSum _ (fun x _ ↦ integrable_countU_sub_countW μ v B t x)]
    have hpt : ∀ G : TemporalGraph V,
        ∑ x ∈ Finset.univ \ B, ((countU v B G t x - countW v B G t x : ℕ) : ℝ) ≤ (k : ℝ) := by
      intro G
      rw [← Nat.cast_sum]
      exact_mod_cast (sum_countU_sub_countW_le_card v hB_ne_univ G t).trans hB_card_le
    have hint_sum : Integrable
        (fun G : TemporalGraph V ↦
          ∑ x ∈ Finset.univ \ B, ((countU v B G t x - countW v B G t x : ℕ) : ℝ))
        (rstMeasure μ) :=
      integrable_finsetSum _ fun x _ ↦ integrable_countU_sub_countW μ v B t x
    calc ∫ G, ∑ x ∈ Finset.univ \ B, ((countU v B G t x - countW v B G t x : ℕ) : ℝ)
            ∂(rstMeasure μ)
        ≤ ∫ _G, (k : ℝ) ∂(rstMeasure μ) :=
          integral_mono hint_sum (integrable_const _) hpt
      _ = (k : ℝ) := by simp
  have hsum_close_le :
      ∑ x ∈ Cl \ B, ∫ G, (countU v B G t x : ℝ) ∂(rstMeasure μ) ≤ 21 * (k : ℝ) := by
    have hterm : ∀ x ∈ Cl \ B,
        ∫ G, (countU v B G t x : ℝ) ∂(rstMeasure μ) ≤
          19 * ∫ G, ((countU v B G t x - countW v B G t x : ℕ) : ℝ) ∂(rstMeasure μ) + 2 :=
      fun x hx ↦ integral_countU_le_of_notMem_dfsBall hp t v (Finset.mem_sdiff.mp hx).2
    have hsub_le :
        ∑ x ∈ Cl \ B, ∫ G, ((countU v B G t x - countW v B G t x : ℕ) : ℝ) ∂(rstMeasure μ) ≤
          ∑ x ∈ Finset.univ \ B,
            ∫ G, ((countU v B G t x - countW v B G t x : ℕ) : ℝ) ∂(rstMeasure μ) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩)
        (fun _ _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    have hcard_le : ((Cl \ B).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hclose
    calc ∑ x ∈ Cl \ B, ∫ G, (countU v B G t x : ℝ) ∂(rstMeasure μ)
        ≤ ∑ x ∈ Cl \ B,
            (19 * ∫ G, ((countU v B G t x - countW v B G t x : ℕ) : ℝ) ∂(rstMeasure μ) + 2) :=
          Finset.sum_le_sum hterm
      _ = 19 * (∑ x ∈ Cl \ B,
            ∫ G, ((countU v B G t x - countW v B G t x : ℕ) : ℝ) ∂(rstMeasure μ)) +
            2 * ((Cl \ B).card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 19 * (k : ℝ) + 2 * (k : ℝ) := by linarith
      _ = 21 * (k : ℝ) := by ring
  have hsum_far_ge : (k : ℝ) ≤ ∑ x ∈ C, ∫ G, (countU v B G t x : ℝ) ∂(rstMeasure μ) := by
    have hsplit : (∑ x ∈ C, ∫ G, (countU v B G t x : ℝ) ∂(rstMeasure μ)) +
        ∑ x ∈ Cl \ B, ∫ G, (countU v B G t x : ℝ) ∂(rstMeasure μ) = (t : ℝ) := by
      rw [← Finset.sum_union hdisj, hunion, hsum_total]
    have ht_cast : (t : ℝ) = 22 * (k : ℝ) := by simp [t]
    linarith
  have hsum_far_eq :
      ∑ x ∈ C, ∫ G, (countU v B G t x : ℝ) ∂(rstMeasure μ) =
        (t : ℝ) * μ.real {F | dfsNext v B F ∈ C} := by
    simp_rw [integral_countU_eq]
    rw [← Finset.mul_sum, measureReal_dfsNext_mem]
  have hlink_ge : μ.real {F | dfsNext v B F ∈ C} ≤ μ.real {F | IsLinking B C F} := by
    have hae : {F : SimpleGraph V | dfsNext v B F ∈ C} ≤ᵐ[μ] {F | IsLinking B C F} := by
      filter_upwards [ae_iff.mpr hconn] with F hF hmem
      exact isLinking_of_dfsNext_mem hF hvB hB_ne_univ hmem
    simp only [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)
  have ht_cast : (t : ℝ) = 22 * (k : ℝ) := by simp [t]
  have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hmul_le : (k : ℝ) ≤ 22 * (k : ℝ) * μ.real {F | IsLinking B C F} := by
    calc (k : ℝ) ≤ (t : ℝ) * μ.real {F | dfsNext v B F ∈ C} := by linarith
      _ ≤ (t : ℝ) * μ.real {F | IsLinking B C F} :=
          mul_le_mul_of_nonneg_left hlink_ge (Nat.cast_nonneg t)
      _ = 22 * (k : ℝ) * μ.real {F | IsLinking B C F} := by rw [ht_cast]
  nlinarith

/-- Upper tail bound on having fewer than `9 * r / 220` linking snapshots among the first `r`
independent snapshots under the hypotheses of `prob_linking_dfsBall_far_ge`. -/
theorem prob_few_linkingSnapshots_le {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ]
    (hconn : μ {F | F.Connected}ᶜ = 0) {p : ℝ} (hp : p ≤ 1 / 9)
    {k τ : ℕ} (hk : k < Fintype.card V) (hτ : 22 * k ≤ τ) (v : V)
    (hclose : (closeFinset μ τ p v).card ≤ k) (r : ℕ) :
    (rstMeasure μ).real
        {G | ((linkingSnapshots (dfsBall μ (22 * k) p v) (farFinset μ τ p v) G r).card : ℝ) <
          9 * (r : ℝ) / 220} ≤
      Real.exp (-(r : ℝ) / 4400) := by
  classical
  set B : Finset V := dfsBall μ (22 * k) p v
  set C : Finset V := farFinset μ τ p v
  set q : ℝ := μ.real {F | IsLinking B C F}
  have hq_ge : (1 / 22 : ℝ) ≤ q := prob_linking_dfsBall_far_ge hconn hp hk hτ v hclose
  have hq_pos : 0 < q := by linarith
  set δ : ℝ := 1 - (9 / 220 : ℝ) / q
  have hδ_nn : 0 ≤ δ := by
    have : (9 / 220 : ℝ) / q ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
    linarith
  have hch := measureReal_card_filter_snapshot_le μ (fun F ↦ IsLinking B C F) r hδ_nn
  have hthresh : (1 - δ) * ((r : ℝ) * q) = 9 * (r : ℝ) / 220 := by
    have hq_ne : q ≠ 0 := hq_pos.ne'
    dsimp only [δ]
    field_simp [hq_ne]
    ring
  have hquad : q ≤ 2200 * (q - 9 / 220) ^ 2 := by
    have hfact : 2200 * (q - 9 / 220) ^ 2 - q = (q - 1 / 22) * (2200 * q - 81) := by ring
    nlinarith
  have hexp_le : -((r : ℝ) * q) * δ ^ 2 / 2 ≤ -(r : ℝ) / 4400 := by
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have hrate : (1 / 2200 : ℝ) ≤ q * δ ^ 2 := by
      have hrewrite : q * δ ^ 2 = (q - 9 / 220) ^ 2 / q := by
        dsimp only [δ]
        field_simp [hq_ne]
      rw [hrewrite, div_le_div_iff₀ (by norm_num) hq_pos]
      linarith
    have hrmul := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg (α := ℝ) r)
    linarith
  have hmono :
      (rstMeasure μ).real
          {G | ((linkingSnapshots B C G r).card : ℝ) < 9 * (r : ℝ) / 220} ≤
        (rstMeasure μ).real
          {G | (((Finset.range r).filter (fun i ↦ IsLinking B C (G i))).card : ℝ) ≤
            (1 - δ) * ((r : ℝ) * q)} := by
    refine measureReal_mono fun G hG ↦ ?_
    simp only [Set.mem_ofPred_eq, linkingSnapshots_eq_filter] at hG ⊢
    linarith
  exact (hmono.trans hch).trans (Real.exp_le_exp.mpr hexp_le)

/-- Among `r` independent snapshots under the hypotheses of `prob_linking_dfsBall_far_ge`, at
least `9 * r / 220` snapshots are `(dfsBall μ (22 * k) p v, farFinset μ τ p v)`-linking with
probability at least `1 - Real.exp (-(r : ℝ) / 4400)`. -/
theorem prob_many_linkingSnapshots_ge {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ]
    (hconn : μ {F | F.Connected}ᶜ = 0) {p : ℝ} (hp : p ≤ 1 / 9)
    {k τ : ℕ} (hk : k < Fintype.card V) (hτ : 22 * k ≤ τ) (v : V)
    (hclose : (closeFinset μ τ p v).card ≤ k) (r : ℕ) :
    1 - Real.exp (-(r : ℝ) / 4400) ≤
      (rstMeasure μ).real
        {G | 9 * (r : ℝ) / 220 ≤
          ((linkingSnapshots (dfsBall μ (22 * k) p v) (farFinset μ τ p v) G r).card : ℝ)} := by
  set B : Finset V := dfsBall μ (22 * k) p v
  set C : Finset V := farFinset μ τ p v
  let bad : Set (TemporalGraph V) :=
    {G | ((linkingSnapshots B C G r).card : ℝ) < 9 * (r : ℝ) / 220}
  have hbad_meas : MeasurableSet bad := by
    refine measurableSet_of_prefix r fun G₁ G₂ h ↦ ?_
    have hflt : linkingSnapshots B C G₁ r = linkingSnapshots B C G₂ r := by
      ext i
      simp only [mem_linkingSnapshots_iff]
      exact and_congr_right fun hi ↦ by rw [h i hi]
    simp only [bad, Set.mem_ofPred_eq, hflt]
  have hcompl :
      {G : TemporalGraph V | 9 * (r : ℝ) / 220 ≤ ((linkingSnapshots B C G r).card : ℝ)} =
        badᶜ := by
    ext G
    simp [bad]
  rw [hcompl, measureReal_compl_eq_one_sub hbad_meas]
  linarith [prob_few_linkingSnapshots_le hconn hp hk hτ v hclose r]

/-- Filter-expression form of `prob_few_linkingSnapshots_le` for any decidability instance on
`IsLinking`. -/
theorem prob_few_linking_snapshots_le {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ]
    (hconn : μ {F | F.Connected}ᶜ = 0) {p : ℝ} (hp : p ≤ 1 / 9)
    {k τ : ℕ} (hk : k < Fintype.card V) (hτ : 22 * k ≤ τ) (v : V)
    (hclose : (closeFinset μ τ p v).card ≤ k) (r : ℕ)
    [DecidablePred (IsLinking (dfsBall μ (22 * k) p v) (farFinset μ τ p v))] :
    (rstMeasure μ).real
        {G | (((Finset.range r).filter (fun i ↦
            IsLinking (dfsBall μ (22 * k) p v) (farFinset μ τ p v) (G i))).card : ℝ) <
          9 * (r : ℝ) / 220} ≤
      Real.exp (-(r : ℝ) / 4400) := by
  simpa only [← linkingSnapshots_eq_filter] using
    prob_few_linkingSnapshots_le hconn hp hk hτ v hclose r

/-- Filter-expression form of `prob_many_linkingSnapshots_ge` for any decidability instance on
`IsLinking`. -/
theorem prob_many_linking_snapshots_ge {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ]
    (hconn : μ {F | F.Connected}ᶜ = 0) {p : ℝ} (hp : p ≤ 1 / 9)
    {k τ : ℕ} (hk : k < Fintype.card V) (hτ : 22 * k ≤ τ) (v : V)
    (hclose : (closeFinset μ τ p v).card ≤ k) (r : ℕ)
    [DecidablePred (IsLinking (dfsBall μ (22 * k) p v) (farFinset μ τ p v))] :
    1 - Real.exp (-(r : ℝ) / 4400) ≤
      (rstMeasure μ).real
        {G | 9 * (r : ℝ) / 220 ≤
          (((Finset.range r).filter (fun i ↦
            IsLinking (dfsBall μ (22 * k) p v) (farFinset μ τ p v) (G i))).card : ℝ)} := by
  simpa only [← linkingSnapshots_eq_filter] using
    prob_many_linkingSnapshots_ge hconn hp hk hτ v hclose r

end LinkingBound

/-! ### Counterexamples showing necessity of `k < Fintype.card V` -/

section Counterexample

/-- The complete graph on `Fin 2` is a tree. -/
theorem top_fin2_isTree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  refine ⟨SimpleGraph.connected_top, ?_⟩
  intro u c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hcard : c.support.tail.length ≤ Fintype.card (Fin 2) := hnd.length_le_card
  have htail : c.support.tail.length = c.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]
    omega
  simp only [Fintype.card_fin] at hcard
  omega

/-- Counterexample showing that omitting `k < Fintype.card V` makes the `1 / 22` linking lower
bound false: on `Fin 2` with the Dirac measure on the 2-vertex tree `⊤`, `p = 1 / 9`, `k = 2`,
and `τ = 44 = 22 * k`, every standing assumption holds, yet `farFinset` is empty and the linking
probability is `0 < 1 / 22`. -/
theorem linking_dfsBall_far_counterexample_k_ge_card :
    let μ : Measure (SimpleGraph (Fin 2)) := Measure.dirac ⊤
    IsProbabilityMeasure μ ∧
      μ {F : SimpleGraph (Fin 2) | F.IsTree}ᶜ = 0 ∧
      (closeFinset μ 44 (1 / 9) (0 : Fin 2)).card ≤ 2 ∧
      farFinset μ 44 (1 / 9) (0 : Fin 2) = ∅ ∧
      μ.real {F | IsLinking (dfsBall μ 44 (1 / 9) (0 : Fin 2))
        (farFinset μ 44 (1 / 9) (0 : Fin 2)) F} = 0 ∧
      μ.real {F | IsLinking (dfsBall μ 44 (1 / 9) (0 : Fin 2))
        (farFinset μ 44 (1 / 9) (0 : Fin 2)) F} < 1 / 22 := by
  dsimp only
  set μ : Measure (SimpleGraph (Fin 2)) := Measure.dirac ⊤
  have htree : μ {F : SimpleGraph (Fin 2) | F.IsTree}ᶜ = 0 := by
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [top_fin2_isTree]
  have hclose_card : (closeFinset μ 44 (1 / 9) (0 : Fin 2)).card ≤ 2 :=
    (Finset.card_le_univ _).trans (by simp)
  have hdirac_top : μ ({(⊤ : SimpleGraph (Fin 2))}ᶜ) = 0 := by
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
  have hfar_empty : farFinset μ 44 (1 / 9) (0 : Fin 2) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_farFinset_iff, isFar_iff] at hw
    have hae : ∀ᵐ G ∂(rstMeasure μ), ReachableIn G 44 (0 : Fin 2) w := by
      filter_upwards [rstMeasure_ae_mem μ hdirac_top] with G hG
      by_cases hw0 : w = 0
      · subst hw0
        exact reachableIn_refl G 44 0
      · have hG0 : G 0 = ⊤ := hG 0
        have hadj : (G 0).Adj 0 w := by
          rw [hG0]
          exact Ne.symm hw0
        exact ⟨TemporalWalk.single (T := 44) (t := 0) (by omega) hadj⟩
    have hprob : (rstMeasure μ).real {G | ReachableIn G 44 (0 : Fin 2) w} = 1 := by
      have hcompl : rstMeasure μ {G | ReachableIn G 44 (0 : Fin 2) w}ᶜ = 0 := ae_iff.mp hae
      have hmeas : rstMeasure μ {G | ReachableIn G 44 (0 : Fin 2) w} = 1 := by
        apply le_antisymm (prob_le_one)
        calc (1 : ℝ≥0∞) = rstMeasure μ Set.univ := measure_univ.symm
          _ = rstMeasure μ ({G | ReachableIn G 44 (0 : Fin 2) w} ∪
                {G | ReachableIn G 44 (0 : Fin 2) w}ᶜ) := by rw [Set.union_compl_self]
          _ ≤ rstMeasure μ {G | ReachableIn G 44 (0 : Fin 2) w} +
                rstMeasure μ {G | ReachableIn G 44 (0 : Fin 2) w}ᶜ := measure_union_le _ _
          _ = rstMeasure μ {G | ReachableIn G 44 (0 : Fin 2) w} := by rw [hcompl, add_zero]
      rw [measureReal_def, hmeas, ENNReal.toReal_one]
    linarith
  have hlink_zero : μ.real {F | IsLinking (dfsBall μ 44 (1 / 9) (0 : Fin 2))
      (farFinset μ 44 (1 / 9) (0 : Fin 2)) F} = 0 := by
    rw [hfar_empty]
    simp
  exact ⟨inferInstance, htree, hclose_card, hfar_empty, hlink_zero, by linarith⟩

/-- Matching counterexample at `r = 1` showing that omitting `k < Fintype.card V` makes the
linking-snapshot concentration lower bound false on the 2-vertex tree `⊤` with `k = 2`. -/
theorem many_linking_snapshots_counterexample_k_ge_card :
    let μ : Measure (SimpleGraph (Fin 2)) := Measure.dirac ⊤
    (rstMeasure μ).real
        {G | 9 * (1 : ℝ) / 220 ≤
          ((linkingSnapshots (dfsBall μ 44 (1 / 9) (0 : Fin 2))
            (farFinset μ 44 (1 / 9) (0 : Fin 2)) G 1).card : ℝ)} = 0 ∧
      (rstMeasure μ).real
        {G | 9 * (1 : ℝ) / 220 ≤
          ((linkingSnapshots (dfsBall μ 44 (1 / 9) (0 : Fin 2))
            (farFinset μ 44 (1 / 9) (0 : Fin 2)) G 1).card : ℝ)} <
        1 - Real.exp (-(1 : ℝ) / 4400) := by
  dsimp only
  have hfar : farFinset (Measure.dirac (⊤ : SimpleGraph (Fin 2))) 44 (1 / 9) (0 : Fin 2) = ∅ :=
    linking_dfsBall_far_counterexample_k_ge_card.2.2.2.1
  have hempty :
      {G : TemporalGraph (Fin 2) | 9 * (1 : ℝ) / 220 ≤
        ((linkingSnapshots (dfsBall (Measure.dirac ⊤) 44 (1 / 9) (0 : Fin 2))
          (farFinset (Measure.dirac ⊤) 44 (1 / 9) (0 : Fin 2)) G 1).card : ℝ)} = ∅ := by
    ext G
    have hsnap : linkingSnapshots (dfsBall (Measure.dirac ⊤) 44 (1 / 9) (0 : Fin 2))
        (farFinset (Measure.dirac ⊤) 44 (1 / 9) (0 : Fin 2)) G 1 = ∅ := by
      ext i
      rw [hfar, mem_linkingSnapshots_iff]
      simp
    simp only [hsnap, Finset.card_empty, Nat.cast_zero, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_le]
    norm_num
  have hzero :
      (rstMeasure (Measure.dirac (⊤ : SimpleGraph (Fin 2)))).real
        {G | 9 * (1 : ℝ) / 220 ≤
          ((linkingSnapshots (dfsBall (Measure.dirac ⊤) 44 (1 / 9) (0 : Fin 2))
            (farFinset (Measure.dirac ⊤) 44 (1 / 9) (0 : Fin 2)) G 1).card : ℝ)} = 0 := by
    rw [hempty, measureReal_empty]
  have hpos : (0 : ℝ) < 1 - Real.exp (-(1 : ℝ) / 4400) := by
    have : Real.exp (-(1 : ℝ) / 4400) < 1 := by
      simpa using Real.exp_lt_exp.mpr (by norm_num : -(1 : ℝ) / 4400 < 0)
    linarith
  exact ⟨hzero, by linarith⟩

end Counterexample

end Papers.arxiv_2508_03361
