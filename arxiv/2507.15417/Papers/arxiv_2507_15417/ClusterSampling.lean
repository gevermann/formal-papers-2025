module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dahoon Lee, Chenglin Fan, Euiwoong Lee,
   "1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP",
   arXiv:2507.15417, https://arxiv.org/abs/2507.15417. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15417.BSCLP
public import Papers.arxiv_2507_15417.RaghavendraTan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cluster Sampling from the Bounded Chromatic Sub-Cluster LP (`main.tex:869-954`)

This module formalizes Section 4.3 (`subsec:sampling`, `main.tex:869-954`) of Dahoon Lee, Chenglin
Fan, and Euiwoong Lee, *1.64-Approximation for Chromatic Correlation Clustering via Chromatic
Cluster LP* (`arXiv:2507.15417`):

- `bsclp_sum_div_size_eq_emptyTotal` (Proposition at `main.tex:896`):
  `∑_{(s, c, u)} y_u^{s, c} / s = y_∅` (and `1 ≤ y_∅` when `V` is nonempty).
- `condLocalPseudoDist`: conditioned degree-`(r - 2)` atom-constant `LocalPseudoDist`
  `y'_S = y_{S ∪ {u}}^{s, c} / y_u^{s, c}` (`main.tex:881`).
- Algorithm 7 (`alg:sampling`, `sampleSingleCluster`, `main.tex:874-884`): samples `(s, c, u)`
  proportional to `y_u^{s, c} / s` and runs `raghavendraTan_exists` on `y'`.
- `sampleSingleCluster_prob_mem` (Chromatic Extension of Lemma 17, `main.tex:902`):
  `Pr[v ∈ C] = 1 / y_∅`.
- `sampleSingleCluster_prob_pair_color_le`, `sampleSingleCluster_prob_pair_le`,
  `sampleSingleCluster_prob_sep_color_le` (Lemma `lem:err` / Chromatic Extension of Lemma 18,
  `main.tex:908-931`).
- `sum_pairErrColorWeighted_le` and `sum_color_pairErrColorWeighted_le` (Chromatic Extension of
  Lemma 19, `main.tex:933-954`), proving `∑_{c, v, w} y_∅^c err_{vw}^c ≤ 2 ε₁ |Ẽ²|` (with zero
  `|L|` factor under the repaired color-blind admissible edge set `Ẽ²`).
-/

public section

namespace Papers.arxiv_2507_15417

open scoped ENNReal NNReal

section ClusterSampling

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-! ### Proposition (`main.tex:896`): `∑_{(s, c, u)} y_u^{s, c} / s = y_∅` -/

/-- Per-color empty-set identity: `∑_{s, u} y_u^{s, c} / s = y_∅^c` (`r ≥ 1`). -/
theorem bsclp_sum_div_size_eq_emptyColor {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r : ℕ} (hr : 1 ≤ r) {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    (c : L) :
    ∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ u : V, y.val s c {u} / (s : ℝ) = y.emptyColor c := by
  rw [BSCLPSol.emptyColor_eq, BSCLPSol.sumS_eq]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have ht := hy.trans s hs c ∅ (by simpa using hr)
  rw [← ht, ← Finset.sum_div, one_div_mul_eq_div]
  rfl

/-- Proposition (`main.tex:896`): `∑_{(s, c, u)} y_u^{s, c} / s = y_∅` (`r ≥ 1`). -/
theorem bsclp_sum_div_size_eq_emptyTotal {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r : ℕ} (hr : 1 ≤ r) {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) :
    ∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ c : L, ∑ u : V, y.val s c {u} / (s : ℝ) =
      y.emptyTotal := by
  rw [BSCLPSol.emptyTotal_eq, BSCLPSol.sumSC_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact bsclp_sum_div_size_eq_emptyColor hr hy c

/-- `y_∅ ≥ 1` whenever `V` is nonempty (`r ≥ 1`). -/
theorem one_le_emptyTotal [Nonempty V] {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r : ℕ} (hr : 1 ≤ r) {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) :
    1 ≤ y.emptyTotal := by
  rw [← bsclp_sum_div_size_eq_emptyTotal hr hy]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hterm : ∀ s ∈ Finset.Icc 1 (Fintype.card V), ∀ c : L, ∀ u : V,
      y.val s c {u} / (Fintype.card V : ℝ) ≤ y.val s c {u} / (s : ℝ) := by
    intro s hs c u
    have hs1 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hs).1
    have hsn : (s : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hs).2
    exact div_le_div_of_nonneg_left (hy.nonneg s c {u}) hs1 hsn
  have hsum : (∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ c : L, ∑ u : V,
        y.val s c {u} / (Fintype.card V : ℝ)) ≤
      ∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ c : L, ∑ u : V, y.val s c {u} / (s : ℝ) :=
    Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun u _ ↦
      hterm s hs c u
  have heq : (∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ c : L, ∑ u : V,
        y.val s c {u} / (Fintype.card V : ℝ)) = 1 := by
    simp_rw [← Finset.sum_div]
    rw [Finset.sum_comm]
    have hswap : (∑ c : L, ∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ u : V, y.val s c {u}) =
        ∑ u : V, y.sumSC {u} := by
      have h1 : ∀ c : L, (∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ u : V, y.val s c {u}) =
          ∑ u : V, y.sumS c {u} := fun c ↦ by rw [Finset.sum_comm]; rfl
      simp_rw [h1]
      rw [Finset.sum_comm]
      rfl
    rw [hswap]
    have hones : ∑ u : V, y.sumSC {u} = (Fintype.card V : ℝ) := by
      rw [Finset.sum_congr rfl fun u _ ↦ hy.vertex_one u, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ]
    rw [hones, div_self hn_pos.ne']
  linarith

/-! ### Conditioned local pseudodistribution `y'_S = y_{S ∪ {u}}^{s, c} / y_u^{s, c}` -/

/-- Conditioned degree-`(r - 2)` local pseudodistribution `y'_S = y_{S ∪ {u}}^{s, c} / y_u^{s, c}`
(`main.tex:881`). -/
noncomputable def condLocalPseudoDist {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r : ℕ} (hr : 2 ≤ r) {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (Fintype.card V)) (c : L) (u : V)
    (hyu : 0 < y.val s c {u}) : LocalPseudoDist V (r - 2) where
  val S := y.val s c (insert u S) / y.val s c {u}
  val_empty := by simp [div_self hyu.ne']
  incl_excl S T hdisj hST := by
    by_cases huT : u ∈ T
    · set T₀ := T.erase u
      have huT₀ : u ∉ T₀ := Finset.notMem_erase u T
      have hT_eq : T = insert u T₀ := (Finset.insert_erase huT).symm
      have hzero : ∑ T' ∈ T.powerset, (-1 : ℝ) ^ T'.card *
          (y.val s c (insert u (S ∪ T')) / y.val s c {u}) = 0 := by
        rw [hT_eq, Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image (by
            intro A hA B hB heq
            have huA : u ∉ A := fun h ↦ huT₀ (Finset.mem_powerset.1 hA h)
            have huB : u ∉ B := fun h ↦ huT₀ (Finset.mem_powerset.1 hB h)
            have h1 := congrArg (fun X ↦ X.erase u) heq
            rwa [Finset.erase_insert huA, Finset.erase_insert huB] at h1)]
          have hneg : ∀ A ∈ T₀.powerset,
              (-1 : ℝ) ^ (insert u A).card *
                (y.val s c (insert u (S ∪ insert u A)) / y.val s c {u}) =
              -((-1 : ℝ) ^ A.card * (y.val s c (insert u (S ∪ A)) / y.val s c {u})) := by
            intro A hA
            have huA : u ∉ A := fun h ↦ huT₀ (Finset.mem_powerset.1 hA h)
            have hset : insert u (S ∪ insert u A) = insert u (S ∪ A) := by
              ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
            rw [hset, Finset.card_insert_of_notMem huA, pow_succ]
            ring
          rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, add_neg_cancel]
        · rw [Finset.disjoint_left]
          intro X h1 h2
          rcases Finset.mem_image.1 h2 with ⟨A, _, rfl⟩
          exact huT₀ (Finset.mem_powerset.1 h1 (Finset.mem_insert_self u A))
      rw [hzero]
    · have hdisj' : Disjoint (insert u S) T :=
        Finset.disjoint_insert_left.2 ⟨huT, hdisj⟩
      have hcard' : (insert u S ∪ T).card ≤ r := by
        have h1 : (insert u S ∪ T).card ≤ (S ∪ T).card + 1 := by
          rw [Finset.insert_union]; exact Finset.card_insert_le _ _
        omega
      have hie := (hy.incl_excl s hs c (insert u S) T hdisj' hcard').1
      have hrew : (∑ T' ∈ T.powerset,
            (-1 : ℝ) ^ T'.card * (y.val s c (insert u (S ∪ T')) / y.val s c {u})) =
          (∑ T' ∈ T.powerset, (-1 : ℝ) ^ T'.card * y.val s c (insert u S ∪ T')) /
            y.val s c {u} := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun T' _ ↦ ?_
        rw [Finset.insert_union, mul_div_assoc]
      rw [hrew]
      exact div_nonneg hie hyu.le

/-- `condLocalPseudoDist` is `AtomConstant Φp`. -/
theorem condLocalPseudoDist_atomConstant {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r : ℕ} (hr : 2 ≤ r) {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (Fintype.card V)) (c : L) (u : V)
    (hyu : 0 < y.val s c {u}) :
    (condLocalPseudoDist hr hy hs c u hyu).AtomConstant Φp := by
  intro S hS a haS b hab
  dsimp only [condLocalPseudoDist]
  congr 1
  set R := insert u S
  have hRr : R.card + 1 ≤ r := by
    have h1 : R.card ≤ S.card + 1 := Finset.card_insert_le u S
    omega
  by_cases hau : a = u
  · subst hau
    have heq : insert a (insert b (S.erase a)) = insert b R := by
      ext x; simp only [R, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | ⟨_, hxS⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hxS)
      · rintro (rfl | rfl | hxS)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr (Or.inr ⟨hxa, hxS⟩)
    rw [heq]
    exact hy.val_insert_atom hs c hRr (Finset.mem_insert_self a S) hab
  · set R' := insert u (insert b (S.erase a))
    have hR'r : R'.card + 1 ≤ r := by
      have h1 : R'.card ≤ (insert b (S.erase a)).card + 1 := Finset.card_insert_le _ _
      have h2 : (insert b (S.erase a)).card ≤ (S.erase a).card + 1 := Finset.card_insert_le _ _
      have h3 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one haS
      omega
    have hjoin : insert b R = insert a R' := by
      ext x; simp only [R, R', Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | hxS)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr (Or.inr (Or.inr ⟨hxa, hxS⟩))
      · rintro (rfl | rfl | rfl | ⟨_, hxS⟩)
        · exact Or.inr (Or.inr haS)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hxS)
    have h1 := hy.val_insert_atom hs c hRr (Finset.mem_insert_of_mem haS) hab
    have h2 := hy.val_insert_atom hs c hR'r
      (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)) hab.symm
    rw [h1, hjoin, ← h2]

/-! ### Conditional cluster sampling (`alg:sampling` inner call) -/

/-- Existence of the conditional Raghavendra–Tan distribution for `(s, c, u)` with
`y_u^{s, c} > 0`. -/
private theorem sampleCondCluster_exists {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    {s : ℕ} (c : L) (u : V) (h : s ∈ Finset.Icc 1 (Fintype.card V) ∧ 0 < y.val s c {u}) :
    ∃ μ : PMF (Finset V),
      (∀ C ∈ μ.support, (∀ K ∈ Φp.clusters, (K ∩ C).Nonempty → K ⊆ C) ∧
        Φp.clusterOf u ⊆ C ∧ C ⊆ admissibleN2 φ Φp ε u) ∧
      (∀ v : V, pmfExpect μ (fun C ↦ if v ∈ C then (1 : ℝ) else 0) =
        y.val s c {u, v} / y.val s c {u}) ∧
      (∑ v ∈ admissibleN2 φ Φp ε u \ Φp.clusterOf u,
        ∑ w ∈ admissibleN2 φ Φp ε u \ Φp.clusterOf u,
          |pmfExpect μ (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) -
            y.val s c {u, v, w} / y.val s c {u}| ≤
        Real.sqrt (Real.log 2 / (2 * (k : ℝ))) *
          ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) ^ 2) := by
  have hr2 : 2 ≤ r := by omega
  obtain ⟨μ, hsupp, hmarg, herr⟩ := raghavendraTan_exists (condLocalPseudoDist hr2 hy h.1 c u h.2)
    Φp (condLocalPseudoDist_atomConstant hr2 hy h.1 c u h.2)
    hk1 (by omega) ((Φp.mem_clusters_iff _).2 ⟨u, rfl⟩)
    Finset.disjoint_sdiff (admissibleN2_sdiff_union_atoms φ Φp ε u)
    (fun v hv ↦ by
      dsimp only [condLocalPseudoDist]
      have hpair : insert u ({v} : Finset V) = insert v ({u} : Finset V) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hpair, ← hy.val_insert_atom h.1 c (by simp; omega) (Finset.mem_singleton_self u)
        (Φp.clusterOf_eq_of_mem hv).symm, div_self h.2.ne'])
    (fun v hv ↦ by
      dsimp only [condLocalPseudoDist]
      have hvN : v ∉ admissibleN2 φ Φp ε u := fun hN ↦ by
        by_cases hvK : v ∈ Φp.clusterOf u
        · exact hv (Finset.mem_union_left _ hvK)
        · exact hv (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hN, hvK⟩))
      have hsum0 := hy.admissible_support u v c hvN
      have hle : y.val s c {u, v} ≤ y.sumS c {u, v} :=
        Finset.single_le_sum (fun s' _ ↦ hy.nonneg s' c {u, v}) h.1
      have hnn := hy.nonneg s c {u, v}
      have h0 : y.val s c {u, v} = 0 := by linarith
      change y.val s c {u, v} / y.val s c {u} = 0
      rw [h0, zero_div])
  have hKu_sub : Φp.clusterOf u ⊆ admissibleN2 φ Φp ε u := fun x hx ↦
    (mem_admissibleN2_iff φ Φp ε u x).2 (Or.inl hx)
  have hunion : Φp.clusterOf u ∪ (admissibleN2 φ Φp ε u \ Φp.clusterOf u) =
      admissibleN2 φ Φp ε u := Finset.union_sdiff_of_subset hKu_sub
  refine ⟨μ, fun C hC ↦ ?_, hmarg, herr⟩
  rcases hsupp C hC with ⟨ha, hb, hc⟩
  exact ⟨ha, hb, hunion ▸ hc⟩

/-- Conditional cluster distribution returned by Raghavendra–Tan on `condLocalPseudoDist` for
`(s, c, u)` with `s ∈ Icc 1 n` and `y_u^{s, c} > 0` (dummy `PMF.pure ∅` outside). -/
noncomputable def sampleCondCluster {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    (s : ℕ) (c : L) (u : V) : PMF (Finset V) := by
  classical
  exact if h : s ∈ Finset.Icc 1 (Fintype.card V) ∧ 0 < y.val s c {u} then
    (sampleCondCluster_exists hk1 hkr hy c u h).choose
  else PMF.pure ∅

/-- Support, marginal, and pairwise error guarantees of `sampleCondCluster`. -/
theorem sampleCondCluster_spec {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (Fintype.card V)) (c : L) (u : V)
    (hyu : 0 < y.val s c {u}) :
    let μ := sampleCondCluster hk1 hkr hy s c u
    (∀ C ∈ μ.support, (∀ K ∈ Φp.clusters, (K ∩ C).Nonempty → K ⊆ C) ∧
      Φp.clusterOf u ⊆ C ∧ C ⊆ admissibleN2 φ Φp ε u) ∧
    (∀ v : V, pmfExpect μ (fun C ↦ if v ∈ C then (1 : ℝ) else 0) =
      y.val s c {u, v} / y.val s c {u}) ∧
    (∑ v ∈ admissibleN2 φ Φp ε u \ Φp.clusterOf u,
      ∑ w ∈ admissibleN2 φ Φp ε u \ Φp.clusterOf u,
        |pmfExpect μ (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) -
          y.val s c {u, v, w} / y.val s c {u}| ≤
      Real.sqrt (Real.log 2 / (2 * (k : ℝ))) *
        ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) ^ 2) := by
  classical
  have hcond : s ∈ Finset.Icc 1 (Fintype.card V) ∧ 0 < y.val s c {u} := ⟨hs, hyu⟩
  dsimp only
  unfold sampleCondCluster
  rw [dite_eq_left hcond]
  exact (sampleCondCluster_exists hk1 hkr hy c u hcond).choose_spec

/-- Conditional pairwise error `err_{vw|u}^{s, c} := |Pr[v, w ∈ C | s, c, u] - y'_{vw}|`
(`main.tex:894`). -/
noncomputable def pairErrCond {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    (s : ℕ) (c : L) (u v w : V) : ℝ :=
  if s ∈ Finset.Icc 1 (Fintype.card V) ∧ 0 < y.val s c {u} then
    |pmfExpect (sampleCondCluster hk1 hkr hy s c u)
      (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) -
      y.val s c {u, v, w} / y.val s c {u}|
  else 0

theorem pairErrCond_nonneg {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    (s : ℕ) (c : L) (u v w : V) :
    0 ≤ pairErrCond hk1 hkr hy s c u v w := by
  unfold pairErrCond
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

/-- `pairErrCond` vanishes whenever `v` or `w` lies outside `Ñ_u² \ K_u` (`main.tex:895`). -/
theorem pairErrCond_eq_zero_of_not_mem {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (Fintype.card V)) (c : L) (u v w : V)
    (hyu : 0 < y.val s c {u})
    (hnot : v ∉ admissibleN2 φ Φp ε u \ Φp.clusterOf u ∨
            w ∉ admissibleN2 φ Φp ε u \ Φp.clusterOf u) :
    pairErrCond hk1 hkr hy s c u v w = 0 := by
  have hspec := sampleCondCluster_spec hk1 hkr hy hs c u hyu
  rcases hspec with ⟨hsupp, hmarg, _⟩
  unfold pairErrCond
  rw [ite_eq_left ⟨hs, hyu⟩]
  have hone : ∀ a b : V, a ∉ admissibleN2 φ Φp ε u \ Φp.clusterOf u →
      pmfExpect (sampleCondCluster hk1 hkr hy s c u)
        (fun C ↦ if a ∈ C ∧ b ∈ C then (1 : ℝ) else 0) =
      y.val s c {u, a, b} / y.val s c {u} := by
    intro a b ha
    by_cases haK : a ∈ Φp.clusterOf u
    · have hind : ∀ C ∈ (sampleCondCluster hk1 hkr hy s c u).support,
          (if a ∈ C ∧ b ∈ C then (1 : ℝ) else 0) = if b ∈ C then (1 : ℝ) else 0 := fun C hC ↦ by
        have haC : a ∈ C := (hsupp C hC).2.1 haK
        simp [haC]
      rw [pmfExpect_congr_on_support _ hind, hmarg b]
      congr 1
      have hcard : ({u, b} : Finset V).card + 1 ≤ r := by
        have := Finset.card_le_two (a := u) (b := b); omega
      have hset : insert a ({u, b} : Finset V) = {u, a, b} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [← hset]
      exact hy.val_insert_atom hs c hcard (Finset.mem_insert_self u {b})
        (Φp.clusterOf_eq_of_mem haK).symm
    · have haN : a ∉ admissibleN2 φ Φp ε u := fun hN ↦ ha (Finset.mem_sdiff.2 ⟨hN, haK⟩)
      have hind : ∀ C ∈ (sampleCondCluster hk1 hkr hy s c u).support,
          (if a ∈ C ∧ b ∈ C then (1 : ℝ) else 0) = 0 := fun C hC ↦ by
        have haC : a ∉ C := fun h ↦ haN ((hsupp C hC).2.2 h)
        simp [haC]
      rw [pmfExpect_congr_on_support _ hind, pmfExpect_const]
      have hsum0 := hy.admissible_support u a c haN
      have h3r : ({u, a, b} : Finset V).card ≤ r := by
        have h1 : ({u, a, b} : Finset V).card ≤ ({a, b} : Finset V).card + 1 :=
          Finset.card_insert_le _ _
        have h2 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      have hsub : ({u, a} : Finset V) ⊆ {u, a, b} := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      have hle1 : y.val s c {u, a, b} ≤ y.val s c {u, a} := hy.mono hs c hsub h3r
      have hle2 : y.val s c {u, a} ≤ y.sumS c {u, a} :=
        Finset.single_le_sum (fun s' _ ↦ hy.nonneg s' c {u, a}) hs
      have hnn := hy.nonneg s c {u, a, b}
      have h0 : y.val s c {u, a, b} = 0 := by linarith
      rw [h0, zero_div]
  rcases hnot with hv | hw
  · rw [hone v w hv, sub_self, abs_zero]
  · have hcomm1 : (fun C : Finset V ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) =
        fun C ↦ if w ∈ C ∧ v ∈ C then (1 : ℝ) else 0 := funext fun C ↦ by simp [and_comm]
    have hcomm2 : ({u, v, w} : Finset V) = {u, w, v} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hcomm1, hcomm2, hone w v hw, sub_self, abs_zero]

/-- `pairErrCond` vanishes for all `(v, w)` when `s = |K_u|` (`main.tex:941`). -/
theorem pairErrCond_eq_zero_of_size_eq_atom {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (Fintype.card V)) (c : L) (u v w : V)
    (hyu : 0 < y.val s c {u}) (hseq : s = (Φp.clusterOf u).card) :
    pairErrCond hk1 hkr hy s c u v w = 0 := by
  by_cases hv : v ∈ admissibleN2 φ Φp ε u \ Φp.clusterOf u
  · have hvK : v ∉ Φp.clusterOf u := (Finset.mem_sdiff.1 hv).2
    have ht := hy.trans s hs c {u} (by simp; omega)
    have hsum_all : ∑ x : V, y.val s c (insert x {u}) = (s : ℝ) * y.val s c {u} := by
      have hs_ne : (s : ℝ) ≠ 0 := by
        have := (Finset.mem_Icc.1 hs).1; exact_mod_cast (by omega : s ≠ 0)
      rw [one_div, inv_mul_eq_iff_eq_mul₀ hs_ne] at ht
      exact ht
    have hsum_Ku : ∑ x ∈ Φp.clusterOf u, y.val s c (insert x {u}) =
        ((Φp.clusterOf u).card : ℝ) * y.val s c {u} := by
      have hpt : ∀ x ∈ Φp.clusterOf u, y.val s c (insert x {u}) = y.val s c {u} := fun x hx ↦
        (hy.val_insert_atom hs c (by simp; omega) (Finset.mem_singleton_self u)
          (Φp.clusterOf_eq_of_mem hx).symm).symm
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have hsum_out : ∑ x ∈ Finset.univ \ Φp.clusterOf u, y.val s c (insert x {u}) = 0 := by
      have hsplit : (∑ x ∈ Φp.clusterOf u, y.val s c (insert x {u})) +
          ∑ x ∈ Finset.univ \ Φp.clusterOf u, y.val s c (insert x {u}) =
          ∑ x : V, y.val s c (insert x {u}) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      have hcard_eq : ((Φp.clusterOf u).card : ℝ) = (s : ℝ) := by exact_mod_cast hseq.symm
      rw [hsum_Ku, hsum_all, hcard_eq] at hsplit
      linarith
    have hv0 : y.val s c {u, v} = 0 := by
      have hpt := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hy.nonneg s c (insert x {u})).1
        hsum_out v (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvK⟩)
      have hpair : insert v ({u} : Finset V) = {u, v} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rwa [hpair] at hpt
    have hspec := sampleCondCluster_spec hk1 hkr hy hs c u hyu
    have hprob_v : pmfExpect (sampleCondCluster hk1 hkr hy s c u)
        (fun C ↦ if v ∈ C then (1 : ℝ) else 0) = 0 := by
      rw [hspec.2.1 v, hv0, zero_div]
    have hprob_vw : pmfExpect (sampleCondCluster hk1 hkr hy s c u)
        (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) = 0 := by
      have hnn : 0 ≤ pmfExpect (sampleCondCluster hk1 hkr hy s c u)
          (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) := by
        rw [pmfExpect_eq_sum]
        exact Finset.sum_nonneg fun C _ ↦
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
      have hle : pmfExpect (sampleCondCluster hk1 hkr hy s c u)
          (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) ≤
          pmfExpect (sampleCondCluster hk1 hkr hy s c u)
            (fun C ↦ if v ∈ C then (1 : ℝ) else 0) := by
        rw [pmfExpect_eq_sum, pmfExpect_eq_sum]
        refine Finset.sum_le_sum fun C _ ↦
          mul_le_mul_of_nonneg_left (by split_ifs <;> simp_all) ENNReal.toReal_nonneg
      linarith
    have h3r : ({u, v, w} : Finset V).card ≤ r := by
      have h1 := Finset.card_insert_le u ({v, w} : Finset V)
      have h2 := Finset.card_le_two (a := v) (b := w)
      omega
    have hsub : ({u, v} : Finset V) ⊆ {u, v, w} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have huvw0 : y.val s c {u, v, w} = 0 := by
      have hle := hy.mono hs c hsub h3r
      have hnn := hy.nonneg s c {u, v, w}
      linarith
    unfold pairErrCond
    rw [ite_eq_left ⟨hs, hyu⟩, hprob_vw, huvw0, zero_div, sub_self, abs_zero]
  · exact pairErrCond_eq_zero_of_not_mem hk1 hkr hy hs c u v w hyu (Or.inl hv)

/-! ### Algorithm 7 (`alg:sampling`, `main.tex:874-884`) -/

/-- Distribution over triples `(s, c, u)` proportional to `y_u^{s, c} / s` (`main.tex:880`). -/
noncomputable def seedTriplePMF [Nonempty V] {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r : ℕ} (hr : 1 ≤ r) {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) :
    PMF (Finset.Icc 1 (Fintype.card V) × L × V) :=
  PMF.ofFintype
    (fun p ↦ ENNReal.ofReal ((y.val p.1.1 p.2.1 {p.2.2} / (p.1.1 : ℝ)) / y.emptyTotal))
    (by
      have hy0 : 0 < y.emptyTotal := lt_of_lt_of_le zero_lt_one (one_le_emptyTotal hr hy)
      have hnn : ∀ p : Finset.Icc 1 (Fintype.card V) × L × V,
          0 ≤ (y.val p.1.1 p.2.1 {p.2.2} / (p.1.1 : ℝ)) / y.emptyTotal := fun p ↦
        div_nonneg (div_nonneg (hy.nonneg _ _ _) (Nat.cast_nonneg _)) hy0.le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hnn p)]
      have hsum : (∑ p : Finset.Icc 1 (Fintype.card V) × L × V,
            (y.val p.1.1 p.2.1 {p.2.2} / (p.1.1 : ℝ)) / y.emptyTotal) = 1 := by
        rw [← Finset.sum_div (f := fun p : Finset.Icc 1 (Fintype.card V) × L × V ↦
          y.val p.1.1 p.2.1 {p.2.2} / (p.1.1 : ℝ)), Fintype.sum_prod_type]
        have h1 : (∑ s : Finset.Icc 1 (Fintype.card V), ∑ q : L × V,
              y.val s.1 q.1 {q.2} / (s.1 : ℝ)) =
            ∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ c : L, ∑ u : V, y.val s c {u} / (s : ℝ) := by
          simp_rw [Fintype.sum_prod_type]
          exact Finset.sum_coe_sort (Finset.Icc 1 (Fintype.card V))
            (fun s : ℕ ↦ ∑ c : L, ∑ u : V, y.val s c {u} / (s : ℝ))
        rw [h1, bsclp_sum_div_size_eq_emptyTotal hr hy, div_self hy0.ne']
      rw [hsum, ENNReal.ofReal_one])

/-- Algorithm 7 (`alg:sampling`, `main.tex:874-884`): samples a single colored cluster `(C, c)`
from a feasible BSCLP solution `y`. -/
noncomputable def sampleSingleCluster [Nonempty V] {φ : CCCInstance V L}
    {Φp : ChromaticClustering V L} {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) : PMF (Finset V × L) :=
  (seedTriplePMF (by omega) hy).bind fun p ↦
    (sampleCondCluster hk1 hkr hy p.1.1 p.2.1 p.2.2).map (·, p.2.1)

/-- Helper rewriting `pmfExpect (sampleSingleCluster ...)` as an explicit triple sum. -/
private theorem sampleSingleCluster_expect_eq [Nonempty V] {φ : CCCInstance V L}
    {Φp : ChromaticClustering V L} {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) (f : Finset V × L → ℝ) :
    pmfExpect (sampleSingleCluster hk1 hkr hy) f =
      (1 / y.emptyTotal) *
        ∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ c : L, ∑ u : V,
          (y.val s c {u} / (s : ℝ)) *
            pmfExpect (sampleCondCluster hk1 hkr hy s c u) (fun C ↦ f (C, c)) := by
  have hy0 : 0 < y.emptyTotal := lt_of_lt_of_le zero_lt_one (one_le_emptyTotal (by omega) hy)
  unfold sampleSingleCluster
  rw [pmfExpect_bind, pmfExpect_eq_sum]
  simp_rw [pmfExpect_map]
  have hpt : ∀ p : Finset.Icc 1 (Fintype.card V) × L × V,
      (seedTriplePMF (by omega) hy p).toReal *
        pmfExpect (sampleCondCluster hk1 hkr hy p.1.1 p.2.1 p.2.2) (fun C ↦ f (C, p.2.1)) =
      (1 / y.emptyTotal) * ((y.val p.1.1 p.2.1 {p.2.2} / (p.1.1 : ℝ)) *
        pmfExpect (sampleCondCluster hk1 hkr hy p.1.1 p.2.1 p.2.2) (fun C ↦ f (C, p.2.1))) := by
    intro p
    unfold seedTriplePMF
    rw [PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (div_nonneg (div_nonneg (hy.nonneg _ _ _) (Nat.cast_nonneg _)) hy0.le)]
    ring
  simp_rw [hpt]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  simp_rw [Fintype.sum_prod_type]
  exact Finset.sum_coe_sort (Finset.Icc 1 (Fintype.card V))
    (fun s : ℕ ↦ ∑ c : L, ∑ u : V,
      (y.val s c {u} / (s : ℝ)) *
        pmfExpect (sampleCondCluster hk1 hkr hy s c u) (fun C ↦ f (C, c)))

/-- Weighted per-color pairwise error `y_∅^c * err_{vw}^c = ∑_{s, u} (y_u^{s,c}/s) err_{vw|u}^{s,c}`
(`main.tex:894`). -/
noncomputable def pairErrColorWeighted {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    (c : L) (v w : V) : ℝ :=
  ∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ u : V,
    (y.val s c {u} / (s : ℝ)) * pairErrCond hk1 hkr hy s c u v w

/-- Per-color average pairwise error `err_{vw}^c = (y_∅^c err_{vw}^c) / y_∅^c` (`main.tex:894`). -/
noncomputable def pairErrColor {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y)
    (c : L) (v w : V) : ℝ :=
  pairErrColorWeighted hk1 hkr hy c v w / y.emptyColor c

/-- Unconditional average pairwise error `err_{vw} = (∑_c y_∅^c err_{vw}^c) / y_∅`
(`main.tex:894`). -/
@[expose] noncomputable def pairErrTotal {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) (v w : V) : ℝ :=
  (∑ c : L, pairErrColorWeighted hk1 hkr hy c v w) / y.emptyTotal

/-- Expansion of `pairErrTotal`. -/
theorem pairErrTotal_eq {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) (v w : V) :
    pairErrTotal hk1 hkr hy v w =
      (∑ c : L, pairErrColorWeighted hk1 hkr hy c v w) / y.emptyTotal := rfl

theorem pairErrColorWeighted_nonneg {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) (c : L) (v w : V) :
    0 ≤ pairErrColorWeighted hk1 hkr hy c v w :=
  Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun u _ ↦
    mul_nonneg (div_nonneg (hy.nonneg s c {u}) (Nat.cast_nonneg s))
      (pairErrCond_nonneg hk1 hkr hy s c u v w)

theorem pairErrColorWeighted_symm {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) (c : L) (v w : V) :
    pairErrColorWeighted hk1 hkr hy c v w = pairErrColorWeighted hk1 hkr hy c w v := by
  unfold pairErrColorWeighted pairErrCond
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  split_ifs
  · have h1 : (fun C : Finset V ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) =
        fun C ↦ if w ∈ C ∧ v ∈ C then (1 : ℝ) else 0 := funext fun C ↦ by simp [and_comm]
    have h2 : ({u, v, w} : Finset V) = {u, w, v} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [h1, h2]
  · rfl

theorem emptyColor_mul_pairErrColor {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) (c : L) (v w : V) :
    y.emptyColor c * pairErrColor hk1 hkr hy c v w = pairErrColorWeighted hk1 hkr hy c v w := by
  unfold pairErrColor
  by_cases hc : y.emptyColor c = 0
  · rw [hc, zero_mul]
    have hsum := bsclp_sum_div_size_eq_emptyColor (by omega) hy c
    rw [hc] at hsum
    have hzero : ∀ s ∈ Finset.Icc 1 (Fintype.card V), ∀ u : V, y.val s c {u} / (s : ℝ) = 0 := by
      intro s hs u
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
        Finset.sum_nonneg fun u' _ ↦ div_nonneg (hy.nonneg s' c {u'}) (Nat.cast_nonneg s')).1
        hsum s hs
      exact (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
        div_nonneg (hy.nonneg s c {u'}) (Nat.cast_nonneg s)).1 hs0 u (Finset.mem_univ u)
    unfold pairErrColorWeighted
    symm
    exact Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun u _ ↦ by rw [hzero s hs u, zero_mul]
  · exact mul_div_cancel₀ _ hc

/-! ### Lemma 17 & Lemma 18 extensions (`main.tex:902-931`) -/

/-- **Chromatic Extension of Lemma 17 of Cao et al. 2024** (`main.tex:902-907`):
`Pr[v ∈ C] = 1 / y_∅`. -/
theorem sampleSingleCluster_prob_mem [Nonempty V] {φ : CCCInstance V L}
    {Φp : ChromaticClustering V L} {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) (v : V) :
    pmfExpect (sampleSingleCluster hk1 hkr hy) (fun p ↦ if v ∈ p.1 then (1 : ℝ) else 0) =
      1 / y.emptyTotal := by
  rw [sampleSingleCluster_expect_eq]
  have hterm : ∀ s ∈ Finset.Icc 1 (Fintype.card V), ∀ c : L, ∀ u : V,
      (y.val s c {u} / (s : ℝ)) *
        pmfExpect (sampleCondCluster hk1 hkr hy s c u) (fun C ↦ if v ∈ C then (1 : ℝ) else 0) =
      y.val s c (insert u {v}) / (s : ℝ) := by
    intro s hs c u
    by_cases hyu : 0 < y.val s c {u}
    · rw [(sampleCondCluster_spec hk1 hkr hy hs c u hyu).2.1 v]
      have hpair : ({u, v} : Finset V) = insert u {v} := rfl
      rw [hpair]
      field_simp [hyu.ne']
    · have h0 : y.val s c {u} = 0 := le_antisymm (not_lt.1 hyu) (hy.nonneg s c {u})
      have huv0 : y.val s c (insert u {v}) = 0 := by
        have hsub : ({u} : Finset V) ⊆ insert u {v} :=
          Finset.singleton_subset_iff.2 (Finset.mem_insert_self u {v})
        have h2r : (insert u ({v} : Finset V)).card ≤ r := (Finset.card_le_two).trans (by omega)
        have hle := hy.mono hs c hsub h2r
        have hnn := hy.nonneg s c (insert u {v})
        linarith
      rw [h0, huv0, zero_div, zero_mul]
  have hsum : (∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ c : L, ∑ u : V,
        (y.val s c {u} / (s : ℝ)) *
          pmfExpect (sampleCondCluster hk1 hkr hy s c u) (fun C ↦ if v ∈ C then (1 : ℝ) else 0)) =
      1 := by
    have h1 : ∀ s ∈ Finset.Icc 1 (Fintype.card V), ∀ c : L,
        (∑ u : V, (y.val s c {u} / (s : ℝ)) *
          pmfExpect (sampleCondCluster hk1 hkr hy s c u) (fun C ↦ if v ∈ C then (1 : ℝ) else 0)) =
        y.val s c {v} := by
      intro s hs c
      rw [Finset.sum_congr rfl fun u _ ↦ hterm s hs c u]
      have ht := hy.trans s hs c {v} (by simp; omega)
      rw [← ht, ← Finset.sum_div, one_div_mul_eq_div]
    rw [Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun c _ ↦ h1 s hs c,
      Finset.sum_comm]
    exact hy.vertex_one v
  rw [hsum, mul_one]

/-- Two-sided colored pair-probability deviation bound powering Lemma `lem:err`
(`main.tex:920-926`): `|Pr[v, w ∈ C ∧ color = c] - y_{vw}^c / y_∅| ≤ (y_∅^c err_{vw}^c) / y_∅`. -/
theorem sampleSingleCluster_prob_pair_color_abs_sub [Nonempty V] {φ : CCCInstance V L}
    {Φp : ChromaticClustering V L} {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) (c : L) (v w : V) :
    |pmfExpect (sampleSingleCluster hk1 hkr hy)
        (fun p ↦ if v ∈ p.1 ∧ w ∈ p.1 ∧ p.2 = c then (1 : ℝ) else 0) -
      y.sumS c {v, w} / y.emptyTotal| ≤
      pairErrColorWeighted hk1 hkr hy c v w / y.emptyTotal := by
  have hy0 : 0 < y.emptyTotal := lt_of_lt_of_le zero_lt_one (one_le_emptyTotal (by omega) hy)
  rw [sampleSingleCluster_expect_eq]
  have hcol_only : (∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ c' : L, ∑ u : V,
        (y.val s c' {u} / (s : ℝ)) *
          pmfExpect (sampleCondCluster hk1 hkr hy s c' u)
            (fun C ↦ if v ∈ C ∧ w ∈ C ∧ c' = c then (1 : ℝ) else 0)) =
      ∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ u : V,
        (y.val s c {u} / (s : ℝ)) *
          pmfExpect (sampleCondCluster hk1 hkr hy s c u)
            (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hne
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      simp [hne, pmfExpect_const]
    · intro hnot; exact absurd (Finset.mem_univ c) hnot
  rw [hcol_only]
  have hyvw_eq : y.sumS c {v, w} =
      ∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ u : V, y.val s c {u, v, w} / (s : ℝ) := by
    rw [BSCLPSol.sumS_eq]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have h2r : ({v, w} : Finset V).card + 1 ≤ r := by
      have := Finset.card_le_two (a := v) (b := w); omega
    have ht := hy.trans s hs c {v, w} h2r
    rw [← ht, ← Finset.sum_div, one_div_mul_eq_div]
  rw [hyvw_eq, one_div_mul_eq_div, ← sub_div, abs_div, abs_of_pos hy0]
  refine div_le_div_of_nonneg_right ?_ hy0.le
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  by_cases hyu : 0 < y.val s c {u}
  · have hrew : (y.val s c {u} / (s : ℝ)) *
        pmfExpect (sampleCondCluster hk1 hkr hy s c u)
          (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) -
        y.val s c {u, v, w} / (s : ℝ) =
        (y.val s c {u} / (s : ℝ)) *
          (pmfExpect (sampleCondCluster hk1 hkr hy s c u)
            (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) -
           y.val s c {u, v, w} / y.val s c {u}) := by
      field_simp [hyu.ne']
    rw [hrew, abs_mul, abs_of_nonneg (div_nonneg hyu.le (Nat.cast_nonneg s))]
    unfold pairErrCond
    rw [ite_eq_left ⟨hs, hyu⟩]
  · have h0 : y.val s c {u} = 0 := le_antisymm (not_lt.1 hyu) (hy.nonneg s c {u})
    have h3r : ({u, v, w} : Finset V).card ≤ r := by
      have h1 := Finset.card_insert_le u ({v, w} : Finset V)
      have h2 := Finset.card_le_two (a := v) (b := w)
      omega
    have hsub : ({u} : Finset V) ⊆ {u, v, w} :=
      Finset.singleton_subset_iff.2 (Finset.mem_insert_self u {v, w})
    have huvw0 : y.val s c {u, v, w} = 0 := by
      have hle := hy.mono hs c hsub h3r
      have hnn := hy.nonneg s c {u, v, w}
      linarith
    rw [h0, huvw0]
    simp

/-- **Lemma `lem:err` (1)** (`main.tex:913`): upper bound on `Pr[v, w ∈ C ∧ color = c]`. -/
theorem sampleSingleCluster_prob_pair_color_le [Nonempty V] {φ : CCCInstance V L}
    {Φp : ChromaticClustering V L} {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) (c : L) (v w : V) :
    pmfExpect (sampleSingleCluster hk1 hkr hy)
        (fun p ↦ if v ∈ p.1 ∧ w ∈ p.1 ∧ p.2 = c then (1 : ℝ) else 0) ≤
      y.sumS c {v, w} / y.emptyTotal + pairErrColorWeighted hk1 hkr hy c v w / y.emptyTotal := by
  have h := (abs_sub_le_iff.1 (sampleSingleCluster_prob_pair_color_abs_sub hk1 hkr hy c v w)).1
  linarith

/-- **Lemma `lem:err` (2)** (`main.tex:914`):
`Pr[v ∈ C ∧ w ∈ C] ≤ y_{vw} / y_∅ + err_{vw}`. -/
theorem sampleSingleCluster_prob_pair_le [Nonempty V] {φ : CCCInstance V L}
    {Φp : ChromaticClustering V L} {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) (v w : V) :
    pmfExpect (sampleSingleCluster hk1 hkr hy)
        (fun p ↦ if v ∈ p.1 ∧ w ∈ p.1 then (1 : ℝ) else 0) ≤
      y.sumSC {v, w} / y.emptyTotal + pairErrTotal hk1 hkr hy v w := by
  have hsplit : (fun p : Finset V × L ↦ if v ∈ p.1 ∧ w ∈ p.1 then (1 : ℝ) else 0) =
      fun p ↦ ∑ c : L, if v ∈ p.1 ∧ w ∈ p.1 ∧ p.2 = c then (1 : ℝ) else 0 := by
    funext p
    by_cases hvw : v ∈ p.1 ∧ w ∈ p.1
    · simp [hvw]
    · rw [ite_eq_right hvw]
      symm
      exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ hvw ⟨h.1, h.2.1⟩
  rw [hsplit, pmfExpect_finset_sum]
  calc ∑ c : L, pmfExpect (sampleSingleCluster hk1 hkr hy)
          (fun p ↦ if v ∈ p.1 ∧ w ∈ p.1 ∧ p.2 = c then (1 : ℝ) else 0)
      ≤ ∑ c : L, (y.sumS c {v, w} / y.emptyTotal +
          pairErrColorWeighted hk1 hkr hy c v w / y.emptyTotal) :=
        Finset.sum_le_sum fun c _ ↦ sampleSingleCluster_prob_pair_color_le hk1 hkr hy c v w
    _ = y.sumSC {v, w} / y.emptyTotal + pairErrTotal hk1 hkr hy v w := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
        rfl

/-- **Lemma `lem:err` (3)** (`main.tex:915`):
`Pr[v ∈ C ∧ ¬(w ∈ C ∧ color = c)] ≤ (1 - y_{vw}^c) / y_∅ + (y_∅^c / y_∅) err_{vw}^c`. -/
theorem sampleSingleCluster_prob_sep_color_le [Nonempty V] {φ : CCCInstance V L}
    {Φp : ChromaticClustering V L} {ε ε₁ : ℝ} {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) (c : L) (v w : V) :
    pmfExpect (sampleSingleCluster hk1 hkr hy)
        (fun p ↦ if v ∈ p.1 ∧ ¬(w ∈ p.1 ∧ p.2 = c) then (1 : ℝ) else 0) ≤
      (1 - y.sumS c {v, w}) / y.emptyTotal +
        pairErrColorWeighted hk1 hkr hy c v w / y.emptyTotal := by
  have hsub : pmfExpect (sampleSingleCluster hk1 hkr hy)
        (fun p ↦ if v ∈ p.1 ∧ ¬(w ∈ p.1 ∧ p.2 = c) then (1 : ℝ) else 0) =
      pmfExpect (sampleSingleCluster hk1 hkr hy) (fun p ↦ if v ∈ p.1 then (1 : ℝ) else 0) -
      pmfExpect (sampleSingleCluster hk1 hkr hy)
        (fun p ↦ if v ∈ p.1 ∧ w ∈ p.1 ∧ p.2 = c then (1 : ℝ) else 0) := by
    rw [pmfExpect_eq_sum, pmfExpect_eq_sum, pmfExpect_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hv : v ∈ p.1 <;> by_cases hw : w ∈ p.1 ∧ p.2 = c <;> simp [hv, hw]
  rw [hsub, sampleSingleCluster_prob_mem hk1 hkr hy v]
  have hlb := (abs_sub_le_iff.1 (sampleSingleCluster_prob_pair_color_abs_sub hk1 hkr hy c v w)).2
  rw [sub_div]
  linarith

/-! ### Lemma 19 extension (`main.tex:933-954`): Global pairwise error sum -/

/-- **Chromatic Extension of Lemma 19 of Cao et al. 2024** (`main.tex:933-954`, per-color form):
when `√(log 2 / (2 k)) ≤ ε₁²`,
`∑_{v, w ∈ V} y_∅^c err_{vw}^c ≤ ε₁ * ∑_{u ∈ V} |Ñ_u² \ K_u| * y_u^c`. -/
theorem sum_pairErrColorWeighted_le {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} (hε₁ : 0 < ε₁) {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    (hk_err : Real.sqrt (Real.log 2 / (2 * (k : ℝ))) ≤ ε₁ ^ 2)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) (c : L) :
    ∑ v : V, ∑ w : V, pairErrColorWeighted hk1 hkr hy c v w ≤
      ε₁ * ∑ u : V, ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) * y.sumS c {u} := by
  have hswap : (∑ v : V, ∑ w : V, pairErrColorWeighted hk1 hkr hy c v w) =
      ∑ u : V, ∑ s ∈ Finset.Icc 1 (Fintype.card V), (y.val s c {u} / (s : ℝ)) *
        ∑ v : V, ∑ w : V, pairErrCond hk1 hkr hy s c u v w := by
    unfold pairErrColorWeighted
    calc (∑ v : V, ∑ w : V, ∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ u : V,
            (y.val s c {u} / (s : ℝ)) * pairErrCond hk1 hkr hy s c u v w)
        = ∑ v : V, ∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ w : V, ∑ u : V,
            (y.val s c {u} / (s : ℝ)) * pairErrCond hk1 hkr hy s c u v w :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ v : V, ∑ u : V, ∑ w : V,
            (y.val s c {u} / (s : ℝ)) * pairErrCond hk1 hkr hy s c u v w := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ u : V, ∑ v : V, ∑ w : V,
            (y.val s c {u} / (s : ℝ)) * pairErrCond hk1 hkr hy s c u v w :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u : V, ∑ s ∈ Finset.Icc 1 (Fintype.card V), ∑ v : V, ∑ w : V,
            (y.val s c {u} / (s : ℝ)) * pairErrCond hk1 hkr hy s c u v w := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  set U := admissibleN2 φ Φp ε u \ Φp.clusterOf u
  have hterm_s : ∀ s ∈ Finset.Icc 1 (Fintype.card V),
      (y.val s c {u} / (s : ℝ)) * (∑ v : V, ∑ w : V, pairErrCond hk1 hkr hy s c u v w) ≤
      ε₁ * (U.card : ℝ) * y.val s c {u} := by
    intro s hs
    by_cases hyu : 0 < y.val s c {u}
    · by_cases hseq : s = (Φp.clusterOf u).card
      · have h0 : ∑ v : V, ∑ w : V, pairErrCond hk1 hkr hy s c u v w = 0 :=
          Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun w _ ↦
            pairErrCond_eq_zero_of_size_eq_atom hk1 hkr hy hs c u v w hyu hseq
        rw [h0, mul_zero]
        exact mul_nonneg (mul_nonneg hε₁.le (Nat.cast_nonneg _)) hyu.le
      · have hs_gt : ((Φp.clusterOf u).card : ℝ) + ε₁ * (U.card : ℝ) < (s : ℝ) := by
          by_contra hle
          push Not at hle
          have h0 := hy.size_gap u s c hseq hle
          linarith
        -- Restrict sum over `v, w : V` to `U × U`.
        have hrestrict : (∑ v : V, ∑ w : V, pairErrCond hk1 hkr hy s c u v w) =
            ∑ v ∈ U, ∑ w ∈ U, pairErrCond hk1 hkr hy s c u v w := by
          rw [← Finset.sum_subset (Finset.subset_univ U)]
          · refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.sum_subset (Finset.subset_univ U)]
            intro w _ hwU
            exact pairErrCond_eq_zero_of_not_mem hk1 hkr hy hs c u v w hyu (Or.inr hwU)
          · intro v _ hvU
            exact Finset.sum_eq_zero fun w _ ↦
              pairErrCond_eq_zero_of_not_mem hk1 hkr hy hs c u v w hyu (Or.inl hvU)
        have herr_U : (∑ v ∈ U, ∑ w ∈ U, pairErrCond hk1 hkr hy s c u v w) ≤
            ε₁ ^ 2 * (U.card : ℝ) ^ 2 := by
          have hspec := (sampleCondCluster_spec hk1 hkr hy hs c u hyu).2.2
          have hcongr : (∑ v ∈ U, ∑ w ∈ U, pairErrCond hk1 hkr hy s c u v w) =
              ∑ v ∈ U, ∑ w ∈ U,
                |pmfExpect (sampleCondCluster hk1 hkr hy s c u)
                  (fun C ↦ if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) -
                  y.val s c {u, v, w} / y.val s c {u}| :=
            Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by
              unfold pairErrCond; rw [ite_eq_left ⟨hs, hyu⟩]
          rw [hcongr]
          exact hspec.trans (mul_le_mul_of_nonneg_right hk_err (sq_nonneg _))
        -- `ε₁ * |U| ≤ s - |K_u| ≤ s`, hence `(y_u^{s,c}/s) * ε₁² |U|² ≤ ε₁ |U| * y_u^{s,c}`.
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hs).1
        have hεU_le_s : ε₁ * (U.card : ℝ) ≤ (s : ℝ) := by
          have hKu_nn : (0 : ℝ) ≤ ((Φp.clusterOf u).card : ℝ) := Nat.cast_nonneg _
          linarith
        rw [hrestrict]
        calc (y.val s c {u} / (s : ℝ)) * ∑ v ∈ U, ∑ w ∈ U, pairErrCond hk1 hkr hy s c u v w
            ≤ (y.val s c {u} / (s : ℝ)) * (ε₁ ^ 2 * (U.card : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left herr_U (div_nonneg hyu.le hs_pos.le)
          _ = (y.val s c {u} * (ε₁ * (U.card : ℝ))) * ((ε₁ * (U.card : ℝ)) / (s : ℝ)) := by ring
          _ ≤ (y.val s c {u} * (ε₁ * (U.card : ℝ))) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hyu.le (mul_nonneg hε₁.le
                (Nat.cast_nonneg _)))
              exact (div_le_one hs_pos).2 hεU_le_s
          _ = ε₁ * (U.card : ℝ) * y.val s c {u} := by ring
    · have h0 : y.val s c {u} = 0 := le_antisymm (not_lt.1 hyu) (hy.nonneg s c {u})
      rw [h0, zero_div, zero_mul, mul_zero]
  calc (∑ s ∈ Finset.Icc 1 (Fintype.card V), (y.val s c {u} / (s : ℝ)) *
          ∑ v : V, ∑ w : V, pairErrCond hk1 hkr hy s c u v w)
      ≤ ∑ s ∈ Finset.Icc 1 (Fintype.card V), ε₁ * (U.card : ℝ) * y.val s c {u} :=
        Finset.sum_le_sum hterm_s
    _ = ε₁ * ((U.card : ℝ) * y.sumS c {u}) := by
        rw [← Finset.mul_sum]
        rw [BSCLPSol.sumS_eq]
        ring

/-- Color-summed Lemma 19 (`main.tex:952, 1056-1058`, ZERO `|L|` factor!):
`∑_{c : L} ∑_{v, w : V} y_∅^c err_{vw}^c ≤ 2 * ε₁ * |Ẽ²|`. -/
theorem sum_color_pairErrColorWeighted_le {φ : CCCInstance V L} {Φp : ChromaticClustering V L}
    {ε ε₁ : ℝ} (hε₁ : 0 < ε₁) {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    (hk_err : Real.sqrt (Real.log 2 / (2 * (k : ℝ))) ≤ ε₁ ^ 2)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) :
    ∑ c : L, ∑ v : V, ∑ w : V, pairErrColorWeighted hk1 hkr hy c v w ≤
      2 * ε₁ * ((admissibleEdges φ Φp ε).card : ℝ) := by
  calc (∑ c : L, ∑ v : V, ∑ w : V, pairErrColorWeighted hk1 hkr hy c v w)
      ≤ ∑ c : L, ε₁ * ∑ u : V,
          ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) * y.sumS c {u} :=
        Finset.sum_le_sum fun c _ ↦ sum_pairErrColorWeighted_le hε₁ hk1 hkr hk_err hy c
    _ = ε₁ * ∑ u : V, ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) * y.sumSC {u} := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.mul_sum]
        rfl
    _ = ε₁ * ∑ u : V, ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) := by
        congr 1
        exact Finset.sum_congr rfl fun u _ ↦ by rw [hy.vertex_one u, mul_one]
    _ = 2 * ε₁ * ((admissibleEdges φ Φp ε).card : ℝ) := by
        rw [sum_card_admissibleN2_sdiff_eq_two_mul φ Φp ε]
        ring

/-- Unconditional global pairwise error bound (`main.tex:933, 1057`):
`y_∅ * ∑_{v, w : V} err_{vw} ≤ 2 * ε₁ * |Ẽ²|`. -/
theorem emptyTotal_mul_sum_pairErrTotal_le [Nonempty V] {φ : CCCInstance V L}
    {Φp : ChromaticClustering V L} {ε ε₁ : ℝ} (hε₁ : 0 < ε₁) {r k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    (hk_err : Real.sqrt (Real.log 2 / (2 * (k : ℝ))) ≤ ε₁ ^ 2)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε ε₁ r y) :
    y.emptyTotal * ∑ v : V, ∑ w : V, pairErrTotal hk1 hkr hy v w ≤
      2 * ε₁ * ((admissibleEdges φ Φp ε).card : ℝ) := by
  have hy0 : 0 < y.emptyTotal := lt_of_lt_of_le zero_lt_one (one_le_emptyTotal (by omega) hy)
  have heq : y.emptyTotal * ∑ v : V, ∑ w : V, pairErrTotal hk1 hkr hy v w =
      ∑ c : L, ∑ v : V, ∑ w : V, pairErrColorWeighted hk1 hkr hy c v w := by
    unfold pairErrTotal
    have h1 : ∀ v : V, (∑ w : V, (∑ c : L, pairErrColorWeighted hk1 hkr hy c v w) / y.emptyTotal) =
        (∑ w : V, ∑ c : L, pairErrColorWeighted hk1 hkr hy c v w) / y.emptyTotal := fun v ↦
      (Finset.sum_div _ _ _).symm
    simp_rw [h1]
    rw [← Finset.sum_div (f := fun v : V ↦ ∑ w : V, ∑ c : L, pairErrColorWeighted hk1 hkr hy c v w),
      mul_div_cancel₀ _ hy0.ne']
    calc (∑ v : V, ∑ w : V, ∑ c : L, pairErrColorWeighted hk1 hkr hy c v w)
        = ∑ v : V, ∑ c : L, ∑ w : V, pairErrColorWeighted hk1 hkr hy c v w :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c : L, ∑ v : V, ∑ w : V, pairErrColorWeighted hk1 hkr hy c v w := Finset.sum_comm
  rw [heq]
  exact sum_color_pairErrColorWeighted_le hε₁ hk1 hkr hk_err hy

end ClusterSampling

end Papers.arxiv_2507_15417
