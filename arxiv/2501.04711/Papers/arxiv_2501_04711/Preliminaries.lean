module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debdas Ghosh, Anshika, Jen-Chih Yao, and
   Xiaopeng Zhao, "Quasi-Newton Method for Set Optimization Problems with Set-Valued Mapping Given
   by Finitely Many Vector-Valued Functions", arXiv:2501.04711, https://arxiv.org/abs/2501.04711.
   Original paper copyright (c) 2024 the author(s), licensed under CC-BY-4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.SetOptimization.Gerstewitz
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Section 2: Preliminaries, Cone Domination, Gerstewitz Scalarization, and `(SOP)`

This module formalizes Section 1 (Problem `(A)`) and Section 2 of
`arXiv:2501.04711` (`Revision_Paper.tex`, lines 119–245):

1. **Cone-induced partial and strict orders (Definition 2.1)**: `ConeLe`,
   `ConeLt`, and the dual cone `dualCone` on `EuclideanSpace ℝ (Fin m)`.
2. **Minimal and weakly minimal elements & compact domination (Definition 2.2, Proposition
2.3)**: `coneMinSet`, `coneWMinSet`, `coneMinSet_subset_coneWMinSet`, and Jahn's
   domination identity `A + K = Min(A, K) + K` (`domination_property_of_isCompact`) for every
   nonempty compact set `A ⊆ ℝ^m` relative to a closed, convex, pointed cone `K`.
3. **Gerstewitz scalarizing functional (Definition 2.4, Proposition 2.5)**:
   `IsLeast` attainment of `min {t ∈ ℝ | t e ∈ y + K}` (`isLeast_gerstewitz`), all six properties
   (i)–(vi) of Proposition 2.5, and the compact dual-slice support representation
   `gerstewitz_eq_sSup_dualSlice` / `exists_mem_dualSlice_gerstewitz`.
4. **Lower set-less relations and problem `(SOP)` (Definitions 2.6–2.7, Assumption 2.8)**:
`LowerSetLe` (`≼^l`), `LowerSetLt` (`≺^l`), general constrained problem
   `(A)` (`IsConstrainedWeakMin`), unconstrained local/global weakly minimal solutions
   (`IsLocalWeakMinSOP`, `IsWeakMinSOP`), and `C²` finitely generated set-valued objectives
   (`FiniteSetObj`).
-/

@[expose] public section

open Filter Topology
open scoped Pointwise NNReal

namespace Papers.arxiv_2501_04711

/-- Euclidean vector space `ℝ^d` with the standard `L²` inner product and norm
(`Revision_Paper.tex:144-148`). -/
abbrev EuclidVec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-! ### Cone-induced partial and strict orders, dual cone, and minimal elements -/

section ConeOrderAndMinimal

variable {m : ℕ}

/-- The dual cone `K* = {y ∈ ℝ^m | ∀ z ∈ K, 0 ≤ ⟪y, z⟫}` (`Revision_Paper.tex:152`). -/
noncomputable def dualCone (K : ProperCone ℝ (EuclidVec m)) : ProperCone ℝ (EuclidVec m) :=
  ProperCone.innerDual (K : Set (EuclidVec m))

@[simp]
theorem mem_dualCone_iff {K : ProperCone ℝ (EuclidVec m)} {y : EuclidVec m} :
    y ∈ dualCone K ↔ ∀ z ∈ K, 0 ≤ inner ℝ z y :=
  ProperCone.mem_innerDual

/-- Cone-induced partial order `y ≼ z ↔ z - y ∈ K`
(Definition 2.1, `Revision_Paper.tex:160-164`). -/
def ConeLe (K : ProperCone ℝ (EuclidVec m)) (y z : EuclidVec m) : Prop :=
  z - y ∈ K

/-- Cone-induced strict order `y ≺ z ↔ z - y ∈ interior K`
(Definition 2.1, `Revision_Paper.tex:160-164`). -/
def ConeLt (K : ProperCone ℝ (EuclidVec m)) (y z : EuclidVec m) : Prop :=
  z - y ∈ interior (K : Set (EuclidVec m))

@[simp]
theorem coneLe_iff {K : ProperCone ℝ (EuclidVec m)} {y z : EuclidVec m} :
    ConeLe K y z ↔ z - y ∈ K := .rfl

@[simp]
theorem coneLt_iff {K : ProperCone ℝ (EuclidVec m)} {y z : EuclidVec m} :
    ConeLt K y z ↔ z - y ∈ interior (K : Set (EuclidVec m)) := .rfl

theorem ConeLe.refl (K : ProperCone ℝ (EuclidVec m)) (y : EuclidVec m) : ConeLe K y y := by
  simp [ConeLe]

theorem ConeLe.trans {K : ProperCone ℝ (EuclidVec m)} {x y z : EuclidVec m}
    (hxy : ConeLe K x y) (hyz : ConeLe K y z) : ConeLe K x z := by
  have hsum := K.add_mem hyz hxy
  rwa [sub_add_sub_cancel] at hsum

theorem ConeLe.antisymm {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {x y : EuclidVec m} (hxy : ConeLe K x y) (hyx : ConeLe K y x) : x = y := by
  rw [coneLe_iff] at hyx
  have hneg : -(y - x) ∈ K := by simpa only [neg_sub] using hyx
  exact (sub_eq_zero.mp (hK hxy hneg)).symm

theorem ConeLt.coneLe {K : ProperCone ℝ (EuclidVec m)} {x y : EuclidVec m}
    (h : ConeLt K x y) : ConeLe K x y :=
  interior_subset h

theorem zero_notMem_interior_of_isSalient [NeZero m] {K : ProperCone ℝ (EuclidVec m)}
    (hK : K.IsSalient) : (0 : EuclidVec m) ∉ interior (K : Set (EuclidVec m)) := by
  intro h0
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  exact ProperCone.neg_notMem_of_mem_interior htop h0 (by simp)

theorem ConeLt.irrefl [NeZero m] {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    (x : EuclidVec m) : ¬ ConeLt K x x := by
  simpa [ConeLt] using zero_notMem_interior_of_isSalient hK

theorem add_mem_interior_cone {K : ProperCone ℝ (EuclidVec m)} {u v : EuclidVec m}
    (hu : u ∈ interior (K : Set (EuclidVec m))) (hv : v ∈ K) :
    u + v ∈ interior (K : Set (EuclidVec m)) := by
  have hsub : (K : Set (EuclidVec m)) + (K : Set (EuclidVec m)) ⊆ (K : Set (EuclidVec m)) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact K.add_mem ha hb
  exact interior_mono hsub (subset_interior_add_left (Set.add_mem_add hu hv))

theorem ConeLt.trans_le {K : ProperCone ℝ (EuclidVec m)} {x y z : EuclidVec m}
    (hxy : ConeLt K x y) (hyz : ConeLe K y z) : ConeLt K x z := by
  have h := add_mem_interior_cone hxy hyz
  rwa [add_comm, sub_add_sub_cancel] at h

theorem ConeLe.trans_lt {K : ProperCone ℝ (EuclidVec m)} {x y z : EuclidVec m}
    (hxy : ConeLe K x y) (hyz : ConeLt K y z) : ConeLt K x z := by
  have h := add_mem_interior_cone hyz hxy
  rwa [sub_add_sub_cancel] at h

/-- Set of minimal elements `Min(A, K) = {z ∈ A : ({z} - K) ∩ A = {z}}`
(Definition 2.2, `Revision_Paper.tex:167-172`). -/
def coneMinSet (K : ProperCone ℝ (EuclidVec m)) (A : Set (EuclidVec m)) : Set (EuclidVec m) :=
  {z ∈ A | (({z} - (K : Set (EuclidVec m))) ∩ A) = {z}}

/-- Set of weakly minimal elements `WMin(A, K) = {z ∈ A : ({z} - interior K) ∩ A = ∅}`
(Definition 2.2, `Revision_Paper.tex:167-172`). -/
def coneWMinSet (K : ProperCone ℝ (EuclidVec m)) (A : Set (EuclidVec m)) : Set (EuclidVec m) :=
  {z ∈ A | (({z} - interior (K : Set (EuclidVec m))) ∩ A) = ∅}

theorem coneMinSet_subset {K : ProperCone ℝ (EuclidVec m)} {A : Set (EuclidVec m)} :
    coneMinSet K A ⊆ A :=
  fun _ hz ↦ hz.1

theorem coneWMinSet_subset {K : ProperCone ℝ (EuclidVec m)} {A : Set (EuclidVec m)} :
    coneWMinSet K A ⊆ A :=
  fun _ hz ↦ hz.1

/-- Pointwise characterization of `z ∈ coneMinSet K A`: `z ∈ A` and every `a ∈ A` with
`z - a ∈ K` satisfies `a = z`. -/
theorem mem_coneMinSet_iff {K : ProperCone ℝ (EuclidVec m)} {A : Set (EuclidVec m)}
    {z : EuclidVec m} :
    z ∈ coneMinSet K A ↔ z ∈ A ∧ ∀ a ∈ A, z - a ∈ K → a = z := by
  refine ⟨fun ⟨hzA, hEq⟩ ↦ ⟨hzA, fun a ha hza ↦ ?_⟩, fun ⟨hzA, hmin⟩ ↦ ⟨hzA, ?_⟩⟩
  · have hmem : a ∈ ({z} - (K : Set (EuclidVec m))) ∩ A :=
      ⟨⟨z, rfl, z - a, hza, sub_sub_cancel z a⟩, ha⟩
    rwa [hEq, Set.mem_singleton_iff] at hmem
  · refine Set.Subset.antisymm ?_
      (Set.singleton_subset_iff.mpr ⟨⟨z, rfl, 0, K.zero_mem, sub_zero z⟩, hzA⟩)
    rintro a ⟨⟨_, rfl, k, hk, hzk⟩, haA⟩
    rw [Set.mem_singleton_iff]
    exact hmin a haA (by rwa [← hzk, sub_sub_cancel])

/-- Pointwise characterization of `z ∈ coneWMinSet K A`: `z ∈ A` and no `a ∈ A` satisfies
`z - a ∈ interior K`. -/
theorem mem_coneWMinSet_iff {K : ProperCone ℝ (EuclidVec m)} {A : Set (EuclidVec m)}
    {z : EuclidVec m} :
    z ∈ coneWMinSet K A ↔ z ∈ A ∧ ∀ a ∈ A, z - a ∉ interior (K : Set (EuclidVec m)) := by
  refine ⟨fun ⟨hzA, hemp⟩ ↦ ⟨hzA, fun a ha hint ↦ ?_⟩,
    fun ⟨hzA, hw⟩ ↦ ⟨hzA, Set.eq_empty_iff_forall_notMem.mpr ?_⟩⟩
  · have hmem : a ∈ ({z} - interior (K : Set (EuclidVec m))) ∩ A :=
      ⟨⟨z, rfl, z - a, hint, sub_sub_cancel z a⟩, ha⟩
    rw [hemp] at hmem
    exact hmem
  · rintro a ⟨⟨_, rfl, k, hk, hzk⟩, haA⟩
    exact hw a haA (by rwa [← hzk, sub_sub_cancel])

/-- Every minimal element wrt a pointed cone in nontrivial `ℝ^m` is weakly minimal. -/
theorem coneMinSet_subset_coneWMinSet [NeZero m] {K : ProperCone ℝ (EuclidVec m)}
    (hK : K.IsSalient) (A : Set (EuclidVec m)) :
    coneMinSet K A ⊆ coneWMinSet K A := by
  intro z hz
  rw [mem_coneMinSet_iff] at hz
  rw [mem_coneWMinSet_iff]
  refine ⟨hz.1, fun a ha hint ↦ ?_⟩
  have heq : a = z := hz.2 a ha (interior_subset hint)
  subst heq
  rw [sub_self] at hint
  exact zero_notMem_interior_of_isSalient hK hint

/-- **Proposition 2.3 (Domination property of compact sets)**:
For every compact set `A ⊆ ℝ^m` and closed, convex, pointed cone `K`, every `a ∈ A` dominates
some minimal element `z ∈ Min(A, K)`, and `A + K = Min(A, K) + K`
(`Revision_Paper.tex:174-175`). -/
theorem exists_mem_coneMinSet_coneLe_of_isCompact {K : ProperCone ℝ (EuclidVec m)}
    (hK : K.IsSalient) {A : Set (EuclidVec m)} (hA : IsCompact A) {a : EuclidVec m} (ha : a ∈ A) :
    ∃ z ∈ coneMinSet K A, ConeLe K z a := by
  obtain ⟨v, hv⟩ := (ProperCone.isSolid_innerDual_iff_isSalient (K := K)).mpr hK
  let S : Set (EuclidVec m) := ({a} - (K : Set (EuclidVec m))) ∩ A
  have hS_ne : S.Nonempty := ⟨a, ⟨a, rfl, 0, K.zero_mem, sub_zero a⟩, ha⟩
  have hclosed_sub : IsClosed ({a} - (K : Set (EuclidVec m))) := by
    have heq : ({a} - (K : Set (EuclidVec m))) = (fun y ↦ a - y) ⁻¹' (K : Set (EuclidVec m)) := by
      ext y
      simp only [Set.mem_sub, Set.mem_singleton_iff, exists_eq_left, Set.mem_preimage]
      exact ⟨fun ⟨k, hk, hy⟩ ↦ by rwa [← hy, sub_sub_cancel],
        fun h ↦ ⟨a - y, h, sub_sub_cancel a y⟩⟩
    rw [heq]
    exact K.isClosed.preimage (continuous_const.sub continuous_id)
  have hS_comp : IsCompact S := hA.inter_left hclosed_sub
  obtain ⟨z, hzS, hmin⟩ :=
    hS_comp.exists_isMinOn hS_ne (continuous_id.inner (𝕜 := ℝ) continuous_const).continuousOn
  rcases hzS with ⟨⟨a', ha'_eq, k₀, hk₀, hza⟩, hzA⟩
  rw [Set.mem_singleton_iff] at ha'_eq
  subst a'
  have haz : a - z ∈ K := by rwa [← hza, sub_sub_cancel]
  refine ⟨z, mem_coneMinSet_iff.mpr ⟨hzA, fun y hy hzy ↦ ?_⟩, haz⟩
  have hay : a - y ∈ K := by
    have hsum := K.add_mem haz hzy
    rwa [sub_add_sub_cancel] at hsum
  have hyS : y ∈ S := ⟨⟨a, rfl, a - y, hay, sub_sub_cancel a y⟩, hy⟩
  have hle : inner ℝ z v ≤ inner ℝ y v := hmin hyS
  by_contra hyz
  have hzy_ne : z - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyz)
  have hmem_dd : z - y ∈ ProperCone.innerDual (dualCone K : Set (EuclidVec m)) := by
    rwa [dualCone, ProperCone.innerDual_innerDual]
  have hpos : 0 < inner ℝ v (z - y) :=
    ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hv hmem_dd hzy_ne
  rw [real_inner_comm, inner_sub_left] at hpos
  linarith

/-- **Proposition 2.3**: For every compact set `A ⊆ ℝ^m` and closed, convex,
pointed cone `K`, `A + K = Min(A, K) + K` (`Revision_Paper.tex:174-175`). -/
theorem domination_property_of_isCompact {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {A : Set (EuclidVec m)} (hA : IsCompact A) :
    A + (K : Set (EuclidVec m)) = coneMinSet K A + (K : Set (EuclidVec m)) := by
  refine Set.Subset.antisymm ?_ (Set.add_subset_add_right coneMinSet_subset)
  rintro _ ⟨a, ha, k, hk, rfl⟩
  obtain ⟨z, hz, haz⟩ := exists_mem_coneMinSet_coneLe_of_isCompact hK hA ha
  exact ⟨z, hz, a - z + k, K.add_mem haz hk, by abel_nf⟩

/-- Whenever `A ⊆ ℝ^m` is nonempty and compact and `K` is pointed, `Min(A, K)` is nonempty. -/
theorem coneMinSet_nonempty_of_isCompact {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {A : Set (EuclidVec m)} (hA : IsCompact A) (hne : A.Nonempty) :
    (coneMinSet K A).Nonempty := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨z, hz, _⟩ := exists_mem_coneMinSet_coneLe_of_isCompact hK hA ha
  exact ⟨z, hz⟩

end ConeOrderAndMinimal

/-! ### Gerstewitz scalarizing functional and dual-slice support representation -/

section GerstewitzProperties

variable {m : ℕ} [NeZero m]

/-- **Definition 2.4 (`Revision_Paper.tex:178-182`)**: Under `K.IsSalient` and `e ∈ interior K`,
`K.gerstewitz e y` is the attained minimum `min {t ∈ ℝ : t • e ∈ {y} + K}`. -/
theorem isLeast_gerstewitz {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m))) (y : EuclidVec m) :
    IsLeast {t : ℝ | t • e ∈ ({y} : Set (EuclidVec m)) + (K : Set (EuclidVec m))}
      (K.gerstewitz e y) := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  have hset : {t : ℝ | t • e ∈ ({y} : Set (EuclidVec m)) + (K : Set (EuclidVec m))} =
      K.gerstewitzSet e y := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.singleton_add, Set.mem_image,
      ProperCone.mem_gerstewitzSet_iff]
    exact ⟨fun ⟨k, hk, htk⟩ ↦ by rwa [← htk, add_sub_cancel_left],
      fun h ↦ ⟨t • e - y, h, add_sub_cancel y (t • e)⟩⟩
  rw [hset]
  refine ⟨?_, fun t ht ↦ csInf_le (ProperCone.bddBelow_gerstewitzSet htop he y) ht⟩
  exact (ProperCone.isClosed_gerstewitzSet K e y).csInf_mem
    (ProperCone.nonempty_gerstewitzSet he y) (ProperCone.bddBelow_gerstewitzSet htop he y)

/-- **Proposition 2.5(i)–(vi) (`\label{gerstewitz}`, `Revision_Paper.tex:186-209`)**:
Complete bundle of the six Gerstewitz scalarizing properties stated in Proposition 2.5:
subadditivity, positive homogeneity of degree `1`, Lipschitz continuity, weak and strict
cone-monotonicity, representability of `-K` and `-interior K`, and translativity along `e`. -/
theorem gerstewitz_properties {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m))) :
    (∀ x y, K.gerstewitz e (x + y) ≤ K.gerstewitz e x + K.gerstewitz e y) ∧
    (∀ (c : ℝ), 0 ≤ c → ∀ x, K.gerstewitz e (c • x) = c * K.gerstewitz e x) ∧
    (∃ L : ℝ≥0, 0 < L ∧ LipschitzWith L (K.gerstewitz e)) ∧
    (∀ x y, (ConeLe K x y → K.gerstewitz e x ≤ K.gerstewitz e y) ∧
      (ConeLt K x y → K.gerstewitz e x < K.gerstewitz e y)) ∧
    (-(K : Set (EuclidVec m)) = {x | K.gerstewitz e x ≤ 0} ∧
      -interior (K : Set (EuclidVec m)) = {x | K.gerstewitz e x < 0}) ∧
    (∀ (x : EuclidVec m) (t : ℝ), K.gerstewitz e (x + t • e) = K.gerstewitz e x + t) := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  refine ⟨ProperCone.gerstewitz_add_le htop he,
    fun c hc x ↦ ProperCone.gerstewitz_smul_of_nonneg htop he hc x,
    ProperCone.lipschitzWith_gerstewitz htop he,
    fun x y ↦ ⟨ProperCone.gerstewitz_mono htop he,
      ProperCone.gerstewitz_strictMono_interior htop he⟩,
    ⟨?_, ?_⟩,
    ProperCone.gerstewitz_add_smul htop he⟩
  · ext x
    simp only [Set.mem_neg, SetLike.mem_coe, Set.mem_ofPred_eq,
      ProperCone.gerstewitz_le_iff htop he, zero_smul, zero_sub]
  · ext x
    simp only [Set.mem_neg, Set.mem_ofPred_eq,
      ProperCone.gerstewitz_lt_iff htop he, zero_smul, zero_sub]

/-- Normalized dual-cone slice `C_e* = {v ∈ K* | ⟪e, v⟫ = 1}`. -/
def dualSlice (K : ProperCone ℝ (EuclidVec m)) (e : EuclidVec m) : Set (EuclidVec m) :=
  {v : EuclidVec m | v ∈ dualCone K ∧ inner ℝ e v = 1}

/-- Every `v ∈ dualSlice K e` yields a linear lower bound `⟪y, v⟫ ≤ K.gerstewitz e y`. -/
theorem inner_le_gerstewitz_of_mem_dualSlice {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e v : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m))) (hv : v ∈ dualSlice K e)
    (y : EuclidVec m) :
    inner ℝ y v ≤ K.gerstewitz e y := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  have hmem : K.gerstewitz e y • e - y ∈ K :=
    (ProperCone.gerstewitz_le_iff htop he).mp le_rfl
  have hnn : 0 ≤ inner ℝ (K.gerstewitz e y • e - y) v := hv.1 hmem
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hv.2, mul_one] at hnn
  linarith

/-- If `K.gerstewitz e` is `L`-Lipschitz, every `v ∈ dualSlice K e` satisfies `‖v‖ ≤ L`. -/
theorem norm_le_of_mem_dualSlice {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e v : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {L : ℝ≥0} (hL : LipschitzWith L (K.gerstewitz e)) (hv : v ∈ dualSlice K e) :
    ‖v‖ ≤ (L : ℝ) := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · have h1 := inner_le_gerstewitz_of_mem_dualSlice hK he hv v
    have h2 : K.gerstewitz e v ≤ (L : ℝ) * ‖v‖ := by
      have hd := hL.dist_le_mul v 0
      rw [ProperCone.gerstewitz_zero htop he, dist_zero_right, dist_zero_right] at hd
      exact (le_abs_self _).trans hd
    rw [real_inner_self_eq_norm_sq] at h1
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    nlinarith [h1.trans h2]

/-- More generally, for any `w ∈ dualCone K`, `‖w‖ ≤ L * inner ℝ e w` where `L` is a Lipschitz
constant of `K.gerstewitz e`. -/
theorem norm_le_mul_inner_of_mem_dualCone {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e w : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {L : ℝ≥0} (hL : LipschitzWith L (K.gerstewitz e)) (hw : w ∈ dualCone K) :
    ‖w‖ ≤ (L : ℝ) * inner ℝ e w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  · have hew : 0 < inner ℝ e w :=
      ProperCone.inner_pos_of_mem_interior_of_mem_innerDual he hw hw0
    let v : EuclidVec m := (inner ℝ e w)⁻¹ • w
    have hv : v ∈ dualSlice K e := by
      refine ⟨(dualCone K).smul_mem hw (inv_nonneg.mpr hew.le), ?_⟩
      rw [inner_smul_right, inv_mul_cancel₀ hew.ne']
    have hnv := norm_le_of_mem_dualSlice hK he hL hv
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hew.le), inv_mul_le_iff₀ hew,
      mul_comm] at hnv
    exact hnv

/-- For every `y ∈ ℝ^m`, `K.gerstewitz e y` is attained by some `v ∈ dualSlice K e`:
`inner ℝ y v = K.gerstewitz e y`. -/
theorem exists_mem_dualSlice_gerstewitz {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m))) (y : EuclidVec m) :
    ∃ v ∈ dualSlice K e, inner ℝ y v = K.gerstewitz e y := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  let t₀ : ℝ := K.gerstewitz e y
  have hnot_int : t₀ • e - y ∉ interior (K : Set (EuclidVec m)) := by
    rw [← ProperCone.gerstewitz_lt_iff htop he]
    exact lt_irrefl t₀
  rw [ProperCone.mem_interior_iff_forall_innerDual_pos] at hnot_int
  push Not at hnot_int
  obtain ⟨v₀, hv₀, hv₀_ne, hle⟩ := hnot_int
  have hev₀ : 0 < inner ℝ e v₀ :=
    ProperCone.inner_pos_of_mem_interior_of_mem_innerDual he hv₀ hv₀_ne
  let v : EuclidVec m := (inner ℝ e v₀)⁻¹ • v₀
  have hv_slice : v ∈ dualSlice K e := by
    refine ⟨(dualCone K).smul_mem hv₀ (inv_nonneg.mpr hev₀.le), ?_⟩
    rw [inner_smul_right, inv_mul_cancel₀ hev₀.ne']
  refine ⟨v, hv_slice, le_antisymm (inner_le_gerstewitz_of_mem_dualSlice hK he hv_slice y) ?_⟩
  have hv_sub : inner ℝ (t₀ • e - y) v ≤ 0 := by
    dsimp [v]
    rw [inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hev₀.le) hle
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hv_slice.2, mul_one] at hv_sub
  linarith

/-- `dualSlice K e` is nonempty and compact whenever `K` is pointed and `e ∈ interior K`. -/
theorem isCompact_dualSlice {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m))) :
    IsCompact (dualSlice K e) := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  obtain ⟨L, _, hL⟩ := ProperCone.lipschitzWith_gerstewitz htop he
  have hclosed : IsClosed (dualSlice K e) :=
    (dualCone K).isClosed.inter
      (isClosed_eq (continuous_const.inner (𝕜 := ℝ) continuous_id) continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [isBounded_iff_forall_norm_le]
  exact ⟨L, fun v hv ↦ norm_le_of_mem_dualSlice hK he hL hv⟩

/-- Dual support formula: `K.gerstewitz e y = sSup ((fun v ↦ inner ℝ y v) '' dualSlice K e)`. -/
theorem gerstewitz_eq_sSup_dualSlice {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m))) (y : EuclidVec m) :
    K.gerstewitz e y = sSup ((fun v : EuclidVec m ↦ inner ℝ y v) '' dualSlice K e) := by
  obtain ⟨v₀, hv₀, heq⟩ := exists_mem_dualSlice_gerstewitz hK he y
  refine le_antisymm ?_ ?_
  · rw [← heq]
    have hbdd : BddAbove ((fun v : EuclidVec m ↦ inner ℝ y v) '' dualSlice K e) :=
      ⟨K.gerstewitz e y, by
        rintro _ ⟨v, hv, rfl⟩
        exact inner_le_gerstewitz_of_mem_dualSlice hK he hv y⟩
    exact le_csSup hbdd ⟨v₀, hv₀, rfl⟩
  · refine csSup_le ⟨inner ℝ y v₀, v₀, hv₀, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact inner_le_gerstewitz_of_mem_dualSlice hK he hv y

end GerstewitzProperties

/-! ### Lower set-less order relations, problems `(A)` and `(SOP)`, and Assumption 2.8 -/

section SetOptimizationProblem

variable {n m : ℕ}

/-- **Definition 2.6 (`\label{set_less}`, `Revision_Paper.tex:213-218`)**:
Lower set-less relation `A ≼^l B ↔ B ⊆ A + K`. -/
def LowerSetLe (K : ProperCone ℝ (EuclidVec m)) (A B : Set (EuclidVec m)) : Prop :=
  B ⊆ A + (K : Set (EuclidVec m))

/-- **Definition 2.6 (`\label{set_less}`, `Revision_Paper.tex:213-218`)**:
Strict lower set-less relation `A ≺^l B ↔ B ⊆ A + interior K`. -/
def LowerSetLt (K : ProperCone ℝ (EuclidVec m)) (A B : Set (EuclidVec m)) : Prop :=
  B ⊆ A + interior (K : Set (EuclidVec m))

@[simp]
theorem lowerSetLe_iff {K : ProperCone ℝ (EuclidVec m)} {A B : Set (EuclidVec m)} :
    LowerSetLe K A B ↔ B ⊆ A + (K : Set (EuclidVec m)) := .rfl

@[simp]
theorem lowerSetLt_iff {K : ProperCone ℝ (EuclidVec m)} {A B : Set (EuclidVec m)} :
    LowerSetLt K A B ↔ B ⊆ A + interior (K : Set (EuclidVec m)) := .rfl

theorem LowerSetLe.refl (K : ProperCone ℝ (EuclidVec m)) (A : Set (EuclidVec m)) :
    LowerSetLe K A A :=
  fun a ha ↦ ⟨a, ha, 0, K.zero_mem, add_zero a⟩

theorem LowerSetLe.trans {K : ProperCone ℝ (EuclidVec m)} {A B C : Set (EuclidVec m)}
    (hAB : LowerSetLe K A B) (hBC : LowerSetLe K B C) : LowerSetLe K A C := by
  rintro c hc
  obtain ⟨b, hb, k₂, hk₂, rfl⟩ := hBC hc
  obtain ⟨a, ha, k₁, hk₁, rfl⟩ := hAB hb
  exact ⟨a, ha, k₁ + k₂, K.add_mem hk₁ hk₂, (add_assoc a k₁ k₂).symm⟩

theorem LowerSetLt.lowerSetLe {K : ProperCone ℝ (EuclidVec m)} {A B : Set (EuclidVec m)}
    (h : LowerSetLt K A B) : LowerSetLe K A B :=
  h.trans (Set.add_subset_add_left interior_subset)

theorem LowerSetLe.trans_lt {K : ProperCone ℝ (EuclidVec m)} {A B C : Set (EuclidVec m)}
    (hAB : LowerSetLe K A B) (hBC : LowerSetLt K B C) : LowerSetLt K A C := by
  rintro c hc
  obtain ⟨b, hb, k₂, hk₂, rfl⟩ := hBC hc
  obtain ⟨a, ha, k₁, hk₁, rfl⟩ := hAB hb
  have hsum : k₁ + k₂ ∈ interior (K : Set (EuclidVec m)) := by
    rw [add_comm]
    exact add_mem_interior_cone hk₂ hk₁
  exact ⟨a, ha, k₁ + k₂, hsum, (add_assoc a k₁ k₂).symm⟩

theorem LowerSetLt.trans_le {K : ProperCone ℝ (EuclidVec m)} {A B C : Set (EuclidVec m)}
    (hAB : LowerSetLt K A B) (hBC : LowerSetLe K B C) : LowerSetLt K A C := by
  rintro c hc
  obtain ⟨b, hb, k₂, hk₂, rfl⟩ := hBC hc
  obtain ⟨a, ha, k₁, hk₁, rfl⟩ := hAB hb
  exact ⟨a, ha, k₁ + k₂, add_mem_interior_cone hk₁ hk₂, (add_assoc a k₁ k₂).symm⟩

/-- General constrained set-valued optimization problem `(A)` (`\label{general_eqn}`,
`Revision_Paper.tex:121-124`): weak minimality of `xBar ∈ X` for `F : ℝ^n → Set (ℝ^m)` on a
constraint set `X ⊆ ℝ^n`. -/
def IsConstrainedWeakMin (K : ProperCone ℝ (EuclidVec m)) (X : Set (EuclidVec n))
    (F : EuclidVec n → Set (EuclidVec m)) (xBar : EuclidVec n) : Prop :=
  xBar ∈ X ∧ ∀ x ∈ X, ¬ LowerSetLt K (F x) (F xBar)

/-- **Assumption 2.8 (`\label{assumption}`, `Revision_Paper.tex:237-244`)**:
A set-valued mapping `F : ℝ^n ⇉ ℝ^m` given by finitely many twice continuously differentiable
vector-valued functions `f^1, ..., f^p : ℝ^n → ℝ^m`. -/
structure FiniteSetObj (n m p : ℕ) where
  /-- Component vector-valued objective mappings `f^1, ..., f^p : ℝ^n → ℝ^m`. -/
  f : Fin p → EuclidVec n → EuclidVec m
  /-- Twice continuous differentiability of every `f^i` on `ℝ^n` (Assumption 2.8). -/
  contDiff_two : ∀ i : Fin p, ContDiff ℝ 2 (f i)

/-- Set-valued evaluation `F(x) = {f^1(x), ..., f^p(x)}` (`Revision_Paper.tex:240`). -/
def FiniteSetObj.eval {n m p : ℕ} (F : FiniteSetObj n m p) (x : EuclidVec n) :
    Set (EuclidVec m) :=
  Set.range (fun i : Fin p ↦ F.f i x)

theorem FiniteSetObj.eval_def {n m p : ℕ} (F : FiniteSetObj n m p) (x : EuclidVec n) :
    F.eval x = Set.range (fun i : Fin p ↦ F.f i x) := rfl

@[simp]
theorem FiniteSetObj.mem_eval_iff {n m p : ℕ} {F : FiniteSetObj n m p} {x : EuclidVec n}
    {y : EuclidVec m} :
    y ∈ F.eval x ↔ ∃ i : Fin p, F.f i x = y := .rfl

theorem FiniteSetObj.eval_finite {n m p : ℕ} (F : FiniteSetObj n m p) (x : EuclidVec n) :
    (F.eval x).Finite :=
  Set.finite_range _

theorem FiniteSetObj.eval_isCompact {n m p : ℕ} (F : FiniteSetObj n m p) (x : EuclidVec n) :
    IsCompact (F.eval x) :=
  (F.eval_finite x).isCompact

theorem FiniteSetObj.eval_nonempty {n m p : ℕ} [NeZero p] (F : FiniteSetObj n m p)
    (x : EuclidVec n) : (F.eval x).Nonempty :=
  ⟨F.f 0 x, 0, rfl⟩

theorem FiniteSetObj.differentiable {n m p : ℕ} (F : FiniteSetObj n m p) (i : Fin p) :
    Differentiable ℝ (F.f i) :=
  (F.contDiff_two i).differentiable (by decide)

theorem FiniteSetObj.continuous {n m p : ℕ} (F : FiniteSetObj n m p) (i : Fin p) :
    Continuous (F.f i) :=
  (F.contDiff_two i).continuous

theorem FiniteSetObj.continuous_fderiv {n m p : ℕ} (F : FiniteSetObj n m p) (i : Fin p) :
    Continuous (fderiv ℝ (F.f i)) :=
  (F.contDiff_two i).continuous_fderiv (by decide)

/-- **Definition 2.7 (`\label{weakly_minimal_solution}`, `Revision_Paper.tex:232-233`)**:
`xBar ∈ ℝ^n` is a *local weakly minimal solution* of `(SOP)` if there exists a neighborhood `U`
of `xBar` such that no `x ∈ U` satisfies `F(x) ≺^l F(xBar)`. -/
def IsLocalWeakMinSOP {n m p : ℕ} (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (xBar : EuclidVec n) : Prop :=
  ∃ U ∈ 𝓝 xBar, ∀ x ∈ U, ¬ LowerSetLt K (F.eval x) (F.eval xBar)

/-- **Definition 2.7 (`\label{weakly_minimal_solution}`, `Revision_Paper.tex:232-233`)**:
`xBar ∈ ℝ^n` is a (global) *weakly minimal solution* of `(SOP)` if no `x ∈ ℝ^n` satisfies
`F(x) ≺^l F(xBar)`. -/
def IsWeakMinSOP {n m p : ℕ} (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (xBar : EuclidVec n) : Prop :=
  ∀ x : EuclidVec n, ¬ LowerSetLt K (F.eval x) (F.eval xBar)

/-- Unconstrained global weak minimality for `(SOP)` coincides with Problem `(A)` on `Set.univ`. -/
theorem isWeakMinSOP_iff_isConstrainedWeakMin_univ {n m p : ℕ} (F : FiniteSetObj n m p)
    (K : ProperCone ℝ (EuclidVec m)) (xBar : EuclidVec n) :
    IsWeakMinSOP F K xBar ↔ IsConstrainedWeakMin K Set.univ F.eval xBar := by
  simp [IsWeakMinSOP, IsConstrainedWeakMin]

/-- Every global weakly minimal solution of `(SOP)` is a local weakly minimal solution. -/
theorem IsWeakMinSOP.isLocalWeakMinSOP {n m p : ℕ} {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} {xBar : EuclidVec n} (h : IsWeakMinSOP F K xBar) :
    IsLocalWeakMinSOP F K xBar :=
  ⟨Set.univ, Filter.univ_mem, fun x _ ↦ h x⟩

/-- Positive directional difference-quotient convergence to `fderiv ℝ g x u`. -/
theorem tendsto_pos_slope_fderiv {d₁ : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclidVec d₁ → E} {x : EuclidVec d₁} (hg : DifferentiableAt ℝ g x)
    (u : EuclidVec d₁) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (g (x + t • u) - g x)) (𝓝[>] 0) (𝓝 (fderiv ℝ g x u)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε' : ℝ := ε / (‖u‖ + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  have ho := hg.hasFDerivAt.isLittleO.bound hε'
  have htend : Tendsto (fun t : ℝ ↦ x + t • u) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ ↦ x + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hc.tendsto (0 : ℝ)
  have hev_nhds := htend.eventually ho
  filter_upwards [nhdsWithin_le_nhds hev_nhds, self_mem_nhdsWithin] with t ht htpos
  have ht_pos : (0 : ℝ) < t := htpos
  have ht' : ‖g (x + t • u) - g x - (fderiv ℝ g x) ((x + t • u) - x)‖ ≤
      ε' * ‖(x + t • u) - x‖ := ht
  rw [add_sub_cancel_left, map_smul] at ht'
  rw [dist_eq_norm]
  have hrew : t⁻¹ • (g (x + t • u) - g x) - (fderiv ℝ g x) u =
      t⁻¹ • (g (x + t • u) - g x - t • (fderiv ℝ g x) u) := by
    rw [smul_sub t⁻¹ (g (x + t • u) - g x), inv_smul_smul₀ ht_pos.ne']
  rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at ht'
  have hle : t⁻¹ * ‖g (x + t • u) - g x - t • (fderiv ℝ g x) u‖ ≤ ε' * ‖u‖ := by
    calc
      t⁻¹ * ‖g (x + t • u) - g x - t • (fderiv ℝ g x) u‖
        ≤ t⁻¹ * (ε' * (t * ‖u‖)) := mul_le_mul_of_nonneg_left ht' (inv_nonneg.mpr ht_pos.le)
      _ = ε' * ‖u‖ := by field_simp [ht_pos.ne']
  have hlt : ε' * ‖u‖ < ε := by
    dsimp [ε']
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < ‖u‖ + 1)]
    nlinarith [norm_nonneg u]
  exact hle.trans_lt hlt

end SetOptimizationProblem

end Papers.arxiv_2501_04711
