module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11110.Variations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiple Riemann-Stieltjes Sums, Integrals, and Existence Under Bounded Variation

This module develops multi-parameter unrestricted and restricted (product-tag) Riemann-Stieltjes
sums and integrals over axis-aligned hyperrectangles in `Fin N → ℝ` under standard Lean axioms.
It establishes sub-grid mesh, monotone-to-strict deduplication, uniqueness, 1D coincidence,
constant-integrand evaluation, coordinate-independent vanishing, bilinearity, and existence of
unrestricted integrals for continuous integrands against Vitali and Hardy-Krause bounded-variation
integrators.

## Main declarations

* `Papers.arxiv_2511_11110.SubGridPartition.mesh` and
  `Papers.arxiv_2511_11110.SubGridPartition.exists_strict_mesh_lt`: sub-grid mesh and existence
  of arbitrarily fine strict sub-grid partitions.
* `Papers.arxiv_2511_11110.IsValidSubTag`, `Papers.arxiv_2511_11110.subRSSum`,
  `Papers.arxiv_2511_11110.IsValidProdSubTag`, `Papers.arxiv_2511_11110.prodTagPoint`, and
  `Papers.arxiv_2511_11110.subProdRSSum`: unrestricted and product-tag Riemann-Stieltjes sums.
* `Papers.arxiv_2511_11110.HasSubUnrestrictedRSIntegral`,
  `Papers.arxiv_2511_11110.HasSubRestrictedRSIntegral`,
  `Papers.arxiv_2511_11110.HasUnrestrictedRSIntegral`, and
  `Papers.arxiv_2511_11110.HasRestrictedRSIntegral`: unrestricted and restricted multi-parameter
  Riemann-Stieltjes integrability predicates, with uniqueness, monotone-partition equivalence,
  univariate coincidence, constant-integrand evaluation, coordinate-independent vanishing, and
  bilinearity.
* `Papers.arxiv_2511_11110.exists_hasSubUnrestrictedRSIntegral_of_continuousOn_of_memSubBV`,
  `Papers.arxiv_2511_11110.exists_hasUnrestrictedRSIntegral_of_continuousOn_of_memBV`, and
  `Papers.arxiv_2511_11110.exists_corner_hasSubUnrestrictedRSIntegral_of_memBVHK`: existence of
  unrestricted Riemann-Stieltjes integrals for continuous integrands against Vitali and
  Hardy-Krause bounded-variation integrators.

## Source correspondence

* Section 2.2 Riemann-Stieltjes sums and integrals (`versio6.tex`, lines 253–291):
  `SubGridPartition.mesh`, `subRSSum`, `subProdRSSum`, `HasSubUnrestrictedRSIntegral`,
  `HasSubRestrictedRSIntegral`, `HasUnrestrictedRSIntegral`, `HasRestrictedRSIntegral`,
  `hasSubUnrestrictedRSIntegral_one`.
* Lemma 2.18 and Remark 2.19 (`\label{lemma:existence}`, lines 334–349):
  `exists_corner_hasSubUnrestrictedRSIntegral_of_memBVHK`,
  `exists_hasSubUnrestrictedRSIntegral_of_continuousOn_of_memSubBV`,
  `exists_hasUnrestrictedRSIntegral_of_continuousOn_of_memBV`.
-/

public section

open scoped ENNReal
open MeasureTheory Set Filter

namespace Papers.arxiv_2511_11110

/-! ### Sub-grid partition mesh and monotone-to-strict deduplication -/

section SubGridMeshAndDedup

private theorem exists_strict_partition1D_mesh_lt {a b : ℝ} (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Partition1D a b, IsStrictPartition1D P ∧ P.mesh < δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / δ)
  have hk1 : 0 < k + 1 := Nat.succ_pos k
  let Q := Partition1D.uniform hab hk1
  let P := Q.refine Q
  have hle : P.mesh ≤ Q.mesh :=
    Partition1D.mesh_le_of_pointSet_subset (Q.pointSet_subset_refine_left Q)
      (Q.isStrictPartition1D_refine Q)
  have hQ : Q.mesh < δ := by
    rw [Partition1D.mesh_uniform hab hk1]
    have h1 : (b - a) / δ < (k + 1 : ℕ) :=
      hk.trans_le (Nat.cast_le.mpr (Nat.le_succ k))
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hk1)).mpr
      ((div_lt_iff₀ hδ).mp h1 |> fun h ↦ by linarith)
  exact ⟨P, Q.isStrictPartition1D_refine Q, hle.trans_lt hQ⟩

namespace SubGridPartition

variable {N : ℕ} {v : Finset (Fin N)} {s t : Fin N → ℝ}

/-- Mesh (norm) `‖P‖ = max_{m ∈ v} ‖P_m‖` of a sub-grid partition (`0` when `v = ∅`). -/
noncomputable def mesh (P : SubGridPartition v s t) : ℝ :=
  if h : v.attach.Nonempty then
    v.attach.sup' h fun m ↦ (P m).mesh
  else 0

theorem mesh_def (P : SubGridPartition v s t) :
    P.mesh = if h : v.attach.Nonempty then v.attach.sup' h fun m ↦ (P m).mesh else 0 := by
  rfl

@[simp]
theorem mesh_empty (P : SubGridPartition (∅ : Finset (Fin N)) s t) : P.mesh = 0 := by
  simp [mesh]

theorem mesh_nonneg (P : SubGridPartition v s t) : 0 ≤ P.mesh := by
  rw [mesh]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    exact (P m).mesh_nonneg.trans (Finset.le_sup' (fun j ↦ (P j).mesh) hm)
  · exact le_rfl

theorem coord_mesh_le (P : SubGridPartition v s t) (m : v) : (P m).mesh ≤ P.mesh := by
  have hne : v.attach.Nonempty := ⟨m, Finset.mem_attach v m⟩
  simp only [mesh, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ (P j).mesh) (Finset.mem_attach v m)

theorem mesh_le_iff (P : SubGridPartition v s t) {B : ℝ} (hB : 0 ≤ B) :
    P.mesh ≤ B ↔ ∀ m : v, (P m).mesh ≤ B := by
  refine ⟨fun h m ↦ (P.coord_mesh_le m).trans h, fun h ↦ ?_⟩
  rw [mesh]
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun m _ ↦ h m
  · exact hB

theorem mesh_refine_le_left (P Q : SubGridPartition v s t) : (P.refine Q).mesh ≤ P.mesh :=
  ((P.refine Q).mesh_le_iff P.mesh_nonneg).mpr fun m ↦
    (Partition1D.mesh_le_of_pointSet_subset (P.pointSet_subset_refine_left Q m)
      ((isStrictSubGridPartition_iff.mp (P.isStrictSubGridPartition_refine Q)) m)).trans
        (P.coord_mesh_le m)

theorem mesh_refine_le_right (P Q : SubGridPartition v s t) : (P.refine Q).mesh ≤ Q.mesh :=
  ((P.refine Q).mesh_le_iff Q.mesh_nonneg).mpr fun m ↦
    (Partition1D.mesh_le_of_pointSet_subset (P.pointSet_subset_refine_right Q m)
      ((isStrictSubGridPartition_iff.mp (P.isStrictSubGridPartition_refine Q)) m)).trans
        (Q.coord_mesh_le m)

theorem mesh_refine_le_min (P Q : SubGridPartition v s t) :
    (P.refine Q).mesh ≤ min P.mesh Q.mesh :=
  le_min (mesh_refine_le_left P Q) (mesh_refine_le_right P Q)

theorem exists_strict_mesh_lt (hst : ∀ m ∈ v, s m ≤ t m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : SubGridPartition v s t, IsStrictSubGridPartition P ∧ P.mesh < δ := by
  choose Pm hPm_strict hPm_mesh using fun m : v ↦ exists_strict_partition1D_mesh_lt (hst m.1 m.2) hδ
  refine ⟨Pm, isStrictSubGridPartition_iff.mpr hPm_strict, ?_⟩
  rw [mesh]
  split_ifs with hne
  · exact (Finset.sup'_lt_iff hne).mpr fun m _ ↦ hPm_mesh m
  · exact hδ

theorem mem_hyperrect_of_mem_cell (P : SubGridPartition v s t) {z x : Fin N → ℝ}
    (hz : z ∈ hyperrect s t) {c : P.Idx}
    (hx : x ∈ hyperrect (P.cellLower c z) (P.cellUpper c z)) :
    x ∈ hyperrect s t := by
  rw [mem_hyperrect_iff] at hz hx ⊢
  intro i
  by_cases hi : i ∈ v
  · have hlow := (P ⟨i, hi⟩).lower_mem_Icc (c ⟨i, hi⟩)
    have hup := (P ⟨i, hi⟩).upper_mem_Icc (c ⟨i, hi⟩)
    have hxi := hx i
    rw [P.cellLower_of_mem c z hi, P.cellUpper_of_mem c z hi] at hxi
    exact ⟨hlow.1.trans hxi.1, hxi.2.trans hup.2⟩
  · have hxi := hx i
    rw [P.cellLower_of_notMem c z hi, P.cellUpper_of_notMem c z hi] at hxi
    have hxz : x i = z i := le_antisymm hxi.2 hxi.1
    exact hxz ▸ hz i

theorem dist_le_mesh_of_mem_cell (P : SubGridPartition v s t) {z x y : Fin N → ℝ}
    {c : P.Idx} (hx : x ∈ hyperrect (P.cellLower c z) (P.cellUpper c z))
    (hy : y ∈ hyperrect (P.cellLower c z) (P.cellUpper c z)) :
    dist x y ≤ P.mesh := by
  rw [dist_pi_le_iff P.mesh_nonneg]
  intro i
  rw [mem_hyperrect_iff] at hx hy
  have hxi := hx i
  have hyi := hy i
  by_cases hi : i ∈ v
  · rw [P.cellLower_of_mem c z hi, P.cellUpper_of_mem c z hi] at hxi hyi
    have hlen : (P ⟨i, hi⟩).upper (c ⟨i, hi⟩) - (P ⟨i, hi⟩).lower (c ⟨i, hi⟩) ≤ P.mesh :=
      ((le_abs_self _).trans ((P ⟨i, hi⟩).abs_sub_le_mesh (c ⟨i, hi⟩))).trans
        (P.coord_mesh_le ⟨i, hi⟩)
    rw [Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [hxi.1, hyi.2], by linarith [hxi.2, hyi.1]⟩).trans hlen
  · rw [P.cellLower_of_notMem c z hi, P.cellUpper_of_notMem c z hi] at hxi hyi
    have hxz : x i = z i := le_antisymm hxi.2 hxi.1
    have hyz : y i = z i := le_antisymm hyi.2 hyi.1
    simp [hxz, hyz, P.mesh_nonneg]

end SubGridPartition

private noncomputable def dedup1D {a b : ℝ} (P : Partition1D a b) : Partition1D a b :=
  Partition1D.ofFinset P.pointSet P.left_mem_pointSet P.right_mem_pointSet
    fun _ hx ↦ P.pointSet_subset_Icc hx

private theorem isStrict_dedup1D {a b : ℝ} (P : Partition1D a b) :
    IsStrictPartition1D (dedup1D P) :=
  Partition1D.isStrictPartition1D_ofFinset _ _ _ _

private theorem pointSet_dedup1D {a b : ℝ} (P : Partition1D a b) :
    (dedup1D P).pointSet = P.pointSet :=
  Partition1D.pointSet_ofFinset _ _ _ _

private theorem mesh_dedup1D_le {a b : ℝ} (P : Partition1D a b) :
    (dedup1D P).mesh ≤ P.mesh :=
  Partition1D.mesh_le_of_pointSet_subset (by rw [pointSet_dedup1D]) (isStrict_dedup1D P)

private noncomputable def dedupParent1D {a b : ℝ} (P : Partition1D a b)
    (l : Fin (dedup1D P).n) : Fin P.n :=
  Partition1D.parentIdx P (dedup1D P) (by rw [pointSet_dedup1D]) (isStrict_dedup1D P) l

private theorem dedupParent1D_lower_eq {a b : ℝ} (P : Partition1D a b)
    (l : Fin (dedup1D P).n) : (dedup1D P).lower l = P.lower (dedupParent1D P l) := by
  have hspec := Partition1D.parentIdx_spec P (dedup1D P) (by rw [pointSet_dedup1D])
    (isStrict_dedup1D P) l
  have hlt := (dedup1D P).lower_lt_upper_of_strict (isStrict_dedup1D P) l
  have hmem : (dedup1D P).lower l ∈ P.pointSet := by
    rw [← pointSet_dedup1D]
    exact (dedup1D P).lower_mem_pointSet l
  obtain ⟨j, hj⟩ := P.mem_pointSet_iff.mp hmem
  refine le_antisymm ?_ hspec.1
  by_contra hgt
  push Not at hgt
  have hk_lt_j : (dedupParent1D P l).castSucc < j := by
    by_contra hle
    push Not at hle
    have := P.mono hle
    rw [hj, ← P.lower_apply] at this
    linarith
  have hsucc_le : (dedupParent1D P l).succ ≤ j := hk_lt_j
  have hup_le := P.mono hsucc_le
  rw [hj, ← P.upper_apply] at hup_le
  change P.upper (dedupParent1D P l) ≤ (dedup1D P).lower l at hup_le
  exact not_lt_of_ge hup_le (lt_of_lt_of_le hlt hspec.2)

private theorem dedupParent1D_upper_eq {a b : ℝ} (P : Partition1D a b)
    (l : Fin (dedup1D P).n) : (dedup1D P).upper l = P.upper (dedupParent1D P l) := by
  have hspec := Partition1D.parentIdx_spec P (dedup1D P) (by rw [pointSet_dedup1D])
    (isStrict_dedup1D P) l
  have hlt := (dedup1D P).lower_lt_upper_of_strict (isStrict_dedup1D P) l
  have hmem : (dedup1D P).upper l ∈ P.pointSet := by
    rw [← pointSet_dedup1D]
    exact (dedup1D P).upper_mem_pointSet l
  obtain ⟨j, hj⟩ := P.mem_pointSet_iff.mp hmem
  refine le_antisymm hspec.2 ?_
  by_contra hlt'
  push Not at hlt'
  have hj_lt : j < (dedupParent1D P l).succ := by
    by_contra hle
    push Not at hle
    have := P.mono hle
    rw [hj, ← P.upper_apply] at this
    linarith
  have hj_le : j ≤ (dedupParent1D P l).castSucc := Nat.le_of_lt_succ hj_lt
  have hlow_ge := P.mono hj_le
  rw [hj, ← P.lower_apply] at hlow_ge
  change (dedup1D P).upper l ≤ P.lower (dedupParent1D P l) at hlow_ge
  exact not_lt_of_ge hlow_ge (lt_of_le_of_lt hspec.1 hlt)

private theorem dedupParent1D_lt {a b : ℝ} (P : Partition1D a b) (l : Fin (dedup1D P).n) :
    P.lower (dedupParent1D P l) < P.upper (dedupParent1D P l) := by
  rw [← dedupParent1D_lower_eq, ← dedupParent1D_upper_eq]
  exact (dedup1D P).lower_lt_upper_of_strict (isStrict_dedup1D P) l

private theorem dedupParent1D_injective {a b : ℝ} (P : Partition1D a b) :
    Function.Injective (dedupParent1D P) := by
  intro l₁ l₂ heq
  have hlow : (dedup1D P).pts l₁.castSucc = (dedup1D P).pts l₂.castSucc := by
    rw [← Partition1D.lower_apply, ← Partition1D.lower_apply,
      dedupParent1D_lower_eq, dedupParent1D_lower_eq, heq]
  have hcs := (isStrictPartition1D_iff.mp (isStrict_dedup1D P)).injective hlow
  exact Fin.castSucc_inj.mp hcs

private theorem dedupParent1D_surjective {a b : ℝ} (P : Partition1D a b)
    {k : Fin P.n} (hk : P.lower k < P.upper k) :
    ∃ l : Fin (dedup1D P).n, dedupParent1D P l = k := by
  have hlow_mem : P.lower k ∈ (dedup1D P).pointSet := by
    rw [pointSet_dedup1D]; exact P.lower_mem_pointSet k
  have hup_mem : P.upper k ∈ (dedup1D P).pointSet := by
    rw [pointSet_dedup1D]; exact P.upper_mem_pointSet k
  obtain ⟨i, hi⟩ := (dedup1D P).mem_pointSet_iff.mp hlow_mem
  obtain ⟨i', hi'⟩ := (dedup1D P).mem_pointSet_iff.mp hup_mem
  have hstrict : StrictMono (dedup1D P).pts := isStrictPartition1D_iff.mp (isStrict_dedup1D P)
  have hii' : i < i' := hstrict.lt_iff_lt.mp (by linarith)
  have hi_lt : i.1 < (dedup1D P).n := by have := i'.2; omega
  let l : Fin (dedup1D P).n := ⟨i.1, hi_lt⟩
  refine ⟨l, (Partition1D.parentIdx_eq_iff P (dedup1D P) (by rw [pointSet_dedup1D])
    (isStrict_dedup1D P) l k).mpr ⟨?_, ?_⟩⟩
  · have hcs : l.castSucc = i := Fin.ext rfl
    have hlow_eq : (dedup1D P).lower l = P.lower k := by
      rw [Partition1D.lower_apply, hcs, hi]
    exact hlow_eq.ge
  · have hsucc_le : l.succ ≤ i' := hii'
    rw [Partition1D.upper_apply]
    exact ((dedup1D P).mono hsucc_le).trans_eq hi'

end SubGridMeshAndDedup

/-! ### Unrestricted and restricted Riemann-Stieltjes sums and integrals -/

section RSSumsAndIntegrals

variable {N : ℕ}

/-- Validity of an unrestricted cell tag `ξ` on `P : SubGridPartition v s t` anchored at `z`:
each tag point `ξ c` lies in the cell `[cellLower c z, cellUpper c z]`. -/
def IsValidSubTag {v : Finset (Fin N)} {s t : Fin N → ℝ} (P : SubGridPartition v s t)
    (z : Fin N → ℝ) (ξ : P.Idx → Fin N → ℝ) : Prop :=
  ∀ c : P.Idx, ξ c ∈ hyperrect (P.cellLower c z) (P.cellUpper c z)

theorem isValidSubTag_def {v : Finset (Fin N)} {s t : Fin N → ℝ} (P : SubGridPartition v s t)
    (z : Fin N → ℝ) (ξ : P.Idx → Fin N → ℝ) :
    IsValidSubTag P z ξ = ∀ c : P.Idx, ξ c ∈ hyperrect (P.cellLower c z) (P.cellUpper c z) := by
  rfl

@[simp, grind =]
theorem isValidSubTag_iff {v : Finset (Fin N)} {s t : Fin N → ℝ} {P : SubGridPartition v s t}
    {z : Fin N → ℝ} {ξ : P.Idx → Fin N → ℝ} :
    IsValidSubTag P z ξ ↔ ∀ c : P.Idx, ξ c ∈ hyperrect (P.cellLower c z) (P.cellUpper c z) := by
  rfl

theorem isValidSubTag_cellLower {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) (z : Fin N → ℝ) :
    IsValidSubTag P z (fun c ↦ P.cellLower c z) :=
  fun c ↦ left_mem_hyperrect (P.cellLower_le_cellUpper c z)

/-- Unrestricted sub-grid Riemann-Stieltjes sum of `g` with respect to `f` along `v` anchored at
`z`. -/
def subRSSum (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ) {s t : Fin N → ℝ} (z : Fin N → ℝ)
    (P : SubGridPartition v s t) (ξ : P.Idx → Fin N → ℝ) : ℝ :=
  ∑ c : P.Idx, g (ξ c) * subRectIncrement v f (P.cellLower c z) (P.cellUpper c z) z

theorem subRSSum_def (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ) {s t : Fin N → ℝ}
    (z : Fin N → ℝ) (P : SubGridPartition v s t) (ξ : P.Idx → Fin N → ℝ) :
    subRSSum v g f z P ξ =
      ∑ c : P.Idx, g (ξ c) * subRectIncrement v f (P.cellLower c z) (P.cellUpper c z) z := by
  rfl

/-- Validity of a restricted (product) coordinatewise tag `τ` on `P : SubGridPartition v s t`. -/
def IsValidProdSubTag {v : Finset (Fin N)} {s t : Fin N → ℝ} (P : SubGridPartition v s t)
    (τ : ∀ m : v, Fin (P m).n → ℝ) : Prop :=
  ∀ (m : v) (k : Fin (P m).n), τ m k ∈ Set.Icc ((P m).lower k) ((P m).upper k)

theorem isValidProdSubTag_def {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) (τ : ∀ m : v, Fin (P m).n → ℝ) :
    IsValidProdSubTag P τ =
      ∀ (m : v) (k : Fin (P m).n), τ m k ∈ Set.Icc ((P m).lower k) ((P m).upper k) := by
  rfl

@[simp, grind =]
theorem isValidProdSubTag_iff {v : Finset (Fin N)} {s t : Fin N → ℝ}
    {P : SubGridPartition v s t} {τ : ∀ m : v, Fin (P m).n → ℝ} :
    IsValidProdSubTag P τ ↔
      ∀ (m : v) (k : Fin (P m).n), τ m k ∈ Set.Icc ((P m).lower k) ((P m).upper k) := by
  rfl

theorem isValidProdSubTag_lower {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) :
    IsValidProdSubTag P (fun m k ↦ (P m).lower k) :=
  fun m k ↦ ⟨le_rfl, (P m).lower_le_upper k⟩

/-- Cell evaluation point induced by a coordinatewise product tag `τ` and anchor `z`. -/
def prodTagPoint {v : Finset (Fin N)} {s t : Fin N → ℝ} (P : SubGridPartition v s t)
    (z : Fin N → ℝ) (τ : ∀ m : v, Fin (P m).n → ℝ) (c : P.Idx) : Fin N → ℝ :=
  fun i ↦ if hi : i ∈ v then τ ⟨i, hi⟩ (c ⟨i, hi⟩) else z i

theorem prodTagPoint_def {v : Finset (Fin N)} {s t : Fin N → ℝ} (P : SubGridPartition v s t)
    (z : Fin N → ℝ) (τ : ∀ m : v, Fin (P m).n → ℝ) (c : P.Idx) :
    prodTagPoint P z τ c = fun i ↦ if hi : i ∈ v then τ ⟨i, hi⟩ (c ⟨i, hi⟩) else z i := by
  rfl

@[simp, grind =]
theorem prodTagPoint_of_mem {v : Finset (Fin N)} {s t : Fin N → ℝ} (P : SubGridPartition v s t)
    (z : Fin N → ℝ) (τ : ∀ m : v, Fin (P m).n → ℝ) (c : P.Idx) {i : Fin N} (hi : i ∈ v) :
    prodTagPoint P z τ c i = τ ⟨i, hi⟩ (c ⟨i, hi⟩) := by
  simp [prodTagPoint, hi]

@[simp, grind =]
theorem prodTagPoint_of_notMem {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) (z : Fin N → ℝ) (τ : ∀ m : v, Fin (P m).n → ℝ) (c : P.Idx)
    {i : Fin N} (hi : i ∉ v) :
    prodTagPoint P z τ c i = z i := by
  simp [prodTagPoint, hi]

theorem IsValidProdSubTag.isValidSubTag {v : Finset (Fin N)} {s t : Fin N → ℝ}
    {P : SubGridPartition v s t} {τ : ∀ m : v, Fin (P m).n → ℝ}
    (hτ : IsValidProdSubTag P τ) (z : Fin N → ℝ) :
    IsValidSubTag P z (prodTagPoint P z τ) := by
  intro c
  rw [mem_hyperrect_iff]
  intro i
  by_cases hi : i ∈ v
  · simpa [hi] using hτ ⟨i, hi⟩ (c ⟨i, hi⟩)
  · simp [hi]

/-- Restricted (product-tag) sub-grid Riemann-Stieltjes sum of `g` with respect to `f`. -/
def subProdRSSum (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ) {s t : Fin N → ℝ} (z : Fin N → ℝ)
    (P : SubGridPartition v s t) (τ : ∀ m : v, Fin (P m).n → ℝ) : ℝ :=
  subRSSum v g f z P (prodTagPoint P z τ)

theorem subProdRSSum_def (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ) {s t : Fin N → ℝ}
    (z : Fin N → ℝ) (P : SubGridPartition v s t) (τ : ∀ m : v, Fin (P m).n → ℝ) :
    subProdRSSum v g f z P τ = subRSSum v g f z P (prodTagPoint P z τ) := by
  rfl

@[simp]
theorem subProdRSSum_empty (g f : (Fin N → ℝ) → ℝ) {s t : Fin N → ℝ} (z : Fin N → ℝ)
    (P : SubGridPartition (∅ : Finset (Fin N)) s t)
    (τ : ∀ m : (∅ : Finset (Fin N)), Fin (P m).n → ℝ) :
    subProdRSSum ∅ g f z P τ = g z * f z := by
  let _ : Unique P.Idx :=
    { default := fun m ↦ (Finset.notMem_empty m.1 m.2).elim
      uniq := fun _ ↦ funext fun m ↦ (Finset.notMem_empty m.1 m.2).elim }
  rw [subProdRSSum_def, subRSSum_def, Fintype.sum_unique]
  have hpt : prodTagPoint P z τ default = z := by ext i; simp
  rw [hpt, subRectIncrement_empty]

private noncomputable def dedupSub {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) : SubGridPartition v s t :=
  fun m ↦ dedup1D (P m)

private theorem isStrict_dedupSub {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) : IsStrictSubGridPartition (dedupSub P) := by
  rw [isStrictSubGridPartition_iff]
  exact fun m ↦ isStrict_dedup1D (P m)

private theorem mesh_dedupSub_le {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) : (dedupSub P).mesh ≤ P.mesh :=
  ((dedupSub P).mesh_le_iff P.mesh_nonneg).mpr fun m ↦
    (mesh_dedup1D_le (P m)).trans (P.coord_mesh_le m)

private noncomputable def dedupSubEmb {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) (d : (dedupSub P).Idx) : P.Idx :=
  fun m ↦ dedupParent1D (P m) (d m)

private theorem dedupSubEmb_injective {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) : Function.Injective (dedupSubEmb P) := fun _ _ heq ↦
  funext fun m ↦ dedupParent1D_injective (P m) (congrFun heq m)

private theorem dedupSub_cellLower {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) (d : (dedupSub P).Idx) (z : Fin N → ℝ) :
    (dedupSub P).cellLower d z = P.cellLower (dedupSubEmb P d) z := by
  ext i
  by_cases hi : i ∈ v
  · rw [SubGridPartition.cellLower_of_mem _ d z hi, SubGridPartition.cellLower_of_mem _ _ z hi]
    exact dedupParent1D_lower_eq (P ⟨i, hi⟩) (d ⟨i, hi⟩)
  · simp [hi]

private theorem dedupSub_cellUpper {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) (d : (dedupSub P).Idx) (z : Fin N → ℝ) :
    (dedupSub P).cellUpper d z = P.cellUpper (dedupSubEmb P d) z := by
  ext i
  by_cases hi : i ∈ v
  · rw [SubGridPartition.cellUpper_of_mem _ d z hi, SubGridPartition.cellUpper_of_mem _ _ z hi]
    exact dedupParent1D_upper_eq (P ⟨i, hi⟩) (d ⟨i, hi⟩)
  · simp [hi]

private theorem subRSSum_dedupSub {v : Finset (Fin N)} (g f : (Fin N → ℝ) → ℝ)
    {s t : Fin N → ℝ} (z : Fin N → ℝ) (P : SubGridPartition v s t) (ξ : P.Idx → Fin N → ℝ) :
    subRSSum v g f z P ξ = subRSSum v g f z (dedupSub P) (fun d ↦ ξ (dedupSubEmb P d)) := by
  classical
  rw [subRSSum_def, subRSSum_def]
  have hterm : ∀ d : (dedupSub P).Idx,
      g (ξ (dedupSubEmb P d)) * subRectIncrement v f ((dedupSub P).cellLower d z)
          ((dedupSub P).cellUpper d z) z =
        g (ξ (dedupSubEmb P d)) * subRectIncrement v f (P.cellLower (dedupSubEmb P d) z)
          (P.cellUpper (dedupSubEmb P d) z) z := fun d ↦ by
    rw [dedupSub_cellLower, dedupSub_cellUpper]
  simp_rw [hterm]
  rw [← Finset.sum_image (f := fun c : P.Idx ↦
    g (ξ c) * subRectIncrement v f (P.cellLower c z) (P.cellUpper c z) z)
    (fun d₁ _ d₂ _ h ↦ dedupSubEmb_injective P h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
  have hdeg : ∃ m : v, (P m).lower (c m) = (P m).upper (c m) := by
    by_contra hlt
    push Not at hlt
    choose lm hlm using fun m : v ↦
      dedupParent1D_surjective (P m) (lt_of_le_of_ne ((P m).lower_le_upper (c m)) (hlt m))
    exact hc (Finset.mem_image.mpr ⟨lm, Finset.mem_univ _, funext hlm⟩)
  obtain ⟨m, hm⟩ := hdeg
  rw [subRectIncrement_eq_zero_of_eq f z ⟨m.1, m.2, by simpa [m.2] using hm⟩, mul_zero]

private theorem subProdRSSum_dedupSub {v : Finset (Fin N)} (g f : (Fin N → ℝ) → ℝ)
    {s t : Fin N → ℝ} (z : Fin N → ℝ) (P : SubGridPartition v s t)
    (τ : ∀ m : v, Fin (P m).n → ℝ) :
    subProdRSSum v g f z P τ =
      subProdRSSum v g f z (dedupSub P) (fun m l ↦ τ m (dedupParent1D (P m) l)) := by
  rw [subProdRSSum_def, subProdRSSum_def, subRSSum_dedupSub]
  refine congrArg (subRSSum v g f z (dedupSub P)) (funext fun d ↦ funext fun i ↦ ?_)
  by_cases hi : i ∈ v
  · rw [prodTagPoint_of_mem _ z _ d hi, prodTagPoint_of_mem _ z _ (dedupSubEmb P d) hi]
    rfl
  · rw [prodTagPoint_of_notMem _ z _ d hi, prodTagPoint_of_notMem _ z _ (dedupSubEmb P d) hi]

/-- Unrestricted sub-grid Riemann-Stieltjes integrability of `g` with respect to `f` along `v`
with anchor `z` and integral value `I` (with the 0-variate convention `I = g z * f z` when
`v = ∅`). -/
def HasSubUnrestrictedRSIntegral (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) (I : ℝ) : Prop :=
  if v = ∅ then I = g z * f z
  else (∀ m ∈ v, s m ≤ t m) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ P : SubGridPartition v s t,
      IsStrictSubGridPartition P → P.mesh < δ →
      ∀ ξ : P.Idx → Fin N → ℝ, IsValidSubTag P z ξ → |subRSSum v g f z P ξ - I| < ε

/-- Restricted (product-tag) sub-grid Riemann-Stieltjes integrability of `g` with respect to `f`
along `v` with anchor `z` and integral value `I` (with `I = g z * f z` when `v = ∅`). -/
def HasSubRestrictedRSIntegral (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) (I : ℝ) : Prop :=
  if v = ∅ then I = g z * f z
  else (∀ m ∈ v, s m ≤ t m) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ P : SubGridPartition v s t,
      IsStrictSubGridPartition P → P.mesh < δ →
      ∀ τ : ∀ m : v, Fin (P m).n → ℝ, IsValidProdSubTag P τ →
        |subProdRSSum v g f z P τ - I| < ε

/-- Full `N`-dimensional unrestricted Riemann-Stieltjes integrability of `g` with respect to `f`
on `[s, t]`. -/
def HasUnrestrictedRSIntegral (g f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) (I : ℝ) : Prop :=
  HasSubUnrestrictedRSIntegral Finset.univ g f s t t I

/-- Full `N`-dimensional restricted Riemann-Stieltjes integrability of `g` with respect to `f` on
`[s, t]`. -/
def HasRestrictedRSIntegral (g f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) (I : ℝ) : Prop :=
  HasSubRestrictedRSIntegral Finset.univ g f s t t I

theorem hasSubUnrestrictedRSIntegral_def (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) (I : ℝ) :
    HasSubUnrestrictedRSIntegral v g f s t z I =
      if v = ∅ then I = g z * f z
      else (∀ m ∈ v, s m ≤ t m) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ P : SubGridPartition v s t,
          IsStrictSubGridPartition P → P.mesh < δ →
          ∀ ξ : P.Idx → Fin N → ℝ, IsValidSubTag P z ξ → |subRSSum v g f z P ξ - I| < ε := by
  rfl

theorem hasSubRestrictedRSIntegral_def (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) (I : ℝ) :
    HasSubRestrictedRSIntegral v g f s t z I =
      if v = ∅ then I = g z * f z
      else (∀ m ∈ v, s m ≤ t m) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ P : SubGridPartition v s t,
          IsStrictSubGridPartition P → P.mesh < δ →
          ∀ τ : ∀ m : v, Fin (P m).n → ℝ, IsValidProdSubTag P τ →
            |subProdRSSum v g f z P τ - I| < ε := by
  rfl

theorem hasUnrestrictedRSIntegral_def (g f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) (I : ℝ) :
    HasUnrestrictedRSIntegral g f s t I =
      HasSubUnrestrictedRSIntegral Finset.univ g f s t t I := by
  rfl

theorem hasRestrictedRSIntegral_def (g f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) (I : ℝ) :
    HasRestrictedRSIntegral g f s t I =
      HasSubRestrictedRSIntegral Finset.univ g f s t t I := by
  rfl

@[simp, grind =]
theorem hasSubUnrestrictedRSIntegral_empty_iff {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    {I : ℝ} : HasSubUnrestrictedRSIntegral ∅ g f s t z I ↔ I = g z * f z := by
  simp [HasSubUnrestrictedRSIntegral]

@[simp, grind =]
theorem hasSubRestrictedRSIntegral_empty_iff {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    {I : ℝ} : HasSubRestrictedRSIntegral ∅ g f s t z I ↔ I = g z * f z := by
  simp [HasSubRestrictedRSIntegral]

theorem hasSubUnrestrictedRSIntegral_of_nonempty_iff {v : Finset (Fin N)} (hv : v.Nonempty)
    {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} {I : ℝ} :
    HasSubUnrestrictedRSIntegral v g f s t z I ↔
      (∀ m ∈ v, s m ≤ t m) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ P : SubGridPartition v s t,
        IsStrictSubGridPartition P → P.mesh < δ →
        ∀ ξ : P.Idx → Fin N → ℝ, IsValidSubTag P z ξ → |subRSSum v g f z P ξ - I| < ε := by
  simp [HasSubUnrestrictedRSIntegral, hv.ne_empty]

theorem hasSubRestrictedRSIntegral_of_nonempty_iff {v : Finset (Fin N)} (hv : v.Nonempty)
    {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} {I : ℝ} :
    HasSubRestrictedRSIntegral v g f s t z I ↔
      (∀ m ∈ v, s m ≤ t m) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ P : SubGridPartition v s t,
        IsStrictSubGridPartition P → P.mesh < δ →
        ∀ τ : ∀ m : v, Fin (P m).n → ℝ, IsValidProdSubTag P τ →
          |subProdRSSum v g f z P τ - I| < ε := by
  simp [HasSubRestrictedRSIntegral, hv.ne_empty]

theorem hasSubUnrestrictedRSIntegral_of_lt_iff {v : Finset (Fin N)} (hv : v.Nonempty)
    {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} (hst : ∀ m ∈ v, s m < t m) {I : ℝ} :
    HasSubUnrestrictedRSIntegral v g f s t z I ↔
      ∀ ε > 0, ∃ δ > 0, ∀ P : SubGridPartition v s t,
        IsStrictSubGridPartition P → P.mesh < δ →
        ∀ ξ : P.Idx → Fin N → ℝ, IsValidSubTag P z ξ → |subRSSum v g f z P ξ - I| < ε := by
  rw [hasSubUnrestrictedRSIntegral_of_nonempty_iff hv]
  exact and_iff_right (fun m hm ↦ (hst m hm).le)

theorem hasSubRestrictedRSIntegral_of_lt_iff {v : Finset (Fin N)} (hv : v.Nonempty)
    {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} (hst : ∀ m ∈ v, s m < t m) {I : ℝ} :
    HasSubRestrictedRSIntegral v g f s t z I ↔
      ∀ ε > 0, ∃ δ > 0, ∀ P : SubGridPartition v s t,
        IsStrictSubGridPartition P → P.mesh < δ →
        ∀ τ : ∀ m : v, Fin (P m).n → ℝ, IsValidProdSubTag P τ →
          |subProdRSSum v g f z P τ - I| < ε := by
  rw [hasSubRestrictedRSIntegral_of_nonempty_iff hv]
  exact and_iff_right (fun m hm ↦ (hst m hm).le)

theorem subRSSum_eq_zero_of_eq {v : Finset (Fin N)} (g f : (Fin N → ℝ) → ℝ)
    {s t : Fin N → ℝ} (z : Fin N → ℝ) (P : SubGridPartition v s t) (ξ : P.Idx → Fin N → ℝ)
    (hdeg : ∃ m ∈ v, s m = t m) :
    subRSSum v g f z P ξ = 0 := by
  obtain ⟨m, hmv, hst_m⟩ := hdeg
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hlow := (P ⟨m, hmv⟩).lower_mem_Icc (c ⟨m, hmv⟩)
  have hup := (P ⟨m, hmv⟩).upper_mem_Icc (c ⟨m, hmv⟩)
  have heq : P.cellLower c z m = P.cellUpper c z m := by
    rw [P.cellLower_of_mem c z hmv, P.cellUpper_of_mem c z hmv]
    linarith [hlow.1, hlow.2, hup.1, hup.2]
  rw [subRectIncrement_eq_zero_of_eq f z ⟨m, hmv, heq⟩, mul_zero]

theorem hasSubUnrestrictedRSIntegral_of_eq_iff {v : Finset (Fin N)} (hv : v.Nonempty)
    {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} (hst : ∀ m ∈ v, s m ≤ t m)
    (hdeg : ∃ m ∈ v, s m = t m) {I : ℝ} :
    HasSubUnrestrictedRSIntegral v g f s t z I ↔ I = 0 := by
  rw [hasSubUnrestrictedRSIntegral_of_nonempty_iff hv]
  refine ⟨fun ⟨_, hlim⟩ ↦ ?_, fun hI ↦ ⟨hst, fun ε hε ↦ ⟨1, zero_lt_one, fun P _ _ ξ _ ↦ ?_⟩⟩⟩
  · by_contra hne
    have hpos : 0 < |I| := abs_pos.mpr hne
    obtain ⟨δ, hδ, hP⟩ := hlim |I| hpos
    obtain ⟨P, hP_strict, hP_mesh⟩ := SubGridPartition.exists_strict_mesh_lt hst hδ
    have hlt := hP P hP_strict hP_mesh _ (isValidSubTag_cellLower P z)
    rw [subRSSum_eq_zero_of_eq g f z P _ hdeg, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ hlt
  · rw [hI, subRSSum_eq_zero_of_eq g f z P ξ hdeg, sub_zero, abs_zero]
    exact hε

theorem hasSubRestrictedRSIntegral_of_eq_iff {v : Finset (Fin N)} (hv : v.Nonempty)
    {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} (hst : ∀ m ∈ v, s m ≤ t m)
    (hdeg : ∃ m ∈ v, s m = t m) {I : ℝ} :
    HasSubRestrictedRSIntegral v g f s t z I ↔ I = 0 := by
  rw [hasSubRestrictedRSIntegral_of_nonempty_iff hv]
  refine ⟨fun ⟨_, hlim⟩ ↦ ?_, fun hI ↦ ⟨hst, fun ε hε ↦ ⟨1, zero_lt_one, fun P _ _ τ _ ↦ ?_⟩⟩⟩
  · by_contra hne
    have hpos : 0 < |I| := abs_pos.mpr hne
    obtain ⟨δ, hδ, hP⟩ := hlim |I| hpos
    obtain ⟨P, hP_strict, hP_mesh⟩ := SubGridPartition.exists_strict_mesh_lt hst hδ
    have hlt := hP P hP_strict hP_mesh _ (isValidProdSubTag_lower P)
    rw [subProdRSSum_def, subRSSum_eq_zero_of_eq g f z P _ hdeg, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ hlt
  · rw [hI, subProdRSSum_def, subRSSum_eq_zero_of_eq g f z P _ hdeg, sub_zero, abs_zero]
    exact hε

/-- Equivalence of unrestricted integrability over strict vs arbitrary monotone sub-grid
partitions when `v.Nonempty`. -/
theorem hasSubUnrestrictedRSIntegral_of_nonempty_iff_monotone {v : Finset (Fin N)}
    (hv : v.Nonempty) {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} {I : ℝ} :
    HasSubUnrestrictedRSIntegral v g f s t z I ↔
      (∀ m ∈ v, s m ≤ t m) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ P : SubGridPartition v s t, P.mesh < δ →
        ∀ ξ : P.Idx → Fin N → ℝ, IsValidSubTag P z ξ → |subRSSum v g f z P ξ - I| < ε := by
  rw [hasSubUnrestrictedRSIntegral_of_nonempty_iff hv]
  refine ⟨fun ⟨hst, hlim⟩ ↦ ⟨hst, fun ε hε ↦ ?_⟩,
    fun ⟨hst, hlim⟩ ↦ ⟨hst, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hP⟩ := hlim ε hε
    refine ⟨δ, hδ, fun P hmesh ξ hξ ↦ ?_⟩
    rw [subRSSum_dedupSub]
    refine hP (dedupSub P) (isStrict_dedupSub P) ((mesh_dedupSub_le P).trans_lt hmesh) _
      (fun d ↦ ?_)
    rw [dedupSub_cellLower, dedupSub_cellUpper]
    exact hξ (dedupSubEmb P d)
  · obtain ⟨δ, hδ, hP⟩ := hlim ε hε
    exact ⟨δ, hδ, fun P _ hmesh ξ hξ ↦ hP P hmesh ξ hξ⟩

/-- Equivalence of restricted integrability over strict vs arbitrary monotone sub-grid partitions
when `v.Nonempty`. -/
theorem hasSubRestrictedRSIntegral_of_nonempty_iff_monotone {v : Finset (Fin N)}
    (hv : v.Nonempty) {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} {I : ℝ} :
    HasSubRestrictedRSIntegral v g f s t z I ↔
      (∀ m ∈ v, s m ≤ t m) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ P : SubGridPartition v s t, P.mesh < δ →
        ∀ τ : ∀ m : v, Fin (P m).n → ℝ, IsValidProdSubTag P τ →
          |subProdRSSum v g f z P τ - I| < ε := by
  rw [hasSubRestrictedRSIntegral_of_nonempty_iff hv]
  refine ⟨fun ⟨hst, hlim⟩ ↦ ⟨hst, fun ε hε ↦ ?_⟩,
    fun ⟨hst, hlim⟩ ↦ ⟨hst, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hP⟩ := hlim ε hε
    refine ⟨δ, hδ, fun P hmesh τ hτ ↦ ?_⟩
    rw [subProdRSSum_dedupSub]
    refine hP (dedupSub P) (isStrict_dedupSub P) ((mesh_dedupSub_le P).trans_lt hmesh) _
      (fun m l ↦ ?_)
    rw [show (dedupSub P m).lower l = (P m).lower (dedupParent1D (P m) l) from
      dedupParent1D_lower_eq (P m) l,
      show (dedupSub P m).upper l = (P m).upper (dedupParent1D (P m) l) from
      dedupParent1D_upper_eq (P m) l]
    exact hτ m (dedupParent1D (P m) l)
  · obtain ⟨δ, hδ, hP⟩ := hlim ε hε
    exact ⟨δ, hδ, fun P _ hmesh τ hτ ↦ hP P hmesh τ hτ⟩

/-- Every unrestricted Riemann-Stieltjes integral is also a restricted Riemann-Stieltjes integral
with the same value. -/
theorem HasSubUnrestrictedRSIntegral.to_restricted {v : Finset (Fin N)}
    {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} {I : ℝ}
    (h : HasSubUnrestrictedRSIntegral v g f s t z I) :
    HasSubRestrictedRSIntegral v g f s t z I := by
  by_cases hv : v = ∅
  · subst hv; simpa using h
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasSubUnrestrictedRSIntegral_of_nonempty_iff hv_ne] at h
    rw [hasSubRestrictedRSIntegral_of_nonempty_iff hv_ne]
    refine ⟨h.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hP⟩ := h.2 ε hε
    exact ⟨δ, hδ, fun P hPs hPm τ hτ ↦ hP P hPs hPm (prodTagPoint P z τ) (hτ.isValidSubTag z)⟩

theorem HasUnrestrictedRSIntegral.to_restricted {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    {I : ℝ} (h : HasUnrestrictedRSIntegral g f s t I) :
    HasRestrictedRSIntegral g f s t I :=
  HasSubUnrestrictedRSIntegral.to_restricted h

theorem HasSubRestrictedRSIntegral.unique {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasSubRestrictedRSIntegral v g f s t z I₁)
    (h₂ : HasSubRestrictedRSIntegral v g f s t z I₂) : I₁ = I₂ := by
  by_cases hv : v = ∅
  · subst hv
    rw [hasSubRestrictedRSIntegral_empty_iff] at h₁ h₂
    exact h₁.trans h₂.symm
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasSubRestrictedRSIntegral_of_nonempty_iff hv_ne] at h₁ h₂
    by_contra hne
    have hpos : 0 < |I₁ - I₂| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    obtain ⟨δ₁, hδ₁, hP₁⟩ := h₁.2 _ hpos
    obtain ⟨δ₂, hδ₂, hP₂⟩ := h₂.2 _ hpos
    obtain ⟨P, hPs, hPm⟩ := SubGridPartition.exists_strict_mesh_lt h₁.1 (lt_min hδ₁ hδ₂)
    have hb₁ := hP₁ P hPs (hPm.trans_le (min_le_left _ _)) _ (isValidProdSubTag_lower P)
    have hb₂ := hP₂ P hPs (hPm.trans_le (min_le_right _ _)) _ (isValidProdSubTag_lower P)
    have htri := abs_sub_le I₁ (subProdRSSum v g f z P fun m k ↦ (P m).lower k) I₂
    rw [abs_sub_comm I₁ (subProdRSSum v g f z P fun m k ↦ (P m).lower k)] at htri
    linarith

theorem HasSubUnrestrictedRSIntegral.unique {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasSubUnrestrictedRSIntegral v g f s t z I₁)
    (h₂ : HasSubUnrestrictedRSIntegral v g f s t z I₂) : I₁ = I₂ :=
  h₁.to_restricted.unique h₂.to_restricted

theorem HasRestrictedRSIntegral.unique {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasRestrictedRSIntegral g f s t I₁) (h₂ : HasRestrictedRSIntegral g f s t I₂) :
    I₁ = I₂ :=
  HasSubRestrictedRSIntegral.unique h₁ h₂

theorem HasUnrestrictedRSIntegral.unique {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasUnrestrictedRSIntegral g f s t I₁) (h₂ : HasUnrestrictedRSIntegral g f s t I₂) :
    I₁ = I₂ :=
  HasSubUnrestrictedRSIntegral.unique h₁ h₂

/-- Canonical value of the unrestricted sub-grid Riemann-Stieltjes integral (`0` if
non-integrable). -/
noncomputable def subUnrestrictedRSIntegral (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) : ℝ :=
  by classical
     exact if h : ∃ I, HasSubUnrestrictedRSIntegral v g f s t z I then
       Classical.choose h else 0

theorem subUnrestrictedRSIntegral_def (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) :
    subUnrestrictedRSIntegral v g f s t z =
      by classical exact if h : ∃ I, HasSubUnrestrictedRSIntegral v g f s t z I then
        Classical.choose h else 0 := by
  rfl

theorem HasSubUnrestrictedRSIntegral.subUnrestrictedRSIntegral_eq {v : Finset (Fin N)}
    {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} {I : ℝ}
    (h : HasSubUnrestrictedRSIntegral v g f s t z I) :
    subUnrestrictedRSIntegral v g f s t z = I := by
  classical
  have hex : ∃ I', HasSubUnrestrictedRSIntegral v g f s t z I' := ⟨I, h⟩
  change (if h' : ∃ I', HasSubUnrestrictedRSIntegral v g f s t z I' then
    Classical.choose h' else 0) = I
  simp only [hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).unique h

theorem hasSubUnrestrictedRSIntegral_subUnrestrictedRSIntegral {v : Finset (Fin N)}
    {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (h : ∃ I, HasSubUnrestrictedRSIntegral v g f s t z I) :
    HasSubUnrestrictedRSIntegral v g f s t z (subUnrestrictedRSIntegral v g f s t z) := by
  classical
  change HasSubUnrestrictedRSIntegral v g f s t z
    (if h' : ∃ I, HasSubUnrestrictedRSIntegral v g f s t z I then Classical.choose h' else 0)
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- When `v` has at most one coordinate (`v.card ≤ 1`), unrestricted and restricted
Riemann-Stieltjes integrability coincide. -/
theorem hasSubUnrestrictedRSIntegral_iff_restricted_of_card_le_one {v : Finset (Fin N)}
    (hv : v.card ≤ 1) {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} {I : ℝ} :
    HasSubUnrestrictedRSIntegral v g f s t z I ↔ HasSubRestrictedRSIntegral v g f s t z I := by
  refine ⟨HasSubUnrestrictedRSIntegral.to_restricted, fun h ↦ ?_⟩
  rcases Nat.eq_zero_or_pos v.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0] at h ⊢
    simpa using h
  · have h1 : v.card = 1 := le_antisymm hv hpos
    obtain ⟨m₀, rfl⟩ := Finset.card_eq_one.mp h1
    have hne : ({m₀} : Finset (Fin N)).Nonempty := Finset.singleton_nonempty m₀
    rw [hasSubRestrictedRSIntegral_of_nonempty_iff hne] at h
    rw [hasSubUnrestrictedRSIntegral_of_nonempty_iff hne]
    refine ⟨h.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hP⟩ := h.2 ε hε
    refine ⟨δ, hδ, fun P hPs hPm ξ hξ ↦ ?_⟩
    let τ : ∀ m : ({m₀} : Finset (Fin N)), Fin (P m).n → ℝ := fun m k ↦
      ξ (fun q ↦ Fin.cast (congrArg (fun x ↦ (P x).n)
        (Subtype.ext ((Finset.mem_singleton.mp m.2).trans (Finset.mem_singleton.mp q.2).symm))) k)
        m.1
    have hτ : IsValidProdSubTag P τ := by
      intro m k
      let ck : P.Idx := fun q ↦ Fin.cast (congrArg (fun x ↦ (P x).n)
        (Subtype.ext ((Finset.mem_singleton.mp m.2).trans (Finset.mem_singleton.mp q.2).symm))) k
      have hmem := mem_hyperrect_iff.mp (hξ ck) m.1
      rw [P.cellLower_of_mem ck z m.2, P.cellUpper_of_mem ck z m.2] at hmem
      have hck_m : ck m = k := by simp [ck]
      simpa [τ, ck, hck_m] using hmem
    have hpt : prodTagPoint P z τ = ξ := by
      ext c i
      by_cases hi : i ∈ ({m₀} : Finset (Fin N))
      · rw [prodTagPoint_of_mem P z τ c hi]
        dsimp only [τ]
        have hce : (fun q : ({m₀} : Finset (Fin N)) ↦ Fin.cast (congrArg (fun x ↦ (P x).n)
            (Subtype.ext ((Finset.mem_singleton.mp hi).trans
              (Finset.mem_singleton.mp q.2).symm))) (c ⟨i, hi⟩)) = c := by
          ext q
          have hq : q = ⟨i, hi⟩ := Subtype.ext
            ((Finset.mem_singleton.mp q.2).trans (Finset.mem_singleton.mp hi).symm)
          subst hq; rfl
        rw [hce]
      · rw [prodTagPoint_of_notMem P z τ c hi]
        have hmem := mem_hyperrect_iff.mp (hξ c) i
        rw [P.cellLower_of_notMem c z hi, P.cellUpper_of_notMem c z hi] at hmem
        exact (le_antisymm hmem.2 hmem.1).symm
    have hsum : subRSSum {m₀} g f z P ξ = subProdRSSum {m₀} g f z P τ := by
      rw [subProdRSSum_def, hpt]
    rw [hsum]
    exact hP P hPs hPm τ hτ

/-- In dimension `N = 1`, unrestricted and restricted Riemann-Stieltjes integrability coincide. -/
theorem hasUnrestrictedRSIntegral_iff_restricted_one (g f : (Fin 1 → ℝ) → ℝ)
    (s t : Fin 1 → ℝ) (I : ℝ) :
    HasUnrestrictedRSIntegral g f s t I ↔ HasRestrictedRSIntegral g f s t I :=
  hasSubUnrestrictedRSIntegral_iff_restricted_of_card_le_one (by simp)

theorem HasSubUnrestrictedRSIntegral.congr_box {v : Finset (Fin N)} (hv : v.Nonempty)
    {g f : (Fin N → ℝ) → ℝ} {s₁ t₁ z₁ s₂ t₂ z₂ : Fin N → ℝ} {I : ℝ}
    (hs : ∀ m ∈ v, s₁ m = s₂ m) (ht : ∀ m ∈ v, t₁ m = t₂ m) (hz : ∀ i ∉ v, z₁ i = z₂ i)
    (h : HasSubUnrestrictedRSIntegral v g f s₁ t₁ z₁ I) :
    HasSubUnrestrictedRSIntegral v g f s₂ t₂ z₂ I := by
  rw [hasSubUnrestrictedRSIntegral_of_nonempty_iff hv] at h ⊢
  refine ⟨fun m hm ↦ hs m hm ▸ ht m hm ▸ h.1 m hm, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hP⟩ := h.2 ε hε
  refine ⟨δ, hδ, fun P hPs hPm ξ hξ ↦ ?_⟩
  let Q : SubGridPartition v s₁ t₁ := fun m ↦
    { n := (P m).n
      pts := (P m).pts
      first_eq := (P m).first_eq.trans (hs m.1 m.2).symm
      last_eq := (P m).last_eq.trans (ht m.1 m.2).symm
      mono := (P m).mono }
  have hQmesh : Q.mesh ≤ P.mesh := by
    refine (Q.mesh_le_iff P.mesh_nonneg).mpr fun m ↦ ?_
    refine ((Q m).mesh_le_iff P.mesh_nonneg).mpr fun k ↦ ?_
    have hlow : (Q m).lower k = (P m).lower k := by
      rw [Partition1D.lower_apply, Partition1D.lower_apply]
    have hup : (Q m).upper k = (P m).upper k := by
      rw [Partition1D.upper_apply, Partition1D.upper_apply]
    rw [hlow, hup]
    exact ((P m).abs_sub_le_mesh k).trans (P.coord_mesh_le m)
  have hQstrict : IsStrictSubGridPartition Q := by
    rw [isStrictSubGridPartition_iff]
    intro m
    rw [isStrictPartition1D_iff]
    have hp : StrictMono (P m).pts :=
      isStrictPartition1D_iff.mp ((isStrictSubGridPartition_iff.mp hPs) m)
    exact hp
  have hlow : ∀ c : P.Idx, Q.cellLower c z₁ = P.cellLower c z₂ := fun c ↦ by
    ext i; by_cases hi : i ∈ v
    · rw [Q.cellLower_of_mem c z₁ hi, P.cellLower_of_mem c z₂ hi,
        Partition1D.lower_apply, Partition1D.lower_apply]
    · simp [hi, hz i hi]
  have hup : ∀ c : P.Idx, Q.cellUpper c z₁ = P.cellUpper c z₂ := fun c ↦ by
    ext i; by_cases hi : i ∈ v
    · rw [Q.cellUpper_of_mem c z₁ hi, P.cellUpper_of_mem c z₂ hi,
        Partition1D.upper_apply, Partition1D.upper_apply]
    · simp [hi, hz i hi]
  have hξQ : IsValidSubTag Q z₁ ξ := fun c ↦ by rw [hlow c, hup c]; exact hξ c
  have hsum : subRSSum v g f z₁ Q ξ = subRSSum v g f z₂ P ξ := by
    refine Finset.sum_congr rfl fun c _ ↦ congrArg (g (ξ c) * ·) ?_
    rw [hlow c, hup c]
    exact subRectIncrement_congr_compl f _ _ hz
  rw [← hsum]
  exact hP Q hQstrict (hQmesh.trans_lt hPm) ξ hξQ

theorem HasSubRestrictedRSIntegral.congr_box {v : Finset (Fin N)} (hv : v.Nonempty)
    {g f : (Fin N → ℝ) → ℝ} {s₁ t₁ z₁ s₂ t₂ z₂ : Fin N → ℝ} {I : ℝ}
    (hs : ∀ m ∈ v, s₁ m = s₂ m) (ht : ∀ m ∈ v, t₁ m = t₂ m) (hz : ∀ i ∉ v, z₁ i = z₂ i)
    (h : HasSubRestrictedRSIntegral v g f s₁ t₁ z₁ I) :
    HasSubRestrictedRSIntegral v g f s₂ t₂ z₂ I := by
  rw [hasSubRestrictedRSIntegral_of_nonempty_iff hv] at h ⊢
  refine ⟨fun m hm ↦ hs m hm ▸ ht m hm ▸ h.1 m hm, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hP⟩ := h.2 ε hε
  refine ⟨δ, hδ, fun P hPs hPm τ hτ ↦ ?_⟩
  let Q : SubGridPartition v s₁ t₁ := fun m ↦
    { n := (P m).n
      pts := (P m).pts
      first_eq := (P m).first_eq.trans (hs m.1 m.2).symm
      last_eq := (P m).last_eq.trans (ht m.1 m.2).symm
      mono := (P m).mono }
  have hQmesh : Q.mesh ≤ P.mesh := by
    refine (Q.mesh_le_iff P.mesh_nonneg).mpr fun m ↦ ?_
    refine ((Q m).mesh_le_iff P.mesh_nonneg).mpr fun k ↦ ?_
    have hlow : (Q m).lower k = (P m).lower k := by
      rw [Partition1D.lower_apply, Partition1D.lower_apply]
    have hup : (Q m).upper k = (P m).upper k := by
      rw [Partition1D.upper_apply, Partition1D.upper_apply]
    rw [hlow, hup]
    exact ((P m).abs_sub_le_mesh k).trans (P.coord_mesh_le m)
  have hQstrict : IsStrictSubGridPartition Q := by
    rw [isStrictSubGridPartition_iff]
    intro m
    rw [isStrictPartition1D_iff]
    have hp : StrictMono (P m).pts :=
      isStrictPartition1D_iff.mp ((isStrictSubGridPartition_iff.mp hPs) m)
    exact hp
  have hτQ : IsValidProdSubTag Q τ := fun m k ↦ by
    have hlow : (Q m).lower k = (P m).lower k := by
      rw [Partition1D.lower_apply, Partition1D.lower_apply]
    have hup : (Q m).upper k = (P m).upper k := by
      rw [Partition1D.upper_apply, Partition1D.upper_apply]
    rw [hlow, hup]
    exact hτ m k
  have hsum : subProdRSSum v g f z₁ Q τ = subProdRSSum v g f z₂ P τ := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hpt : prodTagPoint Q z₁ τ c = prodTagPoint P z₂ τ c := by
      ext i; by_cases hi : i ∈ v
      · rw [prodTagPoint_of_mem Q z₁ τ c hi, prodTagPoint_of_mem P z₂ τ c hi]
      · simp [hi, hz]
    rw [hpt]
    exact congrArg (g _ * ·) (subRectIncrement_congr (fun _ ↦ rfl)
      (fun i hi ↦ by
        rw [Q.cellLower_of_mem c z₁ hi, P.cellLower_of_mem c z₂ hi,
          Partition1D.lower_apply, Partition1D.lower_apply])
      (fun i hi ↦ by
        rw [Q.cellUpper_of_mem c z₁ hi, P.cellUpper_of_mem c z₂ hi,
          Partition1D.upper_apply, Partition1D.upper_apply]) hz)
  rw [← hsum]
  exact hP Q hQstrict (hQmesh.trans_lt hPm) τ hτQ

/-- Integrating the constant function `1` with respect to `f` yields `subRectIncrement v f s t z`
for all `v` whenever `∀ m ∈ v, s m ≤ t m`. -/
theorem hasSubUnrestrictedRSIntegral_one (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    {s t : Fin N → ℝ} (z : Fin N → ℝ) (hst : ∀ m ∈ v, s m ≤ t m) :
    HasSubUnrestrictedRSIntegral v (fun _ ↦ 1) f s t z (subRectIncrement v f s t z) := by
  by_cases hv : v = ∅
  · subst hv; simp
  · rw [hasSubUnrestrictedRSIntegral_of_nonempty_iff (Finset.nonempty_iff_ne_empty.mpr hv)]
    refine ⟨hst, fun ε hε ↦ ⟨1, zero_lt_one, fun P _ _ ξ _ ↦ ?_⟩⟩
    have hsum : subRSSum v (fun _ ↦ 1) f z P ξ = subRectIncrement v f s t z := by
      simp only [subRSSum_def, one_mul]
      exact P.sum_subRectIncrement_cells v f z
    simpa [hsum] using hε

theorem hasSubRestrictedRSIntegral_one (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    {s t : Fin N → ℝ} (z : Fin N → ℝ) (hst : ∀ m ∈ v, s m ≤ t m) :
    HasSubRestrictedRSIntegral v (fun _ ↦ 1) f s t z (subRectIncrement v f s t z) :=
  (hasSubUnrestrictedRSIntegral_one v f z hst).to_restricted

theorem hasUnrestrictedRSIntegral_one (f : (Fin N → ℝ) → ℝ) {s t : Fin N → ℝ}
    (hst : ∀ m, s m ≤ t m) :
    HasUnrestrictedRSIntegral (fun _ ↦ 1) f s t (rectIncrement f s t) := by
  simpa [HasUnrestrictedRSIntegral] using
    hasSubUnrestrictedRSIntegral_one Finset.univ f t fun m _ ↦ hst m

theorem hasRestrictedRSIntegral_one (f : (Fin N → ℝ) → ℝ) {s t : Fin N → ℝ}
    (hst : ∀ m, s m ≤ t m) :
    HasRestrictedRSIntegral (fun _ ↦ 1) f s t (rectIncrement f s t) :=
  (hasUnrestrictedRSIntegral_one f hst).to_restricted

/-- If `f` is independent of a coordinate `j ∈ v`, then the unrestricted Riemann-Stieltjes
integral of any `g` with respect to `f` along `v` vanishes. -/
theorem hasSubUnrestrictedRSIntegral_zero_of_indep {v : Finset (Fin N)} {j : Fin N}
    (hj : j ∈ v) (g : (Fin N → ℝ) → ℝ) {f : (Fin N → ℝ) → ℝ}
    (hf : ∀ x c, f (Function.update x j c) = f x) {s t : Fin N → ℝ} (z : Fin N → ℝ)
    (hst : ∀ m ∈ v, s m ≤ t m) :
    HasSubUnrestrictedRSIntegral v g f s t z 0 := by
  rw [hasSubUnrestrictedRSIntegral_of_nonempty_iff ⟨j, hj⟩]
  refine ⟨hst, fun ε hε ↦ ⟨1, zero_lt_one, fun P _ _ ξ _ ↦ ?_⟩⟩
  have hzero : subRSSum v g f z P ξ = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      rw [subRectIncrement_eq_zero_of_indep hj hf, mul_zero]
  simpa [hzero] using hε

theorem hasSubRestrictedRSIntegral_zero_of_indep {v : Finset (Fin N)} {j : Fin N}
    (hj : j ∈ v) (g : (Fin N → ℝ) → ℝ) {f : (Fin N → ℝ) → ℝ}
    (hf : ∀ x c, f (Function.update x j c) = f x) {s t : Fin N → ℝ} (z : Fin N → ℝ)
    (hst : ∀ m ∈ v, s m ≤ t m) :
    HasSubRestrictedRSIntegral v g f s t z 0 :=
  (hasSubUnrestrictedRSIntegral_zero_of_indep hj g hf z hst).to_restricted

theorem HasSubUnrestrictedRSIntegral.const_mul_left {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (c : ℝ) (h : HasSubUnrestrictedRSIntegral v g f s t z I) :
    HasSubUnrestrictedRSIntegral v (fun x ↦ c * g x) f s t z (c * I) := by
  by_cases hv : v = ∅
  · subst hv
    rw [hasSubUnrestrictedRSIntegral_empty_iff] at h ⊢
    rw [h, mul_assoc]
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasSubUnrestrictedRSIntegral_of_nonempty_iff hv_ne] at h ⊢
    refine ⟨h.1, fun ε hε ↦ ?_⟩
    by_cases hc : c = 0
    · subst hc
      refine ⟨1, zero_lt_one, fun P _ _ ξ _ ↦ ?_⟩
      simpa [subRSSum_def] using hε
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      obtain ⟨δ, hδ, hP⟩ := h.2 (ε / |c|) (div_pos hε hc_pos)
      refine ⟨δ, hδ, fun P hPs hPm ξ hξ ↦ ?_⟩
      have hmul : subRSSum v (fun x ↦ c * g x) f z P ξ - c * I =
          c * (subRSSum v g f z P ξ - I) := by
        rw [subRSSum_def, subRSSum_def, mul_sub, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul, abs_mul]
      exact (lt_div_iff₀' hc_pos).mp (hP P hPs hPm ξ hξ)

theorem HasSubUnrestrictedRSIntegral.add_left {v : Finset (Fin N)} {g₁ g₂ f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasSubUnrestrictedRSIntegral v g₁ f s t z I₁)
    (h₂ : HasSubUnrestrictedRSIntegral v g₂ f s t z I₂) :
    HasSubUnrestrictedRSIntegral v (fun x ↦ g₁ x + g₂ x) f s t z (I₁ + I₂) := by
  by_cases hv : v = ∅
  · subst hv
    rw [hasSubUnrestrictedRSIntegral_empty_iff] at h₁ h₂ ⊢
    rw [h₁, h₂]; ring
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasSubUnrestrictedRSIntegral_of_nonempty_iff hv_ne] at h₁ h₂ ⊢
    refine ⟨h₁.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, hP₁⟩ := h₁.2 (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hP₂⟩ := h₂.2 (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hPs hPm ξ hξ ↦ ?_⟩
    have hsum : subRSSum v (fun x ↦ g₁ x + g₂ x) f z P ξ - (I₁ + I₂) =
        (subRSSum v g₁ f z P ξ - I₁) + (subRSSum v g₂ f z P ξ - I₂) := by
      simp only [subRSSum_def, add_mul, Finset.sum_add_distrib]; ring
    have hb₁ := hP₁ P hPs (hPm.trans_le (min_le_left _ _)) ξ hξ
    have hb₂ := hP₂ P hPs (hPm.trans_le (min_le_right _ _)) ξ hξ
    rw [hsum]
    exact (abs_add_le _ _).trans_lt (by linarith)

theorem HasSubUnrestrictedRSIntegral.neg_left {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (h : HasSubUnrestrictedRSIntegral v g f s t z I) :
    HasSubUnrestrictedRSIntegral v (fun x ↦ -g x) f s t z (-I) := by
  simpa using h.const_mul_left (-1)

theorem HasSubUnrestrictedRSIntegral.sub_left {v : Finset (Fin N)} {g₁ g₂ f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasSubUnrestrictedRSIntegral v g₁ f s t z I₁)
    (h₂ : HasSubUnrestrictedRSIntegral v g₂ f s t z I₂) :
    HasSubUnrestrictedRSIntegral v (fun x ↦ g₁ x - g₂ x) f s t z (I₁ - I₂) := by
  simpa only [sub_eq_add_neg] using h₁.add_left h₂.neg_left

theorem HasSubUnrestrictedRSIntegral.const_mul_right {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (c : ℝ) (h : HasSubUnrestrictedRSIntegral v g f s t z I) :
    HasSubUnrestrictedRSIntegral v g (fun x ↦ c * f x) s t z (c * I) := by
  by_cases hv : v = ∅
  · subst hv
    rw [hasSubUnrestrictedRSIntegral_empty_iff] at h ⊢
    rw [h]; ring
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasSubUnrestrictedRSIntegral_of_nonempty_iff hv_ne] at h ⊢
    refine ⟨h.1, fun ε hε ↦ ?_⟩
    by_cases hc : c = 0
    · subst hc
      refine ⟨1, zero_lt_one, fun P _ _ ξ _ ↦ ?_⟩
      have h0 : subRSSum v g (fun x ↦ (0 : ℝ) * f x) z P ξ = 0 := by
        rw [subRSSum_def]
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [show (fun x ↦ (0 : ℝ) * f x) = (0 : (Fin N → ℝ) → ℝ) from funext fun _ ↦ zero_mul _,
            subRectIncrement_zero, mul_zero]
      rw [h0, zero_mul, sub_zero, abs_zero]
      exact hε
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      obtain ⟨δ, hδ, hP⟩ := h.2 (ε / |c|) (div_pos hε hc_pos)
      refine ⟨δ, hδ, fun P hPs hPm ξ hξ ↦ ?_⟩
      have hmul : subRSSum v g (fun x ↦ c * f x) z P ξ - c * I =
          c * (subRSSum v g f z P ξ - I) := by
        rw [subRSSum_def, subRSSum_def, mul_sub, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [subRectIncrement_const_mul]; ring
      rw [hmul, abs_mul]
      exact (lt_div_iff₀' hc_pos).mp (hP P hPs hPm ξ hξ)

theorem HasSubUnrestrictedRSIntegral.add_right {v : Finset (Fin N)} {g f₁ f₂ : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasSubUnrestrictedRSIntegral v g f₁ s t z I₁)
    (h₂ : HasSubUnrestrictedRSIntegral v g f₂ s t z I₂) :
    HasSubUnrestrictedRSIntegral v g (fun x ↦ f₁ x + f₂ x) s t z (I₁ + I₂) := by
  by_cases hv : v = ∅
  · subst hv
    rw [hasSubUnrestrictedRSIntegral_empty_iff] at h₁ h₂ ⊢
    rw [h₁, h₂]; ring
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasSubUnrestrictedRSIntegral_of_nonempty_iff hv_ne] at h₁ h₂ ⊢
    refine ⟨h₁.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, hP₁⟩ := h₁.2 (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hP₂⟩ := h₂.2 (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hPs hPm ξ hξ ↦ ?_⟩
    have hsum : subRSSum v g (fun x ↦ f₁ x + f₂ x) z P ξ - (I₁ + I₂) =
        (subRSSum v g f₁ z P ξ - I₁) + (subRSSum v g f₂ z P ξ - I₂) := by
      simp only [subRSSum_def, subRectIncrement_add, mul_add, Finset.sum_add_distrib]; ring
    have hb₁ := hP₁ P hPs (hPm.trans_le (min_le_left _ _)) ξ hξ
    have hb₂ := hP₂ P hPs (hPm.trans_le (min_le_right _ _)) ξ hξ
    rw [hsum]
    exact (abs_add_le _ _).trans_lt (by linarith)

theorem HasSubUnrestrictedRSIntegral.neg_right {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (h : HasSubUnrestrictedRSIntegral v g f s t z I) :
    HasSubUnrestrictedRSIntegral v g (fun x ↦ -f x) s t z (-I) := by
  simpa using h.const_mul_right (-1)

theorem HasSubUnrestrictedRSIntegral.sub_right {v : Finset (Fin N)} {g f₁ f₂ : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasSubUnrestrictedRSIntegral v g f₁ s t z I₁)
    (h₂ : HasSubUnrestrictedRSIntegral v g f₂ s t z I₂) :
    HasSubUnrestrictedRSIntegral v g (fun x ↦ f₁ x - f₂ x) s t z (I₁ - I₂) := by
  simpa only [sub_eq_add_neg] using h₁.add_right h₂.neg_right

theorem HasSubRestrictedRSIntegral.const_mul_left {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (c : ℝ) (h : HasSubRestrictedRSIntegral v g f s t z I) :
    HasSubRestrictedRSIntegral v (fun x ↦ c * g x) f s t z (c * I) := by
  by_cases hv : v = ∅
  · subst hv
    rw [hasSubRestrictedRSIntegral_empty_iff] at h ⊢
    rw [h, mul_assoc]
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasSubRestrictedRSIntegral_of_nonempty_iff hv_ne] at h ⊢
    refine ⟨h.1, fun ε hε ↦ ?_⟩
    by_cases hc : c = 0
    · subst hc
      refine ⟨1, zero_lt_one, fun P _ _ τ _ ↦ ?_⟩
      simpa [subProdRSSum_def, subRSSum_def] using hε
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      obtain ⟨δ, hδ, hP⟩ := h.2 (ε / |c|) (div_pos hε hc_pos)
      refine ⟨δ, hδ, fun P hPs hPm τ hτ ↦ ?_⟩
      have hmul : subProdRSSum v (fun x ↦ c * g x) f z P τ - c * I =
          c * (subProdRSSum v g f z P τ - I) := by
        rw [subProdRSSum_def, subProdRSSum_def, subRSSum_def, subRSSum_def, mul_sub,
          Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul, abs_mul]
      exact (lt_div_iff₀' hc_pos).mp (hP P hPs hPm τ hτ)

theorem HasSubRestrictedRSIntegral.add_left {v : Finset (Fin N)} {g₁ g₂ f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasSubRestrictedRSIntegral v g₁ f s t z I₁)
    (h₂ : HasSubRestrictedRSIntegral v g₂ f s t z I₂) :
    HasSubRestrictedRSIntegral v (fun x ↦ g₁ x + g₂ x) f s t z (I₁ + I₂) := by
  by_cases hv : v = ∅
  · subst hv
    rw [hasSubRestrictedRSIntegral_empty_iff] at h₁ h₂ ⊢
    rw [h₁, h₂]; ring
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasSubRestrictedRSIntegral_of_nonempty_iff hv_ne] at h₁ h₂ ⊢
    refine ⟨h₁.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, hP₁⟩ := h₁.2 (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hP₂⟩ := h₂.2 (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hPs hPm τ hτ ↦ ?_⟩
    have hsum : subProdRSSum v (fun x ↦ g₁ x + g₂ x) f z P τ - (I₁ + I₂) =
        (subProdRSSum v g₁ f z P τ - I₁) + (subProdRSSum v g₂ f z P τ - I₂) := by
      simp only [subProdRSSum_def, subRSSum_def, add_mul, Finset.sum_add_distrib]; ring
    have hb₁ := hP₁ P hPs (hPm.trans_le (min_le_left _ _)) τ hτ
    have hb₂ := hP₂ P hPs (hPm.trans_le (min_le_right _ _)) τ hτ
    rw [hsum]
    exact (abs_add_le _ _).trans_lt (by linarith)

theorem HasSubRestrictedRSIntegral.neg_left {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (h : HasSubRestrictedRSIntegral v g f s t z I) :
    HasSubRestrictedRSIntegral v (fun x ↦ -g x) f s t z (-I) := by
  simpa using h.const_mul_left (-1)

theorem HasSubRestrictedRSIntegral.sub_left {v : Finset (Fin N)} {g₁ g₂ f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasSubRestrictedRSIntegral v g₁ f s t z I₁)
    (h₂ : HasSubRestrictedRSIntegral v g₂ f s t z I₂) :
    HasSubRestrictedRSIntegral v (fun x ↦ g₁ x - g₂ x) f s t z (I₁ - I₂) := by
  simpa only [sub_eq_add_neg] using h₁.add_left h₂.neg_left

theorem HasSubRestrictedRSIntegral.const_mul_right {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (c : ℝ) (h : HasSubRestrictedRSIntegral v g f s t z I) :
    HasSubRestrictedRSIntegral v g (fun x ↦ c * f x) s t z (c * I) := by
  by_cases hv : v = ∅
  · subst hv
    rw [hasSubRestrictedRSIntegral_empty_iff] at h ⊢
    rw [h]; ring
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasSubRestrictedRSIntegral_of_nonempty_iff hv_ne] at h ⊢
    refine ⟨h.1, fun ε hε ↦ ?_⟩
    by_cases hc : c = 0
    · subst hc
      refine ⟨1, zero_lt_one, fun P _ _ τ _ ↦ ?_⟩
      have h0 : subProdRSSum v g (fun x ↦ (0 : ℝ) * f x) z P τ = 0 := by
        rw [subProdRSSum_def, subRSSum_def]
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [show (fun x ↦ (0 : ℝ) * f x) = (0 : (Fin N → ℝ) → ℝ) from funext fun _ ↦ zero_mul _,
            subRectIncrement_zero, mul_zero]
      rw [h0, zero_mul, sub_zero, abs_zero]
      exact hε
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      obtain ⟨δ, hδ, hP⟩ := h.2 (ε / |c|) (div_pos hε hc_pos)
      refine ⟨δ, hδ, fun P hPs hPm τ hτ ↦ ?_⟩
      have hmul : subProdRSSum v g (fun x ↦ c * f x) z P τ - c * I =
          c * (subProdRSSum v g f z P τ - I) := by
        rw [subProdRSSum_def, subProdRSSum_def, subRSSum_def, subRSSum_def, mul_sub,
          Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [subRectIncrement_const_mul]; ring
      rw [hmul, abs_mul]
      exact (lt_div_iff₀' hc_pos).mp (hP P hPs hPm τ hτ)

theorem HasSubRestrictedRSIntegral.add_right {v : Finset (Fin N)} {g f₁ f₂ : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasSubRestrictedRSIntegral v g f₁ s t z I₁)
    (h₂ : HasSubRestrictedRSIntegral v g f₂ s t z I₂) :
    HasSubRestrictedRSIntegral v g (fun x ↦ f₁ x + f₂ x) s t z (I₁ + I₂) := by
  by_cases hv : v = ∅
  · subst hv
    rw [hasSubRestrictedRSIntegral_empty_iff] at h₁ h₂ ⊢
    rw [h₁, h₂]; ring
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasSubRestrictedRSIntegral_of_nonempty_iff hv_ne] at h₁ h₂ ⊢
    refine ⟨h₁.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, hP₁⟩ := h₁.2 (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hP₂⟩ := h₂.2 (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hPs hPm τ hτ ↦ ?_⟩
    have hsum : subProdRSSum v g (fun x ↦ f₁ x + f₂ x) z P τ - (I₁ + I₂) =
        (subProdRSSum v g f₁ z P τ - I₁) + (subProdRSSum v g f₂ z P τ - I₂) := by
      simp only [subProdRSSum_def, subRSSum_def, subRectIncrement_add, mul_add,
        Finset.sum_add_distrib]
      ring
    have hb₁ := hP₁ P hPs (hPm.trans_le (min_le_left _ _)) τ hτ
    have hb₂ := hP₂ P hPs (hPm.trans_le (min_le_right _ _)) τ hτ
    rw [hsum]
    exact (abs_add_le _ _).trans_lt (by linarith)

theorem HasSubRestrictedRSIntegral.neg_right {v : Finset (Fin N)} {g f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I : ℝ} (h : HasSubRestrictedRSIntegral v g f s t z I) :
    HasSubRestrictedRSIntegral v g (fun x ↦ -f x) s t z (-I) := by
  simpa using h.const_mul_right (-1)

theorem HasSubRestrictedRSIntegral.sub_right {v : Finset (Fin N)} {g f₁ f₂ : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasSubRestrictedRSIntegral v g f₁ s t z I₁)
    (h₂ : HasSubRestrictedRSIntegral v g f₂ s t z I₂) :
    HasSubRestrictedRSIntegral v g (fun x ↦ f₁ x - f₂ x) s t z (I₁ - I₂) := by
  simpa only [sub_eq_add_neg] using h₁.add_right h₂.neg_right

end RSSumsAndIntegrals

/-! ### Existence of unrestricted Riemann-Stieltjes integrals under bounded variation -/

section ExistenceBV

variable {N : ℕ}

private theorem abs_subRSSum_sub_refine_le {v : Finset (Fin N)} (hv : v.Nonempty)
    {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} {η : ℝ}
    (P R : SubGridPartition v s t) (hPR : ∀ m : v, (P m).pointSet ⊆ (R m).pointSet)
    (hR : IsStrictSubGridPartition R) {ξ : P.Idx → Fin N → ℝ} (hξ : IsValidSubTag P z ξ)
    {ζ : R.Idx → Fin N → ℝ} (hζ : IsValidSubTag R z ζ)
    (hosc : ∀ x ∈ hyperrect s t, ∀ y ∈ hyperrect s t, dist x y ≤ P.mesh → |g x - g y| ≤ η)
    (hz : z ∈ hyperrect s t) :
    |subRSSum v g f z P ξ - subRSSum v g f z R ζ| ≤ η * subPartitionVariation R f z := by
  have hexp : subRSSum v g f z P ξ =
      ∑ d : R.Idx, g (ξ (P.parentCell R hPR hR d)) *
        subRectIncrement v f (R.cellLower d z) (R.cellUpper d z) z := by
    rw [subRSSum_def, ← Finset.sum_fiberwise_of_maps_to (g := P.parentCell R hPR hR)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← P.sum_subRectIncrement_subcells f R hPR hR c z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
  rw [hexp, subRSSum_def, ← Finset.sum_sub_distrib, subPartitionVariation_of_nonempty hv,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [← sub_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  let c := P.parentCell R hPR hR d
  have hζ_in_P : ζ d ∈ hyperrect (P.cellLower c z) (P.cellUpper c z) := by
    rw [mem_hyperrect_iff]
    intro i
    have hζd := mem_hyperrect_iff.mp (hζ d) i
    by_cases hi : i ∈ v
    · have hp := (P.parentCell_eq_iff R hPR hR d c).mp rfl ⟨i, hi⟩
      rw [P.cellLower_of_mem c z hi, P.cellUpper_of_mem c z hi]
      rw [R.cellLower_of_mem d z hi, R.cellUpper_of_mem d z hi] at hζd
      exact ⟨hp.1.trans hζd.1, hζd.2.trans hp.2⟩
    · simpa [hi] using hζd
  exact hosc _ (P.mem_hyperrect_of_mem_cell hz (hξ c)) _
    (P.mem_hyperrect_of_mem_cell hz hζ_in_P) (P.dist_le_mesh_of_mem_cell (hξ c) hζ_in_P)

/-- If `g` is continuous on `hyperrect s t`, `z ∈ hyperrect s t`, and `f` has finite Vitali
variation along `v` anchored at `z` (`MemSubBV v f s t z`), then the unrestricted sub-grid
Riemann-Stieltjes integral of `g` with respect to `f` exists. -/
theorem exists_hasSubUnrestrictedRSIntegral_of_continuousOn_of_memSubBV {v : Finset (Fin N)}
    (hv : v.Nonempty) {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hg : ContinuousOn g (hyperrect s t)) (hz : z ∈ hyperrect s t)
    (hf : MemSubBV v f s t z) :
    ∃ I, HasSubUnrestrictedRSIntegral v g f s t z I := by
  have hst : ∀ m ∈ v, s m ≤ t m := fun m _ ↦
    (mem_hyperrect_iff.mp hz m).1.trans (mem_hyperrect_iff.mp hz m).2
  have huc : UniformContinuousOn g (hyperrect s t) :=
    (isCompact_hyperrect s t).uniformContinuousOn_of_continuous hg
  let V : ℝ := subVitaliVariation v f s t z
  have hV_nonneg : 0 ≤ V := by
    rw [show V = subVitaliVariation v f s t z from rfl, subVitaliVariation_def]
    exact ENNReal.toReal_nonneg
  have hvar_le : ∀ R : SubGridPartition v s t, subPartitionVariation R f z ≤ V := fun R ↦ by
    rw [show V = subVitaliVariation v f s t z from rfl, subVitaliVariation_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (memSubBV_iff.mp hf).ne).mp
      (ofReal_subPartitionVariation_le R f z)
  have hcauchy_pair : ∀ {ε : ℝ} (_ : 0 < ε), ∃ δ > 0,
      ∀ (P₁ : SubGridPartition v s t) (ξ₁ : P₁.Idx → Fin N → ℝ),
        P₁.mesh < δ → IsValidSubTag P₁ z ξ₁ →
      ∀ (P₂ : SubGridPartition v s t) (ξ₂ : P₂.Idx → Fin N → ℝ),
        P₂.mesh < δ → IsValidSubTag P₂ z ξ₂ →
        |subRSSum v g f z P₁ ξ₁ - subRSSum v g f z P₂ ξ₂| < ε := by
    intro ε hε
    let η : ℝ := ε / (2 * (V + 1))
    have hV1 : 0 < V + 1 := by linarith
    have hη_pos : 0 < η := div_pos hε (mul_pos zero_lt_two hV1)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
    refine ⟨δ, hδ_pos, fun P₁ ξ₁ hP₁ hξ₁ P₂ ξ₂ hP₂ hξ₂ ↦ ?_⟩
    let R := P₁.refine P₂
    let ζ : R.Idx → Fin N → ℝ := fun d ↦ R.cellLower d z
    have hR : IsStrictSubGridPartition R := P₁.isStrictSubGridPartition_refine P₂
    have hζ : IsValidSubTag R z ζ := isValidSubTag_cellLower R z
    have hb₁ := abs_subRSSum_sub_refine_le (f := f) hv P₁ R
      (P₁.pointSet_subset_refine_left P₂) hR hξ₁ hζ
      (fun x hx y hy hxy ↦ (Real.dist_eq _ _ ▸ hδ x hx y hy (lt_of_le_of_lt hxy hP₁)).le) hz
    have hb₂ := abs_subRSSum_sub_refine_le (f := f) hv P₂ R
      (P₁.pointSet_subset_refine_right P₂) hR hξ₂ hζ
      (fun x hx y hy hxy ↦ (Real.dist_eq _ _ ▸ hδ x hx y hy (lt_of_le_of_lt hxy hP₂)).le) hz
    have hηV : η * subPartitionVariation R f z < ε / 2 := by
      have hle : η * subPartitionVariation R f z ≤ η * V :=
        mul_le_mul_of_nonneg_left (hvar_le R) hη_pos.le
      have hlt : η * V < η * (V + 1) := mul_lt_mul_of_pos_left (lt_add_one V) hη_pos
      have heq : η * (V + 1) = ε / 2 := by dsimp [η]; field_simp [hV1.ne']
      linarith
    have htri := abs_sub_le (subRSSum v g f z P₁ ξ₁) (subRSSum v g f z R ζ)
      (subRSSum v g f z P₂ ξ₂)
    rw [abs_sub_comm (subRSSum v g f z R ζ)] at htri
    linarith
  choose Pn _ hPn_mesh using fun n : ℕ ↦
    SubGridPartition.exists_strict_mesh_lt hst
      (show 0 < 1 / ((n + 1 : ℕ) : ℝ) by positivity)
  let seq : ℕ → ℝ := fun n ↦ subRSSum v g f z (Pn n) (fun c ↦ (Pn n).cellLower c z)
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hpair⟩ := hcauchy_pair hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
    refine ⟨N₀, fun m hm k hk ↦ ?_⟩
    have hm_lt : 1 / ((m + 1 : ℕ) : ℝ) < δ := by
      have hm1 : 1 / δ < ((m + 1 : ℕ) : ℝ) :=
        hN₀.trans_le (Nat.cast_le.mpr (hm.trans (Nat.le_succ m)))
      exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hδ_pos).mp hm1 |> fun h ↦ by linarith)
    have hk_lt : 1 / ((k + 1 : ℕ) : ℝ) < δ := by
      have hk1 : 1 / δ < ((k + 1 : ℕ) : ℝ) :=
        hN₀.trans_le (Nat.cast_le.mpr (hk.trans (Nat.le_succ k)))
      exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hδ_pos).mp hk1 |> fun h ↦ by linarith)
    rw [Real.dist_eq]
    exact hpair (Pn m) _ ((hPn_mesh m).trans hm_lt) (isValidSubTag_cellLower _ z)
      (Pn k) _ ((hPn_mesh k).trans hk_lt) (isValidSubTag_cellLower _ z)
  obtain ⟨I, hI_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨I, (hasSubUnrestrictedRSIntegral_of_nonempty_iff hv).mpr ⟨hst, fun ε hε ↦ ?_⟩⟩
  obtain ⟨δ, hδ_pos, hpair⟩ := hcauchy_pair (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hI_lim (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δ)
  let M := max N₁ N₂
  have hM_mesh : (Pn M).mesh < δ := by
    refine (hPn_mesh M).trans ?_
    have hM1 : 1 / δ < ((M + 1 : ℕ) : ℝ) :=
      hN₂.trans_le (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (Nat.le_succ M)))
    exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hδ_pos).mp hM1 |> fun h ↦ by linarith)
  have hM_dist : |seq M - I| < ε / 2 := by
    simpa [Real.dist_eq] using hN₁ M (le_max_left N₁ N₂)
  refine ⟨δ, hδ_pos, fun P _ hPm ξ hξ ↦ ?_⟩
  have hdiff := hpair P ξ hPm hξ (Pn M) _ hM_mesh (isValidSubTag_cellLower _ z)
  have htri := abs_sub_le (subRSSum v g f z P ξ) (seq M) I
  linarith

/-- Full-dimensional unrestricted Riemann-Stieltjes integrability for any continuous integrand `g`
and any Vitali bounded-variation integrator `f ∈ BV[s, t]` (`s ≤ t`). -/
theorem exists_hasUnrestrictedRSIntegral_of_continuousOn_of_memBV {g f : (Fin N → ℝ) → ℝ}
    {s t : Fin N → ℝ} (hst : ∀ m, s m ≤ t m) (hg : ContinuousOn g (hyperrect s t))
    (hf : MemBV f s t) :
    ∃ I, HasUnrestrictedRSIntegral g f s t I := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨g t * f t, by simp [HasUnrestrictedRSIntegral]⟩
  · have hsub : MemSubBV Finset.univ f s t t :=
      memSubBV_iff.mpr (eVitaliVariation_def f s t ▸ memBV_iff.mp hf)
    exact exists_hasSubUnrestrictedRSIntegral_of_continuousOn_of_memSubBV
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩ hg (right_mem_hyperrect hst) hsub

/-- If `g` is continuous on `hyperrect s t` (`s ≤ t`) and `f` has bounded Hardy-Krause variation
(`MemBVHK f s t`), then all corner-anchored lower-dimensional unrestricted Riemann-Stieltjes
integrals of `g` with respect to `f` exist. -/
theorem exists_corner_hasSubUnrestrictedRSIntegral_of_memBVHK {v : Finset (Fin N)}
    (hv : v.Nonempty) (w : Finset (Fin N)) {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (hst : ∀ m, s m ≤ t m) (hg : ContinuousOn g (hyperrect s t)) (hf : MemBVHK f s t) :
    ∃ I, HasSubUnrestrictedRSIntegral v g f s t (coordSplice w s t) I := by
  have hz : coordSplice w s t ∈ hyperrect s t :=
    coordSplice_mem_hyperrect w (left_mem_hyperrect hst) (right_mem_hyperrect hst)
  exact exists_hasSubUnrestrictedRSIntegral_of_continuousOn_of_memSubBV hv hg hz
    (hf.memSubBV_of_mem_hyperrect hv hz)

theorem exists_corner_hasSubRestrictedRSIntegral_of_memBVHK {v : Finset (Fin N)}
    (hv : v.Nonempty) (w : Finset (Fin N)) {g f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (hst : ∀ m, s m ≤ t m) (hg : ContinuousOn g (hyperrect s t)) (hf : MemBVHK f s t) :
    ∃ I, HasSubRestrictedRSIntegral v g f s t (coordSplice w s t) I := by
  obtain ⟨I, hI⟩ := exists_corner_hasSubUnrestrictedRSIntegral_of_memBVHK hv w hst hg hf
  exact ⟨I, hI.to_restricted⟩

end ExistenceBV

end Papers.arxiv_2511_11110

end
