module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Clarke, Alexander Milner, "Computing
   all minimal Markov bases in Macaulay2", arXiv:2502.19031, https://arxiv.org/abs/2502.19031v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2502_19031.Counting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certified Fiber Partitions and One-Row Configuration Infrastructure

Certified connected-component decompositions (`FiberPartition`) of fiber graphs `fiberGraph A t`,
together with move-graph reachability, normal-form reduction, and one-row configuration-matrix
evaluations supporting `Papers.arxiv_2502_19031.MonomialCurveExamples` and
`Papers.arxiv_2502_19031.AperyCurveExamples` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_19031.FiberPartition`, `Papers.arxiv_2502_19031.FiberPartition.compEquiv`,
  `Papers.arxiv_2502_19031.fiberPartitionDiscrete`,
  `Papers.arxiv_2502_19031.fiberPartitionTwoParts`,
  `Papers.arxiv_2502_19031.mkDiscrete2`, `Papers.arxiv_2502_19031.mkDiscrete3`:
  certified connected-component partitions of `fiberFinset hA t` and combinatorial evaluation hooks.
* `Papers.arxiv_2502_19031.FiberReach`, `Papers.arxiv_2502_19031.stepAdd`,
  `Papers.arxiv_2502_19031.moveGraph_connected_of_normalForm`,
  `Papers.arxiv_2502_19031.isMinimalMarkovBasis_of_isMarkovBasis_and_ncard`:
  move-graph reachability, normal-form reduction, and minimal-cardinality criteria.

## Source correspondence

* Supports the concrete monomial-curve examples in `main.tex`
  (`arXiv:2502.19031v1`), Sections 1.1 and 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_19031

section FiberPartition

/-- Embedding `d ↦ (fun _ : Fin 1 ↦ d)` identifying integers with one-entry degree vectors. -/
@[expose] def constFin1Emb : ℤ ↪ (Fin 1 → ℤ) where
  toFun d _ := d
  inj' _ _ h := congr_fun h 0

@[simp]
lemma constFin1Emb_apply (d : ℤ) (i : Fin 1) : constFin1Emb d i = d := by
  rfl

lemma fin1_fun_eq_iff {t₁ t₂ : Fin 1 → ℤ} : t₁ = t₂ ↔ t₁ 0 = t₂ 0 :=
  ⟨fun h ↦ congr_fun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩

/-- Canonical embedding `(Fin n → ℕ) ↪ (Fin n →₀ ℕ)` via `Finsupp.equivFunOnFinite.symm`. -/
@[expose] noncomputable def expEmb {n : ℕ} : (Fin n → ℕ) ↪ (Fin n →₀ ℕ) :=
  Finsupp.equivFunOnFinite.symm.toEmbedding

@[simp]
lemma expEmb_apply {n : ℕ} (v : Fin n → ℕ) (j : Fin n) : expEmb v j = v j := by
  rfl

lemma expEmb_eq_symm (n : ℕ) :
    (⇑(expEmb : (Fin n → ℕ) ↪ (Fin n →₀ ℕ))) = Finsupp.equivFunOnFinite.symm := by
  rfl

lemma mem_map_expEmb_iff {n : ℕ} {S : Finset (Fin n → ℕ)} {u : Fin n →₀ ℕ} :
    u ∈ S.map expEmb ↔ (⇑u : Fin n → ℕ) ∈ S := by
  rw [Finset.mem_map]
  refine ⟨?_, fun hu ↦ ⟨⇑u, hu, by ext j; rfl⟩⟩
  rintro ⟨v, hv, rfl⟩
  exact hv

lemma mulVec_oneRow_zero {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ} {w : Fin n → ℤ}
    (hAw : ∀ j, A 0 j = w j) (z : Fin n → ℤ) :
    A.mulVec z 0 = ∑ j : Fin n, w j * z j := by
  change (∑ j : Fin n, A 0 j * z j) = ∑ j : Fin n, w j * z j
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hAw j]

lemma configMul_oneRow_eq {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ} {w : Fin n → ℤ}
    (hAw : ∀ j, A 0 j = w j) (u : Fin n →₀ ℕ) :
    configMul A u = fun _ ↦ ∑ j : Fin n, w j * (u j : ℤ) := by
  rw [fin1_fun_eq_iff, configMul_def, mulVec_oneRow_zero hAw]

lemma mem_intKer_oneRow_iff {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ} {w : Fin n → ℤ}
    (hAw : ∀ j, A 0 j = w j) {z : Fin n → ℤ} :
    z ∈ intKer A ↔ ∑ j : Fin n, w j * z j = 0 := by
  rw [mem_intKer_iff, fin1_fun_eq_iff, mulVec_oneRow_zero hAw, Pi.zero_apply]

lemma mem_fiberSet_oneRow_iff {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ} {w : Fin n → ℤ}
    (hAw : ∀ j, A 0 j = w j) {d : ℤ} {u : Fin n →₀ ℕ} :
    u ∈ fiberSet A (fun _ ↦ d) ↔ ∑ j : Fin n, w j * (u j : ℤ) = d := by
  rw [mem_fiberSet_iff, configMul_oneRow_eq hAw, fin1_fun_eq_iff]

lemma mem_fiberFinset_oneRow_iff {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    (hA : IsConfigMatrix A) {w : Fin n → ℤ} (hAw : ∀ j, A 0 j = w j) {d : ℤ}
    {u : Fin n →₀ ℕ} :
    u ∈ fiberFinset hA (fun _ ↦ d) ↔ ∑ j : Fin n, w j * (u j : ℤ) = d := by
  rw [mem_fiberFinset_iff, configMul_oneRow_eq hAw, fin1_fun_eq_iff]

lemma moveDeg_oneRow_eq {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ} {w : Fin n → ℤ}
    (hAw : ∀ j, A 0 j = w j) (z : Fin n → ℤ) :
    moveDeg A z = fun _ ↦ ∑ j : Fin n, w j * ((z j).toNat : ℤ) := by
  rw [moveDeg_def, configMul_oneRow_eq hAw]
  simp only [posPart_apply]

lemma isConfigMatrix_of_pos_oneRow {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    {w : Fin n → ℤ} (hAw : ∀ j, A 0 j = w j) (hpos : ∀ j, 0 < w j) :
    IsConfigMatrix A := by
  rw [isConfigMatrix_def]
  intro u hu
  have h0 : ∑ j : Fin n, w j * (u j : ℤ) = 0 := by
    rw [← mulVec_oneRow_zero hAw, hu, Pi.zero_apply]
  have hall : ∀ j ∈ Finset.univ, w j * (u j : ℤ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hpos j).le (Nat.cast_nonneg (u j))).mp h0
  ext j
  have hj := mul_eq_zero.mp (hall j (Finset.mem_univ j))
  rcases hj with hw0 | hu0
  · exact absurd hw0 (hpos j).ne'
  · exact Int.ofNat.inj hu0

lemma moveToPair_eq_iff {ι : Type*} [Fintype ι] {z₁ z₂ : ι → ℤ} :
    moveToPair z₁ = moveToPair z₂ ↔ z₁ = z₂ ∨ z₁ = -z₂ := by
  constructor
  · intro h
    rw [moveToPair_def, moveToPair_def, Sym2.eq_iff] at h
    rcases h with ⟨hp, hn⟩ | ⟨hp, hn⟩
    · left; rw [← vecDiff_posPart_negPart z₁, ← vecDiff_posPart_negPart z₂, hp, hn]
    · right; rw [← vecDiff_posPart_negPart z₁, hp, hn, vecDiff_swap, vecDiff_posPart_negPart]
  · rintro (rfl | rfl)
    · rfl
    · exact moveToPair_neg z₂

/-- Reachability of two exponent vectors inside their common fiber move graph. -/
def FiberReach {κ ι : Type*} [Fintype ι] (A : Matrix κ ι ℤ) (M : Set (ι → ℤ))
    (u v : ι →₀ ℕ) : Prop :=
  ∃ (t : κ → ℤ) (hu : u ∈ fiberSet A t) (hv : v ∈ fiberSet A t),
    (moveGraph A M t).Reachable ⟨u, hu⟩ ⟨v, hv⟩

lemma FiberReach.deg_eq {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ} {M : Set (ι → ℤ)}
    {u v : ι →₀ ℕ} : FiberReach A M u v → configMul A u = configMul A v
  | ⟨_, hu, hv, _⟩ => (mem_fiberSet_iff.mp hu).trans (mem_fiberSet_iff.mp hv).symm

lemma FiberReach.refl {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ} {M : Set (ι → ℤ)}
    (u : ι →₀ ℕ) : FiberReach A M u u :=
  ⟨configMul A u, mem_fiberSet_iff.mpr rfl, mem_fiberSet_iff.mpr rfl, .rfl⟩

lemma FiberReach.symm {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ} {M : Set (ι → ℤ)}
    {u v : ι →₀ ℕ} : FiberReach A M u v → FiberReach A M v u
  | ⟨t, hu, hv, hr⟩ => ⟨t, hv, hu, hr.symm⟩

lemma FiberReach.trans {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ} {M : Set (ι → ℤ)}
    {u v w : ι →₀ ℕ} : FiberReach A M u v → FiberReach A M v w → FiberReach A M u w
  | ⟨t, hu, hv, hr₁⟩, ⟨t', hv', hw, hr₂⟩ => by
    have ht : t = t' := (mem_fiberSet_iff.mp hv).symm.trans (mem_fiberSet_iff.mp hv')
    subst ht
    exact ⟨t, hu, hw, hr₁.trans hr₂⟩

/-- Coordinatewise nonnegative lattice-move step `j ↦ ((u j : ℤ) + z j).toNat` on `ι →₀ ℕ`. -/
@[expose] noncomputable def stepAdd {ι : Type*} [Fintype ι] (u : ι →₀ ℕ) (z : ι → ℤ) :
    ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ ((u j : ℤ) + z j).toNat

@[simp]
lemma stepAdd_apply {ι : Type*} [Fintype ι] (u : ι →₀ ℕ) (z : ι → ℤ) (j : ι) :
    stepAdd u z j = ((u j : ℤ) + z j).toNat := by
  rfl

lemma fiberReach_of_vecDiff_mem {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    {M : Set (ι → ℤ)} (hM : M ⊆ intKer A) {u v : ι →₀ ℕ}
    (hmem : vecDiff u v ∈ M ∨ vecDiff v u ∈ M) : FiberReach A M u v := by
  have hker : vecDiff u v ∈ intKer A := by
    rcases hmem with h | h
    · exact hM h
    · rw [← neg_neg (vecDiff u v), ← vecDiff_swap]; exact (intKer A).neg_mem (hM h)
  have hdeg : configMul A v = configMul A u := (vecDiff_mem_intKer_iff.mp hker).symm
  refine ⟨configMul A u, mem_fiberSet_iff.mpr rfl, mem_fiberSet_iff.mpr hdeg, ?_⟩
  by_cases heq : (⟨u, mem_fiberSet_iff.mpr rfl⟩ : fiberSet A (configMul A u)) =
      ⟨v, mem_fiberSet_iff.mpr hdeg⟩
  · rw [heq]
  · exact SimpleGraph.Adj.reachable (moveGraph_adj.mpr ⟨heq, hmem⟩)

lemma fiberReach_stepAdd {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    {M : Set (ι → ℤ)} (hM : M ⊆ intKer A) {u : ι →₀ ℕ} {z : ι → ℤ} (hz : z ∈ M)
    (hnonneg : ∀ j, 0 ≤ (u j : ℤ) + z j) : FiberReach A M u (stepAdd u z) := by
  refine fiberReach_of_vecDiff_mem hM (Or.inr ?_)
  have hvd : vecDiff (stepAdd u z) u = z := by
    ext j; simp only [vecDiff_apply, stepAdd_apply]; have := hnonneg j; omega
  rwa [hvd]

lemma fiberReach_stepSub {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    {M : Set (ι → ℤ)} (hM : M ⊆ intKer A) {u : ι →₀ ℕ} {z : ι → ℤ} (hz : z ∈ M)
    (hnonneg : ∀ j, 0 ≤ (u j : ℤ) - z j) : FiberReach A M u (stepAdd u (-z)) := by
  refine fiberReach_of_vecDiff_mem hM (Or.inl ?_)
  have hvd : vecDiff u (stepAdd u (-z)) = z := by
    ext j; simp only [vecDiff_apply, stepAdd_apply, Pi.neg_apply]; have := hnonneg j; omega
  rwa [hvd]

lemma moveGraph_connected_of_normalForm {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    {M : Set (ι → ℤ)} {NF : (ι →₀ ℕ) → Prop}
    (hred : ∀ u : ι →₀ ℕ, ∃ v : ι →₀ ℕ, NF v ∧ FiberReach A M u v)
    (huniq : ∀ u v : ι →₀ ℕ, NF u → NF v → configMul A u = configMul A v → u = v) :
    ∀ t ∈ affineSemigroup A, (moveGraph A M t).Connected := by
  intro t ht
  have _ : Nonempty (fiberSet A t) := (nonempty_fiberSet_iff.mpr ht).to_subtype
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨vx, hNFx, hx⟩ := hred x.1
  obtain ⟨vy, hNFy, hy⟩ := hred y.1
  have hv_eq : vx = vy := huniq vx vy hNFx hNFy
    (hx.deg_eq.symm.trans ((mem_fiberSet_iff.mp x.2).trans
      ((mem_fiberSet_iff.mp y.2).symm.trans hy.deg_eq)))
  subst hv_eq
  obtain ⟨t', hx', _, hr⟩ := hx.trans hy.symm
  have htt' : t' = t := (mem_fiberSet_iff.mp hx').symm.trans (mem_fiberSet_iff.mp x.2)
  subst htt'
  exact hr

/-- Minimality criterion: if a finite Markov basis `B` has cardinality at most
`∑ t ∈ generatingFiberFinset hA, (Fintype.card (FiberComp hA t) - 1)`, then `B` is minimal. -/
lemma isMinimalMarkovBasis_of_isMarkovBasis_and_ncard {κ ι k : Type*} [Fintype ι]
    [CommRing k] [Nontrivial k] {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    {B : Set (Sym2 (ι →₀ ℕ))} (hMB : IsMarkovBasis k A B) (hBfin : B.Finite)
    (hle : B.ncard ≤ ∑ t ∈ generatingFiberFinset hA, (Fintype.card (FiberComp hA t) - 1)) :
    IsMinimalMarkovBasis k A B := by
  classical
  obtain ⟨B', hB'sub, hmin⟩ := hMB.exists_isMinimalMarkovBasis_subset
  have hB'fin : B'.Finite := hBfin.subset hB'sub
  let F' : Finset (Sym2 (ι →₀ ℕ)) := hB'fin.toFinset
  let S : (κ → ℤ) → Finset (Sym2 (ι →₀ ℕ)) := fun t ↦ F'.filter fun b ↦ HasPairDeg A b t
  have hS_card : ∀ t ∈ generatingFiberFinset hA,
      (S t).card = Fintype.card (FiberComp hA t) - 1 := by
    intro t ht
    have ht_semi : t ∈ affineSemigroup A := ((mem_generatingFiberFinset_iff hA).mp ht).1
    have hset : (S t : Set (Sym2 (ι →₀ ℕ))) = {b ∈ B' | HasPairDeg A b t} := by
      ext b
      simp [S, F']
    rw [← Set.ncard_coe_finset, hset, ncard_minimalMarkovBasis_degSlice hA hmin t,
      ite_eq_left_iff.mpr fun h ↦ (h ht_semi).elim]
  have hdisj : (generatingFiberFinset hA : Set (κ → ℤ)).PairwiseDisjoint S := by
    intro t₁ _ t₂ _ hne
    change Disjoint (S t₁) (S t₂)
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    simp only [S, Finset.mem_filter] at hb₁ hb₂
    exact hne (hb₁.2.unique hb₂.2)
  have hsub_F' : (generatingFiberFinset hA).biUnion S ⊆ F' := by
    intro b hb
    obtain ⟨_, _, hbt⟩ := Finset.mem_biUnion.mp hb
    exact (Finset.mem_filter.mp hbt).1
  have hsum_le :
      (∑ t ∈ generatingFiberFinset hA, (Fintype.card (FiberComp hA t) - 1)) ≤ B'.ncard := by
    calc ∑ t ∈ generatingFiberFinset hA, (Fintype.card (FiberComp hA t) - 1)
        = ∑ t ∈ generatingFiberFinset hA, (S t).card :=
          (Finset.sum_congr rfl fun t ht ↦ hS_card t ht).symm
      _ = ((generatingFiberFinset hA).biUnion S).card := (Finset.card_biUnion hdisj).symm
      _ ≤ F'.card := Finset.card_le_card hsub_F'
      _ = B'.ncard := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hBB' : B' = B := Set.eq_of_subset_of_ncard_le hB'sub (hle.trans hsum_le) hBfin
  rwa [hBB'] at hmin

lemma image_moveToPair_ncard_le {ι : Type*} [Fintype ι] (M : Finset (ι → ℤ)) :
    (moveToPair '' (M : Set (ι → ℤ))).ncard ≤ M.card := by
  classical
  have hcoe : (moveToPair '' (M : Set (ι → ℤ))) = ((M.image moveToPair : Finset _) : Set _) := by
    rw [Finset.coe_image]
  rw [hcoe, Set.ncard_coe_finset]
  exact Finset.card_image_le

lemma prod_map_constFin1Emb {L : List ℤ} (hnodup : L.Nodup) (f : (Fin 1 → ℤ) → ℕ) :
    ∏ t ∈ L.toFinset.map constFin1Emb, f t = (L.map fun d ↦ f (fun _ ↦ d)).prod := by
  rw [Finset.prod_map, List.prod_toFinset _ hnodup]
  rfl

lemma sum_map_constFin1Emb {L : List ℤ} (hnodup : L.Nodup) (f : (Fin 1 → ℤ) → ℕ) :
    ∑ t ∈ L.toFinset.map constFin1Emb, f t = (L.map fun d ↦ f (fun _ ↦ d)).sum := by
  rw [Finset.sum_map, List.sum_toFinset _ hnodup]
  rfl

/-- Certified decomposition of `fiberFinset hA t` into `m` connected-component finsets. -/
structure FiberPartition {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    (hA : IsConfigMatrix A) (t : κ → ℤ) (m : ℕ) where
  /-- Indexed family of candidate connected-component vertex finsets. -/
  parts : Fin m → Finset (ι →₀ ℕ)
  /-- Every element of `fiberFinset hA t` belongs to at least one `parts i`, and conversely. -/
  hcover : ∀ u : ι →₀ ℕ, u ∈ fiberFinset hA t ↔ ∃ i : Fin m, u ∈ parts i
  /-- Each candidate component finset `parts i` is nonempty. -/
  hnonempty : ∀ i : Fin m, (parts i).Nonempty
  /-- Every pair of vertices in the same `parts i` is reachable in `fiberGraph A t`. -/
  hconn : ∀ i : Fin m, ∀ u ∈ parts i, ∀ v ∈ parts i,
    ∀ (hu : u ∈ fiberSet A t) (hv : v ∈ fiberSet A t),
      (fiberGraph A t).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  /-- Vertices in distinct `parts i` and `parts j` are distinct and have disjoint supports. -/
  hsep : ∀ i j : Fin m, i ≠ j → ∀ u ∈ parts i, ∀ v ∈ parts j,
    u ≠ v ∧ Disjoint u.support v.support

lemma FiberPartition.mem_fiberSet {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    {hA : IsConfigMatrix A} {t : κ → ℤ} {m : ℕ} (P : FiberPartition hA t m) {i : Fin m}
    {u : ι →₀ ℕ} (hu : u ∈ P.parts i) : u ∈ fiberSet A t :=
  mem_fiberSet_iff.mpr ((mem_fiberFinset_iff hA).mp ((P.hcover u).mpr ⟨i, hu⟩))

lemma FiberPartition.walk_same_part {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    {hA : IsConfigMatrix A} {t : κ → ℤ} {m : ℕ} (P : FiberPartition hA t m) {i : Fin m}
    {x y : fiberSet A t} (hx : x.1 ∈ P.parts i) (W : (fiberGraph A t).Walk x y) :
    y.1 ∈ P.parts i := by
  induction W with
  | nil => exact hx
  | @cons a b _ hadj _ ih =>
    apply ih
    obtain ⟨j, hj⟩ := (P.hcover b.1).mp ((mem_fiberFinset_iff hA).mpr (mem_fiberSet_iff.mp b.2))
    by_cases hij : i = j
    · subst hij; exact hj
    · obtain ⟨_, k, hak, hbk⟩ := fiberGraph_adj.mp hadj
      exact (Finset.disjoint_left.mp (P.hsep i j hij a.1 hx b.1 hj).2
        (Finsupp.mem_support_iff.mpr hak.ne') (Finsupp.mem_support_iff.mpr hbk.ne')).elim

/-- Bijection `Fin m ≃ FiberComp hA t` induced by a certified `FiberPartition hA t m`. -/
noncomputable def FiberPartition.compEquiv {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    {hA : IsConfigMatrix A} {t : κ → ℤ} {m : ℕ} (P : FiberPartition hA t m) :
    Fin m ≃ FiberComp hA t := by
  refine Equiv.ofBijective (fun i ↦
    ⟨(fiberGraph A t).connectedComponentMk
      ⟨(P.hnonempty i).choose, P.mem_fiberSet (P.hnonempty i).choose_spec⟩,
      mem_componentFinset hA t _⟩) ⟨fun i j hij ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨W⟩ := SimpleGraph.ConnectedComponent.exact (Subtype.ext_iff.mp hij)
    have hv_in_i := P.walk_same_part (P.hnonempty i).choose_spec W
    by_contra hne
    exact (P.hsep i j hne _ hv_in_i _ (P.hnonempty j).choose_spec).1 rfl
  · obtain ⟨u, hu⟩ := nonempty_componentVertFinset hA t c.1
    obtain ⟨hu_f, huc⟩ := (mem_componentVertFinset_iff hA t c.1 u).mp hu
    obtain ⟨i, hi⟩ := (P.hcover u).mp ((mem_fiberFinset_iff hA).mpr (mem_fiberSet_iff.mp hu_f))
    refine ⟨i, Subtype.ext ((SimpleGraph.ConnectedComponent.sound ?_).trans huc)⟩
    exact P.hconn i _ (P.hnonempty i).choose_spec u hi
      (P.mem_fiberSet (P.hnonempty i).choose_spec) hu_f

lemma FiberPartition.componentVertFinset_eq {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    {hA : IsConfigMatrix A} {t : κ → ℤ} {m : ℕ} (P : FiberPartition hA t m) (i : Fin m) :
    componentVertFinset hA t (P.compEquiv i).1 = P.parts i := by
  ext u
  rw [mem_componentVertFinset_iff]
  have hchoose_eq : (P.compEquiv i).1 =
      (fiberGraph A t).connectedComponentMk
        ⟨(P.hnonempty i).choose, P.mem_fiberSet (P.hnonempty i).choose_spec⟩ := rfl
  rw [hchoose_eq]
  refine ⟨fun ⟨_, hcc⟩ ↦ ?_, fun hu ↦ ⟨P.mem_fiberSet hu, SimpleGraph.ConnectedComponent.sound ?_⟩⟩
  · obtain ⟨W⟩ := SimpleGraph.ConnectedComponent.exact hcc.symm
    exact P.walk_same_part (P.hnonempty i).choose_spec W
  · exact P.hconn i u hu _ (P.hnonempty i).choose_spec (P.mem_fiberSet hu)
      (P.mem_fiberSet (P.hnonempty i).choose_spec)

lemma FiberPartition.card_fiberComp {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    {hA : IsConfigMatrix A} {t : κ → ℤ} {m : ℕ} (P : FiberPartition hA t m) :
    Fintype.card (FiberComp hA t) = m := by
  rw [← Fintype.card_congr P.compEquiv, Fintype.card_fin]

lemma FiberPartition.mem_generatingFiberFinset {κ ι : Type*} [Fintype ι]
    {A : Matrix κ ι ℤ} {hA : IsConfigMatrix A} {t : κ → ℤ} {m : ℕ}
    (P : FiberPartition hA t m) (hm : 2 ≤ m) :
    t ∈ generatingFiberFinset hA := by
  let i₀ : Fin m := ⟨0, by omega⟩
  have ht_semi : t ∈ affineSemigroup A :=
    nonempty_fiberSet_iff.mp ⟨(P.hnonempty i₀).choose, P.mem_fiberSet (P.hnonempty i₀).choose_spec⟩
  have ht_gen : t ∈ generatingFibers ℤ A :=
    (mem_generatingFibers_iff_two_le_card_fiberComp hA).mpr ⟨ht_semi, P.card_fiberComp ▸ hm⟩
  rwa [← coe_generatingFiberFinset_eq_generatingFibers (k := ℤ) hA, Finset.mem_coe] at ht_gen

lemma FiberPartition.card_fiberFinset {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    {hA : IsConfigMatrix A} {t : κ → ℤ} {m : ℕ} (P : FiberPartition hA t m) :
    (fiberFinset hA t).card = ∑ i : Fin m, (P.parts i).card := by
  rw [← sum_card_componentVertFinset_eq_card_fiberFinset hA t,
    ← Finset.sum_coe_sort (componentFinset hA t) fun C ↦ (componentVertFinset hA t C).card]
  exact (Fintype.sum_equiv P.compEquiv (fun i ↦ (P.parts i).card)
    (fun c ↦ (componentVertFinset hA t c.1).card)
    fun i ↦ (congrArg Finset.card (P.componentVertFinset_eq i)).symm).symm

lemma FiberPartition.fiberMarkovFactor_eq {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    {hA : IsConfigMatrix A} {t : κ → ℤ} {m : ℕ} (P : FiberPartition hA t m) :
    fiberMarkovFactor hA t =
      (∑ i : Fin m, (P.parts i).card) ^ (m - 2) * ∏ i : Fin m, (P.parts i).card := by
  refine fiberMarkovFactor_eq_of_partition hA P.compEquiv.symm (fun i ↦ (P.parts i).card)
    fun c ↦ ?_
  have hc := P.componentVertFinset_eq (P.compEquiv.symm c)
  rw [Equiv.apply_symm_apply] at hc
  exact congrArg Finset.card hc

lemma FiberPartition.universalSlice_eq {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    {hA : IsConfigMatrix A} {t : κ → ℤ} {m : ℕ} (P : FiberPartition hA t m) :
    ((fiberFinset hA t).card ^ 2 -
        ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card ^ 2) / 2 =
      ((∑ i : Fin m, (P.parts i).card) ^ 2 - ∑ i : Fin m, (P.parts i).card ^ 2) / 2 := by
  rw [P.card_fiberFinset]
  have hsq : ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card ^ 2 =
      ∑ i : Fin m, (P.parts i).card ^ 2 :=
    (Fintype.sum_equiv P.compEquiv (fun i ↦ (P.parts i).card ^ 2)
      (fun c ↦ (componentVertFinset hA t c.1).card ^ 2)
      fun i ↦ by rw [P.componentVertFinset_eq]).symm
  rw [hsq]

/-- Case A constructor: discrete fiber graph on `m` pairwise support-disjoint nonzero vertices. -/
@[expose] noncomputable def fiberPartitionDiscrete {n m : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    (hA : IsConfigMatrix A) {t : Fin 1 → ℤ} (ht0 : t 0 ≠ 0) (v : Fin m → (Fin n → ℕ))
    (hcover : ∀ u : Fin n →₀ ℕ, u ∈ fiberFinset hA t ↔ ∃ i : Fin m, u = expEmb (v i))
    (hdisj : ∀ i j : Fin m, i ≠ j → ∀ k : Fin n, v i k = 0 ∨ v j k = 0) :
    FiberPartition hA t m where
  parts i := {expEmb (v i)}
  hcover u := by simp_rw [Finset.mem_singleton]; exact hcover u
  hnonempty i := Finset.singleton_nonempty _
  hconn i u hu w hw _ _ := by
    rw [Finset.mem_singleton] at hu hw; subst hu hw; exact .rfl
  hsep i j hij u hu w hw := by
    rw [Finset.mem_singleton] at hu hw; subst hu hw
    have hd : Disjoint (expEmb (v i)).support (expEmb (v j)).support := by
      rw [Finset.disjoint_left]
      intro k hki hkj
      rw [Finsupp.mem_support_iff, expEmb_apply] at hki hkj
      exact (hdisj i j hij k).elim hki hkj
    refine ⟨fun heq ↦ ?_, hd⟩
    rw [heq] at hd
    have hv0 : expEmb (v j) = 0 := Finsupp.support_eq_empty.mp (disjoint_self.mp hd)
    have hmem : expEmb (v j) ∈ fiberFinset hA t := (hcover _).mpr ⟨j, rfl⟩
    rw [mem_fiberFinset_iff, hv0, configMul_zero] at hmem
    exact ht0 (congr_fun hmem.symm 0)

@[simp]
lemma fiberPartitionDiscrete_parts {n m : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    (hA : IsConfigMatrix A) {t : Fin 1 → ℤ} (ht0 : t 0 ≠ 0) (v : Fin m → (Fin n → ℕ))
    (hcover : ∀ u : Fin n →₀ ℕ, u ∈ fiberFinset hA t ↔ ∃ i : Fin m, u = expEmb (v i))
    (hdisj : ∀ i j : Fin m, i ≠ j → ∀ k : Fin n, v i k = 0 ∨ v j k = 0) (i : Fin m) :
    (fiberPartitionDiscrete hA ht0 v hcover hdisj).parts i = {expEmb (v i)} := by
  rfl

/-- Case B constructor: 2-component fiber where each component has a shared positive coordinate
and the two components have disjoint supports. -/
@[expose] noncomputable def fiberPartitionTwoParts {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    (hA : IsConfigMatrix A) {t : Fin 1 → ℤ} (ht0 : t 0 ≠ 0)
    (S₀ S₁ : Finset (Fin n → ℕ)) (hS₀ : S₀.Nonempty) (hS₁ : S₁.Nonempty)
    (j₀ j₁ : Fin n) (hpos₀ : ∀ v ∈ S₀, 0 < v j₀) (hpos₁ : ∀ v ∈ S₁, 0 < v j₁)
    (hdisj : ∀ v₀ ∈ S₀, ∀ v₁ ∈ S₁, ∀ k : Fin n, v₀ k = 0 ∨ v₁ k = 0)
    (hcover : ∀ u : Fin n →₀ ℕ,
      u ∈ fiberFinset hA t ↔ (⇑u : Fin n → ℕ) ∈ S₀ ∨ (⇑u : Fin n → ℕ) ∈ S₁) :
    FiberPartition hA t 2 where
  parts := ![S₀.map expEmb, S₁.map expEmb]
  hcover u := by
    rw [hcover u]
    constructor
    · rintro (h0 | h1)
      · exact ⟨0, mem_map_expEmb_iff.mpr h0⟩
      · exact ⟨1, mem_map_expEmb_iff.mpr h1⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (mem_map_expEmb_iff.mp hi)
      · exact Or.inr (mem_map_expEmb_iff.mp hi)
  hnonempty i := by fin_cases i; exacts [hS₀.map, hS₁.map]
  hconn i u hu v hv hu' hv' := by
    fin_cases i
    · change u ∈ S₀.map expEmb at hu; change v ∈ S₀.map expEmb at hv
      rw [mem_map_expEmb_iff] at hu hv
      by_cases heq : (⟨u, hu'⟩ : fiberSet A t) = ⟨v, hv'⟩
      · rw [heq]
      · exact SimpleGraph.Adj.reachable (fiberGraph_adj.mpr ⟨heq, j₀, hpos₀ _ hu, hpos₀ _ hv⟩)
    · change u ∈ S₁.map expEmb at hu; change v ∈ S₁.map expEmb at hv
      rw [mem_map_expEmb_iff] at hu hv
      by_cases heq : (⟨u, hu'⟩ : fiberSet A t) = ⟨v, hv'⟩
      · rw [heq]
      · exact SimpleGraph.Adj.reachable (fiberGraph_adj.mpr ⟨heq, j₁, hpos₁ _ hu, hpos₁ _ hv⟩)
  hsep i j hij u hu v hv := by
    have hsupp_disj : ∀ a b : Fin n →₀ ℕ, (∀ k : Fin n, a k = 0 ∨ b k = 0) →
        a ∈ fiberFinset hA t → a ≠ b ∧ Disjoint a.support b.support := by
      intro a b hab haf
      have hd : Disjoint a.support b.support := by
        rw [Finset.disjoint_left]
        intro k hka hkb
        exact (hab k).elim (Finsupp.mem_support_iff.mp hka) (Finsupp.mem_support_iff.mp hkb)
      refine ⟨fun heq ↦ ?_, hd⟩
      subst heq
      have ha0 : a = 0 := Finsupp.support_eq_empty.mp (disjoint_self.mp hd)
      rw [mem_fiberFinset_iff, ha0, configMul_zero] at haf
      exact ht0 (congr_fun haf.symm 0)
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change u ∈ S₀.map expEmb at hu; change v ∈ S₁.map expEmb at hv
      rw [mem_map_expEmb_iff] at hu hv
      exact hsupp_disj u v (hdisj _ hu _ hv) ((hcover u).mpr (Or.inl hu))
    · change u ∈ S₁.map expEmb at hu; change v ∈ S₀.map expEmb at hv
      rw [mem_map_expEmb_iff] at hu hv
      exact hsupp_disj u v (fun k ↦ (hdisj _ hv _ hu k).symm) ((hcover u).mpr (Or.inr hu))
    · exact (hij rfl).elim

@[simp]
lemma fiberPartitionTwoParts_parts_zero {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    (hA : IsConfigMatrix A) {t : Fin 1 → ℤ} (ht0 : t 0 ≠ 0)
    (S₀ S₁ : Finset (Fin n → ℕ)) (hS₀ : S₀.Nonempty) (hS₁ : S₁.Nonempty)
    (j₀ j₁ : Fin n) (hpos₀ : ∀ v ∈ S₀, 0 < v j₀) (hpos₁ : ∀ v ∈ S₁, 0 < v j₁)
    (hdisj : ∀ v₀ ∈ S₀, ∀ v₁ ∈ S₁, ∀ k : Fin n, v₀ k = 0 ∨ v₁ k = 0)
    (hcover : ∀ u : Fin n →₀ ℕ,
      u ∈ fiberFinset hA t ↔ (⇑u : Fin n → ℕ) ∈ S₀ ∨ (⇑u : Fin n → ℕ) ∈ S₁) :
    (fiberPartitionTwoParts hA ht0 S₀ S₁ hS₀ hS₁ j₀ j₁ hpos₀ hpos₁ hdisj hcover).parts 0 =
      S₀.map expEmb := by
  rfl

@[simp]
lemma fiberPartitionTwoParts_parts_one {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    (hA : IsConfigMatrix A) {t : Fin 1 → ℤ} (ht0 : t 0 ≠ 0)
    (S₀ S₁ : Finset (Fin n → ℕ)) (hS₀ : S₀.Nonempty) (hS₁ : S₁.Nonempty)
    (j₀ j₁ : Fin n) (hpos₀ : ∀ v ∈ S₀, 0 < v j₀) (hpos₁ : ∀ v ∈ S₁, 0 < v j₁)
    (hdisj : ∀ v₀ ∈ S₀, ∀ v₁ ∈ S₁, ∀ k : Fin n, v₀ k = 0 ∨ v₁ k = 0)
    (hcover : ∀ u : Fin n →₀ ℕ,
      u ∈ fiberFinset hA t ↔ (⇑u : Fin n → ℕ) ∈ S₀ ∨ (⇑u : Fin n → ℕ) ∈ S₁) :
    (fiberPartitionTwoParts hA ht0 S₀ S₁ hS₀ hS₁ j₀ j₁ hpos₀ hpos₁ hdisj hcover).parts 1 =
      S₁.map expEmb := by
  rfl

lemma indispensable_fiber_pair_iff {κ ι : Type*} [Fintype ι] [DecidableEq (ι →₀ ℕ)]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {t : κ → ℤ} {z : ι → ℤ} (hz_ne : z ≠ 0)
    (hf : fiberFinset hA t = {posPart z, negPart z}) (b : Sym2 (ι →₀ ℕ)) :
    ((fiberFinset hA t).card = 2 ∧
        ∃ u ∈ fiberFinset hA t, ∃ v ∈ fiberFinset hA t, u ≠ v ∧ b = s(u, v)) ↔
      b = moveToPair z := by
  have hpn_ne : posPart z ≠ negPart z := fun heq ↦ hz_ne (by
    rw [← vecDiff_posPart_negPart z, heq, vecDiff_self])
  rw [hf, moveToPair_def]
  constructor
  · rintro ⟨_, u, hu, v, hv, huv, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (huv rfl).elim
  · rintro rfl
    exact ⟨by rw [Finset.card_pair hpn_ne], posPart z, by simp, negPart z, by simp, hpn_ne, rfl⟩

lemma fiberReach_posPart_negPart_of_mem {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    {M : Set (ι → ℤ)} (hM : M ⊆ intKer A) {z : ι → ℤ} (hz : z ∈ M) :
    FiberReach A M (posPart z) (negPart z) :=
  fiberReach_of_vecDiff_mem hM (Or.inl (by rw [vecDiff_posPart_negPart]; exact hz))

lemma fiberReach_add_right {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}
    {M : Set (ι → ℤ)} {u v : ι →₀ ℕ} (h : FiberReach A M u v) (w : ι →₀ ℕ) :
    FiberReach A M (u + w) (v + w) := by
  obtain ⟨t, hu, hv, hr⟩ := h
  have huw : u + w ∈ fiberSet A (t + configMul A w) := by
    rw [mem_fiberSet_iff, configMul_add, mem_fiberSet_iff.mp hu]
  have hvw : v + w ∈ fiberSet A (t + configMul A w) := by
    rw [mem_fiberSet_iff, configMul_add, mem_fiberSet_iff.mp hv]
  refine ⟨t + configMul A w, huw, hvw, ?_⟩
  let φ : moveGraph A M t →g moveGraph A M (t + configMul A w) :=
    { toFun := fun x ↦ ⟨x.1 + w, by
        rw [mem_fiberSet_iff, configMul_add, mem_fiberSet_iff.mp x.2]⟩
      map_rel' := by
        intro x y hadj
        obtain ⟨hne, hdiff⟩ := moveGraph_adj.mp hadj
        refine moveGraph_adj.mpr
          ⟨fun heq ↦ hne (Subtype.ext (add_right_cancel (Subtype.ext_iff.mp heq))), ?_⟩
        have hvd : ∀ a b : ι →₀ ℕ, vecDiff (a + w) (b + w) = vecDiff a b := fun a b ↦ by
          ext j; simp only [vecDiff_apply, Finsupp.coe_add, Pi.add_apply, Nat.cast_add]; ring
        rwa [hvd, hvd] }
  exact hr.map φ

lemma moveGraph_connected_of_forall_posPart_negPart {κ ι : Type*} [Fintype ι]
    {A : Matrix κ ι ℤ} {M₁ M₂ : Set (ι → ℤ)}
    (hconn : ∀ t ∈ affineSemigroup A, (moveGraph A M₁ t).Connected)
    (hgen : ∀ z ∈ M₁, FiberReach A M₂ (posPart z) (negPart z)) :
    ∀ t ∈ affineSemigroup A, (moveGraph A M₂ t).Connected := by
  intro t ht
  have _ : Nonempty (fiberSet A t) := (nonempty_fiberSet_iff.mpr ht).to_subtype
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨W⟩ := (hconn t ht) x y
  have hwalk : ∀ (a b : fiberSet A t), (moveGraph A M₁ t).Walk a b →
      FiberReach A M₂ a.1 b.1 := by
    intro a b W'
    induction W' with
    | nil => exact .refl _
    | @cons p q _ hadj _ ih =>
      have hpq : FiberReach A M₂ p.1 q.1 := by
        obtain ⟨_, hpq_m | hqp_m⟩ := moveGraph_adj.mp hadj
        · obtain ⟨z, hz, hpqz⟩ : ∃ z ∈ M₁, vecDiff p.1 q.1 = z := ⟨_, hpq_m, rfl⟩
          obtain ⟨w, hpw, hqw⟩ := exists_add_of_vecDiff_eq.mp hpqz
          rw [hpw, hqw]; exact fiberReach_add_right (hgen z hz) w
        · obtain ⟨z, hz, hqpz⟩ : ∃ z ∈ M₁, vecDiff q.1 p.1 = z := ⟨_, hqp_m, rfl⟩
          obtain ⟨w, hqw, hpw⟩ := exists_add_of_vecDiff_eq.mp hqpz
          rw [hpw, hqw]; exact (fiberReach_add_right (hgen z hz) w).symm
      exact hpq.trans ih
  obtain ⟨t', hx', _, hr⟩ := hwalk x y W
  have htt' : t' = t := (mem_fiberSet_iff.mp hx').symm.trans (mem_fiberSet_iff.mp x.2)
  subst htt'
  exact hr

lemma oneRow_moves_spec {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ} {w : Fin n → ℤ}
    (hAw : ∀ j, A 0 j = w j) (M : Finset (Fin n → ℤ)) (c : ℕ)
    (h : (∀ z ∈ M, ∑ j : Fin n, w j * z j = 0 ∧ z ≠ 0) ∧ M.card = c) :
    (M : Set (Fin n → ℤ)) ⊆ intKer A ∧ (0 : Fin n → ℤ) ∉ (M : Set (Fin n → ℤ)) ∧ M.card = c :=
  ⟨fun z hz ↦ (SetLike.mem_coe.mpr ((mem_intKer_oneRow_iff hAw).mpr (h.1 z hz).1)),
    fun h0 ↦ (h.1 0 h0).2 rfl, h.2⟩

lemma image_moveDeg_oneRow_eq {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    {w : Fin n → ℤ} (hAw : ∀ j, A 0 j = w j) (M : Finset (Fin n → ℤ)) :
    M.image (moveDeg A) =
      (M.image fun z ↦ ∑ j : Fin n, w j * ((z j).toNat : ℤ)).map constFin1Emb := by
  ext t
  simp [Finset.mem_image, Finset.mem_map, moveDeg_oneRow_eq hAw, fin1_fun_eq_iff]

lemma vec4_eq_iff {f : Fin 4 → ℕ} {a b c d : ℕ} :
    f = ![a, b, c, d] ↔ f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl⟩, fun ⟨h0, h1, h2, h3⟩ ↦ ?_⟩
  ext j; fin_cases j <;> simp [h0, h1, h2, h3]

lemma vec6_eq_iff {f : Fin 6 → ℕ} {a b c d e g : ℕ} :
    f = ![a, b, c, d, e, g] ↔ f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d ∧ f 4 = e ∧ f 5 = g := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun ⟨h0, h1, h2, h3, h4, h5⟩ ↦ ?_⟩
  ext j; fin_cases j <;> simp [h0, h1, h2, h3, h4, h5]

/-- Two-element discrete `FiberPartition` constructor for a one-row configuration matrix. -/
@[expose] noncomputable def mkDiscrete2 {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    (hA : IsConfigMatrix A) {d : ℤ} (hd : d ≠ 0) (v₀ v₁ : Fin n → ℕ)
    (hdisj : ∀ k : Fin n, v₀ k = 0 ∨ v₁ k = 0)
    (hcov : ∀ u : Fin n →₀ ℕ,
      u ∈ fiberFinset hA (fun _ ↦ d) ↔ (⇑u : Fin n → ℕ) = v₀ ∨ (⇑u : Fin n → ℕ) = v₁) :
    FiberPartition hA (fun _ ↦ d) 2 :=
  fiberPartitionDiscrete hA hd ![v₀, v₁]
    (fun u ↦ by
      rw [hcov u]
      have heq : ∀ w : Fin n → ℕ, (⇑u : Fin n → ℕ) = w ↔ u = expEmb w := fun w ↦
        ⟨fun h ↦ by ext j; exact congr_fun h j, fun h ↦ by ext j; exact congrArg (· j) h⟩
      rw [heq, heq]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩),
        fun ⟨i, hi⟩ ↦ by fin_cases i; exacts [Or.inl hi, Or.inr hi]⟩)
    (fun i j hij k ↦ by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hdisj k
      · exact (hdisj k).symm
      · exact (hij rfl).elim)

lemma FiberPartition.eval_discrete2 {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    {hA : IsConfigMatrix A} {t : Fin 1 → ℤ} (P : FiberPartition hA t 2)
    (hc : (P.parts 0).card = 1 ∧ (P.parts 1).card = 1) :
    Fintype.card (FiberComp hA t) = 2 ∧
      (fiberFinset hA t).card = 2 ∧
      fiberMarkovFactor hA t = 1 ∧
      ((fiberFinset hA t).card ^ 2 -
          ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card ^ 2) / 2 = 1 := by
  refine ⟨P.card_fiberComp, ?_, ?_, ?_⟩
  · rw [P.card_fiberFinset, Fin.sum_univ_two, hc.1, hc.2]
  · rw [P.fiberMarkovFactor_eq, Fin.sum_univ_two, Fin.prod_univ_two, hc.1, hc.2]
    norm_num
  · rw [P.universalSlice_eq, Fin.sum_univ_two, Fin.sum_univ_two, hc.1, hc.2]
    norm_num

lemma mkDiscrete2_eval {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    (hA : IsConfigMatrix A) {d : ℤ} (hd : d ≠ 0) (v₀ v₁ : Fin n → ℕ)
    (hdisj : ∀ k : Fin n, v₀ k = 0 ∨ v₁ k = 0)
    (hcov : ∀ u : Fin n →₀ ℕ,
      u ∈ fiberFinset hA (fun _ ↦ d) ↔ (⇑u : Fin n → ℕ) = v₀ ∨ (⇑u : Fin n → ℕ) = v₁) :
    let P := mkDiscrete2 hA hd v₀ v₁ hdisj hcov
    Fintype.card (FiberComp hA (fun _ ↦ d)) = 2 ∧
      (fiberFinset hA (fun _ ↦ d)).card = 2 ∧
      fiberMarkovFactor hA (fun _ ↦ d) = 1 ∧
      ((fiberFinset hA (fun _ ↦ d)).card ^ 2 -
          ∑ c : FiberComp hA (fun _ ↦ d),
            (componentVertFinset hA (fun _ ↦ d) c.1).card ^ 2) / 2 = 1 ∧
      P.parts 0 = {expEmb v₀} := by
  refine ⟨(mkDiscrete2 hA hd v₀ v₁ hdisj hcov).eval_discrete2 ⟨rfl, rfl⟩ |>.1,
    (mkDiscrete2 hA hd v₀ v₁ hdisj hcov).eval_discrete2 ⟨rfl, rfl⟩ |>.2.1,
    (mkDiscrete2 hA hd v₀ v₁ hdisj hcov).eval_discrete2 ⟨rfl, rfl⟩ |>.2.2.1,
    (mkDiscrete2 hA hd v₀ v₁ hdisj hcov).eval_discrete2 ⟨rfl, rfl⟩ |>.2.2.2, rfl⟩

lemma mkDiscrete2_indisp_iff {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    (hA : IsConfigMatrix A) {d : ℤ} {z : Fin n → ℤ} (hz_ne : z ≠ 0)
    (hcover : ∀ u : Fin n →₀ ℕ, u ∈ fiberFinset hA (fun _ ↦ d) ↔
      (⇑u : Fin n → ℕ) = (fun j ↦ (z j).toNat) ∨ (⇑u : Fin n → ℕ) = (fun j ↦ (-z j).toNat))
    (b : Sym2 (Fin n →₀ ℕ)) :
    ((fiberFinset hA (fun _ ↦ d)).card = 2 ∧
      ∃ u ∈ fiberFinset hA (fun _ ↦ d), ∃ v ∈ fiberFinset hA (fun _ ↦ d),
        u ≠ v ∧ b = s(u, v)) ↔ b = moveToPair z := by
  classical
  refine indispensable_fiber_pair_iff hA hz_ne ?_ b
  ext u
  rw [hcover u, Finset.mem_insert, Finset.mem_singleton, posPart_def, negPart_def]
  exact ⟨fun h ↦ h.imp (fun h0 ↦ by ext j; exact congr_fun h0 j)
      (fun h1 ↦ by ext j; exact congr_fun h1 j),
    fun h ↦ h.imp (fun h0 ↦ by ext j; exact congrArg (· j) h0)
      (fun h1 ↦ by ext j; exact congrArg (· j) h1)⟩

/-- Three-element discrete `FiberPartition` constructor for a one-row configuration matrix. -/
@[expose] noncomputable def mkDiscrete3 {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    (hA : IsConfigMatrix A) {d : ℤ} (hd : d ≠ 0) (v₀ v₁ v₂ : Fin n → ℕ)
    (hdisj : (∀ k, v₀ k = 0 ∨ v₁ k = 0) ∧ (∀ k, v₀ k = 0 ∨ v₂ k = 0) ∧
      (∀ k, v₁ k = 0 ∨ v₂ k = 0))
    (hcover : ∀ u : Fin n →₀ ℕ, u ∈ fiberFinset hA (fun _ ↦ d) ↔
      (⇑u : Fin n → ℕ) = v₀ ∨ (⇑u : Fin n → ℕ) = v₁ ∨ (⇑u : Fin n → ℕ) = v₂) :
    FiberPartition hA (fun _ ↦ d) 3 :=
  fiberPartitionDiscrete hA hd ![v₀, v₁, v₂]
    (fun u ↦ by
      rw [hcover u]
      have heq : ∀ w : Fin n → ℕ, (⇑u : Fin n → ℕ) = w ↔ u = expEmb w := fun w ↦
        ⟨fun h ↦ by ext j; exact congr_fun h j, fun h ↦ by ext j; exact congrArg (· j) h⟩
      rw [heq, heq, heq]
      refine ⟨?_, fun ⟨i, hi⟩ ↦ by
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr hi)⟩
      rintro (h0 | h1 | h2)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩)
    (fun i j hij k ↦ by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hdisj.1 k
      · exact hdisj.2.1 k
      · exact (hdisj.1 k).symm
      · exact (hij rfl).elim
      · exact hdisj.2.2 k
      · exact (hdisj.2.1 k).symm
      · exact (hdisj.2.2 k).symm
      · exact (hij rfl).elim)

lemma FiberPartition.eval_discrete3 {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    {hA : IsConfigMatrix A} {t : Fin 1 → ℤ} (P : FiberPartition hA t 3)
    (hc : (P.parts 0).card = 1 ∧ (P.parts 1).card = 1 ∧ (P.parts 2).card = 1) :
    Fintype.card (FiberComp hA t) = 3 ∧
      (fiberFinset hA t).card = 3 ∧
      fiberMarkovFactor hA t = 3 ∧
      ((fiberFinset hA t).card ^ 2 -
          ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card ^ 2) / 2 = 3 := by
  refine ⟨P.card_fiberComp, ?_, ?_, ?_⟩
  · rw [P.card_fiberFinset, Fin.sum_univ_three, hc.1, hc.2.1, hc.2.2]
  · rw [P.fiberMarkovFactor_eq, Fin.sum_univ_three, Fin.prod_univ_three, hc.1, hc.2.1, hc.2.2]
    norm_num
  · rw [P.universalSlice_eq, Fin.sum_univ_three, Fin.sum_univ_three, hc.1, hc.2.1, hc.2.2]
    norm_num

lemma mkDiscrete3_eval {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    (hA : IsConfigMatrix A) {d : ℤ} (hd : d ≠ 0) (v₀ v₁ v₂ : Fin n → ℕ)
    (hdisj : (∀ k, v₀ k = 0 ∨ v₁ k = 0) ∧ (∀ k, v₀ k = 0 ∨ v₂ k = 0) ∧
      (∀ k, v₁ k = 0 ∨ v₂ k = 0))
    (hcov : ∀ u : Fin n →₀ ℕ, u ∈ fiberFinset hA (fun _ ↦ d) ↔
      (⇑u : Fin n → ℕ) = v₀ ∨ (⇑u : Fin n → ℕ) = v₁ ∨ (⇑u : Fin n → ℕ) = v₂) :
    Fintype.card (FiberComp hA (fun _ ↦ d)) = 3 ∧
      (fiberFinset hA (fun _ ↦ d)).card = 3 ∧
      fiberMarkovFactor hA (fun _ ↦ d) = 3 ∧
      ((fiberFinset hA (fun _ ↦ d)).card ^ 2 -
          ∑ c : FiberComp hA (fun _ ↦ d),
            (componentVertFinset hA (fun _ ↦ d) c.1).card ^ 2) / 2 = 3 :=
  (mkDiscrete3 hA hd v₀ v₁ v₂ hdisj hcov).eval_discrete3 ⟨rfl, rfl, rfl⟩

lemma FiberPartition.eval_twoParts {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    {hA : IsConfigMatrix A} {t : Fin 1 → ℤ} (P : FiberPartition hA t 2) {c₀ c₁ : ℕ}
    (hc : (P.parts 0).card = c₀ ∧ (P.parts 1).card = c₁) :
    Fintype.card (FiberComp hA t) = 2 ∧
      (fiberFinset hA t).card = c₀ + c₁ ∧
      fiberMarkovFactor hA t = c₀ * c₁ ∧
      ((fiberFinset hA t).card ^ 2 -
          ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card ^ 2) / 2 = c₀ * c₁ := by
  refine ⟨P.card_fiberComp, ?_, ?_, ?_⟩
  · rw [P.card_fiberFinset, Fin.sum_univ_two, hc.1, hc.2]
  · rw [P.fiberMarkovFactor_eq, Fin.sum_univ_two, Fin.prod_univ_two, hc.1, hc.2, pow_zero, one_mul]
  · rw [P.universalSlice_eq, Fin.sum_univ_two, Fin.sum_univ_two, hc.1, hc.2]
    have hmul : (c₀ + c₁) ^ 2 = 2 * (c₀ * c₁) + (c₀ ^ 2 + c₁ ^ 2) := by ring
    rw [hmul, Nat.add_sub_cancel, Nat.mul_div_right _ (by decide)]

lemma fiberPartitionTwoParts_eval {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    (hA : IsConfigMatrix A) {t : Fin 1 → ℤ} (ht0 : t 0 ≠ 0)
    (S₀ S₁ : Finset (Fin n → ℕ)) (hS₀ : S₀.Nonempty) (hS₁ : S₁.Nonempty)
    (j₀ j₁ : Fin n) (hpos₀ : ∀ v ∈ S₀, 0 < v j₀) (hpos₁ : ∀ v ∈ S₁, 0 < v j₁)
    (hdisj : ∀ v₀ ∈ S₀, ∀ v₁ ∈ S₁, ∀ k : Fin n, v₀ k = 0 ∨ v₁ k = 0)
    (hcov : ∀ u : Fin n →₀ ℕ,
      u ∈ fiberFinset hA t ↔ (⇑u : Fin n → ℕ) ∈ S₀ ∨ (⇑u : Fin n → ℕ) ∈ S₁)
    {c₀ c₁ : ℕ} (hc₀ : S₀.card = c₀) (hc₁ : S₁.card = c₁) :
    Fintype.card (FiberComp hA t) = 2 ∧
      (fiberFinset hA t).card = c₀ + c₁ ∧
      fiberMarkovFactor hA t = c₀ * c₁ ∧
      ((fiberFinset hA t).card ^ 2 -
          ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card ^ 2) / 2 = c₀ * c₁ :=
  (fiberPartitionTwoParts hA ht0 S₀ S₁ hS₀ hS₁ j₀ j₁ hpos₀ hpos₁ hdisj hcov).eval_twoParts
    ⟨by rw [fiberPartitionTwoParts_parts_zero, Finset.card_map, hc₀],
     by rw [fiberPartitionTwoParts_parts_one, Finset.card_map, hc₁]⟩

lemma ncard_four_moveToPair {n : ℕ} (z₁ z₂ z₃ z₄ : Fin n → ℤ)
    (hne : (z₁ ≠ z₂ ∧ z₁ ≠ -z₂) ∧ (z₁ ≠ z₃ ∧ z₁ ≠ -z₃) ∧ (z₁ ≠ z₄ ∧ z₁ ≠ -z₄) ∧
      (z₂ ≠ z₃ ∧ z₂ ≠ -z₃) ∧ (z₂ ≠ z₄ ∧ z₂ ≠ -z₄) ∧ (z₃ ≠ z₄ ∧ z₃ ≠ -z₄)) :
    ({moveToPair z₁, moveToPair z₂, moveToPair z₃, moveToPair z₄} :
      Set (Sym2 (Fin n →₀ ℕ))).ncard = 4 := by
  have h1 : moveToPair z₁ ∉ ({moveToPair z₂, moveToPair z₃, moveToPair z₄} : Set _) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, moveToPair_eq_iff]; tauto
  have h2 : moveToPair z₂ ∉ ({moveToPair z₃, moveToPair z₄} : Set _) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, moveToPair_eq_iff]; tauto
  have h3 : moveToPair z₃ ∉ ({moveToPair z₄} : Set _) := by
    simp only [Set.mem_singleton_iff, moveToPair_eq_iff]; tauto
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
    Set.ncard_insert_of_notMem h3, Set.ncard_singleton]

lemma not_mem_image_moveToPair {n : ℕ} {z₀ : Fin n → ℤ} {M : Finset (Fin n → ℤ)}
    (h : ∀ z ∈ M, z ≠ z₀ ∧ z ≠ -z₀) :
    moveToPair z₀ ∉ moveToPair '' (M : Set (Fin n → ℤ)) := by
  rintro ⟨z, hz, heq⟩
  rw [moveToPair_eq_iff] at heq
  exact heq.elim (h z (Finset.mem_coe.mp hz)).1 (h z (Finset.mem_coe.mp hz)).2

end FiberPartition

end Papers.arxiv_2502_19031

end
