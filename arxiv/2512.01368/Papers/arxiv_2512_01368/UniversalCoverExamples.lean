module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Thomsen, "On the future cover of a
   sofic shift", arXiv:2512.01368, https://arxiv.org/abs/2512.01368v4. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01368.RegularityExamples
public import Papers.arxiv_2512_01368.UniversalCovers
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Concrete Future-Cover and Non-Factoring Examples (§3.1 & §3.2)

Concrete examples from §3.1–§3.2 of Klaus Thomsen, *On the future cover of a sofic shift*
(`arXiv:2512.01368`), under standard Lean axioms:

* **§3.1**: `exNonRegularFutureGraph`, its isomorphism with the future cover
  of `exNonRegularGraph.presentedShift`, and `not_equiv_exNonRegularGraph_exNonRegularFutureGraph`.
* **§3.1 & §3.2 (`\label{04-10-25}` / `L1157`)**: `evenZeroShiftGraph_isRegularGraph`,
  `evenFutureGraph_equiv_futureCover`, `evenZeroShift_strictly_fewer_vertices_than_futureCover`,
  and `evenFutureGraph_not_factor_through_evenZeroShift`.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01368

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

private theorem not_mem_vFS {V E A : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {G : LabeledGraph V E A} {v : V} {a : A} (h : ∀ e : E, G.src e = v → G.label e ≠ a)
    {w : ℕ → A} (hw : w 0 = a) : w ∉ G.vertexFollowerSet v := fun hm ↦ by
  obtain ⟨γ, _, hs, hl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hm
  exact h (γ 0) hs ((congrFun hl 0).trans hw)

private theorem mem_vFS_of_edgeShift {V E A : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {G : LabeledGraph V E A} {x : ℤ → E} (hx : x ∈ G.edgeShift) {v : V} (hv : G.src (x 0) = v)
    {w : ℕ → A} (hw : ∀ n : ℕ, G.label (x (n : ℤ)) = w n) : w ∈ G.vertexFollowerSet v :=
  LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨fun n ↦ x (n : ℤ),
    LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using LabeledGraph.mem_edgeShift_iff.mp hx (n : ℤ),
    hv, funext fun n ↦ by simpa [oneBlockCode_apply] using hw n⟩

private theorem mem_vFS_tgt_of_edgeShift {V E A : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {G : LabeledGraph V E A} {x : ℤ → E} (hx : x ∈ G.edgeShift) {v : V} (hv : G.tgt (x (-1)) = v)
    {w : ℕ → A} (hw : ∀ n : ℕ, G.label (x (n : ℤ)) = w n) : w ∈ G.vertexFollowerSet v :=
  mem_vFS_of_edgeShift hx ((by simpa using LabeledGraph.mem_edgeShift_iff.mp hx (-1) :
    G.tgt (x (-1)) = G.src (x 0)).symm.trans hv) hw

private theorem futureCover_card_and_equiv {V E A : Type*} [Finite V]
    [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ} (hrr : G.IsRightResolving)
    (hreg : IsRegularGraph G) (hsep : G.IsFollowerSeparated) (hpres : G.presentedShift = Y)
    (hsurj : ∀ y ∈ Y, ∃ v : V, rayFollowerSet (Y : Set (ℤ → A)) y = G.vertexFollowerSet v) :
    Nat.card (FutureCoverVertex (Y : Set (ℤ → A))) = Nat.card V ∧
      Nonempty (LabeledGraphEquiv G (futureCoverGraph (Y : Set (ℤ → A)))) := by
  let _ := finite_futureCoverVertex (hpres ▸ G.presentedShift_isSofic)
  let ψ : FutureCoverVertex (Y : Set (ℤ → A)) → V := fun D ↦
    Classical.choose (hsurj (Classical.choose D.2) (Classical.choose_spec D.2).1)
  have hψ_spec (D : FutureCoverVertex (Y : Set (ℤ → A))) : G.vertexFollowerSet (ψ D) = D.1 :=
    (Classical.choose_spec
      (hsurj (Classical.choose D.2) (Classical.choose_spec D.2).1)).symm.trans
      (Classical.choose_spec D.2).2
  have hcard : Nat.card V = Nat.card (FutureCoverVertex (Y : Set (ℤ → A))) :=
    le_antisymm (cor_02_10_25c_le hrr hreg hsep hpres)
      (Nat.card_le_card_of_injective ψ fun D₁ D₂ h ↦
        Subtype.ext <| by rw [← hψ_spec D₁, ← hψ_spec D₂, h])
  exact ⟨hcard.symm, cor_02_10_25c_eq hrr hreg hsep hpres hcard⟩

section ExNonRegularFuture

/-- Example `\label{03-10-25d}`: `3`-vertex, `8`-edge labeled graph over `Fin 4`
(`a = 0, b = 1, c = 2`; labels `0, 1, 2, 3` for `1, 2, 3, 4`) presenting the future cover of
`exNonRegularGraph.presentedShift`. -/
def exNonRegularFutureGraph : LabeledGraph (Fin 3) (Fin 8) (Fin 4) where
  src := fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 2
  tgt := fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 1
  label := fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 0 | 5 => 0 | 6 => 3 | 7 => 2
theorem exNonRegularFutureGraph_def : exNonRegularFutureGraph =
    ⟨fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 2,
     fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 1,
     fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 0 | 5 => 0 | 6 => 3 | 7 => 2⟩ := by rfl
@[simp, grind =] theorem exNonRegularFutureGraph_src (e : Fin 8) :
    exNonRegularFutureGraph.src e = match e with
      | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 2 := by rfl
@[simp, grind =] theorem exNonRegularFutureGraph_tgt (e : Fin 8) :
    exNonRegularFutureGraph.tgt e = match e with
      | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 1 := by rfl
@[simp, grind =] theorem exNonRegularFutureGraph_label (e : Fin 8) :
    exNonRegularFutureGraph.label e = match e with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 0 | 5 => 0 | 6 => 3 | 7 => 2 := by rfl

theorem exNonRegularFutureGraph_isEssential : exNonRegularFutureGraph.IsEssential :=
  LabeledGraph.isEssential_iff.mpr
    ⟨LabeledGraph.hasNoSinks_iff.mpr fun v ↦
       ⟨if v = 0 then 0 else if v = 1 then 4 else 5, by fin_cases v <;> rfl⟩,
     LabeledGraph.hasNoSources_iff.mpr fun v ↦
       ⟨if v = 0 then 0 else if v = 1 then 4 else 5, by fin_cases v <;> rfl⟩⟩

theorem exNonRegularFutureGraph_isRightResolving : exNonRegularFutureGraph.IsRightResolving :=
  LabeledGraph.isRightResolving_iff.mpr (by decide)

theorem exNonRegularFutureGraph_isFollowerSeparated :
    exNonRegularFutureGraph.IsFollowerSeparated := by
  let r01 : ℕ → Fin 4 := fun n ↦ if n = 0 then 1 else 0
  have hr01 : r01 ∈ exNonRegularFutureGraph.vertexFollowerSet 0 :=
    LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨fun n ↦ if n = 0 then 1 else 4,
      LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ by cases n <;> simp, rfl,
      funext fun n ↦ by cases n <;> simp [r01]⟩
  have hn12 : ∀ v : Fin 3, v ≠ 0 → r01 ∉ exNonRegularFutureGraph.vertexFollowerSet v :=
    fun v hv ↦ not_mem_vFS (a := 1) (by decide +revert) rfl
  have hn3 : (fun _ : ℕ ↦ (3 : Fin 4)) ∉ exNonRegularFutureGraph.vertexFollowerSet 1 :=
    not_mem_vFS (a := 3) (by decide) rfl
  rw [LabeledGraph.isFollowerSeparated_iff]; intro u v huv
  fin_cases u <;> fin_cases v <;> first
    | rfl | exact (hn12 _ (by decide) (huv ▸ hr01)).elim
    | exact (hn3 (huv ▸ LabeledGraph.mem_vertexFollowerSet_iff.mpr
        ⟨fun _ ↦ 6, LabeledGraph.mem_oneSidedShift_iff.mpr fun _ ↦ rfl, rfl, rfl⟩)).elim

private def exNonRegularInclHom :
    LabeledGraphHom exNonRegularGraph exNonRegularFutureGraph where
  vertMap := id
  edgeMap := fun | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7
  map_src e := by fin_cases e <;> simp
  map_tgt e := by fin_cases e <;> simp
  map_label e := by fin_cases e <;> simp

theorem exNonRegularFutureGraph_presentedShift_eq :
    exNonRegularFutureGraph.presentedShift = exNonRegularGraph.presentedShift := by
  refine le_antisymm ?_ exNonRegularInclHom.presentedShift_le
  intro y hy; obtain ⟨x, hx, rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hy
  by_cases h1 : ∃ k : ℤ, x k = 1
  · obtain ⟨k, hk⟩ := h1
    have hpre : ∀ n : ℕ, x (k - 1 - (n : ℤ)) = 0 := fun n ↦ by
      induction n with
      | zero =>
        have h := LabeledGraph.mem_edgeShift_iff.mp hx (k - 1)
        rw [show k - 1 + 1 = k by omega, hk] at h
        simp only [Nat.cast_zero, sub_zero]; revert h; generalize x (k - 1) = e; decide +revert
      | succ m ih =>
        have h := LabeledGraph.mem_edgeShift_iff.mp hx (k - 1 - ((m + 1 : ℕ) : ℤ))
        rw [show k - 1 - ((m + 1 : ℕ) : ℤ) + 1 = k - 1 - (m : ℤ) by omega, ih] at h
        revert h; generalize x (k - 1 - ((m + 1 : ℕ) : ℤ)) = e; decide +revert
    have hpost : ∀ n : ℕ, x (k + 1 + (n : ℤ)) = 4 := fun n ↦ by
      induction n with
      | zero =>
        have h := LabeledGraph.mem_edgeShift_iff.mp hx k; rw [hk] at h
        simp only [Nat.cast_zero, add_zero]; revert h; generalize x (k + 1) = e; decide +revert
      | succ m ih =>
        have h := LabeledGraph.mem_edgeShift_iff.mp hx (k + 1 + (m : ℤ))
        rw [ih, show k + 1 + (m : ℤ) + 1 = k + 1 + ((m + 1 : ℕ) : ℤ) by omega] at h
        revert h; generalize x (k + 1 + ((m + 1 : ℕ) : ℤ)) = e; decide +revert
    let x' : ℤ → Fin 6 := fun i ↦ if i < k then 0 else if i = k then 1 else 2
    refine LabeledGraph.mem_presentedShift_iff.mpr
      ⟨x', LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ by
        dsimp only [x']; split_ifs <;> first | (simp; done) | omega, funext fun i ↦ ?_⟩
    rw [oneBlockCode_apply, oneBlockCode_apply]
    rcases lt_trichotomy i k with hik | rfl | hik
    · have hxi : x i = 0 := by
        rw [show i = k - 1 - ((k - 1 - i).toNat : ℤ) by omega]; exact hpre _
      simp [x', hik, hxi]
    · simp [x', hk]
    · have hxi : x i = 4 := by
        rw [show i = k + 1 + ((i - k - 1).toNat : ℤ) by omega]; exact hpost _
      simp [x', show ¬ i < k by omega, hik.ne', hxi]
  · push Not at h1
    let g : Fin 8 → Fin 6 := fun
      | 0 => 3 | 1 => 3 | 2 => 5 | 3 => 4 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 5
    refine LabeledGraph.mem_presentedShift_iff.mpr
      ⟨fun i ↦ g (x i), LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have ha := LabeledGraph.mem_edgeShift_iff.mp hx i; have h1a := h1 i; have h1b := h1 (i + 1)
      revert ha h1a h1b; generalize x i = e₁; generalize x (i + 1) = e₂
      intro h ha hb; fin_cases e₁ <;> fin_cases e₂ <;> simp_all [g]
    · rw [oneBlockCode_apply, oneBlockCode_apply]
      have h1a := h1 i; revert h1a; generalize x i = e; intro h; fin_cases e <;> simp_all [g]

private theorem exNonRegularFutureGraph_vFS_subset_zero (v : Fin 3) :
    exNonRegularFutureGraph.vertexFollowerSet v ⊆ exNonRegularFutureGraph.vertexFollowerSet 0 := by
  intro w hw; obtain ⟨γ, hγ, hsrc, hlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hw
  fin_cases v
  · exact hw
  · have h4 : ∀ n : ℕ, γ n = 4 := fun n ↦ by
      induction n with
      | zero => revert hsrc; generalize γ 0 = e; decide +revert
      | succ m ih =>
        have h := LabeledGraph.mem_oneSidedShift_iff.mp hγ m; rw [ih] at h
        revert h; generalize γ (m + 1) = e; decide +revert
    exact LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨fun _ ↦ 0,
      LabeledGraph.mem_oneSidedShift_iff.mpr fun _ ↦ rfl, rfl,
      funext fun n ↦ by simpa [oneBlockCode_apply, h4 n] using congrFun hlbl n⟩
  · by_cases h5 : ∃ n : ℕ, γ n ≠ 5
    · let n₀ : ℕ := Nat.find h5; have hn₀ : γ n₀ ≠ 5 := Nat.find_spec h5
      have hpre : ∀ k < n₀, γ k = 5 := fun k hk ↦ not_not.mp (Nat.find_min h5 hk)
      have hsrc0 : exNonRegularFutureGraph.src (γ n₀) = 2 := by
        rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
        · rwa [h0]
        · have h := LabeledGraph.mem_oneSidedShift_iff.mp hγ (n₀ - 1)
          rw [hpre (n₀ - 1) (by omega), show n₀ - 1 + 1 = n₀ by omega] at h; exact h.symm
      have h67 : γ n₀ = 6 ∨ γ n₀ = 7 := by revert hsrc0 hn₀; generalize γ n₀ = e; decide +revert
      let e₀ : Fin 8 := if γ n₀ = 6 then 3 else 2
      have he₀ : exNonRegularFutureGraph.src e₀ = 0 ∧
          exNonRegularFutureGraph.tgt e₀ = exNonRegularFutureGraph.tgt (γ n₀) ∧
          exNonRegularFutureGraph.label e₀ = exNonRegularFutureGraph.label (γ n₀) := by
        rcases h67 with h | h <;> simp [e₀, h]
      let γ' : ℕ → Fin 8 := fun k ↦ if k < n₀ then 0 else if k = n₀ then e₀ else γ k
      refine LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨γ',
        LabeledGraph.mem_oneSidedShift_iff.mpr fun k ↦ ?_, ?_, funext fun k ↦ ?_⟩
      · dsimp only [γ']; split_ifs <;> first
          | omega | rfl | exact he₀.1.symm
          | (rw [show k = n₀ by omega]
             exact he₀.2.1.trans (LabeledGraph.mem_oneSidedShift_iff.mp hγ n₀))
          | exact LabeledGraph.mem_oneSidedShift_iff.mp hγ k
      · by_cases hn₀ : 0 < n₀
        · simp [γ', hn₀]
        · have h0 : n₀ = 0 := by omega
          simp only [γ', h0, lt_irrefl, ↓reduceIte, he₀.1]
      · rw [← congrFun hlbl k, oneBlockCode_apply, oneBlockCode_apply]; dsimp only [γ']; split_ifs
        · simp [hpre k (by omega)]
        · rw [show k = n₀ by omega]; exact he₀.2.2
        · rfl
    · push Not at h5
      exact LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨fun _ ↦ 0,
        LabeledGraph.mem_oneSidedShift_iff.mpr fun _ ↦ rfl, rfl,
        funext fun n ↦ by simpa [oneBlockCode_apply, h5 n] using congrFun hlbl n⟩

theorem exNonRegularFutureGraph_isRegularGraph : IsRegularGraph exNonRegularFutureGraph := by
  have hv0 : IsRegularVertex exNonRegularFutureGraph 0 := by
    refine isRegularVertex_iff_superset.mpr
      ⟨fun _ ↦ 0, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ rfl, rfl, fun w hw ↦ ?_⟩
    obtain ⟨y, hy, _, hypos⟩ := mem_rayFollowerSet_iff.mp hw
    obtain ⟨x, hx, rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hy
    exact exNonRegularFutureGraph_vFS_subset_zero _
      (mem_vFS_of_edgeShift hx rfl fun n ↦ by simpa [oneBlockCode_apply] using hypos n)
  have hns := exNonRegularFutureGraph_isEssential.hasNoSinks
  have hrr := exNonRegularFutureGraph_isRightResolving
  rw [isRegularGraph_iff]; intro v; fin_cases v
  · exact hv0
  · exact isRegularVertex_of_hasPosPath hns hrr
      (LabeledGraph.HasPosPath.of_edge (G := exNonRegularFutureGraph) 1) hv0
  · exact isRegularVertex_of_hasPosPath hns hrr
      (LabeledGraph.HasPosPath.of_edge (G := exNonRegularFutureGraph) 3) hv0

private theorem exNonRegular_rayFollowerSet_eq_vFS {y : ℤ → Fin 4}
    (hy : y ∈ exNonRegularGraph.presentedShift) :
    ∃ v : Fin 3, rayFollowerSet (exNonRegularGraph.presentedShift : Set (ℤ → Fin 4)) y =
      exNonRegularFutureGraph.vertexFollowerSet v := by
  rw [← exNonRegularFutureGraph_presentedShift_eq] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hy
  by_cases h12 : ∃ i ≤ (-1 : ℤ),
      exNonRegularFutureGraph.label (x i) = 1 ∨ exNonRegularFutureGraph.label (x i) = 2
  · obtain ⟨i₀, hi₀, hl₀⟩ := h12
    have htgt1 : ∀ (u : ℤ → Fin 8), u ∈ exNonRegularFutureGraph.edgeShift →
        exNonRegularFutureGraph.label (u i₀) = exNonRegularFutureGraph.label (x i₀) →
        exNonRegularFutureGraph.tgt (u (-1)) = 1 := fun u hu hlu ↦ by
      have hlu' : exNonRegularFutureGraph.label (u i₀) = 1 ∨
          exNonRegularFutureGraph.label (u i₀) = 2 := hlu.symm ▸ hl₀
      have hstay : ∀ m : ℕ, exNonRegularFutureGraph.tgt (u (i₀ + (m : ℤ))) = 1 := fun m ↦ by
        induction m with
        | zero =>
          simp only [Nat.cast_zero, add_zero]; revert hlu'; generalize u i₀ = e; decide +revert
        | succ m ih =>
          have h := LabeledGraph.mem_edgeShift_iff.mp hu (i₀ + (m : ℤ))
          rw [ih, show i₀ + (m : ℤ) + 1 = i₀ + ((m + 1 : ℕ) : ℤ) by omega] at h
          revert h; generalize u (i₀ + ((m + 1 : ℕ) : ℤ)) = e; decide +revert
      have hst := hstay (-1 - i₀).toNat; rwa [show i₀ + ((-1 - i₀).toNat : ℤ) = -1 by omega] at hst
    refine ⟨1, Subset.antisymm ?_ (vertexFollowerSet_subset_rayFollowerSet hx (htgt1 x hx rfl))⟩
    intro w hw; obtain ⟨z, hz, hzneg, hzpos⟩ := mem_rayFollowerSet_iff.mp hw
    obtain ⟨x', hx', rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hz
    exact mem_vFS_tgt_of_edgeShift hx'
      (htgt1 x' hx' (by simpa [oneBlockCode_apply] using hzneg i₀ hi₀))
      fun n ↦ by simpa [oneBlockCode_apply] using hzpos n
  · push Not at h12
    by_cases h3 : ∃ i ≤ (-1 : ℤ), exNonRegularFutureGraph.label (x i) = 3
    · obtain ⟨i₀, hi₀, hl₀⟩ := h3
      have htgt2 : ∀ (u : ℤ → Fin 8), u ∈ exNonRegularFutureGraph.edgeShift →
          (∀ j ≤ (-1 : ℤ),
            exNonRegularFutureGraph.label (u j) = exNonRegularFutureGraph.label (x j)) →
          exNonRegularFutureGraph.tgt (u (-1)) = 2 := fun u hu hlu ↦ by
        have hstay : ∀ m : ℕ, i₀ + (m : ℤ) ≤ -1 →
            exNonRegularFutureGraph.tgt (u (i₀ + (m : ℤ))) = 2 := fun m ↦ by
          induction m with
          | zero =>
            intro _; simp only [Nat.cast_zero, add_zero]
            have h0 := (hlu i₀ hi₀).trans hl₀; revert h0; generalize u i₀ = e; decide +revert
          | succ m ih =>
            intro hle
            have hstep := LabeledGraph.mem_edgeShift_iff.mp hu (i₀ + (m : ℤ))
            rw [ih (by omega), show i₀ + (m : ℤ) + 1 = i₀ + ((m + 1 : ℕ) : ℤ) by omega] at hstep
            have hne := h12 (i₀ + ((m + 1 : ℕ) : ℤ)) hle; rw [← hlu _ hle] at hne
            revert hstep hne; generalize u (i₀ + ((m + 1 : ℕ) : ℤ)) = e; decide +revert
        have hst := hstay (-1 - i₀).toNat (by omega)
        rwa [show i₀ + ((-1 - i₀).toNat : ℤ) = -1 by omega] at hst
      refine ⟨2, Subset.antisymm ?_
        (vertexFollowerSet_subset_rayFollowerSet hx (htgt2 x hx fun _ _ ↦ rfl))⟩
      intro w hw; obtain ⟨z, hz, hzneg, hzpos⟩ := mem_rayFollowerSet_iff.mp hw
      obtain ⟨x', hx', rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hz
      exact mem_vFS_tgt_of_edgeShift hx'
        (htgt2 x' hx' fun j hj ↦ by simpa [oneBlockCode_apply] using hzneg j hj)
        fun n ↦ by simpa [oneBlockCode_apply] using hzpos n
    · push Not at h3
      have h0 : ∀ i ≤ (-1 : ℤ), oneBlockCode exNonRegularFutureGraph.label x i =
          oneBlockCode exNonRegularFutureGraph.label (fun _ ↦ 0) i := fun i hi ↦ by
        rw [oneBlockCode_apply, oneBlockCode_apply]
        have h12i := h12 i hi; have h3i := h3 i hi
        revert h12i h3i; generalize exNonRegularFutureGraph.label (x i) = a; decide +revert
      refine ⟨0, (rayFollowerSet_eq_of_eq_on_neg h0).trans (Subset.antisymm ?_
        (vertexFollowerSet_subset_rayFollowerSet
          (LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ rfl) rfl))⟩
      intro w hw; obtain ⟨z, hz, _, hzpos⟩ := mem_rayFollowerSet_iff.mp hw
      obtain ⟨x', hx', rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hz
      exact exNonRegularFutureGraph_vFS_subset_zero _
        (mem_vFS_of_edgeShift hx' rfl fun n ↦ by simpa [oneBlockCode_apply] using hzpos n)

/-- Example `\label{03-10-25d}`: `exNonRegularFutureGraph` is isomorphic as a labeled graph to
the future cover of `exNonRegularGraph.presentedShift`. -/
theorem exNonRegularFutureGraph_equiv_futureCover :
    Nonempty (LabeledGraphEquiv exNonRegularFutureGraph
      (futureCoverGraph (exNonRegularGraph.presentedShift : Set (ℤ → Fin 4)))) :=
  (futureCover_card_and_equiv exNonRegularFutureGraph_isRightResolving
    exNonRegularFutureGraph_isRegularGraph exNonRegularFutureGraph_isFollowerSeparated
    exNonRegularFutureGraph_presentedShift_eq fun _ hy ↦
      exNonRegular_rayFollowerSet_eq_vFS hy).2

/-- `exNonRegularGraph` and `exNonRegularFutureGraph` have the same number of vertices (`3`) but
are not isomorphic as labeled graphs, showing that regularity cannot be omitted in
`cor_02_10_25c` or `prop_25_09_25`. -/
theorem not_equiv_exNonRegularGraph_exNonRegularFutureGraph :
    IsEmpty (LabeledGraphEquiv exNonRegularGraph exNonRegularFutureGraph) :=
  ⟨fun e ↦ by have hcard := Fintype.card_congr e.edgeEquiv; simp at hcard⟩

end ExNonRegularFuture

section EvenFutureExamples

/-- The minimal right-resolving presentation `evenZeroShiftGraph` of the even shift is regular. -/
theorem evenZeroShiftGraph_isRegularGraph : IsRegularGraph evenZeroShiftGraph :=
  IsMinimalRightResolvingPresentation.isRegularGraph
    evenZeroShiftGraph_isMinimalRightResolvingPresentation

private theorem evenZeroShift_rayFollowerSet_eq_vFS {y : ℤ → Bool}
    (hy : y ∈ evenZeroShiftGraph.presentedShift) :
    ∃ v : Fin 3, rayFollowerSet (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool)) y =
      evenFutureGraph.vertexFollowerSet v := by
  rw [← evenFutureGraph_presentedShift_eq] at hy ⊢
  by_cases htrue : ∃ k : ℕ, y (-1 - (k : ℤ)) = true
  · let k₀ : ℕ := Nat.find htrue; have hk₀ : y (-1 - (k₀ : ℤ)) = true := Nat.find_spec htrue
    have hpre : ∀ j < k₀, y (-1 - (j : ℤ)) = false := fun j hj ↦
      Bool.eq_false_iff.mpr (Nat.find_min htrue hj)
    have htgt_det : ∀ (u : ℤ → Fin 5), u ∈ evenFutureGraph.edgeShift →
        (∀ i ≤ (-1 : ℤ), evenFutureGraph.label (u i) = y i) →
        evenFutureGraph.tgt (u (-1)) = if k₀ % 2 = 0 then 0 else 1 := fun u hu hlu ↦ by
      have hstep : ∀ m ≤ k₀, evenFutureGraph.tgt (u (-1 - (k₀ : ℤ) + (m : ℤ))) =
          if m % 2 = 0 then 0 else 1 := fun m ↦ by
        induction m with
        | zero =>
          intro _; simp only [Nat.cast_zero, add_zero, Nat.zero_mod, ↓reduceIte]
          have ht : evenFutureGraph.label (u (-1 - (k₀ : ℤ))) = true := by
            simpa [hk₀] using hlu (-1 - (k₀ : ℤ)) (by omega)
          revert ht; generalize u (-1 - (k₀ : ℤ)) = e; intro h; fin_cases e <;> simp at h ⊢
        | succ m ih =>
          intro hm
          have hadj := LabeledGraph.mem_edgeShift_iff.mp hu (-1 - (k₀ : ℤ) + (m : ℤ))
          rw [ih (by omega),
            show -1 - (k₀ : ℤ) + (m : ℤ) + 1 = -1 - (k₀ : ℤ) + ((m + 1 : ℕ) : ℤ) by omega] at hadj
          have hfls : evenFutureGraph.label (u (-1 - (k₀ : ℤ) + ((m + 1 : ℕ) : ℤ))) = false := by
            rw [show -1 - (k₀ : ℤ) + ((m + 1 : ℕ) : ℤ) = -1 - ((k₀ - (m + 1) : ℕ) : ℤ) by omega]
            exact (hlu _ (by omega)).trans (hpre _ (by omega))
          have hstep0 : ∀ (e : Fin 5) (b : Bool),
              evenFutureGraph.src e = (if b then 0 else 1) → evenFutureGraph.label e = false →
              evenFutureGraph.tgt e = (if b then 1 else 0) := fun e b ↦ by
            cases b <;> fin_cases e <;> simp
          rcases Nat.mod_two_eq_zero_or_one m with hp | hp
          · simp only [hp, ↓reduceIte] at hadj
            simpa [show (m + 1) % 2 = 1 by omega] using hstep0 _ true hadj.symm hfls
          · simp only [hp, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hadj
            simpa [show (m + 1) % 2 = 0 by omega] using hstep0 _ false hadj.symm hfls
      have hfin := hstep k₀ le_rfl; rwa [show -1 - (k₀ : ℤ) + (k₀ : ℤ) = -1 by omega] at hfin
    obtain ⟨x, hx, rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hy
    refine ⟨if k₀ % 2 = 0 then 0 else 1, Subset.antisymm ?_
      (vertexFollowerSet_subset_rayFollowerSet hx (htgt_det x hx fun _ _ ↦ rfl))⟩
    intro w hw; obtain ⟨z, hz, hzneg, hzpos⟩ := mem_rayFollowerSet_iff.mp hw
    obtain ⟨x', hx', rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hz
    exact mem_vFS_tgt_of_edgeShift hx'
      (htgt_det x' hx' fun i hi ↦ by simpa [oneBlockCode_apply] using hzneg i hi)
      fun n ↦ by simpa [oneBlockCode_apply] using hzpos n
  · push Not at htrue
    obtain ⟨z, hz, hztgt, hzeq⟩ :=
      isRegularVertex_iff.mp (isRegularGraph_iff.mp evenFutureGraph_isRegularGraph 2)
    have h4 : ∀ k : ℕ, z (-1 - (k : ℤ)) = 4 := fun k ↦ by
      induction k with
      | zero =>
        simp only [Nat.cast_zero, sub_zero]
        revert hztgt; generalize z (-1) = e; intro h; fin_cases e <;> simp at h ⊢
      | succ m ih =>
        have h := LabeledGraph.mem_edgeShift_iff.mp hz (-1 - ((m + 1 : ℕ) : ℤ))
        rw [show -1 - ((m + 1 : ℕ) : ℤ) + 1 = -1 - (m : ℤ) by omega, ih] at h
        revert h; generalize z (-1 - ((m + 1 : ℕ) : ℤ)) = e; intro h; fin_cases e <;> simp at h ⊢
    refine ⟨2, (rayFollowerSet_eq_of_eq_on_neg fun i hi ↦ ?_).trans hzeq.symm⟩
    have hyi : y i = false := by
      rw [show i = -1 - ((-1 - i).toNat : ℤ) by omega]; exact Bool.eq_false_iff.mpr (htrue _)
    have hzi : z i = 4 := by rw [show i = -1 - ((-1 - i).toNat : ℤ) by omega]; exact h4 _
    simp [oneBlockCode_apply, hyi, hzi]

/-- Example `\label{04-10-25}`: `evenFutureGraph` (Fig. `\label{11-09-25cx}`) is isomorphic as a
labeled graph to the future cover of the even shift `evenZeroShiftGraph.presentedShift`. -/
theorem evenFutureGraph_equiv_futureCover :
    Nonempty (LabeledGraphEquiv evenFutureGraph
      (futureCoverGraph (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool)))) :=
  (futureCover_card_and_equiv evenFutureGraph_isRightResolving evenFutureGraph_isRegularGraph
    evenFutureGraph_isFollowerSeparated evenFutureGraph_presentedShift_eq
    fun _ hy ↦ evenZeroShift_rayFollowerSet_eq_vFS hy).2

/-- Example `\label{04-10-25}`: `evenZeroShiftGraph` has strictly fewer vertices (`2 < 3`) than
the future cover of the even shift and is not isomorphic to it, showing maximality cannot be
dropped in `cor_02_10_25c`. -/
theorem evenZeroShift_strictly_fewer_vertices_than_futureCover :
    Nat.card Bool < Nat.card (FutureCoverVertex (evenZeroShiftGraph.presentedShift :
      Set (ℤ → Bool))) ∧
      IsEmpty (LabeledGraphEquiv evenZeroShiftGraph
        (futureCoverGraph (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool)))) := by
  have hcard : Nat.card (FutureCoverVertex (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool))) =
      Nat.card (Fin 3) :=
    (futureCover_card_and_equiv evenFutureGraph_isRightResolving evenFutureGraph_isRegularGraph
      evenFutureGraph_isFollowerSeparated evenFutureGraph_presentedShift_eq
      fun _ hy ↦ evenZeroShift_rayFollowerSet_eq_vFS hy).1
  have hlt : Nat.card Bool < Nat.card (FutureCoverVertex
      (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool))) := by
    rw [hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide
  exact ⟨hlt, ⟨fun e ↦ (ne_of_lt hlt) (Nat.card_congr e.vertEquiv)⟩⟩

/-- §3.2 (`futurecover3.tex`): the future cover of the even shift does not factor through the
minimal right-resolving cover `evenZeroShiftGraph` via any shift-commuting map (in particular, via
no sliding block code). -/
theorem evenFutureGraph_not_factor_through_evenZeroShift
    (ρ : evenFutureGraph.edgeShift → evenZeroShiftGraph.edgeShift)
    (hshift : ∀ x : evenFutureGraph.edgeShift,
      ρ (evenFutureGraph.edgeShift.restrictShift 1 x) =
        evenZeroShiftGraph.edgeShift.restrictShift 1 (ρ x))
    (hlbl : ∀ x : evenFutureGraph.edgeShift,
      (evenZeroShiftGraph.labelMap (ρ x) : ℤ → Bool) =
        (evenFutureGraph.labelMap x : ℤ → Bool)) : False := by
  let p : evenFutureGraph.edgeShift :=
    ⟨fun _ ↦ 4, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ by simp⟩
  have hp : evenFutureGraph.edgeShift.restrictShift 1 p = p := Subtype.ext (funext fun _ ↦ rfl)
  have hfix : (ρ p).1 1 = (ρ p).1 0 := by
    have h := congrArg (fun z : evenZeroShiftGraph.edgeShift ↦ z.1 0)
      ((hshift p).symm.trans (congrArg ρ hp))
    simpa [Subshift.coe_restrictShift, shift_apply] using h
  have hloop : evenZeroShiftGraph.tgt ((ρ p).1 0) = evenZeroShiftGraph.src ((ρ p).1 0) := by
    simpa [hfix] using LabeledGraph.mem_edgeShift_iff.mp (ρ p).2 0
  have hl0 : evenZeroShiftGraph.label ((ρ p).1 0) = false := by
    simpa [LabeledGraph.coe_labelMap_apply, p] using congrFun (hlbl p) 0
  revert hloop hl0; generalize (ρ p).1 0 = e; intro h1 h2; fin_cases e <;> simp at h1 h2

end EvenFutureExamples

end Papers.arxiv_2512_01368
