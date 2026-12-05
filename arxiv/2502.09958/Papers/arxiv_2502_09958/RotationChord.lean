module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Prishlyak, "Algorithms and
   topological invariants for dynamic systems. III. Algorithms for Recognition and
   Classification of 2-Dimensional Surfaces", arXiv:2502.09958 (v1),
   https://arxiv.org/abs/2502.09958v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ChordDiagram.Basic
public import PaperLib.Combinatorics.ChordDiagram.Dual
public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import PaperLib.Topology.Surface.SimpleEmbedding
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import TauCeti.Combinatorics.ChordDiagram
public import TauCeti.Combinatorics.Graph.Serre.Basic

import Mathlib.Data.List.Dedup
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Signed Rotation Systems and Multigraph Chord Diagrams

Formalization of Sections 7 and 8 of Alexandr Prishlyak, *"Algorithms and topological invariants
for dynamic systems. III. Algorithms for Recognition and Classification of 2-Dimensional
Surfaces"* (`arXiv:2502.09958v1`, `atids3.tex:367-424`), under standard Lean axioms.

## Main declarations

1. **Signed rotation systems `(R, u)` (`atids3.tex:367-383`)**: `RotationSystem`,
   `IsClosedSurface`, `AllPositiveSigns`, `IsOrientable` (vertex-orientation switching balance,
   equivalent to 3-involution flag bipartiteness), flag realization (`Flag`, `sideFlip`,
   `cornerFlip`, `edgeFlip`, `faceStep`), surface invariants (`faceCount`, `eulerChar`, `genus`,
   `IsConnected`), computable checkers, Section 7 examples (`rotationExampleS2`,
   `rotationExampleRP2`, `sphereFlippedVertex`, `bogusLabelRotationSystem`), and canonical bridges
   `toRibbonGraph` and `toSignedChordDiagram`.
2. **Multigraph chord diagrams, codes, and nice chord diagrams `D(α)` (`atids3.tex:388-417`)**:
   `ChordDiagramGraph` (finite `3`-regular `TauCeti.SerreGraph` with a Hamiltonian cycle),
   `IsIsomorphic`, `ofSimpleGraph`, `ofPerfectMatching`, `IsValidChordCode` (bridged to
   `TauCeti.IsChordCode` and 1-vertex rotation systems), `IsNiceChordDiagram`,
   `AreNiceChordDiagramsCyclicallyEquivalent`, `permAlpha1`, `permAlpha2`,
   `niceChordDiagram_sphere_boundary_iff`, `singleChordDiagramGraph`, and `k4ChordDiagramGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_09958

open Equiv Equiv.Perm PaperLib TauCeti

/-! ### 1. List-Multiplicity and Finite Orbit-Counting Utilities -/

section Helpers

private theorem val_finRotate {m : ℕ} (p : Fin m) : (finRotate m p : ℕ) = (p.1 + 1) % m := by
  cases m with | zero => exact p.elim0 | succ _ => simp [finRotate_apply, Fin.val_add]
private theorem sum_filter_eq_filter_range (m : ℕ) (L : List ℕ) :
    ∑ k ∈ Finset.range m, (L.filter (· = k + 1)).length =
      (L.filter fun x ↦ decide (1 ≤ x ∧ x ≤ m)).length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have h1 : ∀ k ∈ Finset.range m, ((a :: tl).filter (· = k + 1)).length =
        (tl.filter (· = k + 1)).length + if k + 1 = a then 1 else 0 := fun k _ ↦ by
      by_cases h : a = k + 1 <;> simp [h, eq_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ih, List.filter_cons]
    by_cases ha : 1 ≤ a ∧ a ≤ m
    · have : (∑ k ∈ Finset.range m, if k + 1 = a then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single (a - 1)]
        · simp [Nat.sub_add_cancel ha.1]
        · intro k _ _; simp; omega
        · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
      simp [ha, this, Nat.add_comm]
    · have : (∑ k ∈ Finset.range m, if k + 1 = a then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by have := Finset.mem_range.mp hk; simp; omega
      simp [ha, this]
private theorem mem_range_of_length_eq_two_mul {m : ℕ} {L : List ℕ}
    (hlen : L.length = 2 * m)
    (hcnt : ∀ e : ℕ, 1 ≤ e → e ≤ m → (L.filter (· = e)).length = 2)
    {x : ℕ} (hx : x ∈ L) : 1 ≤ x ∧ x ≤ m := by
  have hsum := sum_filter_eq_filter_range m L
  have hlhs : ∑ k ∈ Finset.range m, (L.filter (· = k + 1)).length = 2 * m := by
    rw [Finset.sum_congr rfl fun k hk ↦
      hcnt (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega)]
    simp [Nat.mul_comm]
  have hfeq : (L.filter fun y ↦ decide (1 ≤ y ∧ y ≤ m)).length = L.length := by omega
  simpa using List.filter_eq_self.mp (List.Sublist.eq_of_length List.filter_sublist hfeq) x hx
private theorem length_filter_eq_card_fin_filter {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length = (Finset.univ.filter fun i : Fin L.length ↦ p L[i] = true).card := by
  have hmap : (List.finRange L.length).map (fun i ↦ L[i]) = L :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have hfilt : (L.filter p).length = ((List.finRange L.length).filter (fun i ↦ p L[i])).length := by
    conv_lhs => rw [← hmap]
    rw [List.filter_map, List.length_map]; rfl
  rw [hfilt, ← List.toFinset_card_of_nodup ((List.nodup_finRange L.length).filter _)]
  congr 1; ext i; simp

/-- Iterate `f` for `n` steps from `x`, returning `[x, f x, ..., f^{n-1} x]`. -/
@[expose] def orbitList {α : Type*} (f : α → α) : ℕ → α → List α
  | 0, _ => []
  | n + 1, x => x :: orbitList f n (f x)
private theorem mem_orbitList_iff {α : Type*} (f : α → α) (n : ℕ) (x y : α) :
    y ∈ orbitList f n x ↔ ∃ k < n, (f^[k]) x = y := by
  induction n generalizing x with
  | zero => simp [orbitList]
  | succ m ih =>
    simp only [orbitList, List.mem_cons, ih]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨k, hk, hy⟩)
      · exact ⟨0, Nat.zero_lt_succ m, rfl⟩
      · exact ⟨k + 1, Nat.succ_lt_succ hk, by rw [Function.iterate_succ_apply, hy]⟩
    · rintro ⟨_ | k, hk, hy⟩
      · exact Or.inl hy.symm
      · exact Or.inr ⟨k, Nat.lt_of_succ_lt_succ hk, by rwa [Function.iterate_succ_apply] at hy⟩
private theorem mem_orbitList_card_iff_sameCycle {α : Type*} [Fintype α]
    (σ : Equiv.Perm α) (x y : α) :
    y ∈ orbitList σ (Fintype.card α) x ↔ σ.SameCycle x y := by
  rw [mem_orbitList_iff]
  refine ⟨fun ⟨k, _, hy⟩ ↦ ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow, hy]⟩, fun hsc ↦ ?_⟩
  obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
  have hex : ∃ p, 0 < p ∧ p ≤ Fintype.card α ∧ (σ ^ p) x = x := by
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card α + 1) ↦ (σ ^ k.1) x) (by simp)
    wlog hij : i.1 < j.1 generalizing i j
    · exact this j i hne.symm heq.symm (by omega)
    refine ⟨j.1 - i.1, by omega, by omega, (σ ^ i.1).injective ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hij), heq]
  obtain ⟨p, hp0, hple, hpx⟩ := hex
  have hdiv : ∀ q : ℕ, (σ ^ (p * q)) x = x := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpx, ih]
  refine ⟨m % p, lt_of_lt_of_le (Nat.mod_lt m hp0) hple, ?_⟩
  rw [← Equiv.Perm.coe_pow, ← hm]
  conv_rhs => rw [← Nat.mod_add_div m p, pow_add, Equiv.Perm.mul_apply, hdiv]
private theorem orbitCount_eq_dedup_length {α : Type*} [Finite α] [DecidableEq α]
    (σ : Equiv.Perm α) (L : List α) (hnodup : L.Nodup) (hmem : ∀ x : α, x ∈ L) :
    orbitCount σ =
      ((L.map fun x ↦ L.filter fun y ↦ decide (y ∈ orbitList σ L.length x)).dedup).length := by
  let _ := Fintype.ofFinite α
  have hlen : L.length = Fintype.card α := by
    rw [← List.toFinset_card_of_nodup hnodup,
      show L.toFinset = Finset.univ by ext x; simp [hmem x], Finset.card_univ]
  let rep : α → List α := fun x ↦ L.filter fun y ↦ decide (y ∈ orbitList σ L.length x)
  have hrep : ∀ x y : α, rep x = rep y ↔ σ.SameCycle x y := fun x y ↦
    ⟨fun h ↦ by
      have hx : x ∈ rep y := h ▸ List.mem_filter.mpr ⟨hmem x, decide_eq_true
        (hlen ▸ (mem_orbitList_card_iff_sameCycle σ x x).mpr (.refl σ x))⟩
      exact ((mem_orbitList_card_iff_sameCycle σ y x).mp
        (hlen ▸ of_decide_eq_true (List.mem_filter.mp hx).2)).symm,
     fun hxy ↦ List.filter_congr fun z _ ↦ by
      simp only [decide_eq_decide, hlen, mem_orbitList_card_iff_sameCycle]
      exact ⟨hxy.symm.trans, hxy.trans⟩⟩
  let S : Finset (List α) := (L.map rep).toFinset
  have hS : S = Finset.univ.image rep := by
    ext l; simp only [S, List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ,
      true_and]; exact ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, hmem x, hx⟩⟩
  have heq : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ S := Equiv.ofBijective
    (Quotient.lift (fun x ↦ ⟨rep x, hS ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      fun x y h ↦ Subtype.ext ((hrep x y).mpr h))
    ⟨fun a b hab ↦ Quotient.inductionOn₂ a b
        (fun x y h ↦ Quotient.sound ((hrep x y).mp (congrArg Subtype.val h))) hab,
     fun ⟨l, hl⟩ ↦ by
        rw [hS, Finset.mem_image] at hl; obtain ⟨x, _, rfl⟩ := hl; exact ⟨Quotient.mk _ x, rfl⟩⟩
  rw [orbitCount_def, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  dsimp only [S]; rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
private theorem exists_mask_of_boolFun {k : ℕ} (s : Fin k → Bool) :
    ∃ mask < 2 ^ k, ∀ v : Fin k, ((mask / 2 ^ v.1) % 2 == 1) = s v := by
  induction k with
  | zero => exact ⟨0, by decide, fun v ↦ v.elim0⟩
  | succ k ih =>
    obtain ⟨m, hm, hbits⟩ := ih (fun v : Fin k ↦ s v.succ)
    refine ⟨2 * m + (if s 0 then 1 else 0), ?_, fun v ↦ ?_⟩
    · cases s 0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [Nat.pow_succ] <;> omega
    · refine Fin.cases (by cases s 0 <;> simp) (fun j ↦ ?_) v
      have h0 : (2 * m + if s 0 then 1 else 0) / 2 = m := by
        cases s 0 <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega)
      have hdiv : (2 * m + if s 0 then 1 else 0) / 2 ^ (j.1 + 1) = m / 2 ^ j.1 := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ j.1) 2, ← Nat.div_div_eq_div_mul, h0]
      simpa [Fin.val_succ, hdiv] using hbits j

end Helpers

/-! ### 2. Signed Rotation Systems `(R, u)` (`atids3.tex:367-383`) -/

section RotationSystems

/-- **Section 7 Rotation System (`atids3.tex:371`)**: A cellular embedding of a multigraph with
edges `{1, ..., edgeCount}` in a closed surface, specified by cyclic lists `vertexRotations` of
incident edge labels around each vertex and edge consistency signs `edgeSigns : ℕ → Bool`. -/
structure RotationSystem where
  /-- Number of edges `m` (labeled `1, ..., m`). -/
  edgeCount : ℕ
  /-- Cyclic ordering of incident edges around each vertex. -/
  vertexRotations : List (List ℕ)
  /-- Consistency sign `+` (`true`) or `-` (`false`) for each edge label. -/
  edgeSigns : ℕ → Bool

/-- Number of vertices `V` of a rotation system. -/
@[expose] def RotationSystem.vertexCount (R : RotationSystem) : ℕ := R.vertexRotations.length

/-- **Closed-Surface Condition (`atids3.tex:373`)**: Every vertex rotation list is nonempty,
total half-edges equal `2 * R.edgeCount`, and each edge `e ∈ {1, ..., R.edgeCount}` occurs twice. -/
def RotationSystem.IsClosedSurface (R : RotationSystem) : Prop :=
  R.vertexRotations.flatten.length = 2 * R.edgeCount ∧
    (∀ rot ∈ R.vertexRotations, rot ≠ []) ∧
    ∀ e : ℕ, 1 ≤ e → e ≤ R.edgeCount → (R.vertexRotations.flatten.filter (· = e)).length = 2
@[simp] theorem RotationSystem.isClosedSurface_iff (R : RotationSystem) :
    R.IsClosedSurface ↔
      R.vertexRotations.flatten.length = 2 * R.edgeCount ∧
        (∀ rot ∈ R.vertexRotations, rot ≠ []) ∧
        ∀ e : ℕ, 1 ≤ e → e ≤ R.edgeCount →
          (R.vertexRotations.flatten.filter (· = e)).length = 2 := Iff.rfl

/-- Computable boolean checker for `RotationSystem.IsClosedSurface`. -/
@[expose] def RotationSystem.checkClosedSurface (R : RotationSystem) : Bool :=
  (R.vertexRotations.flatten.length == 2 * R.edgeCount) &&
    (R.vertexRotations.all fun rot ↦ !rot.isEmpty) &&
    ((List.range R.edgeCount).all fun k ↦
      (R.vertexRotations.flatten.filter (· = k + 1)).length == 2)
theorem RotationSystem.isClosedSurface_iff_checkClosedSurface (R : RotationSystem) :
    R.IsClosedSurface ↔ R.checkClosedSurface = true := by
  simp only [isClosedSurface_iff, checkClosedSurface, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.mem_range]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun k hk ↦ h3 (k + 1) (by omega) (by omega)⟩,
    fun ⟨⟨h1, h2⟩, hall⟩ ↦ ⟨h1, h2, fun e he1 hem ↦ by
      simpa [Nat.sub_add_cancel he1] using hall (e - 1) (by omega)⟩⟩

/-- Bogus out-of-range labels (`0`, `999`) are rejected by `RotationSystem.IsClosedSurface`. -/
def bogusLabelRotationSystem : RotationSystem where
  edgeCount := 1; vertexRotations := [[1, 1, 0, 999]]; edgeSigns := fun _ ↦ true
theorem bogusLabelRotationSystem_not_isClosedSurface :
    ¬ bogusLabelRotationSystem.IsClosedSurface := by
  rw [RotationSystem.isClosedSurface_iff_checkClosedSurface]; decide

/-- A half-edge (dart) of `R`: a vertex `v` paired with a position `i` in `R.vertexRotations[v]`. -/
abbrev RotationSystem.Dart (R : RotationSystem) : Type :=
  Σ v : Fin R.vertexRotations.length, Fin (R.vertexRotations[v].length)

/-- Edge label carried by dart `d`. -/
@[expose] def RotationSystem.dartLabel (R : RotationSystem) (d : R.Dart) : ℕ :=
  R.vertexRotations[d.1][d.2]

/-- Edge consistency sign (`+` = `true`, `-` = `false`) of dart `d`. -/
@[expose] def RotationSystem.dartSign (R : RotationSystem) (d : R.Dart) : Bool :=
  R.edgeSigns (R.dartLabel d)

/-- Canonical duplicate-free list of all darts of `R`. -/
@[expose] def RotationSystem.allDarts (R : RotationSystem) : List R.Dart :=
  (List.finRange R.vertexRotations.length).flatMap fun v ↦
    (List.finRange R.vertexRotations[v].length).map fun i ↦ ⟨v, i⟩
private theorem mem_allDarts (R : RotationSystem) (d : R.Dart) : d ∈ R.allDarts := by
  rcases d with ⟨v, i⟩; simp [RotationSystem.allDarts]
private theorem allDarts_nodup (R : RotationSystem) : R.allDarts.Nodup := by
  rw [RotationSystem.allDarts, List.nodup_flatMap]
  refine ⟨fun v _ ↦ (List.nodup_finRange _).map (fun _ _ h ↦ by cases h; rfl),
    (List.nodup_finRange _).imp_of_mem fun {_ _} _ _ hne _ h1 h2 ↦ ?_⟩
  simp only [List.mem_map, List.mem_finRange, true_and] at h1 h2
  obtain ⟨_, rfl⟩ := h1; obtain ⟨_, h2⟩ := h2; exact hne (congrArg Sigma.fst h2).symm
private theorem allDarts_map_dartLabel (R : RotationSystem) :
    R.allDarts.map R.dartLabel = R.vertexRotations.flatten := by
  rw [RotationSystem.allDarts, List.map_flatMap]
  have h1 : (List.finRange R.vertexRotations.length).map
      (fun v ↦ ((List.finRange R.vertexRotations[v].length).map
        (fun i ↦ (⟨v, i⟩ : R.Dart))).map R.dartLabel) = R.vertexRotations :=
    List.ext_getElem (by simp) fun v _ _ ↦ by
      simp only [List.getElem_map, List.map_map]
      exact List.ext_getElem (by simp) fun i _ _ ↦ by simp [RotationSystem.dartLabel]
  change ((List.finRange R.vertexRotations.length).map _).flatten = _; rw [h1]
theorem RotationSystem.card_dart (R : RotationSystem) :
    Fintype.card R.Dart = R.vertexRotations.flatten.length := by
  rw [← allDarts_map_dartLabel R, List.length_map, ← List.toFinset_card_of_nodup (allDarts_nodup R),
    show R.allDarts.toFinset = Finset.univ by ext d; simp [mem_allDarts R d], Finset.card_univ]
private theorem dartLabel_bounds {R : RotationSystem} (hR : R.IsClosedSurface) (d : R.Dart) :
    1 ≤ R.dartLabel d ∧ R.dartLabel d ≤ R.edgeCount :=
  mem_range_of_length_eq_two_mul hR.1 hR.2.2
    (allDarts_map_dartLabel R ▸ List.mem_map_of_mem (mem_allDarts R d))
private theorem vertex_length_pos {R : RotationSystem} (hR : R.IsClosedSurface)
    (v : Fin R.vertexRotations.length) : 0 < R.vertexRotations[v].length :=
  List.length_pos_iff.mpr (hR.2.1 _ (List.getElem_mem v.2))

/-- Cyclic vertex rotation permutation on darts. -/
@[expose] def RotationSystem.vRot (R : RotationSystem) : Equiv.Perm R.Dart :=
  Equiv.sigmaCongrRight fun v ↦ finRotate (R.vertexRotations[v].length)
private theorem vRot_zpow (R : RotationSystem) (z : ℤ) (d : R.Dart) :
    (R.vRot ^ z) d = ⟨d.1, (finRotate (R.vertexRotations[d.1].length) ^ z) d.2⟩ := by
  rcases d with ⟨v, i⟩
  induction z using Int.induction_on generalizing i with
  | zero => simp
  | succ _ ih => simp only [zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact ih (finRotate _ i)
  | pred _ ih =>
    simp only [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    exact ih ((finRotate _).symm i)

/-- Computable partner dart sharing the same edge label as `d`. -/
@[expose] def RotationSystem.partnerDart (R : RotationSystem) (d : R.Dart) : R.Dart :=
  ((R.allDarts.filter fun d' ↦ decide (R.dartLabel d' = R.dartLabel d ∧ d' ≠ d)).head?).getD d
private theorem exists_unique_partnerDart {R : RotationSystem} (hR : R.IsClosedSurface)
    (d : R.Dart) :
    ∃ d' : R.Dart, R.allDarts.filter (fun x ↦ decide (R.dartLabel x = R.dartLabel d ∧ x ≠ d)) =
      [d'] := by
  let L₁ := R.allDarts.filter fun x ↦ decide (R.dartLabel x = R.dartLabel d)
  let L₂ := R.allDarts.filter fun x ↦ decide (R.dartLabel x = R.dartLabel d ∧ x ≠ d)
  have hlen₁ : L₁.length = 2 := by
    have h1 : L₁.length = ((R.allDarts.map R.dartLabel).filter (· = R.dartLabel d)).length := by
      rw [List.filter_map, List.length_map]; rfl
    rw [h1, allDarts_map_dartLabel R]
    have hb := dartLabel_bounds hR d; exact hR.2.2 _ hb.1 hb.2
  have hcard : L₂.toFinset = L₁.toFinset.erase d := by
    ext x; simp only [L₁, L₂, List.mem_toFinset, List.mem_filter, Finset.mem_erase,
      decide_eq_true_eq]; tauto
  have hlen₂ : L₂.length = 1 := by
    rw [← List.toFinset_card_of_nodup ((allDarts_nodup R).filter _), hcard,
      Finset.card_erase_of_mem (by simp [L₁, mem_allDarts R d]),
      List.toFinset_card_of_nodup ((allDarts_nodup R).filter _), hlen₁]
  cases h : L₂ with
  | nil => simp [h] at hlen₂
  | cons a tl => cases tl with | nil => exact ⟨a, h⟩ | cons _ _ => simp [h] at hlen₂
private theorem partnerDart_spec {R : RotationSystem} (hR : R.IsClosedSurface) (d : R.Dart) :
    R.dartLabel (R.partnerDart d) = R.dartLabel d ∧ R.partnerDart d ≠ d := by
  obtain ⟨d', hd'⟩ := exists_unique_partnerDart hR d
  have hval : R.partnerDart d = d' := by rw [RotationSystem.partnerDart, hd']; rfl
  have hmem : d' ∈ R.allDarts.filter
      (fun x ↦ decide (R.dartLabel x = R.dartLabel d ∧ x ≠ d)) := by rw [hd']; simp
  rw [hval]; exact of_decide_eq_true (List.mem_filter.mp hmem).2
private theorem eq_partnerDart_of_label_eq {R : RotationSystem} (hR : R.IsClosedSurface)
    {d d' : R.Dart} (hlab : R.dartLabel d' = R.dartLabel d) (hne : d' ≠ d) :
    d' = R.partnerDart d := by
  obtain ⟨p, hp⟩ := exists_unique_partnerDart hR d
  have hval : R.partnerDart d = p := by rw [RotationSystem.partnerDart, hp]; rfl
  have hmem : d' ∈ [p] := hp ▸ List.mem_filter.mpr ⟨mem_allDarts R d', decide_eq_true ⟨hlab, hne⟩⟩
  simpa [hval] using hmem
private theorem partnerDart_involutive {R : RotationSystem} (hR : R.IsClosedSurface) :
    Function.Involutive R.partnerDart := fun d ↦
  let hs := partnerDart_spec hR d; (eq_partnerDart_of_label_eq hR hs.1.symm hs.2.symm).symm

/-- Fixed-point-free edge involution pairing the two darts of each edge label in `R`. -/
def RotationSystem.ePair (R : RotationSystem) (hR : R.IsClosedSurface) : PerfectMatching R.Dart :=
  PerfectMatching.ofInvolutive (partnerDart_involutive hR) (fun d ↦ (partnerDart_spec hR d).2)
@[simp] theorem RotationSystem.ePair_apply {R : RotationSystem} (hR : R.IsClosedSurface)
    (d : R.Dart) : (R.ePair hR).val d = R.partnerDart d :=
  PerfectMatching.ofInvolutive_apply _ _ d
theorem RotationSystem.dartLabel_ePair {R : RotationSystem} (hR : R.IsClosedSurface)
    (d : R.Dart) : R.dartLabel ((R.ePair hR).val d) = R.dartLabel d := by
  rw [ePair_apply]; exact (partnerDart_spec hR d).1
theorem RotationSystem.dartSign_ePair {R : RotationSystem} (hR : R.IsClosedSurface)
    (d : R.Dart) : R.dartSign ((R.ePair hR).val d) = R.dartSign d := by
  rw [dartSign, dartLabel_ePair]; rfl

/-- Every edge label `e ∈ {1, ..., R.edgeCount}` has positive consistency sign `+` (`true`). -/
def RotationSystem.AllPositiveSigns (R : RotationSystem) : Prop :=
  ∀ e : ℕ, 1 ≤ e → e ≤ R.edgeCount → R.edgeSigns e = true
@[simp] theorem RotationSystem.allPositiveSigns_iff (R : RotationSystem) :
    R.AllPositiveSigns ↔ ∀ e : ℕ, 1 ≤ e → e ≤ R.edgeCount → R.edgeSigns e = true := Iff.rfl

/-- **Orientability of a Signed Rotation System (`atids3.tex:371-373`)**: `(R, u)` defines an
orientable surface iff local vertex orientations can be switched by
`s : Fin R.vertexRotations.length → Bool` so that every edge becomes sign-consistent. -/
def RotationSystem.IsOrientable (R : RotationSystem) : Prop :=
  ∃ s : Fin R.vertexRotations.length → Bool,
    ∀ d₁ d₂ : R.Dart, d₁ ≠ d₂ → R.dartLabel d₁ = R.dartLabel d₂ →
      1 ≤ R.dartLabel d₁ → R.dartLabel d₁ ≤ R.edgeCount → (s d₁.1 == s d₂.1) = R.dartSign d₁
theorem RotationSystem.isOrientable_iff (R : RotationSystem) :
    R.IsOrientable ↔
      ∃ s : Fin R.vertexRotations.length → Bool,
        ∀ d₁ d₂ : R.Dart, d₁ ≠ d₂ → R.dartLabel d₁ = R.dartLabel d₂ →
          1 ≤ R.dartLabel d₁ → R.dartLabel d₁ ≤ R.edgeCount →
            (s d₁.1 == s d₂.1) = R.dartSign d₁ := Iff.rfl

/-- **Section 7 Sign Criterion (`atids3.tex:373`)**: All-`+` edge signs imply orientability. -/
theorem RotationSystem.isOrientable_of_allPositiveSigns {R : RotationSystem}
    (h : R.AllPositiveSigns) : R.IsOrientable :=
  ⟨fun _ ↦ true, fun d₁ _ _ _ h1 hm ↦ by simp [dartSign, h (R.dartLabel d₁) h1 hm]⟩

/-- Computable bitmask checker for `RotationSystem.IsOrientable`. -/
@[expose] def RotationSystem.checkOrientable (R : RotationSystem) : Bool :=
  (List.range (2 ^ R.vertexRotations.length)).any fun mask ↦
    let s : Fin R.vertexRotations.length → Bool := fun v ↦ (mask / 2 ^ v.1) % 2 == 1
    R.allDarts.all fun d₁ ↦ R.allDarts.all fun d₂ ↦
      !(decide (d₁ ≠ d₂ ∧ R.dartLabel d₁ = R.dartLabel d₂ ∧
          1 ≤ R.dartLabel d₁ ∧ R.dartLabel d₁ ≤ R.edgeCount)) ||
        ((s d₁.1 == s d₂.1) == R.dartSign d₁)
theorem RotationSystem.isOrientable_iff_checkOrientable (R : RotationSystem) :
    R.IsOrientable ↔ R.checkOrientable = true := by
  simp only [isOrientable_iff, checkOrientable, List.any_eq_true, List.mem_range,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨mask, _, hm⟩ ↦ ⟨fun v ↦ (mask / 2 ^ v.1) % 2 == 1,
    fun d₁ d₂ hne hlab h1 h2 ↦ (hm d₁ (mem_allDarts R d₁) d₂ (mem_allDarts R d₂)).resolve_left
      (not_not.mpr ⟨hne, hlab, h1, h2⟩)⟩⟩
  obtain ⟨mask, hlt, hbits⟩ := exists_mask_of_boolFun s
  refine ⟨mask, hlt, fun d₁ _ d₂ _ ↦ ?_⟩
  by_cases hc : d₁ ≠ d₂ ∧ R.dartLabel d₁ = R.dartLabel d₂ ∧
      1 ≤ R.dartLabel d₁ ∧ R.dartLabel d₁ ≤ R.edgeCount
  · exact Or.inr (by rw [hbits d₁.1, hbits d₂.1]; exact hs d₁ d₂ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
  · exact Or.inl hc

instance RotationSystem.instDecidableIsOrientable (R : RotationSystem) :
    Decidable R.IsOrientable :=
  decidable_of_iff (R.checkOrientable = true) R.isOrientable_iff_checkOrientable.symm

/-! #### 2a. Three-Involution Flag Model, Face Tracing, Euler Characteristic, and Genus -/

/-- A flag `(d, side)` of `R` pairs a dart `d` with a local side `side : Bool`. -/
abbrev RotationSystem.Flag (R : RotationSystem) : Type := R.Dart × Bool

/-- Canonical duplicate-free list of all flags of `R`. -/
@[expose] def RotationSystem.allFlags (R : RotationSystem) : List R.Flag :=
  R.allDarts.flatMap fun d ↦ [(d, false), (d, true)]
private theorem mem_allFlags (R : RotationSystem) (x : R.Flag) : x ∈ R.allFlags := by
  rcases x with ⟨d, _ | _⟩ <;> simp [RotationSystem.allFlags, mem_allDarts R d]
private theorem allFlags_nodup (R : RotationSystem) : R.allFlags.Nodup := by
  rw [RotationSystem.allFlags, List.nodup_flatMap]
  refine ⟨fun _ _ ↦ by simp, (allDarts_nodup R).imp_of_mem fun {_ _} _ _ hne _ h1 h2 ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact hne (congrArg Prod.fst h)

/-- Vertex-dart side flip `σ₀(d, ε) = (d, !ε)`. -/
def RotationSystem.sideFlip (R : RotationSystem) : PerfectMatching R.Flag :=
  PerfectMatching.ofInvolutive (f := fun x : R.Flag ↦ (x.1, !x.2))
    (fun ⟨_, _⟩ ↦ by simp) (fun ⟨_, b⟩ h ↦ by cases b <;> simp at h)
@[simp] theorem RotationSystem.sideFlip_apply (R : RotationSystem) (d : R.Dart) (ε : Bool) :
    R.sideFlip.val (d, ε) = (d, !ε) := PerfectMatching.ofInvolutive_apply _ _ (d, ε)

/-- Raw vertex-corner step `σ₂(d, ε) = (vRot^{±1} d, !ε)`. -/
@[expose] def RotationSystem.cornerFlipFun (R : RotationSystem) (x : R.Flag) : R.Flag :=
  (if x.2 then R.vRot x.1 else R.vRot.symm x.1, !x.2)

/-- Vertex-corner flag involution `σ₂`, matching `TauCeti.flagArcFlip`. -/
def RotationSystem.cornerFlip (R : RotationSystem) : PerfectMatching R.Flag :=
  PerfectMatching.ofInvolutive (f := R.cornerFlipFun)
    (fun ⟨_, b⟩ ↦ by cases b <;> simp [cornerFlipFun])
    (fun ⟨_, b⟩ ↦ by cases b <;> simp [cornerFlipFun])
@[simp] theorem RotationSystem.cornerFlip_apply (R : RotationSystem) (d : R.Dart) (ε : Bool) :
    R.cornerFlip.val (d, ε) = (if ε then R.vRot d else R.vRot.symm d, !ε) :=
  PerfectMatching.ofInvolutive_apply _ _ (d, ε)

/-- Raw ribbon-edge traversal `σ₁(d, ε) = (partnerDart d, sign ? !ε : ε)`. -/
@[expose] def RotationSystem.edgeFlipFun (R : RotationSystem) (x : R.Flag) : R.Flag :=
  (R.partnerDart x.1, if R.dartSign x.1 then !x.2 else x.2)

/-- Ribbon-edge flag involution `σ₁`, matching `TauCeti.SignedChordDiagram.flagChordFlip`. -/
def RotationSystem.edgeFlip (R : RotationSystem) (hR : R.IsClosedSurface) :
    PerfectMatching R.Flag :=
  PerfectMatching.ofInvolutive (f := R.edgeFlipFun)
    (fun ⟨d, ε⟩ ↦ by
      have hlab : R.dartSign (R.partnerDart d) = R.dartSign d := by
        simpa [ePair_apply] using R.dartSign_ePair hR d
      simp only [edgeFlipFun, partnerDart_involutive hR d, hlab]
      cases R.dartSign d <;> cases ε <;> rfl)
    (fun x h ↦ (partnerDart_spec hR x.1).2 (congrArg Prod.fst h))
@[simp] theorem RotationSystem.edgeFlip_apply {R : RotationSystem} (hR : R.IsClosedSurface)
    (d : R.Dart) (ε : Bool) :
    (R.edgeFlip hR).val (d, ε) = (R.partnerDart d, if R.dartSign d then !ε else ε) :=
  PerfectMatching.ofInvolutive_apply _ _ (d, ε)

/-- Raw face-boundary step `σ₁ ∘ σ₂` on flags. -/
@[expose] def RotationSystem.faceStepFun (R : RotationSystem) (x : R.Flag) : R.Flag :=
  R.edgeFlipFun (R.cornerFlipFun x)

/-- Face-boundary traversal permutation `σ₁ * σ₂` on flags. -/
def RotationSystem.faceStep (R : RotationSystem) (hR : R.IsClosedSurface) : Equiv.Perm R.Flag :=
  (R.edgeFlip hR).val * R.cornerFlip.val
theorem RotationSystem.faceStep_def (R : RotationSystem) (hR : R.IsClosedSurface) :
    R.faceStep hR = (R.edgeFlip hR).val * R.cornerFlip.val := by rfl
@[simp] theorem RotationSystem.faceStep_apply {R : RotationSystem} (hR : R.IsClosedSurface)
    (x : R.Flag) : R.faceStep hR x = R.faceStepFun x := by
  rcases x with ⟨d, ε⟩
  simp only [faceStep, Equiv.Perm.mul_apply, cornerFlip_apply, edgeFlip_apply, faceStepFun,
    edgeFlipFun, cornerFlipFun]
theorem RotationSystem.even_orbitCount_faceStep (R : RotationSystem) (hR : R.IsClosedSurface) :
    Even (orbitCount (R.faceStep hR)) :=
  (R.edgeFlip hR).prop.even_orbitCount_mul R.cornerFlip.prop

/-- Number of faces `F` of the closed surface defined by `(R, u)`. -/
noncomputable def RotationSystem.faceCount (R : RotationSystem) (hR : R.IsClosedSurface) : ℕ :=
  orbitCount (R.faceStep hR) / 2
theorem RotationSystem.faceCount_def (R : RotationSystem) (hR : R.IsClosedSurface) :
    R.faceCount hR = orbitCount (R.faceStep hR) / 2 := by rfl
theorem RotationSystem.two_mul_faceCount (R : RotationSystem) (hR : R.IsClosedSurface) :
    2 * R.faceCount hR = orbitCount (R.faceStep hR) := by
  rw [faceCount_def]; obtain ⟨k, hk⟩ := R.even_orbitCount_faceStep hR; omega

/-- Computable face counter matching `RotationSystem.faceCount`. -/
@[expose] def RotationSystem.computeFaceCount (R : RotationSystem) : ℕ :=
  let flags := R.allFlags
  ((flags.map fun x ↦
    flags.filter fun y ↦ decide (y ∈ orbitList R.faceStepFun flags.length x)).dedup).length / 2
theorem RotationSystem.faceCount_eq_computeFaceCount (R : RotationSystem)
    (hR : R.IsClosedSurface) : R.faceCount hR = R.computeFaceCount := by
  rw [faceCount_def, orbitCount_eq_dedup_length (R.faceStep hR) R.allFlags (allFlags_nodup R)
    (mem_allFlags R), computeFaceCount]
  have hfun : (R.faceStep hR : R.Flag → R.Flag) = R.faceStepFun := funext (R.faceStep_apply hR)
  simp [hfun]

/-- Euler characteristic `χ = V - E + F` of the closed surface defined by `(R, u)`. -/
noncomputable def RotationSystem.eulerChar (R : RotationSystem) (hR : R.IsClosedSurface) : ℤ :=
  (R.vertexCount : ℤ) - (R.edgeCount : ℤ) + (R.faceCount hR : ℤ)
theorem RotationSystem.eulerChar_def (R : RotationSystem) (hR : R.IsClosedSurface) :
    R.eulerChar hR = (R.vertexCount : ℤ) - (R.edgeCount : ℤ) + (R.faceCount hR : ℤ) := by rfl

/-- Genus of `(R, u)`: orientable `(2 - χ)/2` when orientable, non-orientable `2 - χ` else. -/
noncomputable def RotationSystem.genus (R : RotationSystem) (hR : R.IsClosedSurface) : ℕ :=
  if R.IsOrientable then ((2 - R.eulerChar hR) / 2).toNat else (2 - R.eulerChar hR).toNat
theorem RotationSystem.genus_def (R : RotationSystem) (hR : R.IsClosedSurface) :
    R.genus hR =
      if R.IsOrientable then ((2 - R.eulerChar hR) / 2).toNat
      else (2 - R.eulerChar hR).toNat := by rfl

/-- Monodromy group of a closed-surface rotation system, generated by `vRot` and `ePair`. -/
def RotationSystem.monodromyGroup (R : RotationSystem) (hR : R.IsClosedSurface) :
    Subgroup (Equiv.Perm R.Dart) :=
  Subgroup.closure {R.vRot, (R.ePair hR).val}
theorem RotationSystem.monodromyGroup_def (R : RotationSystem) (hR : R.IsClosedSurface) :
    R.monodromyGroup hR = Subgroup.closure {R.vRot, (R.ePair hR).val} := by rfl

/-- Connectedness of `(R, u)` via transitivity of its monodromy group on darts. -/
def RotationSystem.IsConnected (R : RotationSystem) (hR : R.IsClosedSurface) : Prop :=
  Nonempty R.Dart ∧ MulAction.IsPretransitive (R.monodromyGroup hR) R.Dart
theorem RotationSystem.isConnected_iff (R : RotationSystem) (hR : R.IsClosedSurface) :
    R.IsConnected hR ↔ Nonempty R.Dart ∧ MulAction.IsPretransitive (R.monodromyGroup hR) R.Dart :=
  Iff.rfl

/-- One breadth-first reachability step under `vRot` and `partnerDart`. -/
@[expose] def RotationSystem.reachStep (R : RotationSystem) (S : List R.Dart) : List R.Dart :=
  (S ++ S.map R.vRot ++ S.map R.partnerDart).dedup

/-- `n`-step monodromy reachability list from a base dart `d₀`. -/
@[expose] def RotationSystem.reachClosure (R : RotationSystem) (d₀ : R.Dart) : ℕ → List R.Dart
  | 0 => [d₀]
  | n + 1 => R.reachStep (R.reachClosure d₀ n)

/-- Computable connectivity checker from the head dart of `R.allDarts`. -/
@[expose] def RotationSystem.checkConnected (R : RotationSystem) : Bool :=
  match R.allDarts with
  | [] => false
  | d₀ :: _ => R.allDarts.all fun d ↦ decide (d ∈ R.reachClosure d₀ R.allDarts.length)
private theorem reachClosure_mem_orbit {R : RotationSystem} (hR : R.IsClosedSurface)
    (d₀ : R.Dart) (n : ℕ) :
    ∀ d ∈ R.reachClosure d₀ n, ∃ g : R.monodromyGroup hR, g • d₀ = d := by
  induction n with
  | zero =>
    intro d hd
    simp only [RotationSystem.reachClosure, List.mem_singleton] at hd; exact ⟨1, hd.symm⟩
  | succ n ih =>
    intro d hd
    simp only [RotationSystem.reachClosure, RotationSystem.reachStep, List.mem_dedup,
      List.mem_append, List.mem_map] at hd
    rcases hd with (hd | ⟨d', hd', rfl⟩) | ⟨d', hd', rfl⟩
    · exact ih d hd
    · obtain ⟨g, rfl⟩ := ih d' hd'
      exact ⟨⟨R.vRot, Subgroup.subset_closure (by simp)⟩ * g, rfl⟩
    · obtain ⟨g, rfl⟩ := ih d' hd'
      refine ⟨⟨(R.ePair hR).val, Subgroup.subset_closure (by simp)⟩ * g, ?_⟩
      change (R.ePair hR).val (g • d₀) = R.partnerDart (g • d₀); rw [RotationSystem.ePair_apply]
theorem RotationSystem.isConnected_of_checkConnected {R : RotationSystem}
    (hR : R.IsClosedSurface) (hc : R.checkConnected = true) : R.IsConnected hR := by
  unfold checkConnected at hc
  cases hd : R.allDarts with
  | nil => simp [hd] at hc
  | cons d₀ _ =>
    simp only [hd, List.all_eq_true, decide_eq_true_eq] at hc
    have hr : ∀ d : R.Dart, ∃ g : R.monodromyGroup hR, g • d₀ = d := fun d ↦
      reachClosure_mem_orbit hR d₀ _ d (hc d (hd ▸ mem_allDarts R d))
    refine ⟨⟨d₀⟩, ⟨fun x y ↦ ?_⟩⟩
    obtain ⟨gx, hgx⟩ := hr x; obtain ⟨gy, hgy⟩ := hr y
    exact ⟨gy * gx⁻¹, by rw [mul_smul, ← hgx, inv_smul_smul, hgy]⟩

/-- **Flag-Bipartiteness Characterization of Orientability**: `(R, u)` is orientable iff its
3-involution flag graph `(sideFlip, cornerFlip, edgeFlip)` is bipartite. -/
theorem RotationSystem.isOrientable_iff_flagBipartite (R : RotationSystem)
    (hR : R.IsClosedSurface) :
    R.IsOrientable ↔ ∃ c : R.Flag → Bool,
      (∀ x, c (R.sideFlip.val x) = !c x) ∧
      (∀ x, c (R.cornerFlip.val x) = !c x) ∧
      (∀ x, c ((R.edgeFlip hR).val x) = !c x) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun x ↦ s x.1.1 == x.2,
      fun ⟨d, ε⟩ ↦ by simp only [sideFlip_apply]; cases s d.1 <;> cases ε <;> rfl,
      fun ⟨⟨v, _⟩, ε⟩ ↦ by
        simp only [cornerFlip_apply]
        cases ε <;> (simp only [↓reduceIte, Bool.false_eq_true, vRot,
          Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]; cases s v <;> rfl),
      fun ⟨d, ε⟩ ↦ ?_⟩
    have hsp := partnerDart_spec hR d; have hb := dartLabel_bounds hR d
    have hsign := hs d (R.partnerDart d) hsp.2.symm hsp.1.symm hb.1 hb.2
    simp only [edgeFlip_apply]
    cases h1 : s d.1 <;> cases h2 : s (R.partnerDart d).1 <;>
      cases h3 : R.dartSign d <;> cases ε <;> simp_all
  · rintro ⟨c, hS, hC, hE⟩
    have hstep : ∀ (d : R.Dart) (ε : Bool), c (R.vRot d, ε) = c (d, ε) := fun d ε ↦ by
      have h1 := hS (R.vRot d, !ε); have h2 := hC (d, true); have h3 := hS (d, true)
      cases ε <;> simp only [sideFlip_apply, cornerFlip_apply, ↓reduceIte, Bool.not_true,
        Bool.not_false] at h1 h2 h3
      · rw [h2, h3]
      · rw [h1, h2, Bool.not_not]
    have hpow : ∀ (n : ℤ) (d : R.Dart) (ε : Bool), c ((R.vRot ^ n) d, ε) = c (d, ε) :=
      fun n d ε ↦ by
        induction n using Int.induction_on generalizing d with
        | zero => simp
        | succ _ ih =>
          rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact (ih _).trans (hstep d ε)
        | pred _ ih =>
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
          exact (ih _).trans (by simpa using (hstep (R.vRot.symm d) ε).symm)
    let s : Fin R.vertexRotations.length → Bool :=
      fun v ↦ c (⟨v, ⟨0, vertex_length_pos hR v⟩⟩, true)
    have hc_eq : ∀ (d : R.Dart) (ε : Bool), c (d, ε) = (s d.1 == ε) := fun ⟨v, i⟩ ε ↦ by
      have hne : R.vertexRotations[v].length ≠ 0 := Nat.ne_of_gt (vertex_length_pos hR v)
      obtain ⟨n, hn⟩ := orbitCount_le_one_iff.mp
        (by rw [orbitCount_finRotate, ite_eq_right_iff.mpr fun h ↦ absurd h hne])
        ⟨0, vertex_length_pos hR v⟩ i
      have ht : c (⟨v, i⟩, true) = s v := by
        have hp := hpow n ⟨v, ⟨0, vertex_length_pos hR v⟩⟩ true
        rw [vRot_zpow] at hp; dsimp only at hp; rwa [hn] at hp
      cases ε
      · have hf := hS (⟨v, i⟩, true); simp only [sideFlip_apply, Bool.not_true] at hf
        rw [hf, ht]; cases s v <;> rfl
      · rw [ht]; cases s v <;> rfl
    refine ⟨s, fun d₁ d₂ hne hlab _ _ ↦ ?_⟩
    have hp : d₂ = R.partnerDart d₁ := eq_partnerDart_of_label_eq hR hlab.symm hne.symm
    have he := hE (d₁, true); simp only [edgeFlip_apply, ← hp, Bool.not_true] at he
    rw [hc_eq d₂, hc_eq d₁] at he
    cases h1 : s d₁.1 <;> cases h2 : s d₂.1 <;> cases h3 : R.dartSign d₁ <;> simp_all

/-! #### 2b. Section 7 Worked Examples and Switching-Invariance Witness (`atids3.tex:377-382`) -/

/-- **Section 7 Example 1 (`atids3.tex:377`)**: `R = {{1,1,2},{2,3,3}}`, `u = {+,+,+}` on `S²`. -/
@[expose] def rotationExampleS2 : RotationSystem where
  edgeCount := 3; vertexRotations := [[1, 1, 2], [2, 3, 3]]; edgeSigns := fun _ ↦ true
theorem rotationExampleS2_isClosedSurface : rotationExampleS2.IsClosedSurface :=
  rotationExampleS2.isClosedSurface_iff_checkClosedSurface.mpr (by decide)
theorem rotationExampleS2_allPositiveSigns : rotationExampleS2.AllPositiveSigns := fun _ _ _ ↦ rfl
theorem rotationExampleS2_isOrientable : rotationExampleS2.IsOrientable :=
  RotationSystem.isOrientable_of_allPositiveSigns rotationExampleS2_allPositiveSigns
theorem rotationExampleS2_isConnected :
    rotationExampleS2.IsConnected rotationExampleS2_isClosedSurface :=
  RotationSystem.isConnected_of_checkConnected rotationExampleS2_isClosedSurface (by decide)
theorem rotationExampleS2_faceCount :
    rotationExampleS2.faceCount rotationExampleS2_isClosedSurface = 3 := by
  rw [RotationSystem.faceCount_eq_computeFaceCount]; decide
theorem rotationExampleS2_eulerChar :
    rotationExampleS2.eulerChar rotationExampleS2_isClosedSurface = 2 := by
  rw [RotationSystem.eulerChar_def, rotationExampleS2_faceCount]; rfl
theorem rotationExampleS2_genus :
    rotationExampleS2.genus rotationExampleS2_isClosedSurface = 0 := by
  simp only [RotationSystem.genus_def, rotationExampleS2_isOrientable, ↓reduceIte,
    rotationExampleS2_eulerChar]; rfl

/-- **Section 7 Example 2 (`atids3.tex:382`)**: `R = {{1,1}}`, `u = {-}` on `ℝP²`. -/
@[expose] def rotationExampleRP2 : RotationSystem where
  edgeCount := 1; vertexRotations := [[1, 1]]; edgeSigns := fun _ ↦ false
theorem rotationExampleRP2_isClosedSurface : rotationExampleRP2.IsClosedSurface :=
  rotationExampleRP2.isClosedSurface_iff_checkClosedSurface.mpr (by decide)
theorem rotationExampleRP2_not_isOrientable : ¬ rotationExampleRP2.IsOrientable := by
  rw [RotationSystem.isOrientable_iff_checkOrientable]; decide
theorem rotationExampleRP2_isConnected :
    rotationExampleRP2.IsConnected rotationExampleRP2_isClosedSurface :=
  RotationSystem.isConnected_of_checkConnected rotationExampleRP2_isClosedSurface (by decide)
theorem rotationExampleRP2_faceCount :
    rotationExampleRP2.faceCount rotationExampleRP2_isClosedSurface = 1 := by
  rw [RotationSystem.faceCount_eq_computeFaceCount]; decide
theorem rotationExampleRP2_eulerChar :
    rotationExampleRP2.eulerChar rotationExampleRP2_isClosedSurface = 1 := by
  rw [RotationSystem.eulerChar_def, rotationExampleRP2_faceCount]; rfl
theorem rotationExampleRP2_genus :
    rotationExampleRP2.genus rotationExampleRP2_isClosedSurface = 1 := by
  simp only [RotationSystem.genus_def, rotationExampleRP2_not_isOrientable, ↓reduceIte,
    rotationExampleRP2_eulerChar]; rfl

/-- Switching-invariance check: `R = {{1},{1}}`, `u = {-}` is orientable (`S²`, `χ = 2`, `g = 0`)
despite not having all-`+` signs, via vertex-orientation switching. -/
@[expose] def sphereFlippedVertex : RotationSystem where
  edgeCount := 1; vertexRotations := [[1], [1]]; edgeSigns := fun _ ↦ false
theorem sphereFlippedVertex_isClosedSurface : sphereFlippedVertex.IsClosedSurface :=
  sphereFlippedVertex.isClosedSurface_iff_checkClosedSurface.mpr (by decide)
theorem sphereFlippedVertex_not_allPositiveSigns : ¬ sphereFlippedVertex.AllPositiveSigns :=
  fun h ↦ by have := h 1 le_rfl le_rfl; simp [sphereFlippedVertex] at this
theorem sphereFlippedVertex_isOrientable : sphereFlippedVertex.IsOrientable :=
  sphereFlippedVertex.isOrientable_iff_checkOrientable.mpr (by decide)
theorem sphereFlippedVertex_eulerChar :
    sphereFlippedVertex.eulerChar sphereFlippedVertex_isClosedSurface = 2 := by
  rw [RotationSystem.eulerChar_def, RotationSystem.faceCount_eq_computeFaceCount]; decide
theorem sphereFlippedVertex_genus :
    sphereFlippedVertex.genus sphereFlippedVertex_isClosedSurface = 0 := by
  simp only [RotationSystem.genus_def, sphereFlippedVertex_isOrientable, ↓reduceIte,
    sphereFlippedVertex_eulerChar]; rfl

end RotationSystems

/-! ### 3. Canonical Bridges to `TauCeti.RibbonGraph` and `TauCeti.SignedChordDiagram` -/

section CanonicalBridges

/-- Canonical `TauCeti.RibbonGraph` of a closed-surface rotation system `R`. -/
def RotationSystem.toRibbonGraph (R : RotationSystem) (hR : R.IsClosedSurface) :
    PaperLib.RibbonGraph.{0} where
  D := R.Dart; fintypeD := inferInstance; decidableEqD := inferInstance
  rot := R.vRot; edgeRev := (R.ePair hR).val; isPerfectMatching_edgeRev := (R.ePair hR).prop
theorem RotationSystem.toRibbonGraph_vertexCount (R : RotationSystem) (hR : R.IsClosedSurface) :
    (R.toRibbonGraph hR).vertexCount = R.vertexCount := by
  rw [RibbonGraph.vertexCount_eq_orbitCount, orbitCount_def]
  have hsc : ∀ d₁ d₂ : R.Dart, R.vRot.SameCycle d₁ d₂ ↔ d₁.1 = d₂.1 := fun ⟨v₁, i₁⟩ ⟨v₂, i₂⟩ ↦ by
    refine ⟨fun ⟨n, hn⟩ ↦ by simpa [vRot_zpow] using congrArg Sigma.fst hn, fun h ↦ ?_⟩
    subst h
    have hne : R.vertexRotations[v₁].length ≠ 0 := Nat.ne_of_gt (vertex_length_pos hR v₁)
    obtain ⟨n, hn⟩ := orbitCount_le_one_iff.mp
      (by rw [orbitCount_finRotate, ite_eq_right_iff.mpr fun h ↦ absurd h hne]) i₁ i₂
    exact ⟨n, by rw [vRot_zpow, hn]⟩
  have heq : Quotient (Equiv.Perm.SameCycle.setoid (R.toRibbonGraph hR).rot) ≃
      Fin R.vertexRotations.length :=
    Equiv.ofBijective (Quotient.lift Sigma.fst fun _ _ h ↦ (hsc _ _).mp h)
      ⟨fun a b hab ↦ Quotient.inductionOn₂ a b
          (fun x y h ↦ Quotient.sound ((hsc x y).mpr h)) hab,
       fun v ↦ ⟨Quotient.mk _ ⟨v, ⟨0, vertex_length_pos hR v⟩⟩, rfl⟩⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
theorem RotationSystem.toRibbonGraph_edgeCount (R : RotationSystem) (hR : R.IsClosedSurface) :
    (R.toRibbonGraph hR).edgeCount = R.edgeCount := by
  have h2 := (R.toRibbonGraph hR).two_mul_edgeCount
  have hcard : Fintype.card (R.toRibbonGraph hR).D = 2 * R.edgeCount := by
    change Fintype.card R.Dart = 2 * R.edgeCount; rw [R.card_dart, hR.1]
  omega
theorem RotationSystem.toRibbonGraph_isConnected_iff (R : RotationSystem)
    (hR : R.IsClosedSurface) : (R.toRibbonGraph hR).IsConnected ↔ R.IsConnected hR := by
  rw [RibbonGraph.isConnected_iff, R.isConnected_iff, RibbonGraph.monodromyGroup_def,
    R.monodromyGroup_def]; rfl
theorem RotationSystem.toRibbonGraph_faceCount (R : RotationSystem) (hR : R.IsClosedSurface)
    (hpos : R.AllPositiveSigns) : (R.toRibbonGraph hR).faceCount = R.faceCount hR := by
  rw [RibbonGraph.faceCount_eq_orbitCount_mul, R.faceCount_def]
  let e : R.Flag ≃ R.Dart ⊕ R.Dart :=
    { toFun := fun ⟨d, b⟩ ↦ if b then .inl d else .inr d
      invFun := Sum.elim (fun d ↦ (d, true)) (fun d ↦ (d, false))
      left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  have hsign : ∀ d : R.Dart, R.dartSign d = true := fun d ↦
    let hb := dartLabel_bounds hR d; hpos (R.dartLabel d) hb.1 hb.2
  have hconj : e.permCongr (R.faceStep hR) =
      Equiv.Perm.sumCongr ((R.ePair hR).val * R.vRot) ((R.ePair hR).val * R.vRot⁻¹) := by
    ext x; cases x <;> simp [e, Equiv.permCongr_apply, faceStep_apply, faceStepFun,
      cornerFlipFun, edgeFlipFun, hsign, Equiv.Perm.inv_def]
  have horb : orbitCount (R.faceStep hR) =
      orbitCount ((R.ePair hR).val * R.vRot) + orbitCount ((R.ePair hR).val * R.vRot⁻¹) := by
    rw [← Equiv.orbitCount_permCongr e, hconj, Equiv.Perm.orbitCount_sumCongr]
  have heinv : ((R.ePair hR).val)⁻¹ = (R.ePair hR).val :=
    inv_eq_iff_mul_eq_one.mpr (Equiv.ext (R.ePair hR).apply_apply)
  have hinv : orbitCount ((R.ePair hR).val * R.vRot⁻¹) =
      orbitCount ((R.ePair hR).val * R.vRot) := by
    conv_lhs => rw [orbitCount_mul_comm, ← heinv, ← mul_inv_rev, Equiv.Perm.orbitCount_inv]
  change orbitCount ((R.ePair hR).val * R.vRot) = orbitCount (R.faceStep hR) / 2
  rw [horb, hinv]; omega
theorem RotationSystem.toRibbonGraph_eulerChar (R : RotationSystem) (hR : R.IsClosedSurface)
    (hpos : R.AllPositiveSigns) : (R.toRibbonGraph hR).eulerChar = R.eulerChar hR := by
  rw [RibbonGraph.eulerChar_def, R.eulerChar_def, R.toRibbonGraph_vertexCount hR,
    R.toRibbonGraph_edgeCount hR, R.toRibbonGraph_faceCount hR hpos]
theorem RotationSystem.toRibbonGraph_genus (R : RotationSystem) (hR : R.IsClosedSurface)
    (hpos : R.AllPositiveSigns) : (R.toRibbonGraph hR).genus = R.genus hR := by
  simp only [RibbonGraph.genus_def, R.genus_def, R.isOrientable_of_allPositiveSigns hpos,
    ↓reduceIte, R.toRibbonGraph_eulerChar hR hpos]

/-! #### 3a. One-Vertex Rotation System Bridge to `TauCeti.SignedChordDiagram` -/
private theorem oneVertex_rot_length {R : RotationSystem} (hR : R.IsClosedSurface)
    (h1 : R.vertexRotations.length = 1) :
    (R.vertexRotations[0]'(by omega)).length = 2 * R.edgeCount := by
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp h1; simpa [hw] using hR.1
private theorem exists_dart_of_edge_mem {R : RotationSystem} (hR : R.IsClosedSurface)
    {e : ℕ} (he1 : 1 ≤ e) (hem : e ≤ R.edgeCount) : ∃ d : R.Dart, R.dartLabel d = e := by
  have hcnt := hR.2.2 e he1 hem
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos
    (by omega : 0 < (R.vertexRotations.flatten.filter (· = e)).length)
  have hxf := List.mem_filter.mp hx
  obtain ⟨d, _, hd⟩ := List.mem_map.mp
    ((allDarts_map_dartLabel R).symm ▸ (of_decide_eq_true hxf.2 ▸ hxf.1))
  exact ⟨d, hd⟩

/-- Canonical dart bijection `R.Dart ≃ Fin (2 * R.edgeCount)` for a 1-vertex rotation system. -/
def RotationSystem.oneVertexDartEquiv (R : RotationSystem) (hR : R.IsClosedSurface)
    (h1 : R.vertexRotations.length = 1) : R.Dart ≃ Fin (2 * R.edgeCount) where
  toFun d :=
    have hv : d.1 = ⟨0, by omega⟩ := Fin.ext (by omega)
    d.2.cast (by rw [hv]; exact oneVertex_rot_length hR h1)
  invFun p := ⟨⟨0, by omega⟩, p.cast (oneVertex_rot_length hR h1).symm⟩
  left_inv d := by
    rcases d with ⟨v, i⟩; have hv : v = ⟨0, by omega⟩ := Fin.ext (by omega); subst hv; rfl
  right_inv _ := by ext; rfl

/-- Canonical `TauCeti.SignedChordDiagram` of a 1-vertex closed-surface rotation system. -/
def RotationSystem.toSignedChordDiagram (R : RotationSystem) (hR : R.IsClosedSurface)
    (h1 : R.vertexRotations.length = 1) : TauCeti.SignedChordDiagram R.edgeCount where
  matching := PerfectMatching.congr (R.oneVertexDartEquiv hR h1) (R.ePair hR)
  sign p := R.dartSign ((R.oneVertexDartEquiv hR h1).symm p)
  sign_matching p := by
    rw [PerfectMatching.congr_val_apply, Equiv.symm_apply_apply, R.dartSign_ePair hR]
theorem RotationSystem.toSignedChordDiagram_stepPerm (R : RotationSystem) (hR : R.IsClosedSurface)
    (h1 : R.vertexRotations.length = 1) :
    ((R.oneVertexDartEquiv hR h1).prodCongr (Equiv.refl Bool)).permCongr (R.faceStep hR) =
      (R.toSignedChordDiagram hR h1).stepPerm := by
  have hrot : ∀ p : Fin (2 * R.edgeCount),
      R.oneVertexDartEquiv hR h1 (R.vRot ((R.oneVertexDartEquiv hR h1).symm p)) =
        finRotate (2 * R.edgeCount) p := fun p ↦ by
    ext; simp only [oneVertexDartEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, vRot,
      Equiv.sigmaCongrRight_apply, Fin.val_cast, val_finRotate]
    exact congrArg (fun n ↦ (p.1 + 1) % n) (oneVertex_rot_length hR h1)
  have hrotsymm : ∀ p : Fin (2 * R.edgeCount),
      R.oneVertexDartEquiv hR h1 (R.vRot.symm ((R.oneVertexDartEquiv hR h1).symm p)) =
        (finRotate (2 * R.edgeCount)).symm p := fun p ↦ (finRotate _).injective <| by
    rw [Equiv.apply_symm_apply, ← hrot, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  ext ⟨p, ε⟩
  · simp only [Equiv.permCongr_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
      Equiv.refl_apply, Prod.map_apply, faceStep_apply, faceStepFun, cornerFlipFun, edgeFlipFun,
      SignedChordDiagram.stepPerm_apply, SignedChordDiagram.arrivalPoint_apply,
      toSignedChordDiagram, PerfectMatching.congr_val_apply, ePair_apply]
    cases ε <;> simp only [Bool.false_eq_true, ↓reduceIte, ← hrot, ← hrotsymm,
      Equiv.symm_apply_apply]
  · simp only [Equiv.permCongr_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
      Equiv.refl_apply, Prod.map_apply, faceStep_apply, faceStepFun, cornerFlipFun, edgeFlipFun,
      SignedChordDiagram.stepPerm_apply, SignedChordDiagram.arrivalPoint_apply,
      toSignedChordDiagram]
    cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ← hrotsymm, Equiv.symm_apply_apply]
      cases R.dartSign (R.vRot.symm ((R.oneVertexDartEquiv hR h1).symm p)) <;> rfl
    · simp only [↓reduceIte, Bool.not_true, ← hrot, Equiv.symm_apply_apply]
      cases R.dartSign (R.vRot ((R.oneVertexDartEquiv hR h1).symm p)) <;> rfl
theorem RotationSystem.toSignedChordDiagram_boundaryCycleCount (R : RotationSystem)
    (hR : R.IsClosedSurface) (h1 : R.vertexRotations.length = 1) :
    (R.toSignedChordDiagram hR h1).boundaryCycleCount = R.faceCount hR := by
  have hpos : 0 < (R.vertexRotations[0]'(by omega)).length :=
    List.length_pos_iff.mpr (hR.2.1 _ (List.getElem_mem (by omega)))
  have hlen := oneVertex_rot_length hR h1
  rw [SignedChordDiagram.boundaryCycleCount_def,
    ite_eq_right_iff.mpr fun h ↦ by omega, ← R.toSignedChordDiagram_stepPerm hR h1,
    Equiv.orbitCount_permCongr, R.faceCount_def]
theorem RotationSystem.oneVertex_isOrientable_iff_allPositiveSigns (R : RotationSystem)
    (hR : R.IsClosedSurface) (h1 : R.vertexRotations.length = 1) :
    R.IsOrientable ↔ R.AllPositiveSigns := by
  refine ⟨fun ⟨s, hs⟩ e he1 hem ↦ ?_, R.isOrientable_of_allPositiveSigns⟩
  obtain ⟨d, rfl⟩ := exists_dart_of_edge_mem hR he1 hem
  have hsp := partnerDart_spec hR d
  have h := hs d (R.partnerDart d) hsp.2.symm hsp.1.symm he1 hem
  have hv : d.1 = (R.partnerDart d).1 := Fin.ext (by omega)
  rw [hv, beq_self_eq_true] at h; exact h.symm
theorem RotationSystem.toSignedChordDiagram_isOrientable_iff (R : RotationSystem)
    (hR : R.IsClosedSurface) (h1 : R.vertexRotations.length = 1) :
    (R.toSignedChordDiagram hR h1).IsOrientable ↔ R.IsOrientable := by
  rw [R.oneVertex_isOrientable_iff_allPositiveSigns hR h1, SignedChordDiagram.isOrientable_iff,
    allPositiveSigns_iff]
  refine ⟨fun hD e he1 hem ↦ ?_, fun hpos p ↦ ?_⟩
  · obtain ⟨d, rfl⟩ := exists_dart_of_edge_mem hR he1 hem
    simpa [toSignedChordDiagram, dartSign] using hD (R.oneVertexDartEquiv hR h1 d)
  · have hb := dartLabel_bounds hR ((R.oneVertexDartEquiv hR h1).symm p); exact hpos _ hb.1 hb.2

end CanonicalBridges

/-! ### 4. Multigraph Chord Diagrams, Codes, Nice Chord Diagrams `D(α)`, & Bridges
(`atids3.tex:388-417`) -/

section ChordDiagrams

universe u v w x y z

/-- **Section 8 Multigraph Chord Diagram (`atids3.tex:285, 390-395`)**: A finite `3`-regular
multigraph (`TauCeti.SerreGraph`) equipped with a distinguished Hamiltonian cycle visiting every
vertex exactly once along pairwise distinct undirected edges. -/
structure ChordDiagramGraph : Type (max (u + 1) (v + 1)) where
  /-- Underlying multigraph (one-dimensional cellular complex). -/
  graph : SerreGraph.{u, v}
  /-- Finiteness of the vertex set. -/
  finiteV : Finite graph.V
  /-- Finiteness of the dart set. -/
  finiteE : Finite graph.E
  /-- Every vertex has degree `3` (`atids3.tex:394`). -/
  isRegularThree : ∀ v : graph.V, graph.vertexDegree v = 3
  /-- Length `2n` of the distinguished Hamiltonian cycle. -/
  cycleLen : ℕ
  /-- Positivity of the cycle length. -/
  cycleLen_pos : 0 < cycleLen
  /-- Directed darts of the distinguished Hamiltonian cycle in cyclic order. -/
  cycle : Fin cycleLen → graph.E
  /-- Consecutive cycle darts meet head-to-tail around the cycle. -/
  cycle_tgt : ∀ i : Fin cycleLen,
    graph.tgt (cycle i) = graph.src (cycle (finRotate cycleLen i))
  /-- The Hamiltonian cycle visits every vertex exactly once (`atids3.tex:390`). -/
  cycle_src_bijective : Function.Bijective (fun i : Fin cycleLen ↦ graph.src (cycle i))
  /-- The Hamiltonian cycle traverses pairwise distinct undirected edges. -/
  cycle_geomEdge_injective :
    Function.Injective (fun i : Fin cycleLen ↦ graph.toGeomEdge (cycle i))

/-- Undirected edges belonging to the distinguished Hamiltonian cycle of `D`. -/
def ChordDiagramGraph.cycleEdgeSet (D : ChordDiagramGraph.{u, v}) : Set D.graph.GeomEdge :=
  Set.range fun i ↦ D.graph.toGeomEdge (D.cycle i)
@[simp] theorem ChordDiagramGraph.mem_cycleEdgeSet_iff (D : ChordDiagramGraph.{u, v})
    (e : D.graph.GeomEdge) :
    e ∈ D.cycleEdgeSet ↔ ∃ i : Fin D.cycleLen, D.graph.toGeomEdge (D.cycle i) = e := Iff.rfl

/-- **Isomorphism of Chord Diagrams (`atids3.tex:394`)**: Exists a multigraph isomorphism
`φ : D₁.graph.Iso D₂.graph` mapping the Hamiltonian cycle edges of `D₁` onto those of `D₂`. -/
def ChordDiagramGraph.IsIsomorphic (D₁ : ChordDiagramGraph.{u, v})
    (D₂ : ChordDiagramGraph.{w, x}) : Prop :=
  ∃ φ : D₁.graph.Iso D₂.graph,
    ∀ e : D₁.graph.GeomEdge, e ∈ D₁.cycleEdgeSet ↔ φ.geomEdgeEquiv e ∈ D₂.cycleEdgeSet
theorem ChordDiagramGraph.isIsomorphic_refl (D : ChordDiagramGraph.{u, v}) : D.IsIsomorphic D := by
  refine ⟨SerreGraph.Iso.refl D.graph, fun e ↦ ?_⟩
  obtain ⟨_, rfl⟩ := D.graph.toGeomEdge_surjective e
  rw [SerreGraph.Iso.geomEdgeEquiv_toGeomEdge, SerreGraph.Iso.refl_equivE]; rfl
theorem ChordDiagramGraph.IsIsomorphic.symm {D₁ : ChordDiagramGraph.{u, v}}
    {D₂ : ChordDiagramGraph.{w, x}} (h : D₁.IsIsomorphic D₂) : D₂.IsIsomorphic D₁ := by
  obtain ⟨φ, hφ⟩ := h; refine ⟨φ.symm, fun e ↦ ?_⟩
  have h1 := hφ (φ.geomEdgeEquiv.symm e); rw [Equiv.apply_symm_apply] at h1
  have hsymm : φ.symm.geomEdgeEquiv e = φ.geomEdgeEquiv.symm e := φ.geomEdgeEquiv.injective <| by
    obtain ⟨_, rfl⟩ := D₂.graph.toGeomEdge_surjective e
    rw [Equiv.apply_symm_apply, SerreGraph.Iso.geomEdgeEquiv_toGeomEdge,
      SerreGraph.Iso.geomEdgeEquiv_toGeomEdge, SerreGraph.Iso.symm_equivE, Equiv.apply_symm_apply]
  rw [hsymm]; exact h1.symm
theorem ChordDiagramGraph.IsIsomorphic.trans {D₁ : ChordDiagramGraph.{u, v}}
    {D₂ : ChordDiagramGraph.{w, x}} {D₃ : ChordDiagramGraph.{y, z}}
    (h₁ : D₁.IsIsomorphic D₂) (h₂ : D₂.IsIsomorphic D₃) : D₁.IsIsomorphic D₃ := by
  obtain ⟨φ, hφ⟩ := h₁; obtain ⟨ψ, hψ⟩ := h₂; refine ⟨φ.trans ψ, fun e ↦ ?_⟩
  have htr : (φ.trans ψ).geomEdgeEquiv e = ψ.geomEdgeEquiv (φ.geomEdgeEquiv e) := by
    obtain ⟨_, rfl⟩ := D₁.graph.toGeomEdge_surjective e
    simp [SerreGraph.Iso.geomEdgeEquiv_toGeomEdge]
  rw [htr, ← hψ, ← hφ]

/-- Bridge from a `3`-regular `SimpleGraph` with a Hamiltonian cycle to `ChordDiagramGraph`. -/
@[expose] def ChordDiagramGraph.ofSimpleGraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {base : V} (p : G.Walk base base) (hp : p.IsHamiltonianCycle) : ChordDiagramGraph.{u, u} where
  graph := G.toSerreGraph
  finiteV := inferInstanceAs (Finite V)
  finiteE := inferInstanceAs (Finite G.Dart)
  isRegularThree v := by rw [G.toSerreGraph_vertexDegree v]; exact hreg v
  cycleLen := p.length
  cycleLen_pos := by have := hp.isCycle.three_le_length; omega
  cycle i := ⟨(p.getVert i.1, p.getVert (i.1 + 1)), p.adj_getVert_succ i.2⟩
  cycle_tgt i := by
    change p.getVert (i.1 + 1) = p.getVert (finRotate p.length i).1
    rw [val_finRotate]
    by_cases hlt : i.1 + 1 < p.length
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i.1 + 1 = p.length := by omega
      rw [heq, Nat.mod_self, p.getVert_length, p.getVert_zero]
  cycle_src_bijective := by
    change Function.Bijective (fun i : Fin p.length ↦ p.getVert i.1)
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun v ↦ ?_, by rw [Fintype.card_fin, hp.length_eq]⟩
    obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem (hp.mem_support v)
    have hklen : k ≤ p.length := by have := p.length_support; omega
    have hgv : p.getVert k = v := by
      have hopt := p.getVert_eq_support_getElem? hklen
      rw [List.getElem?_eq_getElem hk, hkv] at hopt; exact Option.some.inj hopt
    by_cases hlt : k < p.length
    · exact ⟨⟨k, hlt⟩, hgv⟩
    · have hpos : 0 < p.length := by have := hp.isCycle.three_le_length; omega
      have hkeq : k = p.length := by omega
      exact ⟨⟨0, hpos⟩, by dsimp only; rw [p.getVert_zero, ← p.getVert_length, ← hkeq, hgv]⟩
  cycle_geomEdge_injective := fun i j hij ↦ by
    have hdarts : ∀ k : Fin p.length, p.darts[k.1]'(p.length_darts.symm ▸ k.2) =
        ⟨(p.getVert k.1, p.getVert (k.1 + 1)), p.adj_getVert_succ k.2⟩ := fun k ↦
      p.darts_getElem_eq_getVert k.1 (p.length_darts.symm ▸ k.2)
    have hedge : (p.darts[i.1]'(p.length_darts.symm ▸ i.2)).edge =
        (p.darts[j.1]'(p.length_darts.symm ▸ j.2)).edge := by
      rw [hdarts i, hdarts j]
      rcases G.toSerreGraph.toGeomEdge_eq_toGeomEdge_iff.mp hij with h | h
      · exact (congrArg SimpleGraph.Dart.edge h).symm
      · change _ = SimpleGraph.Dart.symm _ at h; rw [h, SimpleGraph.Dart.edge_symm]
    have hedg_eq : p.edges[i.1]'(p.length_edges.symm ▸ i.2) =
        p.edges[j.1]'(p.length_edges.symm ▸ j.2) := by
      simpa only [SimpleGraph.Walk.edges_eq_map_darts, List.getElem_map] using hedge
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp.isCycle.isTrail.edges_nodup).mp hedg_eq)

/-- Underlying multigraph `SerreGraph` of a nice chord diagram `m : PerfectMatching (Fin (2 * n))`,
working uniformly for every `n ≥ 1` (including `n = 1` with `2` vertices and `3` parallel edges). -/
@[expose] def chordDiagramSerreGraph {n : ℕ} (m : PerfectMatching (Fin (2 * n))) :
    SerreGraph.{0, 0} where
  V := Fin (2 * n)
  E := (Fin (2 * n) × Bool) ⊕ Fin (2 * n)
  src | .inl (i, true) => i | .inl (i, false) => finRotate (2 * n) i | .inr p => p
  rev | .inl (i, b) => .inl (i, !b) | .inr p => .inr (m.val p)
  rev_rev d := by rcases d with ⟨_, _ | _⟩ | p <;> simp [m.apply_apply]
  rev_ne d := by
    rcases d with ⟨_, _ | _⟩ | p
    · simp
    · simp
    · exact fun h ↦ m.apply_ne p (Sum.inr.inj h)

/-- Canonical multigraph `ChordDiagramGraph` of any nice chord diagram with `0 < n`. -/
@[expose] def ChordDiagramGraph.ofPerfectMatching {n : ℕ} (hn : 0 < n)
    (m : PerfectMatching (Fin (2 * n))) : ChordDiagramGraph.{0, 0} where
  graph := chordDiagramSerreGraph m
  finiteV := inferInstanceAs (Finite (Fin (2 * n)))
  finiteE := inferInstanceAs (Finite ((Fin (2 * n) × Bool) ⊕ Fin (2 * n)))
  isRegularThree v := by
    rw [SerreGraph.vertexDegree_def]
    let e : Fin 3 ≃ { d : (chordDiagramSerreGraph m).E // (chordDiagramSerreGraph m).src d = v } :=
      { toFun
          | 0 => ⟨.inl (v, true), rfl⟩
          | 1 => ⟨.inl ((finRotate (2 * n)).symm v, false), Equiv.apply_symm_apply _ v⟩
          | 2 => ⟨.inr v, rfl⟩
        invFun d := match d.1 with | .inl (_, true) => 0 | .inl (_, false) => 1 | .inr _ => 2
        left_inv k := by fin_cases k <;> rfl
        right_inv := fun ⟨d, hd⟩ ↦ by
          rcases d with ⟨i, _ | _⟩ | p
          · change finRotate (2 * n) i = v at hd
            apply Subtype.ext; dsimp only; rw [← hd, Equiv.symm_apply_apply]
          · change i = v at hd; apply Subtype.ext; dsimp only; rw [hd]
          · change p = v at hd; apply Subtype.ext; dsimp only; rw [hd] }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  cycleLen := 2 * n
  cycleLen_pos := by omega
  cycle i := .inl (i, true)
  cycle_tgt _ := rfl
  cycle_src_bijective := Function.bijective_id
  cycle_geomEdge_injective := fun _ _ h ↦ by
    rcases (chordDiagramSerreGraph m).toGeomEdge_eq_toGeomEdge_iff.mp h with h1 | h2
    · exact (Prod.mk.inj (Sum.inl.inj h1)).1.symm
    · cases (Prod.mk.inj (Sum.inl.inj h2)).2

/-! #### 4a. Chord Diagram Codes (`IsValidChordCode`) and Bridges to `TauCeti.IsChordCode` -/

/-- **Section 8 Chord Diagram Code (`atids3.tex:399`)**: A word `code : List ℕ` of length
`2 * chordCount` in which each label `1 ≤ c ≤ chordCount` appears exactly twice. -/
def IsValidChordCode (chordCount : ℕ) (code : List ℕ) : Prop :=
  code.length = 2 * chordCount ∧
    ∀ c : ℕ, 1 ≤ c → c ≤ chordCount → (code.filter (· = c)).length = 2
@[simp] theorem isValidChordCode_iff (chordCount : ℕ) (code : List ℕ) :
    IsValidChordCode chordCount code ↔
      code.length = 2 * chordCount ∧
        ∀ c : ℕ, 1 ≤ c → c ≤ chordCount → (code.filter (· = c)).length = 2 := Iff.rfl
theorem mem_bounds_of_isValidChordCode {n : ℕ} {code : List ℕ} (h : IsValidChordCode n code) :
    ∀ x ∈ code, 1 ≤ x ∧ x ≤ n := fun _ hx ↦ mem_range_of_length_eq_two_mul h.1 h.2 hx

/-- Convert a 1-indexed list chord code to a 0-indexed function `Fin (2 * n) → Fin n`. -/
def chordCodeToFin {n : ℕ} (code : List ℕ) (hlen : code.length = 2 * n)
    (hbnd : ∀ x ∈ code, 1 ≤ x ∧ x ≤ n) : Fin (2 * n) → Fin n :=
  fun p ↦ ⟨code[p.1]'(by omega) - 1, by
    have h := hbnd (code[p.1]'(by omega)) (List.getElem_mem _); omega⟩

/-- Convert a 0-indexed function `Fin (2 * n) → Fin n` to a 1-indexed list chord code. -/
def chordCodeOfFin {n : ℕ} (c : Fin (2 * n) → Fin n) : List ℕ :=
  (List.finRange (2 * n)).map fun p ↦ (c p).1 + 1
theorem chordCodeToFin_chordCodeOfFin {n : ℕ} (c : Fin (2 * n) → Fin n)
    (hlen : (chordCodeOfFin c).length = 2 * n)
    (hbnd : ∀ x ∈ chordCodeOfFin c, 1 ≤ x ∧ x ≤ n) :
    chordCodeToFin (chordCodeOfFin c) hlen hbnd = c :=
  funext fun p ↦ Fin.ext (by simp [chordCodeToFin, chordCodeOfFin])
private theorem card_filter_chordCodeToFin {n : ℕ} (code : List ℕ) (hlen : code.length = 2 * n)
    (hbnd : ∀ x ∈ code, 1 ≤ x ∧ x ≤ n) (i : Fin n) :
    (Finset.univ.filter fun p : Fin (2 * n) ↦ chordCodeToFin code hlen hbnd p = i).card =
      (code.filter (· = i.1 + 1)).length := by
  rw [length_filter_eq_card_fin_filter]
  let e : Fin (2 * n) ≃ Fin code.length := finCongr hlen.symm
  refine Finset.card_bij (fun p _ ↦ e p) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hp ⊢
    have hpb := hbnd (code[p.1]'(by omega)) (List.getElem_mem _)
    have hval := congrArg Fin.val hp; simp only [chordCodeToFin] at hval
    change code[p.1]'(by omega) = i.1 + 1; omega
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hq
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext; simp only [chordCodeToFin, e, finCongr_symm, finCongr_apply, Fin.val_cast]
    change code[q] - 1 = i.1; rw [hq]; omega

/-- Exact equivalence between 1-indexed `IsValidChordCode` and canonical `TauCeti.IsChordCode`. -/
theorem isValidChordCode_iff_tauCeti_isChordCode (n : ℕ) (code : List ℕ) :
    IsValidChordCode n code ↔
      ∃ (hlen : code.length = 2 * n) (hbnd : ∀ x ∈ code, 1 ≤ x ∧ x ≤ n),
        TauCeti.IsChordCode (chordCodeToFin code hlen hbnd) := by
  refine ⟨fun h ↦ ⟨h.1, mem_bounds_of_isValidChordCode h, ?_⟩, fun ⟨hlen, hbnd, hc⟩ ↦ ?_⟩
  · rw [TauCeti.isChordCode_iff]
    exact fun i ↦ by rw [card_filter_chordCodeToFin]; exact h.2 (i.1 + 1) (by omega) (by omega)
  · refine ⟨hlen, fun k hk1 hkn ↦ ?_⟩
    have hi := (TauCeti.isChordCode_iff _).mp hc ⟨k - 1, by omega⟩
    rwa [card_filter_chordCodeToFin, Nat.sub_add_cancel hk1] at hi
theorem isValidChordCode_chordCodeOfFin_iff {n : ℕ} (c : Fin (2 * n) → Fin n) :
    IsValidChordCode n (chordCodeOfFin c) ↔ TauCeti.IsChordCode c := by
  rw [isValidChordCode_iff_tauCeti_isChordCode]
  refine ⟨fun ⟨hlen, hbnd, hc⟩ ↦ by rwa [chordCodeToFin_chordCodeOfFin c hlen hbnd] at hc,
    fun hc ↦ ?_⟩
  have hlen : (chordCodeOfFin c).length = 2 * n := by simp [chordCodeOfFin]
  have hbnd : ∀ x ∈ chordCodeOfFin c, 1 ≤ x ∧ x ≤ n := fun x hx ↦ by
    simp only [chordCodeOfFin, List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨p, rfl⟩ := hx; exact ⟨by omega, (c p).2⟩
  exact ⟨hlen, hbnd, by rwa [chordCodeToFin_chordCodeOfFin c hlen hbnd]⟩
theorem isChordCode_of_isValidChordCode {n : ℕ} {code : List ℕ}
    (hcode : IsValidChordCode n code) :
    TauCeti.IsChordCode (chordCodeToFin code ((isValidChordCode_iff n code).mp hcode).1
      (mem_bounds_of_isValidChordCode hcode)) := by
  rw [TauCeti.isChordCode_iff]
  exact fun i ↦ by
    rw [card_filter_chordCodeToFin]
    exact ((isValidChordCode_iff n code).mp hcode).2 (i.1 + 1) (by omega) (by omega)

/-- Canonical `PerfectMatching (Fin (2 * n))` extracted from a valid 1-indexed chord code. -/
def matchingOfValidChordCode {n : ℕ} (code : List ℕ) (hcode : IsValidChordCode n code) :
    PerfectMatching (Fin (2 * n)) :=
  TauCeti.matchingOfChordCode
    (chordCodeToFin code ((isValidChordCode_iff n code).mp hcode).1
      (mem_bounds_of_isValidChordCode hcode))
    (isChordCode_of_isValidChordCode hcode)

/-- Canonical 1-indexed RGS chord code extracted from a nice chord diagram `m`. -/
def validChordCodeOfMatching {n : ℕ} (m : PerfectMatching (Fin (2 * n))) : List ℕ :=
  chordCodeOfFin (TauCeti.rgsCodeOfMatching m)
theorem isValidChordCode_validChordCodeOfMatching {n : ℕ} (m : PerfectMatching (Fin (2 * n))) :
    IsValidChordCode n (validChordCodeOfMatching m) :=
  (isValidChordCode_chordCodeOfFin_iff _).mpr (TauCeti.isRGSCode_rgsCodeOfMatching m).isChordCode
theorem matchingOfValidChordCode_validChordCodeOfMatching {n : ℕ}
    (m : PerfectMatching (Fin (2 * n))) :
    matchingOfValidChordCode (validChordCodeOfMatching m)
      (isValidChordCode_validChordCodeOfMatching m) = m := by
  have hcode := isValidChordCode_validChordCodeOfMatching m
  have hfin : chordCodeToFin (validChordCodeOfMatching m) hcode.1
      (mem_bounds_of_isValidChordCode hcode) = TauCeti.rgsCodeOfMatching m :=
    chordCodeToFin_chordCodeOfFin (TauCeti.rgsCodeOfMatching m) _ _
  have h1 : matchingOfValidChordCode (validChordCodeOfMatching m) hcode =
      TauCeti.matchingOfChordCode (TauCeti.rgsCodeOfMatching m)
        (TauCeti.isRGSCode_rgsCodeOfMatching m).isChordCode := by
    unfold matchingOfValidChordCode; congr 1
  rw [h1]
  have hc := (TauCeti.isRGSCode_rgsCodeOfMatching m).isChordCode
  have hsymm : (TauCeti.rgsCodeEquivPerfectMatching n).symm m =
      ⟨TauCeti.rgsCodeOfMatching m, TauCeti.isRGSCode_rgsCodeOfMatching m⟩ :=
    Subtype.ext (TauCeti.rgsCodeEquivPerfectMatching_symm_apply m)
  suffices h2 : TauCeti.matchingOfChordCode (TauCeti.rgsCodeOfMatching m) hc =
      TauCeti.rgsCodeEquivPerfectMatching n ((TauCeti.rgsCodeEquivPerfectMatching n).symm m) by
    rw [h2, Equiv.apply_symm_apply]
  rw [hsymm]; apply Subtype.ext; ext p
  rcases TauCeti.eq_firstOcc_or_eq_secondOcc hc (p := p) (i := TauCeti.rgsCodeOfMatching m p) rfl
    with hp | hp
  · rw [hp, TauCeti.matchingOfChordCode_firstOcc,
      TauCeti.rgsCodeEquivPerfectMatching_apply_firstOcc]
  · rw [hp, TauCeti.matchingOfChordCode_secondOcc,
      TauCeti.rgsCodeEquivPerfectMatching_apply_secondOcc]
theorem validChordCodeOfMatching_matchingOfValidChordCode_eq_rgsNormalize {n : ℕ}
    (code : List ℕ) (hcode : IsValidChordCode n code) :
    validChordCodeOfMatching (matchingOfValidChordCode code hcode) =
      chordCodeOfFin
        (TauCeti.rgsNormalize
          (chordCodeToFin code ((isValidChordCode_iff n code).mp hcode).1
            (mem_bounds_of_isValidChordCode hcode))
          (isChordCode_of_isValidChordCode hcode)).val := by
  simp only [validChordCodeOfMatching, matchingOfValidChordCode, TauCeti.rgsNormalize_val]

/-- **Section 8 Worked Chord Diagram Code (`atids3.tex:401`)**: `Ch = {1, 2, 1, 2}`. -/
def chordCodeCrossing2 : List ℕ := [1, 2, 1, 2]
theorem chordCodeCrossing2_isValid : IsValidChordCode 2 chordCodeCrossing2 := by
  refine ⟨rfl, fun c hc1 hc2 ↦ ?_⟩
  rcases c with _ | _ | _ | c <;> simp [chordCodeCrossing2] at hc1 hc2 ⊢

/-! #### 4b. One-Vertex Rotation System ↔ Chord Diagram Code (`atids3.tex:403`) -/

/-- **Section 8 One-Vertex Correspondence (`atids3.tex:403`)**: A 1-vertex rotation system
`R = ⟨m, [code], u⟩` with `0 < m` satisfies `IsClosedSurface` iff `code` is a valid chord code. -/
theorem RotationSystem.oneVertex_isClosedSurface_iff_isValidChordCode (R : RotationSystem)
    {code : List ℕ} (hw : R.vertexRotations = [code]) (hm : 0 < R.edgeCount) :
    R.IsClosedSurface ↔ IsValidChordCode R.edgeCount code := by
  simp only [isClosedSurface_iff, isValidChordCode_iff, hw, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.mem_singleton, forall_eq]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun hnil ↦ by rw [hnil, List.length_nil] at h1; omega, h2⟩⟩

/-- **Coincidence of Chord Diagram and One-Vertex Rotation System (`atids3.tex:403`)**: For any
1-vertex closed-surface rotation system with rotation word `code`, the chord matching of
`R.toSignedChordDiagram` equals `matchingOfValidChordCode code`. -/
theorem RotationSystem.toSignedChordDiagram_matching_eq_matchingOfValidChordCode
    (R : RotationSystem) {code : List ℕ} (hw : R.vertexRotations = [code])
    (hR : R.IsClosedSurface) :
    let h1 : R.vertexRotations.length = 1 := by simp [hw]
    let hm : 0 < R.edgeCount := by
      have hpos : 0 < code.length :=
        List.length_pos_iff.mpr (hR.2.1 code (hw ▸ List.mem_singleton_self code))
      have hflat := hR.1; simp [hw] at hflat; omega
    (R.toSignedChordDiagram hR h1).matching =
      matchingOfValidChordCode code
        ((R.oneVertex_isClosedSurface_iff_isValidChordCode hw hm).mp hR) := by
  rcases R with ⟨m, vr, u⟩; dsimp only at hw; subst hw; intro h1 hm
  let R₀ : RotationSystem := ⟨m, [code], u⟩
  have hcode := (R₀.oneVertex_isClosedSurface_iff_isValidChordCode rfl hm).mp hR
  set c := chordCodeToFin code hcode.1 (mem_bounds_of_isValidChordCode hcode)
  have hc : TauCeti.IsChordCode c := isChordCode_of_isValidChordCode hcode
  have hlen : code.length = 2 * m := hcode.1
  have hlabel : ∀ p : Fin (2 * m),
      R₀.dartLabel ((R₀.oneVertexDartEquiv hR h1).symm p) = (c p).1 + 1 := fun p ↦ by
    have hpb := mem_bounds_of_isValidChordCode hcode _ (List.getElem_mem (by omega : p.1 < _))
    change code[p.1]'(by omega) = (code[p.1]'(by omega) - 1) + 1; omega
  apply Subtype.ext; apply Equiv.ext; intro p
  set q := (R₀.toSignedChordDiagram hR h1).matching.val p
  set q' := (matchingOfValidChordCode code hcode).val p
  have hqne : q ≠ p := (R₀.toSignedChordDiagram hR h1).matching.apply_ne p
  have hq'ne : q' ≠ p := (matchingOfValidChordCode code hcode).apply_ne p
  have hcq : c q = c p := by
    have hdl : R₀.dartLabel ((R₀.oneVertexDartEquiv hR h1).symm q) =
        R₀.dartLabel ((R₀.oneVertexDartEquiv hR h1).symm p) := by
      simp only [q, RotationSystem.toSignedChordDiagram, PerfectMatching.congr_val_apply,
        Equiv.symm_apply_apply, RotationSystem.dartLabel_ePair]
    rw [hlabel q, hlabel p] at hdl; exact Fin.ext (by omega)
  have hcq' : c q' = c p := TauCeti.chordCode_matchingOfChordCode c hc p
  change q = q'
  rcases TauCeti.eq_firstOcc_or_eq_secondOcc hc (p := p) (i := c p) rfl with hp | hp <;>
    rcases TauCeti.eq_firstOcc_or_eq_secondOcc hc hcq with hq | hq <;>
    rcases TauCeti.eq_firstOcc_or_eq_secondOcc hc hcq' with hq' | hq'
  all_goals first
    | exact hq.trans hq'.symm
    | exact absurd (hq.trans hp.symm) hqne
    | exact absurd (hq'.trans hp.symm) hq'ne

/-! #### 4c. Nice Chord Diagrams `D(α)`, Cyclic Equivalence, and Planarity (`atids3.tex:408-416`) -/

/-- **Section 8 Nice Chord Diagram `D(α)` (`atids3.tex:408-416`)**: A fixed-point-free involution
`α : Equiv.Perm (Fin (2 * n))` (`TauCeti.IsPerfectMatching α`). -/
def IsNiceChordDiagram {n : ℕ} (α : Equiv.Perm (Fin (2 * n))) : Prop :=
  TauCeti.IsPerfectMatching α
@[simp] theorem isNiceChordDiagram_iff {n : ℕ} (α : Equiv.Perm (Fin (2 * n))) :
    IsNiceChordDiagram α ↔ TauCeti.IsPerfectMatching α := Iff.rfl

/-- Two nice chord diagrams are cyclically equivalent (`atids3.tex:412`) when conjugate by a
cyclic rotation `finRotate (2 * n) ^ k`. -/
def AreNiceChordDiagramsCyclicallyEquivalent {n : ℕ} (α₁ α₂ : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∃ k : ℕ, ((finRotate (2 * n)) ^ k).permCongr α₁ = α₂
theorem areNiceChordDiagramsCyclicallyEquivalent_iff {n : ℕ}
    (α₁ α₂ : Equiv.Perm (Fin (2 * n))) :
    AreNiceChordDiagramsCyclicallyEquivalent α₁ α₂ ↔
      ∃ k : ℕ, ((finRotate (2 * n)) ^ k).permCongr α₁ = α₂ := Iff.rfl

/-- Cyclically equivalent nice chord diagrams induce isomorphic multigraph `ChordDiagramGraph`s
(`atids3.tex:394, 412`). -/
theorem ChordDiagramGraph.ofPerfectMatching_isIsomorphic_of_cyclicallyEquivalent {n : ℕ}
    (hn : 0 < n) {m₁ m₂ : PerfectMatching (Fin (2 * n))}
    (heq : AreNiceChordDiagramsCyclicallyEquivalent m₁.val m₂.val) :
    (ChordDiagramGraph.ofPerfectMatching hn m₁).IsIsomorphic
      (ChordDiagramGraph.ofPerfectMatching hn m₂) := by
  obtain ⟨k, hk⟩ := heq
  set r : Equiv.Perm (Fin (2 * n)) := (finRotate (2 * n)) ^ k
  have hr_rot : ∀ i : Fin (2 * n), r (finRotate (2 * n) i) = finRotate (2 * n) (r i) := fun i ↦
    DFunLike.congr_fun ((Commute.refl (finRotate (2 * n))).pow_left k) i
  have hr_m : ∀ p : Fin (2 * n), r (m₁.val p) = m₂.val (r p) := fun p ↦ by
    simpa [Equiv.permCongr_apply] using DFunLike.congr_fun hk (r p)
  let φ : (ChordDiagramGraph.ofPerfectMatching hn m₁).graph.Iso
      (ChordDiagramGraph.ofPerfectMatching hn m₂).graph :=
    { equivV := r
      equivE := (r.prodCongr (Equiv.refl Bool)).sumCongr r
      map_src
        | .inl (i, false) => (hr_rot i).symm
        | .inl (_, true) => rfl
        | .inr _ => rfl
      map_rev
        | .inl _ => rfl
        | .inr p => congrArg Sum.inr (hr_m p) }
  refine ⟨φ, fun e ↦ ?_⟩
  obtain ⟨d, rfl⟩ := (ChordDiagramGraph.ofPerfectMatching hn m₁).graph.toGeomEdge_surjective e
  rw [SerreGraph.Iso.geomEdgeEquiv_toGeomEdge]
  rcases d with ⟨i, b⟩ | p
  · refine ⟨fun _ ↦ ⟨r i, ?_⟩, fun _ ↦ ⟨i, ?_⟩⟩
    · cases b with
      | false => exact ((chordDiagramSerreGraph m₂).toGeomEdge_eq_toGeomEdge_iff).2 (Or.inr rfl)
      | true => rfl
    · cases b with
      | false => exact ((chordDiagramSerreGraph m₁).toGeomEdge_eq_toGeomEdge_iff).2 (Or.inr rfl)
      | true => rfl
  · refine ⟨fun ⟨_, hi⟩ ↦ ?_, fun ⟨_, hi⟩ ↦ ?_⟩
    · rcases (chordDiagramSerreGraph m₁).toGeomEdge_eq_toGeomEdge_iff.mp hi with h | h <;> cases h
    · rcases (chordDiagramSerreGraph m₂).toGeomEdge_eq_toGeomEdge_iff.mp hi with h | h <;> cases h

/-- **Section 8 Worked Permutation `α₁ = (1,6)(2,8)(3,7)(4,5)` (`atids3.tex:413`)**. -/
def permAlpha1 : Equiv.Perm (Fin 8) :=
  Equiv.swap 0 5 * Equiv.swap 1 7 * Equiv.swap 2 6 * Equiv.swap 3 4

/-- **Section 8 Worked Permutation `α₂ = (1,7)(2,6)(3,4)(5,8)` (`atids3.tex:414`)**. -/
def permAlpha2 : Equiv.Perm (Fin 8) :=
  Equiv.swap 0 6 * Equiv.swap 1 5 * Equiv.swap 2 3 * Equiv.swap 4 7
theorem permAlpha1_isNiceChordDiagram : @IsNiceChordDiagram 4 permAlpha1 := by
  rw [isNiceChordDiagram_iff, TauCeti.isPerfectMatching_iff]
  exact ⟨fun x ↦ by fin_cases x <;> decide, fun x ↦ by fin_cases x <;> decide⟩
theorem permAlpha2_isNiceChordDiagram : @IsNiceChordDiagram 4 permAlpha2 := by
  rw [isNiceChordDiagram_iff, TauCeti.isPerfectMatching_iff]
  exact ⟨fun x ↦ by fin_cases x <;> decide, fun x ↦ by fin_cases x <;> decide⟩

/-- `α₁` and `α₂` define the same chord diagram (`atids3.tex:413-414`): rotating by `7` steps
conjugates `α₁` into `α₂`. -/
theorem permAlpha1_cyclicallyEquivalent_permAlpha2 :
    @AreNiceChordDiagramsCyclicallyEquivalent 4 permAlpha1 permAlpha2 := by
  refine ⟨7, Equiv.ext fun x ↦ ?_⟩
  simp only [Equiv.permCongr_apply, pow_succ, pow_zero, Equiv.Perm.mul_apply,
    Equiv.Perm.one_apply, finRotate_apply]
  fin_cases x <;> decide
theorem permAlpha1_chordDiagramGraph_isIsomorphic_permAlpha2 :
    (ChordDiagramGraph.ofPerfectMatching (n := 4) (by decide)
      ⟨permAlpha1, (isNiceChordDiagram_iff _).mp permAlpha1_isNiceChordDiagram⟩).IsIsomorphic
    (ChordDiagramGraph.ofPerfectMatching (n := 4) (by decide)
      ⟨permAlpha2, (isNiceChordDiagram_iff _).mp permAlpha2_isNiceChordDiagram⟩) :=
  ChordDiagramGraph.ofPerfectMatching_isIsomorphic_of_cyclicallyEquivalent (by decide)
    permAlpha1_cyclicallyEquivalent_permAlpha2

/-- **Planarity Criterion for One-Vertex Nice Chord Diagrams (`atids3.tex:403`)**: `α` embeds in
`S²` (`n + 1` boundary face cycles for `finRotate (2 * n) * α`) iff `α.IsNoncrossingMatching`. -/
theorem niceChordDiagram_sphere_boundary_iff {n : ℕ} [NeZero n] {α : Equiv.Perm (Fin (2 * n))}
    (hα : IsNiceChordDiagram α) :
    orbitCount (finRotate (2 * n) * α) = n + 1 ↔ α.IsNoncrossingMatching :=
  hα.orbitCount_finRotate_mul_eq_iff

/-! #### 4d. Multigraph and Simple-Graph Chord Diagram Witnesses -/

/-- Genuine non-simple multigraph chord diagram for `Ch₁ = {1, 1}` (`n = 1`): `2` vertices
connected by `3` parallel edges (`2` cycle edges plus `1` chord edge). -/
def singleChordDiagramGraph : ChordDiagramGraph.{0, 0} :=
  ChordDiagramGraph.ofPerfectMatching (n := 1) (by decide)
    (PerfectMatching.mk (Equiv.swap 0 1)
      (fun x ↦ by fin_cases x <;> decide) (fun x ↦ by fin_cases x <;> decide))
theorem singleChordDiagramGraph_cycleLen : singleChordDiagramGraph.cycleLen = 2 := by rfl

/-- Simple-graph witness via `ChordDiagramGraph.ofSimpleGraph`: `K₄` on `Fin 4` with Hamiltonian
cycle `0 → 1 → 2 → 3 → 0` and crossing chords `{0, 2}`, `{1, 3}` (`Ch = {1, 2, 1, 2}`). -/
@[expose] def k4ChordDiagramGraph : ChordDiagramGraph.{0, 0} :=
  ChordDiagramGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    (fun v ↦ by fin_cases v <;> decide)
    (SimpleGraph.Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 0 1 by decide) <|
     SimpleGraph.Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 1 2 by decide) <|
     SimpleGraph.Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 2 3 by decide) <|
     SimpleGraph.Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 3 0 by decide) <|
     SimpleGraph.Walk.nil)
    (by
      refine ⟨⟨⟨?_, fun h ↦ by cases h⟩, ?_⟩, fun v ↦ ?_⟩
      · simp only [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons,
          SimpleGraph.Walk.edges_nil]; decide
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
        decide
      · fin_cases v <;> simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil])
private def crossing2Perm : Equiv.Perm (Fin (2 * 2)) :=
  Equiv.swap 0 2 * Equiv.swap 1 3
private def crossing2Matching : PerfectMatching (Fin (2 * 2)) :=
  PerfectMatching.mk crossing2Perm
    (fun x ↦ by fin_cases x <;> decide) (fun x ↦ by fin_cases x <;> decide)
private theorem crossing2Matching_val : crossing2Matching.val = crossing2Perm :=
  PerfectMatching.val_mk _ _ _
private theorem matchingOfValidChordCode_crossing2_eq :
    matchingOfValidChordCode chordCodeCrossing2 chordCodeCrossing2_isValid = crossing2Matching := by
  set m := matchingOfValidChordCode chordCodeCrossing2 chordCodeCrossing2_isValid
  apply Subtype.ext; apply Equiv.ext; intro p; rw [crossing2Matching_val]
  have hcp := TauCeti.chordCode_matchingOfChordCode _
    (isChordCode_of_isValidChordCode chordCodeCrossing2_isValid) p
  have hne := m.apply_ne p
  have hm : ∀ q : Fin 4, q = m.val p →
      chordCodeToFin chordCodeCrossing2 chordCodeCrossing2_isValid.1
        (mem_bounds_of_isValidChordCode chordCodeCrossing2_isValid) q =
      chordCodeToFin chordCodeCrossing2 chordCodeCrossing2_isValid.1
        (mem_bounds_of_isValidChordCode chordCodeCrossing2_isValid) p := fun q hq ↦ hq ▸ hcp
  fin_cases p <;> (generalize hq : m.val _ = q at hne hm ⊢; fin_cases q <;>
    first
      | exact absurd rfl hne
      | decide
      | (have := hm _ rfl; simp [chordCodeToFin, chordCodeCrossing2] at this))
private def k4ToCrossE (d : (⊤ : SimpleGraph (Fin 4)).Dart) : (Fin 4 × Bool) ⊕ Fin 4 :=
  if d.snd = finRotate 4 d.fst then .inl (d.fst, true)
  else if d.fst = finRotate 4 d.snd then .inl (d.snd, false)
  else .inr d.fst
private def crossToK4E : (Fin 4 × Bool) ⊕ Fin 4 → (⊤ : SimpleGraph (Fin 4)).Dart
  | .inl (i, true) => ⟨(i, finRotate 4 i), by fin_cases i <;> decide⟩
  | .inl (i, false) => ⟨(finRotate 4 i, i), by fin_cases i <;> decide⟩
  | .inr p => ⟨(p, crossing2Perm p), by fin_cases p <;> decide⟩
theorem k4ChordDiagramGraph_isIsomorphic_crossing2 :
    k4ChordDiagramGraph.IsIsomorphic
      (ChordDiagramGraph.ofPerfectMatching (n := 2) (by decide)
        (matchingOfValidChordCode chordCodeCrossing2 chordCodeCrossing2_isValid)) := by
  rw [matchingOfValidChordCode_crossing2_eq]
  let φ : k4ChordDiagramGraph.graph.Iso
      (ChordDiagramGraph.ofPerfectMatching (n := 2) (by decide) crossing2Matching).graph :=
    { equivV := Equiv.refl (Fin 4)
      equivE :=
        { toFun := k4ToCrossE, invFun := crossToK4E,
          left_inv := fun ⟨⟨u, v⟩, huv⟩ ↦ by
            apply SimpleGraph.Dart.ext; fin_cases u <;> fin_cases v
            all_goals first | exact absurd rfl huv | rfl
          right_inv := fun d ↦ by rcases d with ⟨i, _ | _⟩ | i <;> fin_cases i <;> rfl }
      map_src := fun ⟨⟨u, v⟩, huv⟩ ↦ by
        fin_cases u <;> fin_cases v; all_goals first | exact absurd rfl huv | rfl
      map_rev := fun ⟨⟨u, v⟩, huv⟩ ↦ by
        change k4ToCrossE ⟨(v, u), _⟩ =
          (chordDiagramSerreGraph crossing2Matching).rev (k4ToCrossE ⟨(u, v), huv⟩)
        simp only [chordDiagramSerreGraph, crossing2Matching_val]
        fin_cases u <;> fin_cases v; all_goals first | exact absurd rfl huv | rfl }
  have hk4 : ∀ d : (⊤ : SimpleGraph (Fin 4)).Dart,
      k4ChordDiagramGraph.graph.toGeomEdge d ∈ k4ChordDiagramGraph.cycleEdgeSet ↔
        d.snd = finRotate 4 d.fst ∨ d.fst = finRotate 4 d.snd := fun ⟨⟨u, v⟩, huv⟩ ↦ by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases k4ChordDiagramGraph.graph.toGeomEdge_eq_toGeomEdge_iff.mp hi with h | h <;>
        (have hp := congrArg SimpleGraph.Dart.toProd h
         fin_cases i <;>
           (dsimp only [k4ChordDiagramGraph, ChordDiagramGraph.ofSimpleGraph] at hp
            rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; dsimp only; decide))
    · rcases h with h | h
      · refine ⟨u, (k4ChordDiagramGraph.graph.toGeomEdge_eq_toGeomEdge_iff).2 (Or.inl ?_)⟩
        apply SimpleGraph.Dart.ext; fin_cases u <;> fin_cases v <;>
          simp_all [k4ChordDiagramGraph, ChordDiagramGraph.ofSimpleGraph]
      · refine ⟨v, (k4ChordDiagramGraph.graph.toGeomEdge_eq_toGeomEdge_iff).2 (Or.inr ?_)⟩
        apply SimpleGraph.Dart.ext; fin_cases u <;> fin_cases v <;>
          simp_all [k4ChordDiagramGraph, ChordDiagramGraph.ofSimpleGraph]
  have hcr : ∀ d : (chordDiagramSerreGraph crossing2Matching).E,
      (ChordDiagramGraph.ofPerfectMatching Nat.zero_lt_two crossing2Matching).graph.toGeomEdge d ∈
        (ChordDiagramGraph.ofPerfectMatching Nat.zero_lt_two crossing2Matching).cycleEdgeSet ↔
        d.isLeft = true := fun d ↦ by
    rcases d with ⟨i, b⟩ | p
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨i, ?_⟩⟩
      cases b with
      | false => exact ((chordDiagramSerreGraph _).toGeomEdge_eq_toGeomEdge_iff).2 (Or.inr rfl)
      | true => rfl
    · refine ⟨fun ⟨_, hi⟩ ↦ ?_, fun h ↦ by cases h⟩
      rcases (chordDiagramSerreGraph _).toGeomEdge_eq_toGeomEdge_iff.mp hi with h | h <;> cases h
  refine ⟨φ, fun e ↦ ?_⟩
  obtain ⟨d, rfl⟩ := k4ChordDiagramGraph.graph.toGeomEdge_surjective e
  rw [SerreGraph.Iso.geomEdgeEquiv_toGeomEdge, hk4 d, hcr (φ.equivE d)]
  change (d.snd = finRotate 4 d.fst ∨ d.fst = finRotate 4 d.snd) ↔ (k4ToCrossE d).isLeft = true
  unfold k4ToCrossE
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, iff_false, not_or]; exact ⟨h1, h2⟩

end ChordDiagrams

end Papers.arxiv_2502_09958
