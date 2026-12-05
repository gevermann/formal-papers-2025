module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra N. Bhat, Cristian Cobeli, Shuta
   Iwai, Zimeng Ye, Alexandru Zaharescu, "Twisted aughts of alternating involutions",
   arXiv:2509.17838, https://arxiv.org/abs/2509.17838v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2509_17838.Involutions
public import Papers.arxiv_2509_17838.LatticeApprox

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# 2D Alternating Involution Orbits, Bounding Box, Diameter, and Representatives

Formalization of Section 7 (`SectionAughts`, `PropositionOrbits2D`, and Euclidean diameter),
the geometric introduction of Section 8 (`SectionRepresentativeOrbits`), and the Section 1
Pythagorean-square and twin-prime orbit examples of `arXiv:2509.17838v1`, under standard Lean
axioms. Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2509_17838

open Matrix Set

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin6_eq (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

/-! ### 1. General $n$ Operators $\mathcal{K}_j$ and Orbit Distance -/

/-- The alternating involution operator $\mathcal{K}_j : \mathbb{Z}^n \to \mathbb{Z}^n$. -/
def opK (n : ℕ) (j : Fin n) (x : Fin n → ℤ) : Fin n → ℤ := (involutionK n j).mulVec x
theorem opK_def : opK = fun n j x ↦ (involutionK n j).mulVec x := rfl
@[simp] theorem opK_apply (n : ℕ) (j : Fin n) (x : Fin n → ℤ) (i : Fin n) :
    opK n j x i =
      if i = j then ∑ k : Fin n, (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ) + 1) * x k else x i := by
  rw [opK_def]; dsimp only
  by_cases hij : i = j
  · subst hij; simp [Matrix.mulVec, dotProduct, involutionK_apply]
  · simp only [hij, ↓reduceIte, Matrix.mulVec, dotProduct, involutionK_apply, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · exact fun _ _ hki ↦ by simp [hki.symm]
    · simp
theorem opK_involutive (n : ℕ) (j : Fin n) (x : Fin n → ℤ) : opK n j (opK n j x) = x := by
  rw [opK_def]; dsimp only; rw [Matrix.mulVec_mulVec, involutionK_sq, Matrix.one_mulVec]

/-- Reachability of `y` from `x` under a finite word of operators `opK n j`. -/
def orbitReachable (n : ℕ) (x y : Fin n → ℤ) : Prop :=
  ∃ w : List (Fin n), w.foldr (opK n) x = y
theorem orbitReachable_def :
    orbitReachable = fun n x y ↦ ∃ w : List (Fin n), w.foldr (opK n) x = y := rfl
private lemma foldr_opK_reverse {n : ℕ} (w : List (Fin n)) (x : Fin n → ℤ) :
    w.reverse.foldr (opK n) (w.foldr (opK n) x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil,
      opK_involutive]; exact ih x
theorem orbitReachable_refl (n : ℕ) (x : Fin n → ℤ) : orbitReachable n x x := ⟨[], rfl⟩
theorem orbitReachable_symm {n : ℕ} {x y : Fin n → ℤ} (h : orbitReachable n x y) :
    orbitReachable n y x := by rcases h with ⟨w, hw⟩; exact ⟨w.reverse, hw ▸ foldr_opK_reverse w x⟩
theorem orbitReachable_trans {n : ℕ} {x y z : Fin n → ℤ}
    (hxy : orbitReachable n x y) (hyz : orbitReachable n y z) : orbitReachable n x z := by
  rcases hxy with ⟨w₁, hw₁⟩; rcases hyz with ⟨w₂, hw₂⟩
  exact ⟨w₂ ++ w₁, by rw [List.foldr_append, hw₁, hw₂]⟩

/-- Orbit distance $d_o(x, y)$: minimum word length in `opK n` taking `x` to `y` (`0` if
unreachable). -/
noncomputable def orbitDist (n : ℕ) (x y : Fin n → ℤ) : ℕ :=
  sInf { r : ℕ | ∃ w : List (Fin n), w.length = r ∧ w.foldr (opK n) x = y }
theorem orbitDist_def : orbitDist = fun n x y ↦
    sInf { r : ℕ | ∃ w : List (Fin n), w.length = r ∧ w.foldr (opK n) x = y } := rfl
@[simp] theorem orbitDist_self (n : ℕ) (x : Fin n → ℤ) : orbitDist n x x = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨[], rfl, rfl⟩)
theorem orbitDist_symm (n : ℕ) (x y : Fin n → ℤ) : orbitDist n x y = orbitDist n y x := by
  rw [orbitDist_def]; dsimp only; congr 1; ext r; constructor <;>
    exact fun ⟨w, hwlen, hwx⟩ ↦ ⟨w.reverse, by simpa using hwlen, hwx ▸ foldr_opK_reverse w _⟩
theorem orbitDist_le_length {n : ℕ} {x y : Fin n → ℤ} {w : List (Fin n)}
    (hw : w.foldr (opK n) x = y) : orbitDist n x y ≤ w.length := Nat.sInf_le ⟨w, rfl, hw⟩
theorem exists_list_length_eq_orbitDist {n : ℕ} {x y : Fin n → ℤ} (h : orbitReachable n x y) :
    ∃ w : List (Fin n), w.length = orbitDist n x y ∧ w.foldr (opK n) x = y :=
  let ⟨w₀, hw₀⟩ := h
  Nat.sInf_mem (s := { r : ℕ | ∃ w : List (Fin n), w.length = r ∧ w.foldr (opK n) x = y })
    ⟨w₀.length, ⟨w₀, rfl, hw₀⟩⟩
theorem orbitDist_eq_zero_iff {n : ℕ} {x y : Fin n → ℤ} (h : orbitReachable n x y) :
    orbitDist n x y = 0 ↔ x = y :=
  ⟨fun hd ↦ by
    rcases exists_list_length_eq_orbitDist h with ⟨w, hwlen, hwx⟩
    rw [hd, List.length_eq_zero_iff] at hwlen; subst hwlen; exact hwx,
   fun hxy ↦ hxy ▸ orbitDist_self n x⟩
theorem orbitDist_triangle {n : ℕ} {x y z : Fin n → ℤ}
    (hxy : orbitReachable n x y) (hyz : orbitReachable n y z) :
    orbitDist n x z ≤ orbitDist n x y + orbitDist n y z := by
  rcases exists_list_length_eq_orbitDist hxy with ⟨w₁, hl₁, hx₁⟩
  rcases exists_list_length_eq_orbitDist hyz with ⟨w₂, hl₂, hx₂⟩
  calc orbitDist n x z ≤ (w₂ ++ w₁).length :=
        orbitDist_le_length (by rw [List.foldr_append, hx₁, hx₂])
    _ = orbitDist n x y + orbitDist n y z := by rw [List.length_append, hl₁, hl₂]; omega

/-! ### 2. 2D Operators and 6-Point Orbits (`SectionAughts`) -/

/-- The first 2D involution $\mathcal{K}_1(x_1, x_2) = (-x_1 + x_2, x_2)$. -/
def opK1 (x : ℤ × ℤ) : ℤ × ℤ := (-x.1 + x.2, x.2)
theorem opK1_def : opK1 = fun x : ℤ × ℤ ↦ (-x.1 + x.2, x.2) := rfl
@[simp] theorem opK1_apply (x : ℤ × ℤ) : opK1 x = (-x.1 + x.2, x.2) := rfl
/-- The second 2D involution $\mathcal{K}_2(x_1, x_2) = (x_1, x_1 - x_2)$. -/
def opK2 (x : ℤ × ℤ) : ℤ × ℤ := (x.1, x.1 - x.2)
theorem opK2_def : opK2 = fun x : ℤ × ℤ ↦ (x.1, x.1 - x.2) := rfl
@[simp] theorem opK2_apply (x : ℤ × ℤ) : opK2 x = (x.1, x.1 - x.2) := rfl
theorem opK1_involutive (x : ℤ × ℤ) : opK1 (opK1 x) = x := by ext <;> simp
theorem opK2_involutive (x : ℤ × ℤ) : opK2 (opK2 x) = x := by ext <;> simp
theorem opK_finTwo_zero (x : ℤ × ℤ) : opK 2 0 ![x.1, x.2] = ![(opK1 x).1, (opK1 x).2] := by
  ext i; rcases fin2_eq i with rfl | rfl <;> simp [Fin.sum_univ_two]
theorem opK_finTwo_one (x : ℤ × ℤ) : opK 2 1 ![x.1, x.2] = ![(opK2 x).1, (opK2 x).2] := by
  ext i; rcases fin2_eq i with rfl | rfl <;> simp [Fin.sum_univ_two]; ring
theorem opK1_eq_self_iff (x : ℤ × ℤ) : opK1 x = x ↔ x.2 = 2 * x.1 := by
  rw [opK1_apply, Prod.ext_iff]; omega
theorem opK2_eq_self_iff (x : ℤ × ℤ) : opK2 x = x ↔ x.1 = 2 * x.2 := by
  rw [opK2_apply, Prod.ext_iff]; omega
theorem opK1_opK2_opK1_eq (x : ℤ × ℤ) : opK1 (opK2 (opK1 x)) = (-x.2, -x.1) := by ext <;> simp
theorem opK2_opK1_opK2_eq (x : ℤ × ℤ) : opK2 (opK1 (opK2 x)) = (-x.2, -x.1) := by
  ext <;> simp; ring

/-- The 6 points $P_1, \dots, P_6$ of the 2D orbit cycle starting at `x`. -/
def orbit2DPoint (x : ℤ × ℤ) (i : Fin 6) : ℤ × ℤ :=
  match i with
  | ⟨0, _⟩ => x | ⟨1, _⟩ => (-x.1 + x.2, x.2) | ⟨2, _⟩ => (-x.1 + x.2, -x.1)
  | ⟨3, _⟩ => (-x.2, -x.1) | ⟨4, _⟩ => (-x.2, x.1 - x.2) | ⟨5, _⟩ => (x.1, x.1 - x.2)
theorem orbit2DPoint_def : orbit2DPoint = fun (x : ℤ × ℤ) (i : Fin 6) ↦ match i with
    | ⟨0, _⟩ => x | ⟨1, _⟩ => (-x.1 + x.2, x.2) | ⟨2, _⟩ => (-x.1 + x.2, -x.1)
    | ⟨3, _⟩ => (-x.2, -x.1) | ⟨4, _⟩ => (-x.2, x.1 - x.2) | ⟨5, _⟩ => (x.1, x.1 - x.2) := rfl
@[simp] theorem orbit2DPoint_zero (x : ℤ × ℤ) : orbit2DPoint x 0 = x := rfl
@[simp] theorem orbit2DPoint_one (x : ℤ × ℤ) : orbit2DPoint x 1 = (-x.1 + x.2, x.2) := rfl
@[simp] theorem orbit2DPoint_two (x : ℤ × ℤ) : orbit2DPoint x 2 = (-x.1 + x.2, -x.1) := rfl
@[simp] theorem orbit2DPoint_three (x : ℤ × ℤ) : orbit2DPoint x 3 = (-x.2, -x.1) := rfl
@[simp] theorem orbit2DPoint_four (x : ℤ × ℤ) : orbit2DPoint x 4 = (-x.2, x.1 - x.2) := rfl
@[simp] theorem orbit2DPoint_five (x : ℤ × ℤ) : orbit2DPoint x 5 = (x.1, x.1 - x.2) := rfl

theorem opK1_orbit2DPoint (x : ℤ × ℤ) (i : Fin 6) :
    opK1 (orbit2DPoint x i) = orbit2DPoint x (![1, 0, 3, 2, 5, 4] i) := by
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;> apply Prod.ext <;>
    simp only [Fin.isValue, opK1_apply, orbit2DPoint, cons_val, Nat.succ_eq_add_one, Nat.reduceAdd]
  all_goals ring
theorem opK2_orbit2DPoint (x : ℤ × ℤ) (i : Fin 6) :
    opK2 (orbit2DPoint x i) = orbit2DPoint x (![5, 2, 1, 4, 3, 0] i) := by
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;> apply Prod.ext <;>
    simp only [Fin.isValue, opK2_apply, orbit2DPoint, cons_val, Nat.succ_eq_add_one, Nat.reduceAdd]
  all_goals ring

/-- The finite 2D orbit $o(x) \subseteq \mathbb{Z}^2$ generated by `x` under `opK1` and `opK2`. -/
def orbit2D (x : ℤ × ℤ) : Finset (ℤ × ℤ) := Finset.univ.image (orbit2DPoint x)
theorem orbit2D_def : orbit2D = fun x : ℤ × ℤ ↦ Finset.univ.image (orbit2DPoint x) := rfl
theorem mem_orbit2D_iff {x y : ℤ × ℤ} : y ∈ orbit2D x ↔ ∃ i : Fin 6, orbit2DPoint x i = y := by
  simp [orbit2D]
@[simp] theorem mem_orbit2D_self (x : ℤ × ℤ) : x ∈ orbit2D x := mem_orbit2D_iff.mpr ⟨0, rfl⟩
theorem orbit2D_nonempty (x : ℤ × ℤ) : (orbit2D x).Nonempty := ⟨x, mem_orbit2D_self x⟩
theorem opK1_mem_orbit2D {x y : ℤ × ℤ} (hy : y ∈ orbit2D x) : opK1 y ∈ orbit2D x := by
  rcases mem_orbit2D_iff.mp hy with ⟨i, rfl⟩
  exact mem_orbit2D_iff.mpr ⟨![1, 0, 3, 2, 5, 4] i, (opK1_orbit2DPoint x i).symm⟩
theorem opK2_mem_orbit2D {x y : ℤ × ℤ} (hy : y ∈ orbit2D x) : opK2 y ∈ orbit2D x := by
  rcases mem_orbit2D_iff.mp hy with ⟨i, rfl⟩
  exact mem_orbit2D_iff.mpr ⟨![5, 2, 1, 4, 3, 0] i, (opK2_orbit2DPoint x i).symm⟩

/-- `orbit2D x` equals the set of points reachable from `x` via words in `opK1` and `opK2`. -/
theorem orbit2D_eq_of_list (x y : ℤ × ℤ) :
    y ∈ orbit2D x ↔
      ∃ w : List (Fin 2), w.foldr (fun j z ↦ if j = 0 then opK1 z else opK2 z) x = y := by
  constructor
  · intro hy; rcases mem_orbit2D_iff.mp hy with ⟨i, rfl⟩
    rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      [exact ⟨[], rfl⟩; exact ⟨[0], rfl⟩; exact ⟨[1, 0], Prod.ext rfl (by simp)⟩;
       exact ⟨[0, 1, 0], by ext <;> simp⟩;
       exact ⟨[0, 1], Prod.ext (by simp; ring) (by simp)⟩; exact ⟨[1], rfl⟩]
  · rintro ⟨w, rfl⟩; induction w with
    | nil => exact mem_orbit2D_self x
    | cons j _ ih =>
      rcases fin2_eq j with rfl | rfl <;>
        [simpa using opK1_mem_orbit2D ih; simpa using opK2_mem_orbit2D ih]

theorem orbit2D_opK1 (x : ℤ × ℤ) : orbit2D (opK1 x) = orbit2D x := by
  ext z; simp only [orbit2D_eq_of_list]; constructor
  · rintro ⟨w, rfl⟩; exact ⟨w ++ [0], by rw [List.foldr_append]; rfl⟩
  · rintro ⟨w, rfl⟩; exact ⟨w ++ [0], by rw [List.foldr_append]; simp⟩
theorem orbit2D_opK2 (x : ℤ × ℤ) : orbit2D (opK2 x) = orbit2D x := by
  ext z; simp only [orbit2D_eq_of_list]; constructor
  · rintro ⟨w, rfl⟩; exact ⟨w ++ [1], by rw [List.foldr_append]; rfl⟩
  · rintro ⟨w, rfl⟩; exact ⟨w ++ [1], by rw [List.foldr_append]; simp⟩
theorem orbit2D_eq_of_mem {x y : ℤ × ℤ} (hy : y ∈ orbit2D x) : orbit2D y = orbit2D x := by
  rcases (orbit2D_eq_of_list x y).mp hy with ⟨w, rfl⟩; clear hy
  induction w with
  | nil => rfl
  | cons j _ ih =>
    rcases fin2_eq j with rfl | rfl <;>
      [simpa using (orbit2D_opK1 _).trans ih; simpa using (orbit2D_opK2 _).trans ih]

/-- Orbits partition $\mathbb{Z}^2$: any two 2D orbits are either equal or disjoint. -/
theorem orbit2D_partition (x y : ℤ × ℤ) :
    orbit2D x = orbit2D y ∨ Disjoint (orbit2D x) (orbit2D y) := by
  by_cases hd : Disjoint (orbit2D x) (orbit2D y)
  · exact Or.inr hd
  · rw [Finset.not_disjoint_iff] at hd; rcases hd with ⟨z, hzx, hzy⟩
    exact Or.inl ((orbit2D_eq_of_mem hzx).symm.trans (orbit2D_eq_of_mem hzy))

theorem mem_orbit2D_iff_orbitReachable (x y : ℤ × ℤ) :
    y ∈ orbit2D x ↔ orbitReachable 2 ![x.1, x.2] ![y.1, y.2] := by
  have hfold : ∀ (w : List (Fin 2)) (z : ℤ × ℤ), w.foldr (opK 2) ![z.1, z.2] =
      ![(w.foldr (fun j u ↦ if j = 0 then opK1 u else opK2 u) z).1,
        (w.foldr (fun j u ↦ if j = 0 then opK1 u else opK2 u) z).2] := fun w z ↦ by
    induction w with
    | nil => rfl
    | cons j _ ih =>
      simp only [List.foldr_cons, ih]; rcases fin2_eq j with rfl | rfl <;>
        [simpa using opK_finTwo_zero _; simpa using opK_finTwo_one _]
  rw [orbit2D_eq_of_list, orbitReachable_def]; constructor
  · rintro ⟨w, hw⟩; exact ⟨w, by rw [hfold, hw]⟩
  · rintro ⟨w, hw⟩; rw [hfold] at hw; exact ⟨w, Prod.ext (congrFun hw 0) (congrFun hw 1)⟩

/-! #### Orbit Size Classification (1, 3, or 6) -/

theorem orbit2D_card_eq_one_iff (x : ℤ × ℤ) : (orbit2D x).card = 1 ↔ x = (0, 0) := by
  constructor
  · intro hc
    have hsub : ∀ i : Fin 6, orbit2DPoint x i = x := fun i ↦
      Finset.card_le_one.mp hc.le _ (mem_orbit2D_iff.mpr ⟨i, rfl⟩) _ (mem_orbit2D_self x)
    have h1 := congrArg Prod.fst (hsub 1); have h2 := congrArg Prod.snd (hsub 2)
    ext <;> simp at h1 h2 ⊢ <;> omega
  · rintro rfl
    have heq : orbit2D (0, 0) = {(0, 0)} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_orbit2D_self _, fun z hz ↦ by
        rcases mem_orbit2D_iff.mp hz with ⟨i, rfl⟩
        rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩
    rw [heq, Finset.card_singleton]

private lemma card_orbit_three {x : ℤ × ℤ} (hx : x ≠ (0, 0)) (b c : ℤ × ℤ)
    (hb : b ∈ orbit2D x) (hc : c ∈ orbit2D x)
    (hsub : ∀ i : Fin 6, orbit2DPoint x i = x ∨ orbit2DPoint x i = b ∨ orbit2DPoint x i = c)
    (hxb : x.1 = b.1 → x.2 = b.2 → x.1 = 0 ∧ x.2 = 0)
    (hxc : x.1 = c.1 → x.2 = c.2 → x.1 = 0 ∧ x.2 = 0)
    (hbc : b.1 = c.1 → b.2 = c.2 → x.1 = 0 ∧ x.2 = 0) : (orbit2D x).card = 3 := by
  have heq : orbit2D x = {x, b, c} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hz; rcases mem_orbit2D_iff.mp hz with ⟨i, rfl⟩; exact hsub i
    · rintro (rfl | rfl | rfl) <;> [exact mem_orbit2D_self _; exact hb; exact hc]
  have h1 : x ≠ b := fun h ↦ hx (by rcases h; exact Prod.ext (hxb rfl rfl).1 (hxb rfl rfl).2)
  have h2 : x ≠ c := fun h ↦ hx (by rcases h; exact Prod.ext (hxc rfl rfl).1 (hxc rfl rfl).2)
  have h3 : b ≠ c := fun h ↦ hx (by rcases h; exact Prod.ext (hbc rfl rfl).1 (hbc rfl rfl).2)
  rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa using h3
  · simp [h1, h2]

private lemma orbit2D_card_three_aux {x : ℤ × ℤ} (hx : x ≠ (0, 0))
    (hline : x.2 = 2 * x.1 ∨ x.1 = 2 * x.2 ∨ x.1 + x.2 = 0) : (orbit2D x).card = 3 := by
  rcases hline with h | h | h <;> [
    refine card_orbit_three hx (x.1, -x.1) (-2 * x.1, -x.1)
      (mem_orbit2D_iff.mpr ⟨2, Prod.ext (by dsimp [orbit2DPoint]; omega) rfl⟩)
      (mem_orbit2D_iff.mpr ⟨3, Prod.ext (by dsimp [orbit2DPoint]; omega) rfl⟩)
      (fun i ↦ ?_) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega);
    refine card_orbit_three hx (-x.2, x.2) (-x.2, -2 * x.2)
      (mem_orbit2D_iff.mpr ⟨1, Prod.ext (by dsimp [orbit2DPoint]; omega) rfl⟩)
      (mem_orbit2D_iff.mpr ⟨2, Prod.ext (by dsimp [orbit2DPoint]; omega)
        (by dsimp [orbit2DPoint]; omega)⟩)
      (fun i ↦ ?_) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega);
    refine card_orbit_three hx (-2 * x.1, -x.1) (x.1, 2 * x.1)
      (mem_orbit2D_iff.mpr ⟨1, Prod.ext (by dsimp [orbit2DPoint]; omega)
        (by dsimp [orbit2DPoint]; omega)⟩)
      (mem_orbit2D_iff.mpr ⟨4, Prod.ext (by dsimp [orbit2DPoint]; omega)
        (by dsimp [orbit2DPoint]; omega)⟩)
      (fun i ↦ ?_) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)]
  all_goals
    rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [orbit2DPoint] <;> first
      | exact Or.inl (Prod.ext (by omega) (by omega))
      | exact Or.inr (Or.inl (Prod.ext (by omega) (by omega)))
      | exact Or.inr (Or.inr (Prod.ext (by omega) (by omega)))

private lemma orbit2D_card_six_aux {x : ℤ × ℤ}
    (h1 : x.2 ≠ 2 * x.1) (h2 : x.1 ≠ 2 * x.2) (h3 : x.1 + x.2 ≠ 0) : (orbit2D x).card = 6 := by
  have hinj : Function.Injective (orbit2DPoint x) := fun i j hij ↦ by
    have hp := Prod.ext_iff.mp hij
    rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [orbit2DPoint] at hp <;> first | rfl | omega
  rw [orbit2D_def, Finset.card_image_of_injective _ hinj, Finset.card_fin]

theorem orbit2D_card_eq_three_iff (x : ℤ × ℤ) :
    (orbit2D x).card = 3 ↔ x ≠ (0, 0) ∧ (x.2 = 2 * x.1 ∨ x.1 = 2 * x.2 ∨ x.1 + x.2 = 0) := by
  constructor
  · intro hc; refine ⟨fun h0 ↦ by rw [(orbit2D_card_eq_one_iff x).mpr h0] at hc; norm_num at hc, ?_⟩
    by_contra hnot; push Not at hnot
    rw [orbit2D_card_six_aux hnot.1 hnot.2.1 hnot.2.2] at hc; norm_num at hc
  · rintro ⟨hx, hline⟩; exact orbit2D_card_three_aux hx hline

theorem orbit2D_card_eq_six_iff (x : ℤ × ℤ) :
    (orbit2D x).card = 6 ↔ x.2 ≠ 2 * x.1 ∧ x.1 ≠ 2 * x.2 ∧ x.1 + x.2 ≠ 0 := by
  constructor
  · intro hc; by_contra hnot; by_cases hx : x = (0, 0)
    · rw [(orbit2D_card_eq_one_iff x).mpr hx] at hc; norm_num at hc
    · rw [orbit2D_card_three_aux hx (by by_contra hc'; push Not at hc'; exact hnot hc')] at hc
      norm_num at hc
  · rintro ⟨h1, h2, h3⟩; exact orbit2D_card_six_aux h1 h2 h3

/-! #### Taxicab Distance, Semi-Perimeter, and Perimeter -/

/-- Taxicab semi-perimeter $p(x) = |2x_1 - x_2| + |x_1 + x_2| + |2x_2 - x_1|$ of `orbit2D x`. -/
def semiPerimeter2D (x : ℤ × ℤ) : ℕ :=
  Int.natAbs (2 * x.1 - x.2) + Int.natAbs (x.1 + x.2) + Int.natAbs (2 * x.2 - x.1)
theorem semiPerimeter2D_def : semiPerimeter2D = fun x : ℤ × ℤ ↦
    Int.natAbs (2 * x.1 - x.2) + Int.natAbs (x.1 + x.2) + Int.natAbs (2 * x.2 - x.1) := rfl
@[simp] theorem semiPerimeter2D_apply (x : ℤ × ℤ) : semiPerimeter2D x =
    Int.natAbs (2 * x.1 - x.2) + Int.natAbs (x.1 + x.2) + Int.natAbs (2 * x.2 - x.1) := rfl

/-- Total taxicab perimeter $2p(x)$ of the 6-step orbit cycle containing `x`. -/
def perimeter2D (x : ℤ × ℤ) : ℕ := 2 * semiPerimeter2D x
theorem perimeter2D_def : perimeter2D = fun x : ℤ × ℤ ↦ 2 * semiPerimeter2D x := rfl
@[simp] theorem perimeter2D_apply (x : ℤ × ℤ) : perimeter2D x = 2 * semiPerimeter2D x := rfl

theorem semiPerimeter2D_opK1 (x : ℤ × ℤ) : semiPerimeter2D (opK1 x) = semiPerimeter2D x := by
  simp only [semiPerimeter2D_apply, opK1_apply]
  rw [show 2 * (-x.1 + x.2) - x.2 = -(2 * x.1 - x.2) by ring,
    show -x.1 + x.2 + x.2 = 2 * x.2 - x.1 by ring,
    show 2 * x.2 - (-x.1 + x.2) = x.1 + x.2 by ring, Int.natAbs_neg]; omega
theorem semiPerimeter2D_opK2 (x : ℤ × ℤ) : semiPerimeter2D (opK2 x) = semiPerimeter2D x := by
  simp only [semiPerimeter2D_apply, opK2_apply]
  rw [show 2 * x.1 - (x.1 - x.2) = x.1 + x.2 by ring,
    show x.1 + (x.1 - x.2) = 2 * x.1 - x.2 by ring,
    show 2 * (x.1 - x.2) - x.1 = -(2 * x.2 - x.1) by ring, Int.natAbs_neg]; omega
theorem semiPerimeter2D_neg (x : ℤ × ℤ) : semiPerimeter2D (-x.1, -x.2) = semiPerimeter2D x := by
  simp only [semiPerimeter2D_apply]
  rw [show 2 * -x.1 - -x.2 = -(2 * x.1 - x.2) by ring, show -x.1 + -x.2 = -(x.1 + x.2) by ring,
    show 2 * -x.2 - -x.1 = -(2 * x.2 - x.1) by ring, Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_neg]
theorem semiPerimeter2D_swap (x : ℤ × ℤ) : semiPerimeter2D (x.2, x.1) = semiPerimeter2D x := by
  simp only [semiPerimeter2D_apply, add_comm x.2 x.1]; omega
theorem semiPerimeter2D_eq_of_mem {x y : ℤ × ℤ} (hy : y ∈ orbit2D x) :
    semiPerimeter2D y = semiPerimeter2D x := by
  rcases (orbit2D_eq_of_list x y).mp hy with ⟨w, rfl⟩; clear hy
  induction w with
  | nil => rfl
  | cons j _ ih => rcases fin2_eq j with rfl | rfl <;>
      [simpa using (semiPerimeter2D_opK1 _).trans ih;
       simpa using (semiPerimeter2D_opK2 _).trans ih]

theorem perimeter2D_opK1 (x : ℤ × ℤ) : perimeter2D (opK1 x) = perimeter2D x := by
  rw [perimeter2D_apply, semiPerimeter2D_opK1, ← perimeter2D_apply]
theorem perimeter2D_opK2 (x : ℤ × ℤ) : perimeter2D (opK2 x) = perimeter2D x := by
  rw [perimeter2D_apply, semiPerimeter2D_opK2, ← perimeter2D_apply]
theorem perimeter2D_neg (x : ℤ × ℤ) : perimeter2D (-x.1, -x.2) = perimeter2D x := by
  rw [perimeter2D_apply, semiPerimeter2D_neg, ← perimeter2D_apply]
theorem perimeter2D_swap (x : ℤ × ℤ) : perimeter2D (x.2, x.1) = perimeter2D x := by
  rw [perimeter2D_apply, semiPerimeter2D_swap, ← perimeter2D_apply]
theorem perimeter2D_eq_of_mem {x y : ℤ × ℤ} (hy : y ∈ orbit2D x) :
    perimeter2D y = perimeter2D x := by
  rw [perimeter2D_apply, semiPerimeter2D_eq_of_mem hy, ← perimeter2D_apply]

/-- $\ell^1$ / taxicab distance between lattice points in $\mathbb{Z}^2$. -/
def taxicabDist2D (p q : ℤ × ℤ) : ℕ := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs
theorem taxicabDist2D_def :
    taxicabDist2D = fun p q : ℤ × ℤ ↦ (p.1 - q.1).natAbs + (p.2 - q.2).natAbs := rfl
@[simp] theorem taxicabDist2D_apply (p q : ℤ × ℤ) :
    taxicabDist2D p q = (p.1 - q.1).natAbs + (p.2 - q.2).natAbs := rfl

theorem taxicabDist2D_step_one (x : ℤ × ℤ) :
    taxicabDist2D (orbit2DPoint x 0) (orbit2DPoint x 1) = (2 * x.1 - x.2).natAbs ∧
      taxicabDist2D (orbit2DPoint x 3) (orbit2DPoint x 4) = (2 * x.1 - x.2).natAbs := by
  simp only [taxicabDist2D_apply, orbit2DPoint_zero, orbit2DPoint_one, orbit2DPoint_three,
    orbit2DPoint_four, sub_self, Int.natAbs_zero, add_zero, zero_add]
  exact ⟨by rw [show x.1 - (-x.1 + x.2) = 2 * x.1 - x.2 by ring],
    by rw [show -x.1 - (x.1 - x.2) = -(2 * x.1 - x.2) by ring, Int.natAbs_neg]⟩
theorem taxicabDist2D_step_two (x : ℤ × ℤ) :
    taxicabDist2D (orbit2DPoint x 1) (orbit2DPoint x 2) = (x.1 + x.2).natAbs ∧
      taxicabDist2D (orbit2DPoint x 4) (orbit2DPoint x 5) = (x.1 + x.2).natAbs := by
  simp only [taxicabDist2D_apply, orbit2DPoint_one, orbit2DPoint_two, orbit2DPoint_four,
    orbit2DPoint_five, sub_self, Int.natAbs_zero, zero_add, add_zero]
  exact ⟨by rw [show x.2 - -x.1 = x.1 + x.2 by ring],
    by rw [show -x.2 - x.1 = -(x.1 + x.2) by ring, Int.natAbs_neg]⟩
theorem taxicabDist2D_step_three (x : ℤ × ℤ) :
    taxicabDist2D (orbit2DPoint x 2) (orbit2DPoint x 3) = (2 * x.2 - x.1).natAbs ∧
      taxicabDist2D (orbit2DPoint x 5) (orbit2DPoint x 0) = (2 * x.2 - x.1).natAbs := by
  simp only [taxicabDist2D_apply, orbit2DPoint_two, orbit2DPoint_three, orbit2DPoint_five,
    orbit2DPoint_zero, sub_self, Int.natAbs_zero, add_zero, zero_add]
  exact ⟨by rw [show -x.1 + x.2 - -x.2 = 2 * x.2 - x.1 by ring],
    by rw [show x.1 - x.2 - x.2 = -(2 * x.2 - x.1) by ring, Int.natAbs_neg]⟩
theorem taxicabPathLength_opposite_eq_semiPerimeter2D (x : ℤ × ℤ) :
    taxicabDist2D (orbit2DPoint x 0) (orbit2DPoint x 1) +
        taxicabDist2D (orbit2DPoint x 1) (orbit2DPoint x 2) +
        taxicabDist2D (orbit2DPoint x 2) (orbit2DPoint x 3) = semiPerimeter2D x ∧
      taxicabDist2D (orbit2DPoint x 1) (orbit2DPoint x 2) +
        taxicabDist2D (orbit2DPoint x 2) (orbit2DPoint x 3) +
        taxicabDist2D (orbit2DPoint x 3) (orbit2DPoint x 4) = semiPerimeter2D x ∧
      taxicabDist2D (orbit2DPoint x 2) (orbit2DPoint x 3) +
        taxicabDist2D (orbit2DPoint x 3) (orbit2DPoint x 4) +
        taxicabDist2D (orbit2DPoint x 4) (orbit2DPoint x 5) = semiPerimeter2D x := by
  have := taxicabDist2D_step_one x; have := taxicabDist2D_step_two x
  have := taxicabDist2D_step_three x; simp only [semiPerimeter2D_apply]; omega
theorem taxicabCycleLength_eq_perimeter2D (x : ℤ × ℤ) :
    ∑ i : Fin 6, taxicabDist2D (orbit2DPoint x i) (orbit2DPoint x (i + 1)) = perimeter2D x := by
  have := taxicabDist2D_step_one x; have := taxicabDist2D_step_two x
  have := taxicabDist2D_step_three x
  rw [Fin.sum_univ_six]; simp only [Fin.reduceAdd] at *
  simp only [perimeter2D_apply, semiPerimeter2D_apply]; omega

/-! ### 3. `PropositionOrbits2D`: Divisibility, Congruence Surjectivity, and Square Bounding Box -/

theorem two_dvd_semiPerimeter2D (x : ℤ × ℤ) : 2 ∣ semiPerimeter2D x := by
  rw [Nat.dvd_iff_mod_eq_zero, ← Int.natCast_inj]; push_cast [semiPerimeter2D_apply]
  rcases abs_cases (2 * x.1 - x.2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (x.1 + x.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (2 * x.2 - x.1) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h1, h2, h3] <;> omega

/-- Every 2D orbit perimeter is divisible by `4`. -/
theorem four_dvd_perimeter2D (x : ℤ × ℤ) : 4 ∣ perimeter2D x := by
  rcases two_dvd_semiPerimeter2D x with ⟨k, hk⟩; exact ⟨k, by rw [perimeter2D_apply, hk]; ring⟩

/-- For any odd `d ≥ 3` and `r < d`, there exists a nonzero lattice point whose orbit perimeter
is congruent to `r` modulo `d`. -/
theorem exists_perimeter2D_modEq {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) {r : ℕ} (hr : r < d) :
    ∃ x : ℤ × ℤ, x ≠ (0, 0) ∧ perimeter2D x % d = r := by
  have hcop8 : Nat.Coprime 8 d := by
    simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using (Nat.coprime_two_left.mpr hodd).pow_left 3
  have hbez := Nat.gcd_eq_gcd_ab 8 d; rw [hcop8.gcd_eq_one] at hbez; push_cast at hbez
  set a : ℤ := Nat.gcdA 8 d; set b : ℤ := Nat.gcdB 8 d
  set m : ℕ := ((a * (r : ℤ)) % (d : ℤ)).toNat
  have hm_cast : (m : ℤ) = (a * (r : ℤ)) % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  refine ⟨(((m + d : ℕ) : ℤ), 0), by simp; omega, ?_⟩
  have hper : perimeter2D (((m + d : ℕ) : ℤ), 0) = 8 * (m + d) := by
    simp only [perimeter2D_apply, semiPerimeter2D_apply, add_zero, sub_zero, mul_zero, zero_sub,
      Int.natAbs_neg, Int.natAbs_natCast]
    rw [show (2 * ((m + d : ℕ) : ℤ)).natAbs = 2 * (m + d) by omega]; ring
  rw [hper, ← Int.natCast_inj]; push_cast
  have hmod1 : (8 : ℤ) * ((m + d : ℕ) : ℤ) ≡ 8 * (a * (r : ℤ)) [ZMOD (d : ℤ)] :=
    Int.ModEq.mul_left 8 (by
      rw [Int.ModEq, Nat.cast_add, hm_cast, Int.add_emod, Int.emod_self, add_zero,
        Int.emod_emod, Int.emod_emod])
  have hmod2 : (8 : ℤ) * (a * (r : ℤ)) ≡ (r : ℤ) [ZMOD (d : ℤ)] := by
    have ha : (8 : ℤ) * a = 1 - (d : ℤ) * b := by linarith
    rw [Int.ModEq, show (8 : ℤ) * (a * (r : ℤ)) = (r : ℤ) + (d : ℤ) * (-b * (r : ℤ)) by
      rw [← mul_assoc, ha]; ring, Int.add_mul_emod_self_left]
  rw [Int.ModEq] at hmod1 hmod2
  exact hmod1.trans (hmod2.trans (Int.emod_eq_of_lt (by omega) (by omega)))

/-- Side length $L(x) = \max(|x_1 + x_2|, |x_1 - 2x_2|, |x_2 - 2x_1|)$ of the square bounding box
enclosing `orbit2D x`. -/
def orbitBoxSide2D (x : ℤ × ℤ) : ℕ :=
  max (max (x.1 + x.2).natAbs (x.1 - 2 * x.2).natAbs) (x.2 - 2 * x.1).natAbs
theorem orbitBoxSide2D_def : orbitBoxSide2D = fun x : ℤ × ℤ ↦
    max (max (x.1 + x.2).natAbs (x.1 - 2 * x.2).natAbs) (x.2 - 2 * x.1).natAbs := rfl
@[simp] theorem orbitBoxSide2D_apply (x : ℤ × ℤ) : orbitBoxSide2D x =
    max (max (x.1 + x.2).natAbs (x.1 - 2 * x.2).natAbs) (x.2 - 2 * x.1).natAbs := rfl

/-- Twice the square bounding-box side length equals the orbit semi-perimeter. -/
theorem two_mul_orbitBoxSide2D_eq_semiPerimeter2D (x : ℤ × ℤ) :
    2 * orbitBoxSide2D x = semiPerimeter2D x := by
  rw [orbitBoxSide2D_apply, semiPerimeter2D_apply,
    show (2 * x.1 - x.2).natAbs = (x.2 - 2 * x.1).natAbs by rw [← Int.natAbs_neg]; congr 1; ring,
    show (2 * x.2 - x.1).natAbs = (x.1 - 2 * x.2).natAbs by rw [← Int.natAbs_neg]; congr 1; ring]
  rcases Int.natAbs_eq (x.1 + x.2) with ha | ha <;>
    rcases Int.natAbs_eq (x.1 - 2 * x.2) with hb | hb <;>
    rcases Int.natAbs_eq (x.2 - 2 * x.1) with hc | hc <;> omega

private lemma natAbs_max_sub_min (a b c : ℤ) :
    (max a (max b c) - min a (min b c)).natAbs =
      max (max (a - b).natAbs (b - c).natAbs) (a - c).natAbs := by
  rcases Int.natAbs_eq (max a (max b c) - min a (min b c)) with hm | hm <;>
    rcases Int.natAbs_eq (a - b) with hab | hab <;>
    rcases Int.natAbs_eq (b - c) with hbc | hbc <;>
    rcases Int.natAbs_eq (a - c) with hac | hac <;> omega

private lemma finset_sup_inf_triple {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℤ)
    {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hmem : ∀ y ∈ s, f y = f a ∨ f y = f b ∨ f y = f c) :
    s.sup' hs f = max (f a) (max (f b) (f c)) ∧
      s.inf' hs f = min (f a) (min (f b) (f c)) :=
  ⟨le_antisymm (Finset.sup'_le hs f fun y hy ↦ by rcases hmem y hy with h | h | h <;> omega)
      (max_le (Finset.le_sup' f ha) (max_le (Finset.le_sup' f hb) (Finset.le_sup' f hc))),
    le_antisymm (le_min (Finset.inf'_le f ha) (le_min (Finset.inf'_le f hb) (Finset.inf'_le f hc)))
      (Finset.le_inf' hs f fun y hy ↦ by rcases hmem y hy with h | h | h <;> omega)⟩

private lemma orbit2D_sup_inf_fst (x : ℤ × ℤ) (hne : (orbit2D x).Nonempty) :
    (orbit2D x).sup' hne Prod.fst = max x.1 (max (-x.1 + x.2) (-x.2)) ∧
      (orbit2D x).inf' hne Prod.fst = min x.1 (min (-x.1 + x.2) (-x.2)) := by
  refine finset_sup_inf_triple (orbit2D x) hne Prod.fst (mem_orbit2D_self x)
    (mem_orbit2D_iff.mpr ⟨1, rfl⟩) (mem_orbit2D_iff.mpr ⟨3, rfl⟩) fun y hy ↦ ?_
  rcases mem_orbit2D_iff.mp hy with ⟨i, rfl⟩
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [orbit2DPoint] <;> omega

private lemma orbit2D_sup_inf_snd (x : ℤ × ℤ) (hne : (orbit2D x).Nonempty) :
    (orbit2D x).sup' hne Prod.snd = max x.2 (max (-x.1) (x.1 - x.2)) ∧
      (orbit2D x).inf' hne Prod.snd = min x.2 (min (-x.1) (x.1 - x.2)) := by
  refine finset_sup_inf_triple (orbit2D x) hne Prod.snd (mem_orbit2D_self x)
    (mem_orbit2D_iff.mpr ⟨2, rfl⟩) (mem_orbit2D_iff.mpr ⟨4, rfl⟩) fun y hy ↦ ?_
  rcases mem_orbit2D_iff.mp hy with ⟨i, rfl⟩
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [orbit2DPoint] <;> omega

/-- The horizontal span of `orbit2D x` equals `orbitBoxSide2D x`. -/
theorem orbit2D_fst_span (x : ℤ × ℤ) (hne : (orbit2D x).Nonempty) :
    ((orbit2D x).sup' hne Prod.fst - (orbit2D x).inf' hne Prod.fst).natAbs = orbitBoxSide2D x := by
  rcases orbit2D_sup_inf_fst x hne with ⟨hs, hi⟩
  rw [hs, hi, natAbs_max_sub_min, orbitBoxSide2D_apply,
    show x.1 - (-x.1 + x.2) = -(x.2 - 2 * x.1) by ring,
    show -x.1 + x.2 - -x.2 = -(x.1 - 2 * x.2) by ring,
    show x.1 - -x.2 = x.1 + x.2 by ring, Int.natAbs_neg, Int.natAbs_neg]; omega

/-- The vertical span of `orbit2D x` equals `orbitBoxSide2D x`. -/
theorem orbit2D_snd_span (x : ℤ × ℤ) (hne : (orbit2D x).Nonempty) :
    ((orbit2D x).sup' hne Prod.snd - (orbit2D x).inf' hne Prod.snd).natAbs = orbitBoxSide2D x := by
  rcases orbit2D_sup_inf_snd x hne with ⟨hs, hi⟩
  rw [hs, hi, natAbs_max_sub_min, orbitBoxSide2D_apply,
    show x.2 - -x.1 = x.1 + x.2 by ring, show -x.1 - (x.1 - x.2) = x.2 - 2 * x.1 by ring,
    show x.2 - (x.1 - x.2) = -(x.1 - 2 * x.2) by ring, Int.natAbs_neg]; omega

/-! ### 4. Euclidean Diameter of 2D Orbits -/

/-- Exact Euclidean diameter $\sqrt{2} L(x)$ of the 2D orbit `orbit2D x`. -/
noncomputable def diam2D (x : ℤ × ℤ) : ℝ := Real.sqrt 2 * (orbitBoxSide2D x : ℝ)
theorem diam2D_def : diam2D = fun x : ℤ × ℤ ↦ Real.sqrt 2 * (orbitBoxSide2D x : ℝ) := rfl
@[simp] theorem diam2D_apply (x : ℤ × ℤ) : diam2D x = Real.sqrt 2 * (orbitBoxSide2D x : ℝ) := rfl

private lemma dist_toEuclid_eq (p q : ℤ × ℤ) :
    dist (toEuclid p) (toEuclid q) =
      Real.sqrt (((p.1 - q.1 : ℤ) : ℝ) ^ 2 + ((p.2 - q.2 : ℤ) : ℝ) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, toEuclid_apply_zero, toEuclid_apply_one, Real.norm_eq_abs, sq_abs]
  congr 1; push_cast; ring

private lemma dist_toEuclid_diag (p q : ℤ × ℤ) (d : ℤ)
    (h1 : (p.1 - q.1) ^ 2 = d ^ 2) (h2 : (p.2 - q.2) ^ 2 = d ^ 2) :
    dist (toEuclid p) (toEuclid q) = Real.sqrt 2 * (d.natAbs : ℝ) := by
  rw [dist_toEuclid_eq, show ((p.1 - q.1 : ℤ) : ℝ) ^ 2 = (d : ℝ) ^ 2 by exact_mod_cast h1,
    show ((p.2 - q.2 : ℤ) : ℝ) ^ 2 = (d : ℝ) ^ 2 by exact_mod_cast h2,
    ← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs, ← Int.cast_abs, ← Int.cast_natCast]
  congr 2; rcases Int.natAbs_eq d with hd | hd
  · rw [abs_of_nonneg (by omega)]; exact hd
  · rw [abs_of_nonpos (by omega)]; omega

theorem dist_toEuclid_P1_P4 (x : ℤ × ℤ) :
    dist (toEuclid (orbit2DPoint x 0)) (toEuclid (orbit2DPoint x 3)) =
      Real.sqrt 2 * ((x.1 + x.2).natAbs : ℝ) :=
  dist_toEuclid_diag _ _ (x.1 + x.2) (by dsimp; ring) (by dsimp; ring)
theorem dist_toEuclid_P2_P5 (x : ℤ × ℤ) :
    dist (toEuclid (orbit2DPoint x 1)) (toEuclid (orbit2DPoint x 4)) =
      Real.sqrt 2 * ((x.1 - 2 * x.2).natAbs : ℝ) :=
  dist_toEuclid_diag _ _ (x.1 - 2 * x.2) (by dsimp; ring) (by dsimp; ring)
theorem dist_toEuclid_P3_P6 (x : ℤ × ℤ) :
    dist (toEuclid (orbit2DPoint x 2)) (toEuclid (orbit2DPoint x 5)) =
      Real.sqrt 2 * ((x.2 - 2 * x.1).natAbs : ℝ) :=
  dist_toEuclid_diag _ _ (x.2 - 2 * x.1) (by dsimp; ring) (by dsimp; ring)

/-- The Euclidean metric diameter of `toEuclid '' (orbit2D x)` equals `diam2D x`. -/
theorem metricDiam_orbit2D_eq (x : ℤ × ℤ) :
    Metric.diam (toEuclid '' (orbit2D x : Set (ℤ × ℤ))) = diam2D x := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) := toEuclid '' (orbit2D x : Set (ℤ × ℤ))
  have hS_bdd : Bornology.IsBounded S := ((orbit2D x).finite_toSet.image toEuclid).isBounded
  have hne : (orbit2D x).Nonempty := orbit2D_nonempty x
  have hle : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ diam2D x := by
    rintro u ⟨p, hp, rfl⟩ v ⟨q, hq, rfl⟩
    have hsq : ∀ (f : ℤ × ℤ → ℤ),
        ((orbit2D x).sup' hne f - (orbit2D x).inf' hne f).natAbs = orbitBoxSide2D x →
        f p ∈ Set.Icc ((orbit2D x).inf' hne f) ((orbit2D x).sup' hne f) →
        f q ∈ Set.Icc ((orbit2D x).inf' hne f) ((orbit2D x).sup' hne f) →
        ((f p - f q : ℤ) : ℝ) ^ 2 ≤ (orbitBoxSide2D x : ℝ) ^ 2 := fun f hf hpI hqI ↦ by
      have hd : (f p - f q).natAbs ≤ orbitBoxSide2D x := by
        rw [← hf]; rcases hpI with ⟨_, _⟩; rcases hqI with ⟨_, _⟩; omega
      exact_mod_cast (by rw [← Int.natAbs_sq (f p - f q)]; exact_mod_cast
        Nat.pow_le_pow_left hd 2 : (f p - f q) ^ 2 ≤ (orbitBoxSide2D x : ℤ) ^ 2)
    have hsq1 := hsq Prod.fst (orbit2D_fst_span x hne)
      ⟨Finset.inf'_le _ hp, Finset.le_sup' _ hp⟩ ⟨Finset.inf'_le _ hq, Finset.le_sup' _ hq⟩
    have hsq2 := hsq Prod.snd (orbit2D_snd_span x hne)
      ⟨Finset.inf'_le _ hp, Finset.le_sup' _ hp⟩ ⟨Finset.inf'_le _ hq, Finset.le_sup' _ hq⟩
    rw [dist_toEuclid_eq, diam2D_apply]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (by rw [diam2D_apply]; positivity) hle) ?_
  have hmem : ∀ i : Fin 6, toEuclid (orbit2DPoint x i) ∈ S :=
    fun i ↦ ⟨orbit2DPoint x i, mem_orbit2D_iff.mpr ⟨i, rfl⟩, rfl⟩
  have h14 := (dist_toEuclid_P1_P4 x) ▸ Metric.dist_le_diam_of_mem hS_bdd (hmem 0) (hmem 3)
  have h25 := (dist_toEuclid_P2_P5 x) ▸ Metric.dist_le_diam_of_mem hS_bdd (hmem 1) (hmem 4)
  have h36 := (dist_toEuclid_P3_P6 x) ▸ Metric.dist_le_diam_of_mem hS_bdd (hmem 2) (hmem 5)
  rw [diam2D_apply, orbitBoxSide2D_apply]; push_cast
  rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg 2), mul_max_of_nonneg _ _ (Real.sqrt_nonneg 2)]
  exact max_le (max_le h14 h25) h36

/-- `x` belongs to the Euclidean diameter of `orbit2D x` if some orbit point attains the
Euclidean diameter distance from `x`. -/
def belongsToDiam2D (x : ℤ × ℤ) : Prop :=
  ∃ y ∈ orbit2D x,
    dist (toEuclid x) (toEuclid y) = Metric.diam (toEuclid '' (orbit2D x : Set (ℤ × ℤ)))
theorem belongsToDiam2D_def : belongsToDiam2D = fun x : ℤ × ℤ ↦ ∃ y ∈ orbit2D x,
    dist (toEuclid x) (toEuclid y) = Metric.diam (toEuclid '' (orbit2D x : Set (ℤ × ℤ))) := rfl

private lemma natAbs_add_eq_boxSide_iff (x : ℤ × ℤ) :
    (x.1 + x.2).natAbs = orbitBoxSide2D x ↔
      (0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) ∨
        (x.1 ≤ 0 ∧ 2 * x.1 ≤ x.2 ∧ 2 * x.2 ≤ x.1) := by
  rw [orbitBoxSide2D_apply]
  rcases Int.natAbs_eq (x.1 + x.2) with ha | ha <;>
    rcases Int.natAbs_eq (x.1 - 2 * x.2) with hb | hb <;>
    rcases Int.natAbs_eq (x.2 - 2 * x.1) with hc | hc <;> omega

/-- Exact characterization of points belonging to the Euclidean diameter of their 2D orbit. -/
theorem belongsToDiam2D_iff (x : ℤ × ℤ) :
    belongsToDiam2D x ↔
      (0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) ∨
        (x.1 ≤ 0 ∧ 2 * x.1 ≤ x.2 ∧ 2 * x.2 ≤ x.1) := by
  rw [belongsToDiam2D_def]; dsimp only
  rw [metricDiam_orbit2D_eq, ← natAbs_add_eq_boxSide_iff]
  constructor
  · rintro ⟨y, hy, hdist⟩; rcases mem_orbit2D_iff.mp hy with ⟨i, rfl⟩
    have hsqZ : (x.1 - (orbit2DPoint x i).1) ^ 2 + (x.2 - (orbit2DPoint x i).2) ^ 2 =
        2 * (orbitBoxSide2D x : ℤ) ^ 2 := by
      have h0 : 0 ≤ ((x.1 - (orbit2DPoint x i).1 : ℤ) : ℝ) ^ 2 +
          ((x.2 - (orbit2DPoint x i).2 : ℤ) : ℝ) ^ 2 := by positivity
      rw [dist_toEuclid_eq, diam2D_apply] at hdist
      have hs := congrArg (fun t : ℝ ↦ t ^ 2) hdist
      rw [Real.sq_sqrt h0, mul_pow, Real.sq_sqrt (by norm_num)] at hs; exact_mod_cast hs
    have hbd : ∀ d : ℤ, d.natAbs ≤ orbitBoxSide2D x → d ^ 2 ≤ (orbitBoxSide2D x : ℤ) ^ 2 :=
      fun d hd ↦ by rw [← Int.natAbs_sq]; exact_mod_cast Nat.pow_le_pow_left hd 2
    have hL1 := hbd (x.1 + x.2) (by rw [orbitBoxSide2D_apply]; omega)
    have hL2 := hbd (x.1 - 2 * x.2) (by rw [orbitBoxSide2D_apply]; omega)
    have hL3 := hbd (x.2 - 2 * x.1) (by rw [orbitBoxSide2D_apply]; omega)
    have heq : ∀ d : ℤ, d ^ 2 = (orbitBoxSide2D x : ℤ) ^ 2 → d.natAbs = orbitBoxSide2D x :=
      fun d hd ↦ Nat.pow_left_injective (by decide : 2 ≠ 0)
        (by exact_mod_cast (by rw [Int.natAbs_sq, hd] :
          (d.natAbs : ℤ) ^ 2 = (orbitBoxSide2D x : ℤ) ^ 2))
    have hZ0 : (orbitBoxSide2D x : ℤ) ^ 2 = 0 → (x.1 + x.2).natAbs = orbitBoxSide2D x := fun hz ↦ by
      have hz' : orbitBoxSide2D x = 0 := Int.natCast_eq_zero.mp (sq_eq_zero_iff.mp hz)
      rw [orbitBoxSide2D_apply] at hz' ⊢; omega
    have hnn := sq_nonneg (orbitBoxSide2D x : ℤ)
    have hz2 : (0 : ℤ) ^ 2 = 0 := rfl
    have h12 : x.1 - (-x.1 + x.2) = -(x.2 - 2 * x.1) := by ring
    have h45 : x.2 - (x.1 - x.2) = -(x.1 - 2 * x.2) := by ring
    rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [orbit2DPoint_zero, sub_self, hz2, add_zero] at hsqZ; exact hZ0 (by linarith)
    · simp only [orbit2DPoint_one, h12, sub_self, hz2, add_zero, neg_sq] at hsqZ
      exact hZ0 (by linarith)
    · simp only [orbit2DPoint_two, h12, show x.2 - -x.1 = x.1 + x.2 by ring, neg_sq] at hsqZ
      exact heq _ (by linarith)
    · simp only [orbit2DPoint_three, sub_neg_eq_add, add_comm x.2 x.1, ← two_mul] at hsqZ
      exact heq _ (by linarith)
    · simp only [orbit2DPoint_four, sub_neg_eq_add, h45, neg_sq] at hsqZ; exact heq _ (by linarith)
    · simp only [orbit2DPoint_five, sub_self, hz2, zero_add, h45, neg_sq] at hsqZ
      exact hZ0 (by linarith)
  · intro hbox; refine ⟨orbit2DPoint x 3, mem_orbit2D_iff.mpr ⟨3, rfl⟩, ?_⟩
    change dist (toEuclid (orbit2DPoint x 0)) (toEuclid (orbit2DPoint x 3)) = _
    rw [dist_toEuclid_P1_P4, diam2D_apply, hbox]

/-! ### 5. Representative Domain, Hexagon $\mathcal{H}$, Triangle Cycles, and Arithmetic Orbits -/

/-- Fundamental cone $0 \le x_1 \le 2x_2$, $x_2 \le 2x_1$ of orbit representatives in Q₁. -/
def inFundCone2D (x : ℤ × ℤ) : Prop := 0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1
theorem inFundCone2D_def :
    inFundCone2D = fun x : ℤ × ℤ ↦ 0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1 := rfl
@[simp] theorem inFundCone2D_iff (x : ℤ × ℤ) :
    inFundCone2D x ↔ 0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1 := Iff.rfl
theorem inFundCone2D_iff_op_nonneg (x : ℤ × ℤ) :
    inFundCone2D x ↔ 0 ≤ 2 * x.1 - x.2 ∧ 0 ≤ 2 * x.2 - x.1 := by rw [inFundCone2D_iff]; omega

/-- Lattice square $[0, M]^2 \cap \mathbb{Z}^2$. -/
def inBox2D (M : ℕ) (x : ℤ × ℤ) : Prop := 0 ≤ x.1 ∧ x.1 ≤ M ∧ 0 ≤ x.2 ∧ x.2 ≤ M
theorem inBox2D_def :
    inBox2D = fun (M : ℕ) (x : ℤ × ℤ) ↦ 0 ≤ x.1 ∧ x.1 ≤ M ∧ 0 ≤ x.2 ∧ x.2 ≤ M := rfl
@[simp] theorem inBox2D_iff (M : ℕ) (x : ℤ × ℤ) :
    inBox2D M x ↔ 0 ≤ x.1 ∧ x.1 ≤ M ∧ 0 ≤ x.2 ∧ x.2 ≤ M := Iff.rfl

/-- Hexagon $\mathcal{H}(M) = \{ (x_1, x_2) \in \mathbb{Z}^2 : |x_1| \le M, |x_2| \le M,
|x_1 - x_2| \le M \}$. -/
def inHexagonH (M : ℕ) (x : ℤ × ℤ) : Prop := |x.1| ≤ M ∧ |x.2| ≤ M ∧ |x.1 - x.2| ≤ M
theorem inHexagonH_def :
    inHexagonH = fun (M : ℕ) (x : ℤ × ℤ) ↦ |x.1| ≤ M ∧ |x.2| ≤ M ∧ |x.1 - x.2| ≤ M := rfl
@[simp] theorem inHexagonH_iff (M : ℕ) (x : ℤ × ℤ) :
    inHexagonH M x ↔ |x.1| ≤ M ∧ |x.2| ≤ M ∧ |x.1 - x.2| ≤ M := Iff.rfl

/-- Every 2D orbit in $\mathbb{Z}^2$ has a unique representative in `inFundCone2D`. -/
theorem existsUnique_inFundCone2D (x : ℤ × ℤ) : ∃! y, y ∈ orbit2D x ∧ inFundCone2D y := by
  have hunique : ∀ y z, y ∈ orbit2D x → inFundCone2D y → z ∈ orbit2D x → inFundCone2D z →
      y = z := fun y z hy hyc hz hzc ↦ by
    rcases mem_orbit2D_iff.mp (orbit2D_eq_of_mem hy ▸ hz) with ⟨i, rfl⟩
    rw [inFundCone2D_iff_op_nonneg] at hyc hzc
    rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [orbit2DPoint] at hzc ⊢ <;> ext <;> omega
  suffices hex : ∃ y, y ∈ orbit2D x ∧ inFundCone2D y by
    rcases hex with ⟨y, hy, hyc⟩; exact ⟨y, ⟨hy, hyc⟩, fun z ⟨hz, hzc⟩ ↦ hunique z y hz hzc hy hyc⟩
  by_cases ha : 0 ≤ 2 * x.1 - x.2 <;> by_cases hc : 0 ≤ 2 * x.2 - x.1
  · exact ⟨orbit2DPoint x 0, mem_orbit2D_self x, (inFundCone2D_iff_op_nonneg _).mpr ⟨ha, hc⟩⟩
  · by_cases hb : 0 ≤ x.1 + x.2 <;>
      [exact ⟨orbit2DPoint x 5, mem_orbit2D_iff.mpr ⟨5, rfl⟩, by simp; omega⟩;
       exact ⟨orbit2DPoint x 4, mem_orbit2D_iff.mpr ⟨4, rfl⟩, by simp; omega⟩]
  · by_cases hb : 0 ≤ x.1 + x.2 <;>
      [exact ⟨orbit2DPoint x 1, mem_orbit2D_iff.mpr ⟨1, rfl⟩, by simp; omega⟩;
       exact ⟨orbit2DPoint x 2, mem_orbit2D_iff.mpr ⟨2, rfl⟩, by simp; omega⟩]
  · exact ⟨orbit2DPoint x 3, mem_orbit2D_iff.mpr ⟨3, rfl⟩, by simp; omega⟩

theorem inBox2D_of_mem_orbit2D_of_inFundCone2D {M : ℕ} {x y : ℤ × ℤ}
    (hx : inBox2D M x) (hy : y ∈ orbit2D x) (hc : inFundCone2D y) : inBox2D M y := by
  rcases mem_orbit2D_iff.mp hy with ⟨i, rfl⟩
  rw [inBox2D_iff] at hx ⊢; rw [inFundCone2D_iff] at hc
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [orbit2DPoint] at hc ⊢ <;> omega
theorem inHexagonH_of_mem_orbit2D {M : ℕ} {x y : ℤ × ℤ}
    (hx : inHexagonH M x) (hy : y ∈ orbit2D x) : inHexagonH M y := by
  rcases mem_orbit2D_iff.mp hy with ⟨i, rfl⟩
  rw [inHexagonH_iff] at hx ⊢; simp only [abs_le] at hx ⊢
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [orbit2DPoint] <;> exact ⟨by omega, by omega, by omega⟩
theorem existsUnique_inFundCone2D_of_inBox2D {M : ℕ} {x : ℤ × ℤ} (hx : inBox2D M x) :
    ∃! y, y ∈ orbit2D x ∧ inFundCone2D y ∧ inBox2D M y :=
  let ⟨y, ⟨hy, hyc⟩, huniq⟩ := existsUnique_inFundCone2D x
  ⟨y, ⟨hy, hyc, inBox2D_of_mem_orbit2D_of_inFundCone2D hx hy hyc⟩,
    fun z ⟨hz, hzc, _⟩ ↦ huniq z ⟨hz, hzc⟩⟩
theorem existsUnique_inFundCone2D_of_inHexagonH {M : ℕ} {x : ℤ × ℤ} (hx : inHexagonH M x) :
    ∃! y, y ∈ orbit2D x ∧ inFundCone2D y ∧ inHexagonH M y :=
  let ⟨y, ⟨hy, hyc⟩, huniq⟩ := existsUnique_inFundCone2D x
  ⟨y, ⟨hy, hyc, inHexagonH_of_mem_orbit2D hx hy⟩, fun z ⟨hz, hzc, _⟩ ↦ huniq z ⟨hz, hzc⟩⟩

/-! #### Triangle and Segment Cycles on $\mathbb{R}^2$ (`SectionRepresentativeOrbits`) -/

/-- Linear extension of $\mathcal{K}_1$ to $\mathbb{R}^2$. -/
def opK1Lin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (-x.1 + x.2, x.2)
  map_add' _ _ := Prod.ext (by simp; ring) rfl
  map_smul' _ _ := Prod.ext (by simp; ring) (by simp)
@[simp] theorem opK1Lin_apply (x : ℝ × ℝ) : opK1Lin x = (-x.1 + x.2, x.2) := rfl
/-- Linear extension of $\mathcal{K}_2$ to $\mathbb{R}^2$. -/
def opK2Lin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (x.1, x.1 - x.2)
  map_add' _ _ := Prod.ext rfl (by simp; ring)
  map_smul' _ _ := Prod.ext (by simp) (by simp; ring)
@[simp] theorem opK2Lin_apply (x : ℝ × ℝ) : opK2Lin x = (x.1, x.1 - x.2) := rfl
/-- Closed triangle $\triangle PQR = \mathrm{conv}\{P, Q, R\}$ in $\mathbb{R}^2$. -/
def triangle2D (P Q R : ℝ × ℝ) : Set (ℝ × ℝ) := convexHull ℝ {P, Q, R}
theorem triangle2D_def : triangle2D = fun P Q R : ℝ × ℝ ↦ convexHull ℝ {P, Q, R} := rfl
private lemma linearMap_image_triangle2D (f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (P Q R : ℝ × ℝ) :
    f '' triangle2D P Q R = triangle2D (f P) (f Q) (f R) := by
  rw [triangle2D_def, f.image_convexHull]; congr 1; ext u; simp
private lemma linearMap_image_segment (f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (P Q : ℝ × ℝ) :
    f '' segment ℝ P Q = segment ℝ (f P) (f Q) := image_segment ℝ f.toAffineMap P Q

/-- Hexagonal boundary segment cycle starting at the top-right segment from $(M, M)$ to
$(M/2, M)$. -/
theorem seg_A_alpha_cycle (M : ℝ) :
    opK1Lin '' segment ℝ (M, M) (M / 2, M) = segment ℝ (0, M) (M / 2, M) ∧
      opK2Lin '' segment ℝ (0, M) (M / 2, M) = segment ℝ (0, -M) (M / 2, -M / 2) ∧
      opK1Lin '' segment ℝ (0, -M) (M / 2, -M / 2) = segment ℝ (-M, -M) (-M, -M / 2) ∧
      opK2Lin '' segment ℝ (-M, -M) (-M, -M / 2) = segment ℝ (-M, 0) (-M, -M / 2) ∧
      opK1Lin '' segment ℝ (-M, 0) (-M, -M / 2) = segment ℝ (M, 0) (M / 2, -M / 2) ∧
      opK2Lin '' segment ℝ (M, 0) (M / 2, -M / 2) = segment ℝ (M, M) (M / 2, M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [linearMap_image_segment]; congr 1 <;> ext <;> dsimp only [opK1Lin_apply, opK2Lin_apply])
  all_goals ring

/-- Hexagonal boundary segment cycle starting at the right-upper segment from $(M, M)$ to
$(M, M/2)$. -/
theorem seg_A_eta_cycle (M : ℝ) :
    opK1Lin '' segment ℝ (M, M) (M, M / 2) = segment ℝ (0, M) (-M / 2, M / 2) ∧
      opK2Lin '' segment ℝ (0, M) (-M / 2, M / 2) = segment ℝ (0, -M) (-M / 2, -M) ∧
      opK1Lin '' segment ℝ (0, -M) (-M / 2, -M) = segment ℝ (-M, -M) (-M / 2, -M) ∧
      opK2Lin '' segment ℝ (-M, -M) (-M / 2, -M) = segment ℝ (-M, 0) (-M / 2, M / 2) ∧
      opK1Lin '' segment ℝ (-M, 0) (-M / 2, M / 2) = segment ℝ (M, 0) (M, M / 2) ∧
      opK2Lin '' segment ℝ (M, 0) (M, M / 2) = segment ℝ (M, M) (M, M / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [linearMap_image_segment]; congr 1 <;> ext <;> dsimp only [opK1Lin_apply, opK2Lin_apply])
  all_goals ring

/-- Six-triangle cycle starting at $\triangle A\alpha O$ with vertices $(M, M)$, $(M/2, M)$,
and $(0, 0)$. -/
theorem tri_A_alpha_O_cycle (M : ℝ) :
    opK1Lin '' triangle2D (M, M) (M / 2, M) (0, 0) = triangle2D (0, M) (M / 2, M) (0, 0) ∧
      opK2Lin '' triangle2D (0, M) (M / 2, M) (0, 0) =
        triangle2D (0, -M) (M / 2, -M / 2) (0, 0) ∧
      opK1Lin '' triangle2D (0, -M) (M / 2, -M / 2) (0, 0) =
        triangle2D (-M, -M) (-M, -M / 2) (0, 0) ∧
      opK2Lin '' triangle2D (-M, -M) (-M, -M / 2) (0, 0) =
        triangle2D (-M, 0) (-M, -M / 2) (0, 0) ∧
      opK1Lin '' triangle2D (-M, 0) (-M, -M / 2) (0, 0) =
        triangle2D (M, 0) (M / 2, -M / 2) (0, 0) ∧
      opK2Lin '' triangle2D (M, 0) (M / 2, -M / 2) (0, 0) =
        triangle2D (M, M) (M / 2, M) (0, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [linearMap_image_triangle2D]; congr 1 <;> ext <;> dsimp only [opK1Lin_apply, opK2Lin_apply])
  all_goals ring

/-- Six-triangle cycle starting at $\triangle A\eta O$ with vertices $(M, M)$, $(M, M/2)$,
and $(0, 0)$. -/
theorem tri_A_eta_O_cycle (M : ℝ) :
    opK1Lin '' triangle2D (M, M) (M, M / 2) (0, 0) = triangle2D (0, M) (-M / 2, M / 2) (0, 0) ∧
      opK2Lin '' triangle2D (0, M) (-M / 2, M / 2) (0, 0) =
        triangle2D (0, -M) (-M / 2, -M) (0, 0) ∧
      opK1Lin '' triangle2D (0, -M) (-M / 2, -M) (0, 0) =
        triangle2D (-M, -M) (-M / 2, -M) (0, 0) ∧
      opK2Lin '' triangle2D (-M, -M) (-M / 2, -M) (0, 0) =
        triangle2D (-M, 0) (-M / 2, M / 2) (0, 0) ∧
      opK1Lin '' triangle2D (-M, 0) (-M / 2, M / 2) (0, 0) =
        triangle2D (M, 0) (M, M / 2) (0, 0) ∧
      opK2Lin '' triangle2D (M, 0) (M, M / 2) (0, 0) =
        triangle2D (M, M) (M, M / 2) (0, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [linearMap_image_triangle2D]; congr 1 <;> ext <;> dsimp only [opK1Lin_apply, opK2Lin_apply])
  all_goals ring

/-- Reflection of the second- and fourth-quadrant triangles $\triangle OB\beta$ and
$\triangle OE\epsilon$ across the secondary diagonal via length-3 words. -/
theorem tri_NQSE_selfReflection (M : ℝ) :
    (opK2Lin.comp (opK1Lin.comp opK2Lin)) '' triangle2D (0, 0) (0, M) (-M / 2, M / 2) =
        triangle2D (0, 0) (-M, 0) (-M / 2, M / 2) ∧
      (opK1Lin.comp (opK2Lin.comp opK1Lin)) '' triangle2D (0, 0) (0, -M) (M / 2, -M / 2) =
        triangle2D (0, 0) (M, 0) (M / 2, -M / 2) := by
  refine ⟨?_, ?_⟩ <;>
    (rw [linearMap_image_triangle2D]; congr 1 <;> ext <;>
      dsimp only [LinearMap.comp_apply, opK1Lin_apply, opK2Lin_apply])
  all_goals ring

private lemma orbitDist_step_eq_one (j : Fin 2) (x y : ℤ × ℤ)
    (hj : opK 2 j ![x.1, x.2] = ![y.1, y.2]) (hne : x ≠ y) :
    orbitDist 2 ![x.1, x.2] ![y.1, y.2] = 1 := by
  have hv : ![x.1, x.2] ≠ ![y.1, y.2] := fun h ↦ hne (Prod.ext (congrFun h 0) (congrFun h 1))
  have hle : orbitDist 2 ![x.1, x.2] ![y.1, y.2] ≤ 1 :=
    orbitDist_le_length (w := [j]) (by simpa [List.foldr_cons, List.foldr_nil] using hj)
  have hne0 : orbitDist 2 ![x.1, x.2] ![y.1, y.2] ≠ 0 :=
    (orbitDist_eq_zero_iff ⟨[j], by simpa⟩).ne.mpr hv
  omega
theorem orbitDist_opK1_eq_one {x : ℤ × ℤ} (hx : x.2 ≠ 2 * x.1) :
    orbitDist 2 ![x.1, x.2] ![(opK1 x).1, (opK1 x).2] = 1 :=
  orbitDist_step_eq_one 0 x (opK1 x) (opK_finTwo_zero x)
    fun h ↦ hx ((opK1_eq_self_iff x).mp h.symm)
theorem orbitDist_opK2_eq_one {x : ℤ × ℤ} (hx : x.1 ≠ 2 * x.2) :
    orbitDist 2 ![x.1, x.2] ![(opK2 x).1, (opK2 x).2] = 1 :=
  orbitDist_step_eq_one 1 x (opK2 x) (opK_finTwo_one x)
    fun h ↦ hx ((opK2_eq_self_iff x).mp h.symm)

theorem orbitDist_opposite_eq_three {x : ℤ × ℤ}
    (h1 : x.1 + x.2 ≠ 0) (h2 : x.1 ≠ 2 * x.2) (h3 : x.2 ≠ 2 * x.1) :
    orbitDist 2 ![x.1, x.2] ![-x.2, -x.1] = 3 := by
  have hw3 : ([0, 1, 0] : List (Fin 2)).foldr (opK 2) ![x.1, x.2] = ![-x.2, -x.1] := by
    simp only [List.foldr_cons, List.foldr_nil, opK_finTwo_zero, opK_finTwo_one]
    ext i; rcases fin2_eq i with rfl | rfl <;>
      (dsimp only [Fin.isValue, cons_val_zero, cons_val_one, opK1_apply, opK2_apply]; ring)
  have hle : orbitDist 2 ![x.1, x.2] ![-x.2, -x.1] ≤ 3 := orbitDist_le_length hw3
  rcases exists_list_length_eq_orbitDist ⟨[0, 1, 0], hw3⟩ with ⟨w, hwlen, hwx⟩
  by_contra hne; have hlt : w.length < 3 := by omega
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> [
    (have h0 := congrFun hwx 0; simp at h0; omega);
    rcases fin2_eq a with rfl | rfl;
    (rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl);
    (simp only [List.length_cons] at hlt; omega)]
  all_goals
    simp only [List.foldr_cons, List.foldr_nil, opK_finTwo_zero, opK_finTwo_one] at hwx
    have h0 := congrFun hwx 0; have h1' := congrFun hwx 1
    simp only [Fin.isValue, cons_val_zero, cons_val_one, opK1_apply, opK2_apply] at h0 h1'
    omega

/-! #### Arithmetic Examples: Pythagorean Squares and Twin Primes -/

/-- If $a^2 + b^2 = c^2$, every point in `orbit2D (a^2, c^2)` has coordinates equal to squares
or negatives of squares. -/
theorem orbit2D_pythagorean_squares {a b c : ℤ} (h : a ^ 2 + b ^ 2 = c ^ 2) {y : ℤ × ℤ}
    (hy : y ∈ orbit2D (a ^ 2, c ^ 2)) :
    (∃ k : ℤ, y.1 = k ^ 2 ∨ y.1 = -(k ^ 2)) ∧ (∃ k : ℤ, y.2 = k ^ 2 ∨ y.2 = -(k ^ 2)) := by
  have hcb : -(a ^ 2) + c ^ 2 = b ^ 2 := by linarith
  have hab : a ^ 2 - c ^ 2 = -(b ^ 2) := by linarith
  rcases mem_orbit2D_iff.mp hy with ⟨i, rfl⟩
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    [exact ⟨⟨a, Or.inl rfl⟩, ⟨c, Or.inl rfl⟩⟩; exact ⟨⟨b, Or.inl hcb⟩, ⟨c, Or.inl rfl⟩⟩;
     exact ⟨⟨b, Or.inl hcb⟩, ⟨a, Or.inr rfl⟩⟩; exact ⟨⟨c, Or.inr rfl⟩, ⟨a, Or.inr rfl⟩⟩;
     exact ⟨⟨c, Or.inr rfl⟩, ⟨b, Or.inr hab⟩⟩; exact ⟨⟨a, Or.inl rfl⟩, ⟨b, Or.inr hab⟩⟩]

/-- If $p$ and $p + 2$ are prime, every coordinate of every point in `orbit2D (p, p + 2)` is a
prime number or the negative of a prime number. -/
theorem orbit2D_twin_primes {p : ℕ} (hp : Nat.Prime p) (hp2 : Nat.Prime (p + 2)) {y : ℤ × ℤ}
    (hy : y ∈ orbit2D (p, p + 2)) :
    (∃ q : ℕ, Nat.Prime q ∧ (y.1 = q ∨ y.1 = -(q : ℤ))) ∧
      (∃ q : ℕ, Nat.Prime q ∧ (y.2 = q ∨ y.2 = -(q : ℤ))) := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  rcases mem_orbit2D_iff.mp hy with ⟨i, rfl⟩
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    [exact ⟨⟨p, hp, Or.inl rfl⟩, ⟨p + 2, hp2, Or.inl (by push_cast; rfl)⟩⟩;
     exact ⟨⟨2, h2, Or.inl (by simp)⟩, ⟨p + 2, hp2, Or.inl (by simp)⟩⟩;
     exact ⟨⟨2, h2, Or.inl (by simp)⟩, ⟨p, hp, Or.inr (by simp)⟩⟩;
     exact ⟨⟨p + 2, hp2, Or.inr (by simp)⟩, ⟨p, hp, Or.inr (by simp)⟩⟩;
     exact ⟨⟨p + 2, hp2, Or.inr (by simp)⟩, ⟨2, h2, Or.inr (by simp)⟩⟩;
     exact ⟨⟨p, hp, Or.inl (by simp)⟩, ⟨2, h2, Or.inr (by simp)⟩⟩]

end Papers.arxiv_2509_17838
