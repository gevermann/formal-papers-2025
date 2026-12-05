module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15855.Defs
public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.CoverGraph
public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.GirthObstruction
public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.LogGirthGraph

/-!
# Nowak and Ostrovskii Hamming Obstructions for `arXiv:2511.15855`

This module formalizes the two Hamming-cube coarse geometry obstructions used in Sections 6 and 7
of V. Manuilov, *Paths in graphs: bounded geometry and property A* (`arXiv:2511.15855`):

1. **The Hamming cube $(\mathbb{Z}/2\mathbb{Z})^m$ and coordinate-flip involutions**:
   * `HammingCube`: the finite metric space $(\mathbb{Z}/2\mathbb{Z})^m$ equipped with the Hamming
     metric from `Mathlib.InformationTheory.Hamming`.
   * `hammingFlip`: the coordinate-flip involution $x \mapsto x + e_i$ on `HammingCube m`.
2. **Nowak's Higson–Roe obstruction (Section 6, p. 12)**:
   * `hammingCube_pointwise_obstruction` and `hammingCube_higsonRoe_obstruction`: the quantitative
     double-counting inequality $(m - S) \le 2S + 2m\varepsilon^2$ for unit-normalized functions on
     $(\mathbb{Z}/2\mathbb{Z})^m$ with support radius $S$ and edge variation $\varepsilon$.
   * `not_satisfiesHigsonRoe_of_hammingCube_embeddings` and `not_satisfiesHigsonRoe_nowakSpace`:
     any metric space admitting uniform bilipschitz embeddings of `HammingCube m` for all
     $m \in \mathbb{N}$ (in particular Nowak's coarse disjoint union
     $\bigsqcup_{m \in \mathbb{N}} (\mathbb{Z}/2\mathbb{Z})^m$) fails the Higson–Roe condition.
3. **Ostrovskii's bounded-geometry non-Property-A subspace theorem (Section 7, p. 13)**:
   * `ostrovskiiBaseGraph`, `OstrovskiiVert`, `ostrovskiiDist`, `ostrovskiiToHamming`:
     high-girth $\mathbb{Z}/2\mathbb{Z}$-homology cover graphs embedded isometrically into Hamming
     cubes via cut-set parity coordinates, with uniform degree bounds in $[3, 5]$ and ball growth
     $\le 6^r$ up to the girth scale.
   * `exists_boundedGeometry_not_hasPropertyA_of_hammingCube_embeddings` and
     `exists_boundedGeometry_not_hasPropertyA_nowakSpace`: any metric space admitting uniform
     bilipschitz embeddings of `HammingCube m` for all $m \in \mathbb{N}$ contains a subset of
     bounded geometry without Yu's property $\mathrm{A}$.

All proofs are complete under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff ENNReal

/-! ## Section 1: The Hamming Cube $(\mathbb{Z}/2\mathbb{Z})^m$ and Coordinate Flips -/

section HammingCubeBasics

/-- The $m$-dimensional Hamming cube $(\mathbb{Z}/2\mathbb{Z})^m$ equipped with the Hamming metric
$\rho(x, y) = |\{i \in \mathrm{Fin}\ m : x_i \neq y_i\}|$ (Section 4, p. 10; Section 6, p. 12). -/
abbrev HammingCube (m : ℕ) : Type :=
  Hamming (fun _ : Fin m ↦ ZMod 2)

/-- Flip the $i$-th coordinate of a point $x \in (\mathbb{Z}/2\mathbb{Z})^m$ by adding
$1 \in \mathbb{Z}/2\mathbb{Z}$. -/
def hammingFlip {m : ℕ} (i : Fin m) (x : HammingCube m) : HammingCube m :=
  Hamming.toHamming (Function.update (Hamming.ofHamming x) i (Hamming.ofHamming x i + 1))

private lemma zmod2_add_one_add_one (a : ZMod 2) : a + 1 + 1 = a := by
  fin_cases a <;> rfl

private lemma zmod2_add_one_ne_self (a : ZMod 2) : a + 1 ≠ a := by
  intro h
  have h1 : (1 : ZMod 2) = 0 := by
    have := congrArg (· - a) h
    simp at this
  exact one_ne_zero h1

private lemma zmod2_add_one_eq_iff_ne (a b : ZMod 2) : a + 1 = b ↔ a ≠ b := by
  constructor
  · rintro rfl
    exact (zmod2_add_one_ne_self a).symm
  · intro hne
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd rfl hne

/-- Coordinate flip `hammingFlip i` is an involution on `HammingCube m`. -/
theorem hammingFlip_involutive {m : ℕ} (i : Fin m) :
    Function.Involutive (hammingFlip i) := by
  intro x
  dsimp only [hammingFlip]
  apply Hamming.ofHamming.injective
  funext j
  by_cases hj : j = i
  · subst hj
    simp [zmod2_add_one_add_one]
  · simp [hj]

@[simp]
theorem hammingFlip_hammingFlip {m : ℕ} (i : Fin m) (x : HammingCube m) :
    hammingFlip i (hammingFlip i x) = x :=
  hammingFlip_involutive i x

/-- Equivalence of `HammingCube m` induced by the coordinate-flip involution `hammingFlip i`. -/
def hammingFlipEquiv {m : ℕ} (i : Fin m) : HammingCube m ≃ HammingCube m :=
  (hammingFlip_involutive i).toPerm

@[simp]
theorem hammingFlipEquiv_apply {m : ℕ} (i : Fin m) (x : HammingCube m) :
    hammingFlipEquiv i x = hammingFlip i x := by rfl

@[simp]
theorem hammingFlip_coord_same {m : ℕ} (i : Fin m) (x : HammingCube m) :
    Hamming.ofHamming (hammingFlip i x) i = Hamming.ofHamming x i + 1 := by
  simp [hammingFlip]

theorem hammingFlip_coord_eq_iff {m : ℕ} (i : Fin m) (x z : HammingCube m) :
    Hamming.ofHamming (hammingFlip i x) i = Hamming.ofHamming z i ↔
      Hamming.ofHamming x i ≠ Hamming.ofHamming z i := by
  rw [hammingFlip_coord_same, zmod2_add_one_eq_iff_ne]

/-- Flipping one coordinate changes a point of `HammingCube m` by Hamming distance `1`. -/
theorem dist_hammingFlip_self {m : ℕ} (i : Fin m) (x : HammingCube m) :
    dist x (hammingFlip i x) = 1 := by
  rw [Hamming.dist_eq_hammingDist]
  have hfilter :
      Finset.univ.filter
        (fun j : Fin m ↦ Hamming.ofHamming x j ≠ Hamming.ofHamming (hammingFlip i x) j) = {i} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, hammingFlip, Hamming.ofHamming_toHamming]
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, iff_true]
      exact (zmod2_add_one_ne_self _).symm
    · simp [hj]
  rw [hammingDist, hfilter, Finset.card_singleton, Nat.cast_one]

end HammingCubeBasics

/-! ## Section 2: Nowak's Higson–Roe Obstruction -/

section NowakObstruction

private lemma sq_le_two_mul_sq_add_two_mul_sub_sq (a b : ℝ) :
    a ^ 2 ≤ 2 * b ^ 2 + 2 * (a - b) ^ 2 := by
  have h : 0 ≤ (a - 2 * b) ^ 2 := sq_nonneg (a - 2 * b)
  linarith

private lemma card_filter_eq_add_hammingDist {m : ℕ} (x z : HammingCube m) :
    (Finset.univ.filter
      (fun i : Fin m ↦ Hamming.ofHamming x i = Hamming.ofHamming z i)).card +
      hammingDist (Hamming.ofHamming x) (Hamming.ofHamming z) = m := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m)))
    (p := fun i : Fin m ↦ Hamming.ofHamming x i = Hamming.ofHamming z i)
  simpa [hammingDist] using h

/-- Pointwise double-counting inequality on `HammingCube m` for a single scalar function
`g : HammingCube m → ℝ` supported inside the Hamming ball of radius `S` around `z`. -/
theorem hammingCube_pointwise_obstruction {m S : ℕ} (z : HammingCube m)
    (g : HammingCube m → ℝ)
    (hsupp : ∀ x : HammingCube m,
      S ≤ hammingDist (Hamming.ofHamming x) (Hamming.ofHamming z) → g x = 0) :
    ((m : ℝ) - (S : ℝ)) * (∑ x : HammingCube m, (g x) ^ 2) ≤
      2 * (S : ℝ) * (∑ x : HammingCube m, (g x) ^ 2) +
        2 * ∑ x : HammingCube m, ∑ i : Fin m, (g x - g (hammingFlip i x)) ^ 2 := by
  have hlower_x : ∀ x : HammingCube m,
      ((m : ℝ) - (S : ℝ)) * (g x) ^ 2 ≤
        ∑ i : Fin m, if Hamming.ofHamming x i = Hamming.ofHamming z i then (g x) ^ 2 else 0 := by
    intro x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hlt : hammingDist (Hamming.ofHamming x) (Hamming.ofHamming z) < S
    · have hcard := card_filter_eq_add_hammingDist x z
      have hle : (m : ℝ) - (S : ℝ) ≤
          ((Finset.univ.filter
            (fun i : Fin m ↦ Hamming.ofHamming x i = Hamming.ofHamming z i)).card : ℝ) := by
        have hnat : m ≤ (Finset.univ.filter
            (fun i : Fin m ↦ Hamming.ofHamming x i = Hamming.ofHamming z i)).card + S := by
          omega
        have hreal : (m : ℝ) ≤
            ((Finset.univ.filter
              (fun i : Fin m ↦ Hamming.ofHamming x i = Hamming.ofHamming z i)).card : ℝ) +
              (S : ℝ) := by
          exact_mod_cast hnat
        linarith
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg (g x))
    · push Not at hlt
      rw [hsupp x hlt]
      simp
  have hupper_y : ∀ y : HammingCube m,
      (∑ i : Fin m, if Hamming.ofHamming y i ≠ Hamming.ofHamming z i then (g y) ^ 2 else 0) ≤
        (S : ℝ) * (g y) ^ 2 := by
    intro y
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (hammingDist (Hamming.ofHamming y) (Hamming.ofHamming z) : ℝ) * (g y) ^ 2 ≤
      (S : ℝ) * (g y) ^ 2
    by_cases hlt : hammingDist (Hamming.ofHamming y) (Hamming.ofHamming z) < S
    · have hle : (hammingDist (Hamming.ofHamming y) (Hamming.ofHamming z) : ℝ) ≤ (S : ℝ) := by
        exact_mod_cast le_of_lt hlt
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg (g y))
    · push Not at hlt
      rw [hsupp y hlt]
      simp
  have hstep_i : ∀ i : Fin m,
      (∑ x : HammingCube m,
        if Hamming.ofHamming x i = Hamming.ofHamming z i then (g x) ^ 2 else 0) ≤
      2 * (∑ y : HammingCube m,
        if Hamming.ofHamming y i ≠ Hamming.ofHamming z i then (g y) ^ 2 else 0) +
      2 * (∑ x : HammingCube m, (g x - g (hammingFlip i x)) ^ 2) := by
    intro i
    have hpt : ∀ x : HammingCube m,
        (if Hamming.ofHamming x i = Hamming.ofHamming z i then (g x) ^ 2 else 0) ≤
          2 * (if Hamming.ofHamming x i = Hamming.ofHamming z i then
            (g (hammingFlip i x)) ^ 2 else 0) +
          2 * (g x - g (hammingFlip i x)) ^ 2 := by
      intro x
      by_cases hEq : Hamming.ofHamming x i = Hamming.ofHamming z i
      · simp only [hEq, ↓reduceIte]
        exact sq_le_two_mul_sq_add_two_mul_sub_sq (g x) (g (hammingFlip i x))
      · simp only [hEq, ↓reduceIte, mul_zero, zero_add]
        positivity
    have hsum1 :
        (∑ x : HammingCube m,
          if Hamming.ofHamming x i = Hamming.ofHamming z i then (g x) ^ 2 else 0) ≤
        2 * (∑ x : HammingCube m,
          if Hamming.ofHamming x i = Hamming.ofHamming z i then
            (g (hammingFlip i x)) ^ 2 else 0) +
        2 * (∑ x : HammingCube m, (g x - g (hammingFlip i x)) ^ 2) := by
      calc ∑ x : HammingCube m,
            (if Hamming.ofHamming x i = Hamming.ofHamming z i then (g x) ^ 2 else 0)
          ≤ ∑ x : HammingCube m,
              (2 * (if Hamming.ofHamming x i = Hamming.ofHamming z i then
                (g (hammingFlip i x)) ^ 2 else 0) +
              2 * (g x - g (hammingFlip i x)) ^ 2) :=
            Finset.sum_le_sum fun x _ ↦ hpt x
        _ = 2 * (∑ x : HammingCube m,
              if Hamming.ofHamming x i = Hamming.ofHamming z i then
                (g (hammingFlip i x)) ^ 2 else 0) +
            2 * (∑ x : HammingCube m, (g x - g (hammingFlip i x)) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hbij :
        (∑ x : HammingCube m,
          if Hamming.ofHamming x i = Hamming.ofHamming z i then
            (g (hammingFlip i x)) ^ 2 else 0) =
        ∑ y : HammingCube m,
          if Hamming.ofHamming y i ≠ Hamming.ofHamming z i then (g y) ^ 2 else 0 := by
      rw [← Equiv.sum_comp (hammingFlipEquiv i)]
      refine Fintype.sum_congr _ _ fun y ↦ ?_
      simp [zmod2_add_one_eq_iff_ne]
    linarith
  calc ((m : ℝ) - (S : ℝ)) * (∑ x : HammingCube m, (g x) ^ 2)
      = ∑ x : HammingCube m, ((m : ℝ) - (S : ℝ)) * (g x) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ x : HammingCube m, ∑ i : Fin m,
          if Hamming.ofHamming x i = Hamming.ofHamming z i then (g x) ^ 2 else 0 :=
        Finset.sum_le_sum fun x _ ↦ hlower_x x
    _ = ∑ i : Fin m, ∑ x : HammingCube m,
          if Hamming.ofHamming x i = Hamming.ofHamming z i then (g x) ^ 2 else 0 :=
        Finset.sum_comm
    _ ≤ ∑ i : Fin m,
          (2 * (∑ y : HammingCube m,
            if Hamming.ofHamming y i ≠ Hamming.ofHamming z i then (g y) ^ 2 else 0) +
          2 * (∑ x : HammingCube m, (g x - g (hammingFlip i x)) ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ hstep_i i
    _ = 2 * (∑ y : HammingCube m, ∑ i : Fin m,
          if Hamming.ofHamming y i ≠ Hamming.ofHamming z i then (g y) ^ 2 else 0) +
        2 * (∑ x : HammingCube m, ∑ i : Fin m, (g x - g (hammingFlip i x)) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        · exact Finset.sum_comm
        · exact Finset.sum_comm
    _ ≤ 2 * (∑ y : HammingCube m, (S : ℝ) * (g y) ^ 2) +
        2 * (∑ x : HammingCube m, ∑ i : Fin m, (g x - g (hammingFlip i x)) ^ 2) := by
        gcongr with y
        exact hupper_y y
    _ = 2 * (S : ℝ) * (∑ x : HammingCube m, (g x) ^ 2) +
        2 * (∑ x : HammingCube m, ∑ i : Fin m, (g x - g (hammingFlip i x)) ^ 2) := by
        rw [← Finset.mul_sum, mul_assoc]

/-- **Nowak's Finite-Hypercube Obstruction Lemma**:
if $\xi : (\mathbb{Z}/2\mathbb{Z})^m \to (\mathbb{Z}/2\mathbb{Z})^m \to \mathbb{R}$ has unit
$\ell_2$-norm at every vertex, support radius $S$, and coordinate-flip $\ell_2$-variation at most
$\varepsilon$, then $m - S \le 2S + 2m\varepsilon^2$ (Section 6, p. 12, citing Nowak \cite{Nowak}).
-/
theorem hammingCube_higsonRoe_obstruction {m S : ℕ} {ε : ℝ}
    (ξ : HammingCube m → HammingCube m → ℝ)
    (hnorm : ∀ x : HammingCube m, ∑ z : HammingCube m, (ξ x z) ^ 2 = 1)
    (hsupp : ∀ x z : HammingCube m,
      S ≤ hammingDist (Hamming.ofHamming x) (Hamming.ofHamming z) → ξ x z = 0)
    (hvar : ∀ (x : HammingCube m) (i : Fin m),
      ∑ z : HammingCube m, (ξ x z - ξ (hammingFlip i x) z) ^ 2 ≤ ε ^ 2) :
    (m : ℝ) - (S : ℝ) ≤ 2 * (S : ℝ) + 2 * (m : ℝ) * ε ^ 2 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (HammingCube m) : ℝ) := by
    have hne : Nonempty (HammingCube m) := ⟨Hamming.toHamming (fun _ ↦ 0)⟩
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
  have hsum_norm :
      (∑ z : HammingCube m, ∑ x : HammingCube m, (ξ x z) ^ 2) =
        (Fintype.card (HammingCube m) : ℝ) := by
    rw [Finset.sum_comm]
    simp [hnorm]
  have hsum_var :
      (∑ z : HammingCube m, ∑ x : HammingCube m, ∑ i : Fin m,
        (ξ x z - ξ (hammingFlip i x) z) ^ 2) ≤
        (Fintype.card (HammingCube m) : ℝ) * ((m : ℝ) * ε ^ 2) := by
    calc ∑ z : HammingCube m, ∑ x : HammingCube m, ∑ i : Fin m,
          (ξ x z - ξ (hammingFlip i x) z) ^ 2
        = ∑ x : HammingCube m, ∑ i : Fin m, ∑ z : HammingCube m,
            (ξ x z - ξ (hammingFlip i x) z) ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ∑ _x : HammingCube m, ∑ _i : Fin m, ε ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun i _ ↦ hvar x i
      _ = (Fintype.card (HammingCube m) : ℝ) * ((m : ℝ) * ε ^ 2) := by
          simp
  have hsum_pt :
      ((m : ℝ) - (S : ℝ)) * (∑ z : HammingCube m, ∑ x : HammingCube m, (ξ x z) ^ 2) ≤
        2 * (S : ℝ) * (∑ z : HammingCube m, ∑ x : HammingCube m, (ξ x z) ^ 2) +
        2 * (∑ z : HammingCube m, ∑ x : HammingCube m, ∑ i : Fin m,
          (ξ x z - ξ (hammingFlip i x) z) ^ 2) := by
    calc ((m : ℝ) - (S : ℝ)) * (∑ z : HammingCube m, ∑ x : HammingCube m, (ξ x z) ^ 2)
        = ∑ z : HammingCube m, ((m : ℝ) - (S : ℝ)) * (∑ x : HammingCube m, (ξ x z) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ z : HammingCube m,
            (2 * (S : ℝ) * (∑ x : HammingCube m, (ξ x z) ^ 2) +
            2 * (∑ x : HammingCube m, ∑ i : Fin m, (ξ x z - ξ (hammingFlip i x) z) ^ 2)) :=
          Finset.sum_le_sum fun z _ ↦
            hammingCube_pointwise_obstruction z (fun x ↦ ξ x z) (fun x ↦ hsupp x z)
      _ = 2 * (S : ℝ) * (∑ z : HammingCube m, ∑ x : HammingCube m, (ξ x z) ^ 2) +
          2 * (∑ z : HammingCube m, ∑ x : HammingCube m, ∑ i : Fin m,
            (ξ x z - ξ (hammingFlip i x) z) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum_norm] at hsum_pt
  nlinarith

private lemma lp2_summable_sq {Y : Type*} (v : lp (fun _ : Y ↦ ℝ) 2) :
    Summable (fun y : Y ↦ ((v : Y → ℝ) y) ^ 2) := by
  have hmem := lp.memℓp v
  rw [memℓp_gen_iff (by norm_num)] at hmem
  simpa [Real.rpow_two] using hmem

private lemma lp2_tsum_sq_eq_norm_sq {Y : Type*} (v : lp (fun _ : Y ↦ ℝ) 2) :
    (∑' y : Y, ((v : Y → ℝ) y) ^ 2) = ‖v‖ ^ 2 := by
  have hnorm := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
  simpa [Real.rpow_two] using hnorm.symm

/-- **Nowak's Theorem for Spaces Containing Bilipschitz Hamming Cubes** (general lower/upper scaling
constants $0 < c \le R$): if a metric space $Y$ admits maps
$f_m : (\mathbb{Z}/2\mathbb{Z})^m \to Y$ satisfying
$c \cdot d(x, x') \le d_Y(f_m(x), f_m(x')) \le R \cdot d(x, x')$ for all $m \in \mathbb{N}$,
then $Y$ does not satisfy the Higson–Roe condition (Section 6, p. 12). -/
theorem not_satisfiesHigsonRoe_of_hammingCube_embeddings_of_pos
    {Y : Type*} [PseudoMetricSpace Y]
    {c R : ℝ} (hc : 0 < c) (hR : c ≤ R)
    (f : ∀ m : ℕ, HammingCube m → Y)
    (hf_lower : ∀ (m : ℕ) (x y : HammingCube m),
      c * dist x y ≤ dist (f m x) (f m y))
    (hf_upper : ∀ (m : ℕ) (x y : HammingCube m),
      dist (f m x) (f m y) ≤ R * dist x y) :
    ¬ SatisfiesHigsonRoe Y := by
  classical
  intro hHR
  have hRpos : 0 < R := lt_of_lt_of_le hc hR
  obtain ⟨S, hSpos, ξ, hξ_w⟩ :=
    satisfiesHigsonRoe_iff.mp hHR R hRpos (1 / 2) (by norm_num)
  obtain ⟨hξ_norm, hξ_var, hξ_supp⟩ := isHigsonRoeWitness_iff.mp hξ_w
  let Snat : ℕ := Nat.ceil (2 * S / c)
  let m : ℕ := 6 * Snat + 2
  have hcard_pos : (0 : ℝ) < (Fintype.card (HammingCube m) : ℝ) := by
    have hne : Nonempty (HammingCube m) := ⟨Hamming.toHamming (fun _ ↦ 0)⟩
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
  -- For each `y : Y`, pick a center `π y : HammingCube m` if `y` lies in `⋃ x, openBall S (f m x)`
  let π (y : Y) : HammingCube m :=
    if h : ∃ x : HammingCube m, y ∈ openBall S (f m x) then
      Classical.choose h
    else
      Hamming.toHamming (fun _ ↦ 0)
  have hsupp_y : ∀ (y : Y) (x : HammingCube m),
      Snat ≤ hammingDist (Hamming.ofHamming x) (Hamming.ofHamming (π y)) →
        (ξ (f m x) : Y → ℝ) y = 0 := by
    intro y x hge
    by_contra hne
    have hy_ball : y ∈ openBall S (f m x) := hξ_supp (f m x) hne
    have hex : ∃ x' : HammingCube m, y ∈ openBall S (f m x') := ⟨x, hy_ball⟩
    have hy_pi : y ∈ openBall S (f m (π y)) := by
      dsimp only [π]
      simp only [hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    rw [mem_openBall_iff] at hy_ball hy_pi
    have hdist_lt : dist (f m x) (f m (π y)) < 2 * S := by
      calc dist (f m x) (f m (π y))
          ≤ dist (f m x) y + dist y (f m (π y)) := dist_triangle _ _ _
        _ = dist (f m x) y + dist (f m (π y)) y := by rw [dist_comm y]
        _ < S + S := add_lt_add hy_ball hy_pi
        _ = 2 * S := by ring
    have hlow := hf_lower m x (π y)
    rw [Hamming.dist_eq_hammingDist] at hlow
    have hge_real : (2 * S / c : ℝ) ≤
        (hammingDist (Hamming.ofHamming x) (Hamming.ofHamming (π y)) : ℝ) :=
      (Nat.le_ceil (2 * S / c)).trans (by exact_mod_cast hge)
    have hmul : 2 * S ≤ c * (hammingDist (Hamming.ofHamming x) (Hamming.ofHamming (π y)) : ℝ) := by
      have := (div_le_iff₀ hc).mp hge_real
      linarith
    linarith
  have hpt_y : ∀ y : Y,
      ((m : ℝ) - (Snat : ℝ)) * (∑ x : HammingCube m, ((ξ (f m x) : Y → ℝ) y) ^ 2) ≤
        2 * (Snat : ℝ) * (∑ x : HammingCube m, ((ξ (f m x) : Y → ℝ) y) ^ 2) +
          2 * ∑ x : HammingCube m, ∑ i : Fin m,
            ((ξ (f m x) : Y → ℝ) y - (ξ (f m (hammingFlip i x)) : Y → ℝ) y) ^ 2 := by
    intro y
    exact hammingCube_pointwise_obstruction (π y)
      (fun x ↦ (ξ (f m x) : Y → ℝ) y) (hsupp_y y)
  have hsum_sq_x : ∀ x : HammingCube m,
      Summable (fun y : Y ↦ ((ξ (f m x) : Y → ℝ) y) ^ 2) :=
    fun x ↦ lp2_summable_sq (ξ (f m x))
  have htsum_sq_x : ∀ x : HammingCube m,
      (∑' y : Y, ((ξ (f m x) : Y → ℝ) y) ^ 2) = 1 := by
    intro x
    rw [lp2_tsum_sq_eq_norm_sq, hξ_norm (f m x), one_pow]
  have hsum_diff : ∀ (x : HammingCube m) (i : Fin m),
      Summable (fun y : Y ↦
        ((ξ (f m x) : Y → ℝ) y - (ξ (f m (hammingFlip i x)) : Y → ℝ) y) ^ 2) :=
    fun x i ↦ lp2_summable_sq (ξ (f m x) - ξ (f m (hammingFlip i x)))
  have htsum_diff_le : ∀ (x : HammingCube m) (i : Fin m),
      (∑' y : Y,
        ((ξ (f m x) : Y → ℝ) y - (ξ (f m (hammingFlip i x)) : Y → ℝ) y) ^ 2) ≤ (1 / 2 : ℝ) ^ 2 := by
    intro x i
    have hEq :
        (fun y : Y ↦ ((ξ (f m x) : Y → ℝ) y - (ξ (f m (hammingFlip i x)) : Y → ℝ) y) ^ 2) =
          (fun y : Y ↦
            (((ξ (f m x) - ξ (f m (hammingFlip i x)) : lp (fun _ : Y ↦ ℝ) 2) : Y → ℝ) y) ^ 2) :=
      rfl
    rw [hEq, lp2_tsum_sq_eq_norm_sq]
    have hd : dist (f m x) (f m (hammingFlip i x)) ≤ R := by
      calc dist (f m x) (f m (hammingFlip i x))
          ≤ R * dist x (hammingFlip i x) := hf_upper m x (hammingFlip i x)
        _ = R * 1 := by rw [dist_hammingFlip_self]
        _ = R := mul_one R
    have hlt := le_of_lt (hξ_var (f m x) (f m (hammingFlip i x)) hd)
    nlinarith [norm_nonneg (ξ (f m x) - ξ (f m (hammingFlip i x)))]
  have hsum_left :
      Summable (fun y : Y ↦
        ((m : ℝ) - (Snat : ℝ)) * (∑ x : HammingCube m, ((ξ (f m x) : Y → ℝ) y) ^ 2)) :=
    (summable_sum fun x _ ↦ hsum_sq_x x).mul_left _
  have hsum_right :
      Summable (fun y : Y ↦
        2 * (Snat : ℝ) * (∑ x : HammingCube m, ((ξ (f m x) : Y → ℝ) y) ^ 2) +
          2 * ∑ x : HammingCube m, ∑ i : Fin m,
            ((ξ (f m x) : Y → ℝ) y - (ξ (f m (hammingFlip i x)) : Y → ℝ) y) ^ 2) :=
    ((summable_sum fun x _ ↦ hsum_sq_x x).mul_left _).add
      ((summable_sum fun x _ ↦ summable_sum fun i _ ↦ hsum_diff x i).mul_left _)
  have htsum_ineq := hsum_left.tsum_le_tsum hpt_y hsum_right
  have hleft_eval :
      (∑' y : Y,
        ((m : ℝ) - (Snat : ℝ)) * (∑ x : HammingCube m, ((ξ (f m x) : Y → ℝ) y) ^ 2)) =
        ((m : ℝ) - (Snat : ℝ)) * (Fintype.card (HammingCube m) : ℝ) := by
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun x _ ↦ hsum_sq_x x)]
    simp [htsum_sq_x]
  have hright_eval :
      (∑' y : Y,
        (2 * (Snat : ℝ) * (∑ x : HammingCube m, ((ξ (f m x) : Y → ℝ) y) ^ 2) +
          2 * ∑ x : HammingCube m, ∑ i : Fin m,
            ((ξ (f m x) : Y → ℝ) y - (ξ (f m (hammingFlip i x)) : Y → ℝ) y) ^ 2)) ≤
        (2 * (Snat : ℝ) + 2 * (m : ℝ) * (1 / 2 : ℝ) ^ 2) *
          (Fintype.card (HammingCube m) : ℝ) := by
    rw [Summable.tsum_add
      ((summable_sum fun x _ ↦ hsum_sq_x x).mul_left _)
      ((summable_sum fun x _ ↦ summable_sum fun i _ ↦ hsum_diff x i).mul_left _),
      tsum_mul_left, tsum_mul_left,
      Summable.tsum_finsetSum (fun x _ ↦ hsum_sq_x x),
      Summable.tsum_finsetSum (fun x _ ↦ summable_sum fun i _ ↦ hsum_diff x i)]
    have h1 : (∑ x : HammingCube m, ∑' y : Y, ((ξ (f m x) : Y → ℝ) y) ^ 2) =
        (Fintype.card (HammingCube m) : ℝ) := by
      simp [htsum_sq_x]
    have h2 :
        (∑ x : HammingCube m, ∑' y : Y, ∑ i : Fin m,
          ((ξ (f m x) : Y → ℝ) y - (ξ (f m (hammingFlip i x)) : Y → ℝ) y) ^ 2) ≤
          (Fintype.card (HammingCube m) : ℝ) * ((m : ℝ) * (1 / 2 : ℝ) ^ 2) := by
      calc ∑ x : HammingCube m, ∑' y : Y, ∑ i : Fin m,
            ((ξ (f m x) : Y → ℝ) y - (ξ (f m (hammingFlip i x)) : Y → ℝ) y) ^ 2
          = ∑ x : HammingCube m, ∑ i : Fin m, ∑' y : Y,
              ((ξ (f m x) : Y → ℝ) y - (ξ (f m (hammingFlip i x)) : Y → ℝ) y) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            exact Summable.tsum_finsetSum (fun i _ ↦ hsum_diff x i)
        _ ≤ ∑ _x : HammingCube m, ∑ _i : Fin m, (1 / 2 : ℝ) ^ 2 :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun i _ ↦ htsum_diff_le x i
        _ = (Fintype.card (HammingCube m) : ℝ) * ((m : ℝ) * (1 / 2 : ℝ) ^ 2) := by
            simp
    rw [h1]
    nlinarith
  rw [hleft_eval] at htsum_ineq
  have hcomb := htsum_ineq.trans hright_eval
  have hm_eq : (m : ℝ) = 6 * (Snat : ℝ) + 2 := by
    dsimp only [m]
    push_cast
    ring
  nlinarith

/-- **Nowak's Theorem for Cycle-Switching Hamming Cube Embeddings** (Section 6, p. 12):
if a metric space $Y$ admits, for some $n \ge 2$ and for every $m \in \mathbb{N}$, a map
$f_m : (\mathbb{Z}/2\mathbb{Z})^m \to Y$ satisfying
$2 d(x, y) \le d_Y(f_m(x), f_m(y)) \le n d(x, y)$, then $Y$ does not satisfy the Higson–Roe
condition. -/
theorem not_satisfiesHigsonRoe_of_hammingCube_embeddings
    {Y : Type*} [PseudoMetricSpace Y]
    {n : ℕ} (hn : 2 ≤ n)
    (f : ∀ m : ℕ, HammingCube m → Y)
    (hf_lower : ∀ (m : ℕ) (x y : HammingCube m),
      2 * dist x y ≤ dist (f m x) (f m y))
    (hf_upper : ∀ (m : ℕ) (x y : HammingCube m),
      dist (f m x) (f m y) ≤ (n : ℝ) * dist x y) :
    ¬ SatisfiesHigsonRoe Y :=
  not_satisfiesHigsonRoe_of_hammingCube_embeddings_of_pos
    (c := 2) (R := (n : ℝ)) (by norm_num) (by exact_mod_cast hn) f hf_lower hf_upper

/-- **Nowak's Theorem (2007)** (Section 6, p. 12, citing \cite{Nowak}):
the coarse disjoint union $X = \bigsqcup_{m \in \mathbb{N}} (\mathbb{Z}/2\mathbb{Z})^m$ of the
finite Hamming cubes does not satisfy the Higson–Roe condition. -/
theorem not_satisfiesHigsonRoe_nowakSpace
    (D : CoarseDisjointUnionData ℕ HammingCube)
    [PseudoMetricSpace (CoarseDisjointUnion D)]
    (hdist : ∀ (m : ℕ) (x y : HammingCube m),
      dist (CoarseDisjointUnion.mk D m x) (CoarseDisjointUnion.mk D m y) = dist x y) :
    ¬ SatisfiesHigsonRoe (CoarseDisjointUnion D) := by
  refine not_satisfiesHigsonRoe_of_hammingCube_embeddings_of_pos
    (c := 1) (R := 1) (by norm_num) le_rfl (fun m x ↦ CoarseDisjointUnion.mk D m x) ?_ ?_
  · intro m x y
    rw [hdist, one_mul]
  · intro m x y
    rw [hdist, one_mul]

end NowakObstruction

/-! ## Section 3: Ostrovskii's Bounded-Geometry Non-Property-A Subspace Theorem -/

section OstrovskiiGraphs

/-- Base logarithmic-girth bipartite graph $Z_g$ of girth $> g + 3$ and vertex degrees in $[3, 5]$
for the $g$-th Ostrovskii component. -/
noncomputable def ostrovskiiBaseGraph (g : ℕ) : Group.LogGirthBipartiteGraph (g + 3) :=
  Classical.choice (Group.exists_logGirthBipartiteGraph (g + 3))

/-- Vertex type of the $g$-th Ostrovskii high-girth finite graph
$\Gamma_g = \mathrm{CoverVert}(Z_g)$ (Section 7, p. 13). -/
abbrev OstrovskiiVert (g : ℕ) : Type :=
  Group.CoverVert (ostrovskiiBaseGraph g)

/-- Dimension $m_g = |E(Z_g)|$ of the ambient Hamming cube $(\mathbb{Z}/2\mathbb{Z})^{m_g}$ into
which `OstrovskiiVert g` embeds isometrically. -/
noncomputable def ostrovskiiDim (g : ℕ) : ℕ :=
  Fintype.card (Group.BipartiteEdge (ostrovskiiBaseGraph g))

/-- Cut-set Hamming distance $d_g(a, b) = |\{e \in E(Z_g) : a_2(e) \neq b_2(e)\}|$ on
`OstrovskiiVert g`. -/
noncomputable def ostrovskiiDist (g : ℕ) (a b : OstrovskiiVert g) : ℕ :=
  (Finset.univ.filter
    (fun e : Group.BipartiteEdge (ostrovskiiBaseGraph g) ↦ a.1.2 e ≠ b.1.2 e)).card

theorem ostrovskiiDist_comm (g : ℕ) (a b : OstrovskiiVert g) :
    ostrovskiiDist g a b = ostrovskiiDist g b a := by
  dsimp only [ostrovskiiDist]
  congr 1
  ext e
  simp [ne_comm]

private def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

private lemma boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> revert h <;> decide

/-- Isometric parity-coordinate embedding of `OstrovskiiVert g` into
`HammingCube (ostrovskiiDim g)` (Section 7, p. 13). -/
noncomputable def ostrovskiiToHamming (g : ℕ) (a : OstrovskiiVert g) :
    HammingCube (ostrovskiiDim g) :=
  Hamming.toHamming (fun i : Fin (ostrovskiiDim g) ↦
    boolToZMod2
      (a.1.2 ((Fintype.equivFin (Group.BipartiteEdge (ostrovskiiBaseGraph g))).symm i)))

/-- The Hamming distance between `ostrovskiiToHamming g a` and `ostrovskiiToHamming g b` equals
`ostrovskiiDist g a b`. -/
theorem dist_ostrovskiiToHamming (g : ℕ) (a b : OstrovskiiVert g) :
    dist (ostrovskiiToHamming g a) (ostrovskiiToHamming g b) = (ostrovskiiDist g a b : ℝ) := by
  rw [Hamming.dist_eq_hammingDist]
  congr 1
  dsimp only [hammingDist, ostrovskiiDist, ostrovskiiToHamming]
  let eEquiv := Fintype.equivFin (Group.BipartiteEdge (ostrovskiiBaseGraph g))
  refine Finset.card_bij (fun i _ ↦ eEquiv.symm i) ?_ ?_ ?_
  · intro i hi
    have hne := (Finset.mem_filter.mp hi).2
    rw [Hamming.ofHamming_toHamming, Hamming.ofHamming_toHamming,
      boolToZMod2_injective.ne_iff] at hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  · intro i₁ _ i₂ _ h
    exact eEquiv.symm.injective h
  · intro e he
    have hne := (Finset.mem_filter.mp he).2
    refine ⟨eEquiv e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eEquiv.symm_apply_apply e⟩
    rw [Hamming.ofHamming_toHamming, Hamming.ofHamming_toHamming,
      boolToZMod2_injective.ne_iff, eEquiv.symm_apply_apply]
    exact hne

/-- Whenever $d_g(a, b) \le g + 3$, the separating cut set contains no short cycle in $Z_g$, so
`Group.cover_forest_sep` produces a walk in `OstrovskiiVert g` of length $d_g(a, b)$ from $a$ to
$b$. -/
theorem exists_coverWalk_of_ostrovskiiDist_le (g : ℕ) {a b : OstrovskiiVert g}
    (hle : ostrovskiiDist g a b ≤ g + 3) :
    ∃ q : Fin (ostrovskiiDist g a b + 1) → OstrovskiiVert g,
      Group.IsGraphWalk (Group.coverAdj (ostrovskiiBaseGraph g)) q ∧
        q 0 = a ∧ q (Fin.last (ostrovskiiDist g a b)) = b := by
  let Z := ostrovskiiBaseGraph g
  let S := Finset.univ.filter (fun e : Group.BipartiteEdge Z ↦ a.1.2 e ≠ b.1.2 e)
  refine Group.cover_forest_sep Z (ostrovskiiDist g a b) a b rfl ?_
  intro k hk3 c hinj hadj
  have hk_le : k ≤ S.card := Group.simpleCycle_len_le_card Z S c hk3 hinj hadj
  have hk_girth : k ≤ g + 3 := hk_le.trans hle
  exact Z.girth k c hk3 hk_girth hinj (fun i ↦ (hadj i).1)

/-- `ostrovskiiDist g a b = 0` if and only if `a = b`. -/
@[simp]
theorem ostrovskiiDist_eq_zero_iff (g : ℕ) (a b : OstrovskiiVert g) :
    ostrovskiiDist g a b = 0 ↔ a = b := by
  constructor
  · intro h0
    obtain ⟨q, _, hq0, hqL⟩ :=
      exists_coverWalk_of_ostrovskiiDist_le g (a := a) (b := b) (by omega)
    have hidx : (0 : Fin (ostrovskiiDist g a b + 1)) = Fin.last (ostrovskiiDist g a b) := by
      ext
      simp [h0]
    exact hq0.symm.trans ((congrArg q hidx).trans hqL)
  · rintro rfl
    simp [ostrovskiiDist]

/-- The parity-coordinate map `ostrovskiiToHamming g` is injective. -/
theorem ostrovskiiToHamming_injective (g : ℕ) :
    Function.Injective (ostrovskiiToHamming g) := by
  intro a b hEq
  have hd : dist (ostrovskiiToHamming g a) (ostrovskiiToHamming g b) = 0 := by
    rw [hEq, dist_self]
  rw [dist_ostrovskiiToHamming] at hd
  have h0 : ostrovskiiDist g a b = 0 := by exact_mod_cast hd
  exact (ostrovskiiDist_eq_zero_iff g a b).mp h0

/-- Adjacent vertices in `OstrovskiiVert g` have cut-set Hamming distance `1`. -/
theorem ostrovskiiDist_of_coverAdj (g : ℕ) {a b : OstrovskiiVert g}
    (hadj : Group.coverAdj (ostrovskiiBaseGraph g) a b) :
    ostrovskiiDist g a b = 1 := by
  rcases hadj with ⟨hZadj, hxor⟩
  let Z := ostrovskiiBaseGraph g
  let e₀ : Group.BipartiteEdge Z := Z.edgeOf a.1.1 b.1.1 hZadj
  have hfilter :
      Finset.univ.filter (fun e : Group.BipartiteEdge Z ↦ a.1.2 e ≠ b.1.2 e) = {e₀} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have he := congrFun hxor e
    change b.1.2 e = xor (a.1.2 e) (decide (e = e₀)) at he
    rw [he]
    by_cases hEq : e = e₀
    · cases a.1.2 e <;> simp [hEq]
    · cases a.1.2 e <;> simp [hEq]
  dsimp only [ostrovskiiDist]
  rw [hfilter, Finset.card_singleton]

private noncomputable def coverWalkBall (g : ℕ) : ℕ → OstrovskiiVert g → Finset (OstrovskiiVert g)
  | 0, a => {a}
  | r + 1, a =>
      coverWalkBall g r a ∪
        (coverWalkBall g r a).biUnion (fun u ↦
          Finset.univ.filter (fun v ↦ Group.coverAdj (ostrovskiiBaseGraph g) u v))

private lemma coverWalkBall_subset_succ (g r : ℕ) (a : OstrovskiiVert g) :
    coverWalkBall g r a ⊆ coverWalkBall g (r + 1) a :=
  Finset.subset_union_left

private lemma coverWalkBall_mono (g : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (a : OstrovskiiVert g) :
    coverWalkBall g r₁ a ⊆ coverWalkBall g r₂ a := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih => exact ih.trans (coverWalkBall_subset_succ g m a)

private lemma mem_coverWalkBall_of_walk (g : ℕ) :
    ∀ {L : ℕ} (a : OstrovskiiVert g) (q : Fin (L + 1) → OstrovskiiVert g),
      Group.IsGraphWalk (Group.coverAdj (ostrovskiiBaseGraph g)) q →
      q 0 = a → q (Fin.last L) ∈ coverWalkBall g L a := by
  intro L
  induction L with
  | zero =>
    intro a q _ hq0
    change q 0 ∈ ({a} : Finset (OstrovskiiVert g))
    rw [hq0]
    exact Finset.mem_singleton_self a
  | succ L ih =>
    intro a q hq hq0
    let q' : Fin (L + 1) → OstrovskiiVert g := fun i ↦ q i.castSucc
    have hq' : Group.IsGraphWalk (Group.coverAdj (ostrovskiiBaseGraph g)) q' :=
      fun i ↦ hq i.castSucc
    have hq'0 : q' 0 = a := hq0
    have hmem_prev : q' (Fin.last L) ∈ coverWalkBall g L a := ih a q' hq' hq'0
    have hstep :
        Group.coverAdj (ostrovskiiBaseGraph g) (q' (Fin.last L)) (q (Fin.last (L + 1))) := by
      simpa [q', Fin.succ_last] using hq (Fin.last L)
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q' (Fin.last L), hmem_prev, ?_⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩

private lemma card_coverWalkBall_le (g r : ℕ) (a : OstrovskiiVert g) :
    (coverWalkBall g r a).card ≤ 6 ^ r := by
  induction r with
  | zero =>
    simp [coverWalkBall]
  | succ r ih =>
    have hbi :
        ((coverWalkBall g r a).biUnion (fun u ↦
          Finset.univ.filter (fun v ↦ Group.coverAdj (ostrovskiiBaseGraph g) u v))).card ≤
          5 * (coverWalkBall g r a).card := by
      calc ((coverWalkBall g r a).biUnion (fun u ↦
            Finset.univ.filter (fun v ↦ Group.coverAdj (ostrovskiiBaseGraph g) u v))).card
          ≤ ∑ u ∈ coverWalkBall g r a,
              (Finset.univ.filter (fun v ↦ Group.coverAdj (ostrovskiiBaseGraph g) u v)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ coverWalkBall g r a, 5 :=
            Finset.sum_le_sum fun u _ ↦ Group.coverAdj_maxDeg (ostrovskiiBaseGraph g) u
        _ = 5 * (coverWalkBall g r a).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc (coverWalkBall g (r + 1) a).card
        ≤ (coverWalkBall g r a).card +
            ((coverWalkBall g r a).biUnion (fun u ↦
              Finset.univ.filter (fun v ↦ Group.coverAdj (ostrovskiiBaseGraph g) u v))).card :=
          Finset.card_union_le _ _
      _ ≤ (coverWalkBall g r a).card + 5 * (coverWalkBall g r a).card :=
          Nat.add_le_add_left hbi _
      _ = 6 * (coverWalkBall g r a).card := by omega
      _ ≤ 6 * 6 ^ r := Nat.mul_le_mul_left 6 ih
      _ = 6 ^ (r + 1) := by ring

/-- Every Hamming ball of radius $r \le g + 3$ in `OstrovskiiVert g` has cardinality at most
$6^r$. -/
theorem card_ostrovskiiDist_le (g r : ℕ) (hr : r ≤ g + 3) (a : OstrovskiiVert g) :
    (Finset.univ.filter (fun b : OstrovskiiVert g ↦ ostrovskiiDist g a b ≤ r)).card ≤ 6 ^ r := by
  have hsub :
      Finset.univ.filter (fun b : OstrovskiiVert g ↦ ostrovskiiDist g a b ≤ r) ⊆
        coverWalkBall g r a := by
    intro b hb
    have hle : ostrovskiiDist g a b ≤ r := (Finset.mem_filter.mp hb).2
    obtain ⟨q, hq, hq0, hqL⟩ :=
      exists_coverWalk_of_ostrovskiiDist_le g (hle.trans hr)
    have hmem := mem_coverWalkBall_of_walk g a q hq hq0
    rw [hqL] at hmem
    exact coverWalkBall_mono g hle a hmem
  exact (Finset.card_le_card hsub).trans (card_coverWalkBall_le g r a)

end OstrovskiiGraphs

/-! ## Section 4: Separated Subspace Construction and Failure of Property A -/

section OstrovskiiSubspaceTheorem

private def hammingPad (K m : ℕ) (b : ZMod 2) (x : HammingCube m) : HammingCube (K + m) :=
  Hamming.toHamming (fun i : Fin (K + m) ↦
    if _ : i.1 < K then b else Hamming.ofHamming x ⟨i.1 - K, by omega⟩)

private lemma dist_hammingPad_same (K m : ℕ) (b : ZMod 2) (x y : HammingCube m) :
    dist (hammingPad K m b x) (hammingPad K m b y) = dist x y := by
  rw [Hamming.dist_eq_hammingDist, Hamming.dist_eq_hammingDist]
  congr 1
  dsimp only [hammingDist, hammingPad]
  refine Finset.card_bij
    (fun i hi ↦ ⟨i.1 - K, by
      have hnot : ¬ (i.1 < K) := by
        intro hlt
        have h := (Finset.mem_filter.mp hi).2
        simp [hlt] at h
      omega⟩) ?_ ?_ ?_
  · intro i hi
    have hne := (Finset.mem_filter.mp hi).2
    have hnot : ¬ (i.1 < K) := by
      intro hlt
      simp [hlt] at hne
    simpa [hnot] using hne
  · intro i₁ hi₁ i₂ hi₂ hEq
    have hnot₁ : ¬ (i₁.1 < K) := by
      intro hlt
      have h := (Finset.mem_filter.mp hi₁).2
      simp [hlt] at h
    have hnot₂ : ¬ (i₂.1 < K) := by
      intro hlt
      have h := (Finset.mem_filter.mp hi₂).2
      simp [hlt] at h
    have hval := congrArg Fin.val hEq
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro j hj
    have hne := (Finset.mem_filter.mp hj).2
    let i : Fin (K + m) := ⟨K + j.1, by omega⟩
    have hnot : ¬ (i.1 < K) := by
      dsimp only [i]
      omega
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp [i]; omega)⟩
    simpa [i, hnot] using hne

private lemma le_dist_hammingPad_zero_one (K m : ℕ) (x y : HammingCube m) :
    (K : ℝ) ≤ dist (hammingPad K m 0 x) (hammingPad K m 1 y) := by
  rw [Hamming.dist_eq_hammingDist]
  exact_mod_cast (show K ≤ hammingDist
      (Hamming.ofHamming (hammingPad K m 0 x))
      (Hamming.ofHamming (hammingPad K m 1 y)) by
    dsimp only [hammingDist, hammingPad]
    let emb : Fin K ↪ Fin (K + m) := ⟨fun i ↦ ⟨i.1, by omega⟩, fun i₁ i₂ h ↦
      Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsub : (Finset.univ : Finset (Fin K)).map emb ⊆
        Finset.univ.filter (fun idx : Fin (K + m) ↦
          Hamming.ofHamming (hammingPad K m 0 x) idx ≠
            Hamming.ofHamming (hammingPad K m 1 y) idx) := by
      intro idx hidx
      rcases Finset.mem_map.mp hidx with ⟨i, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hlt : (emb i).1 < K := i.2
      simp only [hammingPad, Hamming.ofHamming_toHamming, hlt, ↓reduceDIte]
      decide
    calc K = ((Finset.univ : Finset (Fin K)).map emb).card := by
            rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.card_le_card hsub)

private lemma sum_card_filter_fst_eq_card {α β : Type*} [DecidableEq α]
    (F : Finset (α × β)) (Z : Finset α)
    (hsub : F.image Prod.fst ⊆ Z) :
    (∑ z ∈ Z, ((F.filter (fun p ↦ p.1 = z)).card : ℝ)) = (F.card : ℝ) := by
  exact_mod_cast
    (Finset.card_eq_sum_card_fiberwise
      (f := Prod.fst) (s := F) (t := Z)
      (fun p hp ↦ hsub (Finset.mem_image.mpr ⟨p, hp, rfl⟩))).symm

private lemma l1_fiber_variation_le_two_mul_symmDiff_div_inter
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F₁ F₂ : Finset (α × β)) (Z : Finset α)
    (hsub₁ : F₁.image Prod.fst ⊆ Z)
    (hsub₂ : F₂.image Prod.fst ⊆ Z)
    (hinter : (F₁ ∩ F₂).Nonempty) :
    (∑ z ∈ Z,
      |((F₁.filter (fun p ↦ p.1 = z)).card : ℝ) / (F₁.card : ℝ) -
        ((F₂.filter (fun p ↦ p.1 = z)).card : ℝ) / (F₂.card : ℝ)|) ≤
      2 * (((F₁ ∆ F₂).card : ℝ) / ((F₁ ∩ F₂).card : ℝ)) := by
  let c : ℝ := ((F₁ ∩ F₂).card : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (Finset.card_pos.mpr hinter)
  have hsub₁₂ : (F₁ ∩ F₂).image Prod.fst ⊆ Z :=
    (Finset.image_subset_image Finset.inter_subset_left).trans hsub₁
  have hhalf : ∀ (F : Finset (α × β)),
      F₁ ∩ F₂ ⊆ F → F.image Prod.fst ⊆ Z →
      (∑ z ∈ Z,
        |((F.filter (fun p ↦ p.1 = z)).card : ℝ) / (F.card : ℝ) -
          (((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ) / c|) ≤
        2 * (((F \ (F₁ ∩ F₂)).card : ℝ) / c) := by
    intro F hinc hsubF
    let a : ℝ := (F.card : ℝ)
    have hca : c ≤ a := Nat.cast_le.mpr (Finset.card_le_card hinc)
    have ha_pos : 0 < a := lt_of_lt_of_le hc_pos hca
    have hsdiff : ((F \ (F₁ ∩ F₂)).card : ℝ) = a - c := by
      have hcard := Finset.card_sdiff_add_card_eq_card hinc
      have hreal : ((F \ (F₁ ∩ F₂)).card : ℝ) + ((F₁ ∩ F₂).card : ℝ) = (F.card : ℝ) := by
        exact_mod_cast hcard
      dsimp only [a, c]
      linarith
    have hpt : ∀ z ∈ Z,
        |((F.filter (fun p ↦ p.1 = z)).card : ℝ) / a -
          (((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ) / c| ≤
        (((F.filter (fun p ↦ p.1 = z)).card : ℝ) -
          (((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ)) / c +
        (((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ) * ((a - c) / (c * c)) := by
      intro z _
      let nF : ℝ := ((F.filter (fun p ↦ p.1 = z)).card : ℝ)
      let nI : ℝ := (((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ)
      have hn_le : nI ≤ nF :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hinc))
      have hnI_nonneg : 0 ≤ nI := Nat.cast_nonneg _
      have hId : nF / a - nI / c = (nF - nI) / a - nI * ((a - c) / (a * c)) := by
        field_simp
        ring
      have h1 : (nF - nI) / a ≤ (nF - nI) / c :=
        div_le_div_of_nonneg_left (by linarith) hc_pos hca
      have h2 : nI * ((a - c) / (a * c)) ≤ nI * ((a - c) / (c * c)) := by
        refine mul_le_mul_of_nonneg_left ?_ hnI_nonneg
        exact div_le_div_of_nonneg_left (by linarith) (mul_pos hc_pos hc_pos)
          (mul_le_mul_of_nonneg_right hca (le_of_lt hc_pos))
      rw [hId]
      calc |(nF - nI) / a - nI * ((a - c) / (a * c))|
          ≤ |(nF - nI) / a| + |nI * ((a - c) / (a * c))| := abs_sub _ _
        _ = (nF - nI) / a + nI * ((a - c) / (a * c)) := by
            rw [abs_of_nonneg (div_nonneg (by linarith) (le_of_lt ha_pos)),
              abs_of_nonneg (mul_nonneg hnI_nonneg
                (div_nonneg (by linarith) (le_of_lt (mul_pos ha_pos hc_pos))))]
        _ ≤ (nF - nI) / c + nI * ((a - c) / (c * c)) := add_le_add h1 h2
    calc ∑ z ∈ Z,
          |((F.filter (fun p ↦ p.1 = z)).card : ℝ) / a -
            (((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ) / c|
        ≤ ∑ z ∈ Z,
            ((((F.filter (fun p ↦ p.1 = z)).card : ℝ) -
              (((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ)) / c +
            (((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ) * ((a - c) / (c * c))) :=
          Finset.sum_le_sum hpt
      _ = ((∑ z ∈ Z, ((F.filter (fun p ↦ p.1 = z)).card : ℝ)) -
            (∑ z ∈ Z, (((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ))) / c +
          (∑ z ∈ Z, (((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ)) * ((a - c) / (c * c)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (a - c) / c + c * ((a - c) / (c * c)) := by
          rw [sum_card_filter_fst_eq_card F Z hsubF,
            sum_card_filter_fst_eq_card (F₁ ∩ F₂) Z hsub₁₂]
      _ = 2 * (((F \ (F₁ ∩ F₂)).card : ℝ) / c) := by
          rw [hsdiff]
          field_simp
          ring
  have h1 := hhalf F₁ Finset.inter_subset_left hsub₁
  have h2 := hhalf F₂ Finset.inter_subset_right hsub₂
  have hsymm_card :
      ((F₁ \ (F₁ ∩ F₂)).card : ℝ) + ((F₂ \ (F₁ ∩ F₂)).card : ℝ) = ((F₁ ∆ F₂).card : ℝ) := by
    have hEq₁ : F₁ \ (F₁ ∩ F₂) = F₁ \ F₂ := by simp
    have hEq₂ : F₂ \ (F₁ ∩ F₂) = F₂ \ F₁ := by simp
    rw [hEq₁, hEq₂, Finset.symmDiff_def]
    exact_mod_cast (Finset.card_union_of_disjoint disjoint_sdiff_sdiff).symm
  have htri : ∀ z ∈ Z,
      |((F₁.filter (fun p ↦ p.1 = z)).card : ℝ) / (F₁.card : ℝ) -
        ((F₂.filter (fun p ↦ p.1 = z)).card : ℝ) / (F₂.card : ℝ)| ≤
      |((F₁.filter (fun p ↦ p.1 = z)).card : ℝ) / (F₁.card : ℝ) -
        (((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ) / c| +
      |((F₂.filter (fun p ↦ p.1 = z)).card : ℝ) / (F₂.card : ℝ) -
        (((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ) / c| := by
    intro z _
    have := abs_sub_le
      (((F₁.filter (fun p ↦ p.1 = z)).card : ℝ) / (F₁.card : ℝ))
      ((((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ) / c)
      (((F₂.filter (fun p ↦ p.1 = z)).card : ℝ) / (F₂.card : ℝ))
    rwa [abs_sub_comm ((((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ) / c)] at this
  calc ∑ z ∈ Z,
        |((F₁.filter (fun p ↦ p.1 = z)).card : ℝ) / (F₁.card : ℝ) -
          ((F₂.filter (fun p ↦ p.1 = z)).card : ℝ) / (F₂.card : ℝ)|
      ≤ (∑ z ∈ Z,
          |((F₁.filter (fun p ↦ p.1 = z)).card : ℝ) / (F₁.card : ℝ) -
            (((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ) / c|) +
        (∑ z ∈ Z,
          |((F₂.filter (fun p ↦ p.1 = z)).card : ℝ) / (F₂.card : ℝ) -
            (((F₁ ∩ F₂).filter (fun p ↦ p.1 = z)).card : ℝ) / c|) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum htri
    _ ≤ 2 * (((F₁ \ (F₁ ∩ F₂)).card : ℝ) / c) + 2 * (((F₂ \ (F₁ ∩ F₂)).card : ℝ) / c) :=
        add_le_add h1 h2
    _ = 2 * (((F₁ ∆ F₂).card : ℝ) / c) := by
        rw [← hsymm_card]
        ring

/-- **Ostrovskii's Bounded-Geometry Non-Property-A Subspace Theorem** (general lower/upper scaling
constants $0 < c \le R$): if a metric space $Y$ admits maps
$f_m : (\mathbb{Z}/2\mathbb{Z})^m \to Y$ satisfying
$c \cdot d(x, x') \le d_Y(f_m(x), f_m(x')) \le R \cdot d(x, x')$ for all $m \in \mathbb{N}$,
then $Y$ contains a subset $W \subseteq Y$ of bounded geometry without Yu's property $\mathrm{A}$
(Section 7, p. 13, citing Ostrovskii \cite{Ostrovsky}). -/
theorem exists_boundedGeometry_not_hasPropertyA_of_hammingCube_embeddings_of_pos
    {Y : Type*} [PseudoMetricSpace Y] [DecidableEq Y]
    {c R : ℝ} (hc : 0 < c) (hR : c ≤ R)
    (f : ∀ m : ℕ, HammingCube m → Y)
    (hf_lower : ∀ (m : ℕ) (x y : HammingCube m),
      c * dist x y ≤ dist (f m x) (f m y))
    (hf_upper : ∀ (m : ℕ) (x y : HammingCube m),
      dist (f m x) (f m y) ≤ R * dist x y) :
    ∃ W : Set Y, HasBoundedGeometry W ∧ ¬ HasPropertyA W := by
  classical
  have hRpos : 0 < R := lt_of_lt_of_le hc hR
  let y₀ : Y := f 0 (Hamming.toHamming (fun _ ↦ 0))
  -- Construct separated embeddings `φ g : OstrovskiiVert g → Y` via two-coset padding
  let stepMap (g : ℕ) (D : ℝ) (b : ZMod 2) (a : OstrovskiiVert g) : Y :=
    let K := Nat.ceil (2 * (D + (g : ℝ) + 1) / c) + 1
    f (K + ostrovskiiDim g) (hammingPad K (ostrovskiiDim g) b (ostrovskiiToHamming g a))
  let chooseMap (g : ℕ) (D : ℝ) : OstrovskiiVert g → Y :=
    if ∀ a : OstrovskiiVert g, D + (g : ℝ) + 1 ≤ dist y₀ (stepMap g D 0 a) then
      stepMap g D 0
    else
      stepMap g D 1
  let radiusSeq : ℕ → ℝ := fun g ↦
    Nat.rec 0
      (fun k Dk ↦
        max Dk
          (Finset.univ.sup'
            (Finset.univ_nonempty_iff.mpr (Group.coverVert_nonempty (ostrovskiiBaseGraph k)))
            (fun a : OstrovskiiVert k ↦ dist y₀ (chooseMap k Dk a))))
      g
  let φ (g : ℕ) : OstrovskiiVert g → Y := chooseMap g (radiusSeq g)
  have hrad_mono : ∀ {g₁ g₂ : ℕ}, g₁ ≤ g₂ → radiusSeq g₁ ≤ radiusSeq g₂ := by
    intro g₁ g₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (le_max_left _ _)
  have hφ_upper_y₀ : ∀ (g : ℕ) (a : OstrovskiiVert g),
      dist y₀ (φ g a) ≤ radiusSeq (g + 1) := by
    intro g a
    refine le_trans ?_ (le_max_right (radiusSeq g) _)
    exact Finset.le_sup' (f := fun a' : OstrovskiiVert g ↦ dist y₀ (φ g a')) (Finset.mem_univ a)
  have hφ_lower_y₀ : ∀ (g : ℕ) (a : OstrovskiiVert g),
      radiusSeq g + (g : ℝ) + 1 ≤ dist y₀ (φ g a) := by
    intro g a
    dsimp only [φ, chooseMap]
    split_ifs with h0
    · exact h0 a
    · push Not at h0
      obtain ⟨a₀, ha₀⟩ := h0
      let D := radiusSeq g
      let M := D + (g : ℝ) + 1
      let K := Nat.ceil (2 * M / c) + 1
      have hK_gt : 2 * M < c * (K : ℝ) := by
        have h1 : 2 * M / c < (K : ℝ) := by
          calc 2 * M / c ≤ (Nat.ceil (2 * M / c) : ℝ) := Nat.le_ceil _
            _ < (Nat.ceil (2 * M / c) : ℝ) + 1 := lt_add_one _
            _ = (K : ℝ) := by dsimp [K]; push_cast; ring
        have h2 := (div_lt_iff₀ hc).mp h1
        linarith
      have hsep : c * (K : ℝ) ≤ dist (stepMap g D 0 a₀) (stepMap g D 1 a) := by
        calc c * (K : ℝ)
            ≤ c * dist
                (hammingPad K (ostrovskiiDim g) 0 (ostrovskiiToHamming g a₀))
                (hammingPad K (ostrovskiiDim g) 1 (ostrovskiiToHamming g a)) :=
              mul_le_mul_of_nonneg_left
                (le_dist_hammingPad_zero_one K (ostrovskiiDim g) _ _) (le_of_lt hc)
          _ ≤ dist (stepMap g D 0 a₀) (stepMap g D 1 a) :=
              hf_lower (K + ostrovskiiDim g) _ _
      have htri : dist (stepMap g D 0 a₀) (stepMap g D 1 a) ≤
          dist y₀ (stepMap g D 0 a₀) + dist y₀ (stepMap g D 1 a) :=
        dist_triangle_left _ _ _
      linarith
  have hφ_sep : ∀ {g₁ g₂ : ℕ}, g₁ < g₂ →
      ∀ (a : OstrovskiiVert g₁) (b : OstrovskiiVert g₂),
        (g₂ : ℝ) + 1 ≤ dist (φ g₁ a) (φ g₂ b) := by
    intro g₁ g₂ hlt a b
    have h1 : dist y₀ (φ g₁ a) ≤ radiusSeq g₂ :=
      (hφ_upper_y₀ g₁ a).trans (hrad_mono hlt)
    have h2 : radiusSeq g₂ + (g₂ : ℝ) + 1 ≤ dist y₀ (φ g₂ b) := hφ_lower_y₀ g₂ b
    have htri : dist y₀ (φ g₂ b) ≤ dist y₀ (φ g₁ a) + dist (φ g₁ a) (φ g₂ b) :=
      dist_triangle _ _ _
    linarith
  have hφ_dist_lower : ∀ (g : ℕ) (a b : OstrovskiiVert g),
      c * (ostrovskiiDist g a b : ℝ) ≤ dist (φ g a) (φ g b) := by
    intro g a b
    let K := Nat.ceil (2 * (radiusSeq g + (g : ℝ) + 1) / c) + 1
    dsimp only [φ, chooseMap]
    split_ifs
    · dsimp only [stepMap]
      have h := hf_lower (K + ostrovskiiDim g)
        (hammingPad K (ostrovskiiDim g) 0 (ostrovskiiToHamming g a))
        (hammingPad K (ostrovskiiDim g) 0 (ostrovskiiToHamming g b))
      rwa [dist_hammingPad_same, dist_ostrovskiiToHamming] at h
    · dsimp only [stepMap]
      have h := hf_lower (K + ostrovskiiDim g)
        (hammingPad K (ostrovskiiDim g) 1 (ostrovskiiToHamming g a))
        (hammingPad K (ostrovskiiDim g) 1 (ostrovskiiToHamming g b))
      rwa [dist_hammingPad_same, dist_ostrovskiiToHamming] at h
  have hφ_dist_upper : ∀ (g : ℕ) (a b : OstrovskiiVert g),
      dist (φ g a) (φ g b) ≤ R * (ostrovskiiDist g a b : ℝ) := by
    intro g a b
    let K := Nat.ceil (2 * (radiusSeq g + (g : ℝ) + 1) / c) + 1
    dsimp only [φ, chooseMap]
    split_ifs
    · dsimp only [stepMap]
      have h := hf_upper (K + ostrovskiiDim g)
        (hammingPad K (ostrovskiiDim g) 0 (ostrovskiiToHamming g a))
        (hammingPad K (ostrovskiiDim g) 0 (ostrovskiiToHamming g b))
      rwa [dist_hammingPad_same, dist_ostrovskiiToHamming] at h
    · dsimp only [stepMap]
      have h := hf_upper (K + ostrovskiiDim g)
        (hammingPad K (ostrovskiiDim g) 1 (ostrovskiiToHamming g a))
        (hammingPad K (ostrovskiiDim g) 1 (ostrovskiiToHamming g b))
      rwa [dist_hammingPad_same, dist_ostrovskiiToHamming] at h
  let W : Set Y := ⋃ g : ℕ, Set.range (φ g)
  let Φ (g : ℕ) (a : OstrovskiiVert g) : W :=
    ⟨φ g a, Set.mem_iUnion.mpr ⟨g, a, rfl⟩⟩
  have hΦ_inj : ∀ g : ℕ, Function.Injective (Φ g) := by
    intro g a b hEq
    have hd : dist (φ g a) (φ g b) = 0 := by
      have hval : φ g a = φ g b := congrArg Subtype.val hEq
      rw [hval, dist_self]
    have hlow := hφ_dist_lower g a b
    rw [hd] at hlow
    have hle0 : (ostrovskiiDist g a b : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hlow hc
    have h0 : ostrovskiiDist g a b = 0 := by
      have : ostrovskiiDist g a b ≤ 0 := by exact_mod_cast hle0
      omega
    exact (ostrovskiiDist_eq_zero_iff g a b).mp h0
  have hclose_same : ∀ {g₁ g₂ : ℕ} {a : OstrovskiiVert g₁} {b : OstrovskiiVert g₂} {M : ℝ},
      M ≤ (max g₁ g₂ : ℕ) → dist (φ g₁ a) (φ g₂ b) < M → g₁ = g₂ := by
    intro g₁ g₂ a b M hM hlt
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hsep := hφ_sep h12 a b
      have hmax : (max g₁ g₂ : ℕ) = g₂ := Nat.max_eq_right (le_of_lt h12)
      rw [hmax] at hM
      linarith
    · have hsep := hφ_sep h21 b a
      rw [dist_comm] at hsep
      have hmax : (max g₁ g₂ : ℕ) = g₁ := Nat.max_eq_left (le_of_lt h21)
      rw [hmax] at hM
      linarith
  refine ⟨W, ?_, ?_⟩
  · -- Prove `HasBoundedGeometry W`
    rw [hasBoundedGeometry_iff]
    intro r hr
    let rNat : ℕ := Nat.floor (r / c)
    let G : ℕ := max (Nat.ceil r) rNat
    let lowSet : Finset W :=
      (Finset.range G).biUnion (fun g ↦ Finset.univ.image (Φ g))
    refine ⟨lowSet.card + 6 ^ rNat, ?_⟩
    intro w
    rcases Set.mem_iUnion.mp w.2 with ⟨g, a, hwa⟩
    have hw_eq : w = Φ g a := Subtype.ext hwa.symm
    let ballFinset : Finset W :=
      lowSet ∪
        (Finset.univ.filter (fun b : OstrovskiiVert g ↦ ostrovskiiDist g a b ≤ rNat)).image (Φ g)
    have hsub : openBall r w ⊆ (ballFinset : Set W) := by
      intro w' hw'
      rw [mem_openBall_iff] at hw'
      rcases Set.mem_iUnion.mp w'.2 with ⟨g', b, hw'b⟩
      have hw'_eq : w' = Φ g' b := Subtype.ext hw'b.symm
      by_cases hltG : max g g' < G
      · have hg' : g' < G := (le_max_right g g').trans_lt hltG
        refine Finset.mem_coe.mpr (Finset.mem_union_left _ ?_)
        refine Finset.mem_biUnion.mpr ⟨g', Finset.mem_range.mpr hg', ?_⟩
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hw'_eq.symm⟩
      · push Not at hltG
        have hr_le : r ≤ (max g g' : ℕ) :=
          (Nat.le_ceil r).trans (by exact_mod_cast (le_max_left _ _).trans hltG)
        have hdist : dist (φ g a) (φ g' b) < r := by
          simpa [hw_eq, hw'_eq, Subtype.dist_eq] using hw'
        have hgg' : g = g' := hclose_same hr_le hdist
        subst hgg'
        refine Finset.mem_coe.mpr (Finset.mem_union_right _ ?_)
        refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩, hw'_eq.symm⟩
        have hlow := hφ_dist_lower g a b
        have hdiv : (ostrovskiiDist g a b : ℝ) ≤ r / c :=
          le_of_lt ((lt_div_iff₀ hc).mpr (by linarith))
        exact Nat.le_floor hdiv
    have hfin : (openBall r w).Finite := ballFinset.finite_toSet.subset hsub
    refine ⟨hfin, ?_⟩
    have hcard_le : (openBall r w).ncard ≤ ballFinset.card :=
      (Set.ncard_le_ncard hsub ballFinset.finite_toSet).trans (by simp)
    have hball_le : ballFinset.card ≤ lowSet.card + 6 ^ rNat := by
      by_cases hg : rNat ≤ g + 3
      · calc ballFinset.card
            ≤ lowSet.card +
                ((Finset.univ.filter
                  (fun b : OstrovskiiVert g ↦ ostrovskiiDist g a b ≤ rNat)).image (Φ g)).card :=
              Finset.card_union_le _ _
          _ ≤ lowSet.card +
                (Finset.univ.filter
                  (fun b : OstrovskiiVert g ↦ ostrovskiiDist g a b ≤ rNat)).card :=
              Nat.add_le_add_left Finset.card_image_le _
          _ ≤ lowSet.card + 6 ^ rNat :=
              Nat.add_le_add_left (card_ostrovskiiDist_le g rNat hg a) _
      · have hgG : g < G := by
          have : rNat ≤ G := le_max_right _ _
          omega
        have himg_sub :
            (Finset.univ.filter
              (fun b : OstrovskiiVert g ↦ ostrovskiiDist g a b ≤ rNat)).image (Φ g) ⊆ lowSet := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨b, _, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_range.mpr hgG,
            Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩
        have heq : ballFinset = lowSet := Finset.union_eq_left.mpr himg_sub
        rw [heq]
        exact Nat.le_add_right _ _
    exact hcard_le.trans hball_le
  · -- Prove `¬ HasPropertyA W`
    intro hA
    obtain ⟨S, hSpos, A, hA_w⟩ :=
      hasPropertyA_iff.mp hA R hRpos (1 / 6) (by norm_num)
    obtain ⟨hA_ne, hA_var, hA_supp⟩ := isPropertyAWitness_iff.mp hA_w
    let rS : ℕ := Nat.floor (S / c)
    let g : ℕ := max (Nat.ceil S) (6 ^ rS)
    have hg_rS : rS ≤ g + 3 := by
      have h1 : rS ≤ 6 ^ rS := le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 6))
      have h2 : 6 ^ rS ≤ g := le_max_right _ _
      omega
    have hg_6rS : 6 ^ rS ≤ 2 * (g + 3) := by
      have : 6 ^ rS ≤ g := le_max_right _ _
      omega
    let Zg := ostrovskiiBaseGraph g
    let adj := Group.coverAdj Zg
    let Zfin : Finset W :=
      Finset.univ.biUnion (fun a : OstrovskiiVert g ↦ (A (Φ g a)).image Prod.fst)
    let η (a : OstrovskiiVert g) (z : W) : ℝ :=
      (((A (Φ g a)).filter (fun p ↦ p.1 = z)).card : ℝ) / ((A (Φ g a)).card : ℝ)
    have hη_nonneg : ∀ (a : OstrovskiiVert g) (z : W), 0 ≤ η a z :=
      fun a z ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hsub_Zfin : ∀ a : OstrovskiiVert g, (A (Φ g a)).image Prod.fst ⊆ Zfin :=
      fun a z hz ↦ Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hz⟩
    have hη_sum_one : ∀ a : OstrovskiiVert g, ∑ z ∈ Zfin, η a z = 1 := by
      intro a
      dsimp only [η]
      rw [← Finset.sum_div, sum_card_filter_fst_eq_card (A (Φ g a)) Zfin (hsub_Zfin a)]
      have hpos : (0 : ℝ) < ((A (Φ g a)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (hA_ne (Φ g a)))
      exact div_self (ne_of_gt hpos)
    have hη_supp_card : ∀ z : W,
        (Finset.univ.filter (fun a : OstrovskiiVert g ↦ 0 < η a z)).card ≤ 2 * (g + 3) := by
      intro z
      by_cases hne : (Finset.univ.filter (fun a : OstrovskiiVert g ↦ 0 < η a z)).Nonempty
      · obtain ⟨a₀, ha₀⟩ := hne
        have hpos₀ : 0 < η a₀ z := (Finset.mem_filter.mp ha₀).2
        have hcard_pos₀ : 0 < ((A (Φ g a₀)).filter (fun p ↦ p.1 = z)).card := by
          by_contra h0
          have heq0 : ((A (Φ g a₀)).filter (fun p ↦ p.1 = z)).card = 0 := by omega
          simp [η, heq0] at hpos₀
        obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hcard_pos₀
        rcases Finset.mem_filter.mp hp₀ with ⟨hp₀A, rfl⟩
        have hz_ball₀ : p₀.1 ∈ openBall S (Φ g a₀) := hA_supp (Φ g a₀) p₀ hp₀A
        rw [mem_openBall_iff] at hz_ball₀
        rcases Set.mem_iUnion.mp p₀.1.2 with ⟨g', b, hzb⟩
        have hz_eq : p₀.1 = Φ g' b := Subtype.ext hzb.symm
        have hS_le : S ≤ (max g g' : ℕ) :=
          (Nat.le_ceil S).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_left g g'))
        have hgg' : g = g' := hclose_same hS_le (by simpa [hz_eq, Subtype.dist_eq] using hz_ball₀)
        subst hgg'
        have hsub_ball :
            Finset.univ.filter (fun a : OstrovskiiVert g ↦ 0 < η a p₀.1) ⊆
              Finset.univ.filter (fun a : OstrovskiiVert g ↦ ostrovskiiDist g b a ≤ rS) := by
          intro a ha
          have hpos : 0 < η a p₀.1 := (Finset.mem_filter.mp ha).2
          have hcard_pos : 0 < ((A (Φ g a)).filter (fun p ↦ p.1 = p₀.1)).card := by
            by_contra h0
            have heq0 : ((A (Φ g a)).filter (fun p ↦ p.1 = p₀.1)).card = 0 := by omega
            simp [η, heq0] at hpos
          obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
          rcases Finset.mem_filter.mp hp with ⟨hpA, hp_eq⟩
          have hz_ball : p₀.1 ∈ openBall S (Φ g a) := hp_eq ▸ hA_supp (Φ g a) p hpA
          rw [mem_openBall_iff, hz_eq] at hz_ball
          have hdist_lt : dist (φ g a) (φ g b) < S := hz_ball
          have hlow := hφ_dist_lower g a b
          have hdiv : (ostrovskiiDist g a b : ℝ) ≤ S / c :=
            le_of_lt ((lt_div_iff₀ hc).mpr (by linarith))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
          rw [ostrovskiiDist_comm g b a]
          exact Nat.le_floor hdiv
        calc (Finset.univ.filter (fun a : OstrovskiiVert g ↦ 0 < η a p₀.1)).card
            ≤ (Finset.univ.filter
                (fun a : OstrovskiiVert g ↦ ostrovskiiDist g b a ≤ rS)).card :=
              Finset.card_le_card hsub_ball
          _ ≤ 6 ^ rS := card_ostrovskiiDist_le g rS hg_rS b
          _ ≤ 2 * (g + 3) := hg_6rS
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    have hexp : ∀ T : Finset (OstrovskiiVert g), T.card ≤ 2 * (g + 3) →
        T.card ≤ (Finset.univ.filter
          (fun p : OstrovskiiVert g × OstrovskiiVert g ↦
            p.1 ∈ T ∧ p.2 ∉ T ∧ adj p.1 p.2)).card :=
      Group.edgeBoundary_ge_card_of_noShortSimpleCycle adj
        (fun _ _ ↦ Group.coverAdj_symm Zg) (Group.coverAdj_irrefl Zg)
        (Group.coverAdj_minDeg Zg) (Group.cover_hasNoShortSimpleCycle Zg)
    have hcoarea_z : ∀ z ∈ Zfin,
        2 * (∑ a : OstrovskiiVert g, η a z) ≤
          ∑ a : OstrovskiiVert g, ∑ b : OstrovskiiVert g,
            if adj a b then |η a z - η b z| else 0 := by
      intro z _
      exact Group.discrete_coarea_of_smallSubsetExpansion adj
        (fun _ _ ↦ Group.coverAdj_symm Zg) hexp
        (fun a ↦ η a z) (fun a ↦ hη_nonneg a z) (hη_supp_card z)
    have hsum_coarea :
        2 * (Fintype.card (OstrovskiiVert g) : ℝ) ≤
          ∑ a : OstrovskiiVert g, ∑ b : OstrovskiiVert g,
            if adj a b then ∑ z ∈ Zfin, |η a z - η b z| else 0 := by
      calc 2 * (Fintype.card (OstrovskiiVert g) : ℝ)
          = 2 * ∑ a : OstrovskiiVert g, (1 : ℝ) := by simp
        _ = 2 * ∑ a : OstrovskiiVert g, ∑ z ∈ Zfin, η a z := by
            congr 1
            exact Finset.sum_congr rfl fun a _ ↦ (hη_sum_one a).symm
        _ = ∑ z ∈ Zfin, 2 * (∑ a : OstrovskiiVert g, η a z) := by
            rw [Finset.sum_comm, Finset.mul_sum]
        _ ≤ ∑ z ∈ Zfin, ∑ a : OstrovskiiVert g, ∑ b : OstrovskiiVert g,
              if adj a b then |η a z - η b z| else 0 :=
            Finset.sum_le_sum hcoarea_z
        _ = ∑ a : OstrovskiiVert g, ∑ b : OstrovskiiVert g, ∑ z ∈ Zfin,
              if adj a b then |η a z - η b z| else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a : OstrovskiiVert g, ∑ b : OstrovskiiVert g,
              if adj a b then ∑ z ∈ Zfin, |η a z - η b z| else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            by_cases h : adj a b <;> simp [h]
    have hedge_var : ∀ a b : OstrovskiiVert g, adj a b →
        (∑ z ∈ Zfin, |η a z - η b z|) ≤ 1 / 3 := by
      intro a b hadj
      have hd1 : ostrovskiiDist g a b = 1 := ostrovskiiDist_of_coverAdj g hadj
      have hdist_le : dist (Φ g a) (Φ g b) ≤ R := by
        calc dist (Φ g a) (Φ g b)
            = dist (φ g a) (φ g b) := rfl
          _ ≤ R * (ostrovskiiDist g a b : ℝ) := hφ_dist_upper g a b
          _ = R := by rw [hd1, Nat.cast_one, mul_one]
      obtain ⟨hinter, hlt⟩ := hA_var (Φ g a) (Φ g b) hdist_le
      have hfib := l1_fiber_variation_le_two_mul_symmDiff_div_inter
        (A (Φ g a)) (A (Φ g b)) Zfin (hsub_Zfin a) (hsub_Zfin b) hinter
      linarith
    have hupper :
        (∑ a : OstrovskiiVert g, ∑ b : OstrovskiiVert g,
          if adj a b then ∑ z ∈ Zfin, |η a z - η b z| else 0) ≤
        (5 / 3 : ℝ) * (Fintype.card (OstrovskiiVert g) : ℝ) := by
      calc ∑ a : OstrovskiiVert g, ∑ b : OstrovskiiVert g,
            (if adj a b then ∑ z ∈ Zfin, |η a z - η b z| else 0)
          ≤ ∑ a : OstrovskiiVert g, ∑ b : OstrovskiiVert g,
              (if adj a b then (1 / 3 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
            by_cases h : adj a b
            · simp only [h, ↓reduceIte]; exact hedge_var a b h
            · simp [h]
        _ = ∑ a : OstrovskiiVert g,
              ((Finset.univ.filter (fun b ↦ adj a b)).card : ℝ) * (1 / 3 : ℝ) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ _a : OstrovskiiVert g, (5 : ℝ) * (1 / 3 : ℝ) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Group.coverAdj_maxDeg Zg a)) (by norm_num)
        _ = (5 / 3 : ℝ) * (Fintype.card (OstrovskiiVert g) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have hVpos : (0 : ℝ) < (Fintype.card (OstrovskiiVert g) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (Group.coverVert_nonempty Zg))
    linarith

/-- **Ostrovskii's Theorem for Cycle-Switching Hamming Cube Embeddings** (Section 7, p. 13):
if a metric space $Y$ admits, for some $n \ge 2$ and for every $m \in \mathbb{N}$, a map
$f_m : (\mathbb{Z}/2\mathbb{Z})^m \to Y$ satisfying
$2 d(x, y) \le d_Y(f_m(x), f_m(y)) \le n d(x, y)$, then $Y$ contains a subset $W \subseteq Y$
of bounded geometry without Yu's property $\mathrm{A}$. -/
theorem exists_boundedGeometry_not_hasPropertyA_of_hammingCube_embeddings
    {Y : Type*} [PseudoMetricSpace Y] [DecidableEq Y]
    {n : ℕ} (hn : 2 ≤ n)
    (f : ∀ m : ℕ, HammingCube m → Y)
    (hf_lower : ∀ (m : ℕ) (x y : HammingCube m),
      2 * dist x y ≤ dist (f m x) (f m y))
    (hf_upper : ∀ (m : ℕ) (x y : HammingCube m),
      dist (f m x) (f m y) ≤ (n : ℝ) * dist x y) :
    ∃ W : Set Y, HasBoundedGeometry W ∧ ¬ HasPropertyA W :=
  exists_boundedGeometry_not_hasPropertyA_of_hammingCube_embeddings_of_pos
    (c := 2) (R := (n : ℝ)) (by norm_num) (by exact_mod_cast hn) f hf_lower hf_upper

/-- **Ostrovskii's Theorem for Nowak's Space**
$X = \bigsqcup_{m \in \mathbb{N}} (\mathbb{Z}/2\mathbb{Z})^m$ (Section 7, p. 13): Nowak's coarse
disjoint union of finite Hamming cubes contains a subset of bounded geometry without Yu's
property $\mathrm{A}$. -/
theorem exists_boundedGeometry_not_hasPropertyA_nowakSpace
    (D : CoarseDisjointUnionData ℕ HammingCube)
    [PseudoMetricSpace (CoarseDisjointUnion D)]
    [DecidableEq (CoarseDisjointUnion D)]
    (hdist : ∀ (m : ℕ) (x y : HammingCube m),
      dist (CoarseDisjointUnion.mk D m x) (CoarseDisjointUnion.mk D m y) = dist x y) :
    ∃ W : Set (CoarseDisjointUnion D), HasBoundedGeometry W ∧ ¬ HasPropertyA W := by
  refine exists_boundedGeometry_not_hasPropertyA_of_hammingCube_embeddings_of_pos
    (c := 1) (R := 1) (by norm_num) le_rfl (fun m x ↦ CoarseDisjointUnion.mk D m x) ?_ ?_
  · intro m x y
    rw [hdist, one_mul]
  · intro m x y
    rw [hdist, one_mul]

end OstrovskiiSubspaceTheorem

end Papers.arxiv_2511_15855
