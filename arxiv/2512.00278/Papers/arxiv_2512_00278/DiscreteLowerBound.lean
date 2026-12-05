module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oluyinka Lindblad, Ezra Guerrero, "Simple
   Eigenvalues and Non-vanishing Eigenvectors of the Anderson Model", arXiv:2512.00278 (v1),
   https://arxiv.org/abs/2512.00278v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2512_00278.Defs

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Papers.arxiv_2512_00278.Symmetry
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Positive Probability of Bad Potentials in the Bernoulli Anderson Model

This module formalizes the discrete Bernoulli lower bound on the finite $d$-dimensional periodic
torus $(\mathbb{Z}/L_1\mathbb{Z}) \times \cdots \times (\mathbb{Z}/L_d\mathbb{Z})$ with
$L_1, \dots, L_d > 2$. Every coordinate shift $S_i : x \mapsto x + e_i$ defines an orthogonal
permutation symmetry of the discrete Laplacian $\Delta$ satisfying $S_i^2 \neq I$. Consequently, any
onsite potential $v$ invariant under at least one coordinate shift $S_i$ is a bad potential.
Evaluating the product Bernoulli($p$) measure of intersections of shift-invariant events by
projection onto complementary coordinate slices and applying the inclusion-exclusion principle
yields an explicit strictly positive lower bound for $\mathbb{P}(V \text{ is bad})$ under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_00278.torusShiftPerm`: coordinate shift permutation $x \mapsto x + e_i$ on
  `TorusVertex L`.
- `Papers.arxiv_2512_00278.torusShiftPerm_permMatrix_mem_orthogonalGroup`,
  `Papers.arxiv_2512_00278.torusShiftPerm_permMatrix_commute_lapMatrix`,
  `Papers.arxiv_2512_00278.torusShiftPerm_permMatrix_sq_ne_one`: orthogonality, commutation with
  `(torusGraph L).lapMatrix ℝ`, and non-involution of the shift permutation matrix when $L_i > 2$.
- `Papers.arxiv_2512_00278.torusShiftInvariantEvent`,
  `Papers.arxiv_2512_00278.isBadPotential_of_mem_torusShiftInvariantEvent`: shift-invariant
  potential events and badness of shift-invariant potentials.
- `Papers.arxiv_2512_00278.bernoulli_torusShiftInvariantEvent_inter_real`,
  `Papers.arxiv_2512_00278.bernoulli_torusShiftInvariantEvent_iUnion_real`,
  `Papers.arxiv_2512_00278.torusGraph_shiftLowerBound_pos`,
  `Papers.arxiv_2512_00278.torusGraph_isBadPotential_prob_lower_bound`: product-Bernoulli
  probabilities of shift-invariant intersections and union, positivity, and the main lower bound.

## Source correspondence

- `Paper.tex` (`arXiv:2512.00278v1`):
  - Section 1 and Section 4 (`\label{section_discrete}`,
    lines 479–503): `torusShiftPerm`, `torusShiftInvariantEvent`,
    `isBadPotential_of_mem_torusShiftInvariantEvent`,
    `bernoulli_torusShiftInvariantEvent_inter_real`,
    `torusGraph_isBadPotential_prob_lower_bound`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set SimpleGraph
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2512_00278

/-! ### Coordinate Shift Symmetries on the Discrete Torus -/

/-- The coordinate shift permutation $S_i$ on `TorusVertex L` mapping $x \mapsto x + e_i$, where
$e_i = \mathrm{Pi.single}\; i\; 1$. -/
@[expose] def torusShiftPerm {d : ℕ} (L : Fin d → ℕ) (i : Fin d) :
    Equiv.Perm (TorusVertex L) where
  toFun x := x + Pi.single i 1
  invFun x := x - Pi.single i 1
  left_inv x := add_sub_cancel_right x (Pi.single i 1)
  right_inv x := sub_add_cancel x (Pi.single i 1)

@[simp]
theorem torusShiftPerm_apply {d : ℕ} (L : Fin d → ℕ) (i : Fin d) (x : TorusVertex L) :
    torusShiftPerm L i x = x + Pi.single i 1 :=
  rfl

@[simp]
theorem torusShiftPerm_symm_apply {d : ℕ} (L : Fin d → ℕ) (i : Fin d) (x : TorusVertex L) :
    (torusShiftPerm L i).symm x = x - Pi.single i 1 :=
  rfl

private def torusShiftIso {d : ℕ} (L : Fin d → ℕ) (i : Fin d) :
    torusGraph L ≃g torusGraph L where
  toEquiv := torusShiftPerm L i
  map_rel_iff' {x y} := by
    simp only [torusShiftPerm_apply, torusGraph_adj_iff, ne_eq, add_left_inj]
    refine and_congr_right fun _ ↦ exists_congr fun j ↦ ?_
    constructor
    · rintro (h | h)
      · left
        have h' : y + Pi.single i 1 = (x + Pi.single j 1) + Pi.single i 1 := by
          simpa [add_right_comm] using h
        exact add_right_cancel h'
      · right
        have h' : y + Pi.single i 1 = (x - Pi.single j 1) + Pi.single i 1 := by
          simpa [sub_add_eq_add_sub] using h
        exact add_right_cancel h'
    · rintro (rfl | rfl)
      · left; ac_rfl
      · right; exact sub_add_eq_add_sub x (Pi.single j 1) (Pi.single i 1)

private lemma permMatrix_mul_apply {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (M : Matrix V V ℝ) (x y : V) :
    (σ.permMatrix ℝ * M) x y = M (σ x) y := by
  simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma mul_permMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (σ : Equiv.Perm V) (x y : V) :
    (M * σ.permMatrix ℝ) x y = M x (σ.symm y) := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single (σ.symm y) ?_ ?_).trans ?_
  · intro z _ hz
    have hne : σ z ≠ y := fun h ↦ hz (σ.injective (h.trans (σ.apply_symm_apply y).symm))
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
  · intro hmem
    exact absurd (Finset.mem_univ (σ.symm y)) hmem
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma iso_permMatrix_commute_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : G ≃g G) :
    Equiv.Perm.permMatrix ℝ φ.toEquiv * G.lapMatrix ℝ =
      G.lapMatrix ℝ * Equiv.Perm.permMatrix ℝ φ.toEquiv := by
  ext x y
  rw [permMatrix_mul_apply, mul_permMatrix_apply]
  have hdeg : G.degree (φ x) = G.degree x := by
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun u _ ↦ φ.symm u) ?_ ?_ ?_
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu ⊢
      have hadj : G.Adj (φ x) (φ (φ.symm u)) := by simpa using hu
      exact φ.map_rel_iff.mp hadj
    · intro u₁ _ u₂ _ h
      exact φ.symm.injective h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine ⟨φ w, ?_, φ.symm_apply_apply w⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact φ.map_rel_iff.mpr hw
  have hidx : (φ x = y) ↔ (x = φ.symm y) := ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩
  have hadj : G.Adj (φ x) y ↔ G.Adj x (φ.symm y) := by
    calc G.Adj (φ x) y ↔ G.Adj (φ x) (φ (φ.symm y)) := by simp
      _ ↔ G.Adj x (φ.symm y) := φ.map_rel_iff
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, RelIso.coe_fn_toEquiv, hdeg, hidx, hadj]
  rfl

/-- The permutation matrix of the coordinate shift `torusShiftPerm L i` is orthogonal. -/
theorem torusShiftPerm_permMatrix_mem_orthogonalGroup {d : ℕ} (L : Fin d → ℕ) (i : Fin d)
    [Fintype (TorusVertex L)] [DecidableEq (TorusVertex L)] :
    (torusShiftPerm L i).permMatrix ℝ ∈ Matrix.orthogonalGroup (TorusVertex L) ℝ :=
  Matrix.permMatrix_mem_orthogonalGroup ℝ (torusShiftPerm L i)

/-- The permutation matrix of the coordinate shift `torusShiftPerm L i` commutes with the graph
Laplacian `(torusGraph L).lapMatrix ℝ`. -/
theorem torusShiftPerm_permMatrix_commute_lapMatrix {d : ℕ} (L : Fin d → ℕ) (i : Fin d)
    [Fintype (TorusVertex L)] [DecidableEq (TorusVertex L)]
    [DecidableRel (torusGraph L).Adj] :
    (torusShiftPerm L i).permMatrix ℝ * (torusGraph L).lapMatrix ℝ =
      (torusGraph L).lapMatrix ℝ * (torusShiftPerm L i).permMatrix ℝ :=
  iso_permMatrix_commute_lapMatrix (torusGraph L) (torusShiftIso L i)

/-- Whenever `2 < L i`, the coordinate shift `torusShiftPerm L i` has order greater than `2`, so
its permutation matrix satisfies `O ^ 2 ≠ 1`. -/
theorem torusShiftPerm_permMatrix_sq_ne_one {d : ℕ} {L : Fin d → ℕ} {i : Fin d}
    (hLi : 2 < L i) [Fintype (TorusVertex L)] [DecidableEq (TorusVertex L)] :
    ((torusShiftPerm L i).permMatrix ℝ) ^ 2 ≠ 1 := by
  intro hsq
  have hmul : ((torusShiftPerm L i) * (torusShiftPerm L i)).permMatrix ℝ = 1 := by
    rw [Matrix.permMatrix_mul, ← sq, hsq]
  have h0 := congrFun (congrArg (· *ᵥ Pi.single (0 : TorusVertex L) (1 : ℝ)) hmul) 0
  rw [Matrix.permMatrix_mulVec, Matrix.one_mulVec, Function.comp_apply, Equiv.Perm.mul_apply,
    Pi.single_eq_same] at h0
  have hfix0 : torusShiftPerm L i (torusShiftPerm L i 0) = 0 := by
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at h0
    exact zero_ne_one h0
  have hi := congrFun hfix0 i
  simp only [torusShiftPerm_apply, Pi.add_apply, Pi.zero_apply, zero_add,
    Pi.single_eq_same] at hi
  have hcast : ((2 : ℕ) : ZMod (L i)) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]
    exact hi
  have hdvd : L i ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (L i)).mp hcast
  have hle : L i ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

/-! ### Shift-Invariant Potential Events -/

/-- The event that an onsite potential `v : TorusVertex L → ℝ` is invariant under the `i`-th
coordinate shift $x \mapsto x + e_i$. -/
def torusShiftInvariantEvent {d : ℕ} (L : Fin d → ℕ) (i : Fin d) :
    Set (TorusVertex L → ℝ) :=
  {v | ∀ x : TorusVertex L, v (x + Pi.single i 1) = v x}

theorem torusShiftInvariantEvent_def {d : ℕ} (L : Fin d → ℕ) (i : Fin d) :
    torusShiftInvariantEvent L i = {v | ∀ x : TorusVertex L, v (x + Pi.single i 1) = v x} := by
  rw [torusShiftInvariantEvent]

@[simp]
theorem mem_torusShiftInvariantEvent_iff {d : ℕ} (L : Fin d → ℕ) (i : Fin d)
    (v : TorusVertex L → ℝ) :
    v ∈ torusShiftInvariantEvent L i ↔ ∀ x : TorusVertex L, v (x + Pi.single i 1) = v x :=
  Iff.rfl

/-- Any potential invariant under a coordinate shift `torusShiftPerm L i` with `2 < L i` is a
bad potential on `torusGraph L`. -/
theorem isBadPotential_of_mem_torusShiftInvariantEvent {d : ℕ} {L : Fin d → ℕ} {i : Fin d}
    (hLi : 2 < L i) [Fintype (TorusVertex L)] [DecidableRel (torusGraph L).Adj]
    {v : TorusVertex L → ℝ} (hv : v ∈ torusShiftInvariantEvent L i) :
    IsBadPotential (torusGraph L) v := by
  rw [isBadPotential_def]
  have hcommV : (torusShiftPerm L i).permMatrix ℝ * Matrix.diagonal v =
      Matrix.diagonal v * (torusShiftPerm L i).permMatrix ℝ := by
    ext x y
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, torusShiftPerm_apply]
    by_cases hxy : x + Pi.single i 1 = y
    · simp [hxy, ← hv x]
    · simp [hxy]
  have hvHerm : (Matrix.diagonal v).IsHermitian := by
    ext x y
    by_cases h : x = y <;> simp [h, Ne.symm]
  exact isBadPair_of_commute_sq_ne_one
    (SimpleGraph.isHermitian_lapMatrix (R := ℝ) (torusGraph L))
    hvHerm
    (torusShiftPerm_permMatrix_mem_orthogonalGroup L i)
    (torusShiftPerm_permMatrix_commute_lapMatrix L i)
    hcommV
    (torusShiftPerm_permMatrix_sq_ne_one hLi)

/-! ### Discrete Hypercube Pushforward and Intersection Probabilities -/

private def embedSign {V : Type*} (b : V → Bool) : V → ℝ :=
  fun x ↦ if b x then 1 else -1

private lemma embedSign_injective {V : Type*} : Function.Injective (embedSign (V := V)) := by
  intro b₁ b₂ h
  ext x
  have hx := congrFun h x
  simp only [embedSign] at hx
  cases hb₁ : b₁ x <;> cases hb₂ : b₂ x <;> simp only [hb₁, hb₂, Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte] at hx ⊢
  · norm_num at hx
  · norm_num at hx

private def bernoulliWeight {V : Type*} [Fintype V] (p : ℝ) (b : V → Bool) : ℝ :=
  ∏ x : V, if b x then p else 1 - p

private lemma bernoulliWeight_nonneg {V : Type*} [Fintype V] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : V → Bool) :
    0 ≤ bernoulliWeight p b := by
  refine Finset.prod_nonneg fun x _ ↦ ?_
  split_ifs <;> linarith

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ b ∈ s, μ b) E = ∑ b ∈ s, μ b E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma measure_pi_bernoulliMeasure_eq {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure.pi (fun _ : V ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0, hp1⟩) =
      ∑ b : V → Bool, ENNReal.ofReal (bernoulliWeight p b) • Measure.dirac (embedSign b) := by
  classical
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [measure_finset_sum_apply]
  let g : V → Bool → ℝ := fun x c ↦
    (if c then p else 1 - p) * (if (if c then (1 : ℝ) else -1) ∈ s x then 1 else 0)
  have hterm : ∀ b : V → Bool,
      (ENNReal.ofReal (bernoulliWeight p b) • Measure.dirac (embedSign b)) (Set.univ.pi s) =
        ∏ x : V, ENNReal.ofReal (g x (b x)) := by
    intro b
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    have hprod_w : ENNReal.ofReal (bernoulliWeight p b) =
        ∏ x : V, ENNReal.ofReal (if b x then p else 1 - p) :=
      ENNReal.ofReal_prod_of_nonneg fun x _ ↦ by split_ifs <;> linarith
    have hind : (Set.univ.pi s).indicator (1 : (V → ℝ) → ℝ≥0∞) (embedSign b) =
        ∏ x : V, ENNReal.ofReal (if embedSign b x ∈ s x then 1 else 0) := by
      by_cases hb : embedSign b ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hb, Pi.one_apply]
        symm
        refine Finset.prod_eq_one fun x _ ↦ ?_
        have hx : embedSign b x ∈ s x := hb x (Set.mem_univ x)
        simp [hx]
      · rw [Set.indicator_of_notMem hb]
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hb
        obtain ⟨x₀, hx₀⟩ := hb
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀])
    rw [hprod_w, hind, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by split_ifs <;> linarith)]
    rfl
  calc ∑ b : V → Bool,
        (ENNReal.ofReal (bernoulliWeight p b) • Measure.dirac (embedSign b)) (Set.univ.pi s)
      = ∑ b : V → Bool, ∏ x : V, ENNReal.ofReal (g x (b x)) :=
        Finset.sum_congr rfl fun b _ ↦ hterm b
    _ = ∏ x : V, ∑ c : Bool, ENNReal.ofReal (g x c) :=
        (Fintype.prod_sum fun x c ↦ ENNReal.ofReal (g x c)).symm
    _ = ∏ x : V, ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0, hp1⟩ (s x) := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        let q : unitInterval := ⟨p, hp0, hp1⟩
        have hp_coe : ((unitInterval.toNNReal q : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal p :=
          (ENNReal.ofReal_eq_coe_nnreal hp0).symm
        have hq_coe :
            ((unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0) : ℝ≥0∞) =
              ENNReal.ofReal (1 - p) :=
          (ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp1)).symm
        rw [Fintype.sum_bool, ProbabilityTheory.bernoulliMeasure_def, add_apply, smul_apply,
          smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply' _ (hs x), Measure.dirac_apply' _ (hs x), hp_coe, hq_coe]
        have h1 : ENNReal.ofReal (g x true) =
            ENNReal.ofReal p * (s x).indicator 1 (1 : ℝ) := by
          by_cases hmem : (1 : ℝ) ∈ s x
          · simp [g, hmem]
          · simp [g, hmem]
        have h2 : ENNReal.ofReal (g x false) =
            ENNReal.ofReal (1 - p) * (s x).indicator 1 (-1 : ℝ) := by
          by_cases hmem : (-1 : ℝ) ∈ s x
          · simp [g, hmem]
          · simp [g, hmem]
        rw [h1, h2]

private lemma measureReal_pi_bernoulliMeasure_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : Set (V → ℝ))
    [DecidablePred (fun b : V → Bool ↦ embedSign b ∈ E)] :
    (Measure.pi (fun _ : V ↦
        ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0, hp1⟩)).real E =
      ∑ b ∈ Finset.univ.filter (fun b : V → Bool ↦ embedSign b ∈ E), bernoulliWeight p b := by
  rw [Measure.real, measure_pi_bernoulliMeasure_eq hp0 hp1, measure_finset_sum_apply]
  have hsum : (∑ b : V → Bool,
      (ENNReal.ofReal (bernoulliWeight p b) • Measure.dirac (embedSign b)) E) =
      ENNReal.ofReal (∑ b : V → Bool, if embedSign b ∈ E then bernoulliWeight p b else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply]
      by_cases hb : embedSign b ∈ E
      · simp [hb]
      · simp [hb]
    · intro b _
      split_ifs
      · exact bernoulliWeight_nonneg hp0 hp1 b
      · exact le_rfl
  rw [hsum, ENNReal.toReal_ofReal, Finset.sum_filter]
  refine Finset.sum_nonneg fun b _ ↦ ?_
  split_ifs
  · exact bernoulliWeight_nonneg hp0 hp1 b
  · exact le_rfl

private abbrev SliceVertex {d : ℕ} (L : Fin d → ℕ) (J : Finset (Fin d)) : Type :=
  ∀ i : {i : Fin d // i ∉ J}, ZMod (L i.1)

private abbrev FiberVertex {d : ℕ} (L : Fin d → ℕ) (J : Finset (Fin d)) : Type :=
  ∀ j : {j : Fin d // j ∈ J}, ZMod (L j.1)

private def torusSplitEquiv {d : ℕ} (L : Fin d → ℕ) (J : Finset (Fin d)) :
    TorusVertex L ≃ SliceVertex L J × FiberVertex L J where
  toFun x := (fun i ↦ x i.1, fun j ↦ x j.1)
  invFun q i := if hi : i ∈ J then q.2 ⟨i, hi⟩ else q.1 ⟨i, hi⟩
  left_inv x := by
    ext i
    by_cases hi : i ∈ J <;> simp [hi]
  right_inv q := by
    ext ⟨i, hi⟩ <;> simp [hi]

private def liftSlice {d : ℕ} {L : Fin d → ℕ} (J : Finset (Fin d))
    (c : SliceVertex L J → Bool) : TorusVertex L → Bool :=
  fun x ↦ c (fun i ↦ x i.1)

private lemma liftSlice_injective {d : ℕ} {L : Fin d → ℕ} (J : Finset (Fin d)) :
    Function.Injective (liftSlice (L := L) J) := by
  intro c₁ c₂ h
  ext y
  let x : TorusVertex L := fun i ↦ if hi : i ∈ J then 0 else y ⟨i, hi⟩
  have hx : (fun i : {i : Fin d // i ∉ J} ↦ x i.1) = y := by
    ext ⟨i, hi⟩
    simp [x, hi]
  have hval := congrFun h x
  simpa [liftSlice, hx] using hval

private lemma liftSlice_mem_inter {d : ℕ} {L : Fin d → ℕ} (J : Finset (Fin d))
    (c : SliceVertex L J → Bool) :
    embedSign (liftSlice J c) ∈ ⋂ j ∈ J, torusShiftInvariantEvent L j := by
  simp only [Set.mem_iInter, mem_torusShiftInvariantEvent_iff]
  intro j hj x
  let y : TorusVertex L := x + Pi.single j 1
  change embedSign (liftSlice J c) y = embedSign (liftSlice J c) x
  have hproj : (fun i : {i : Fin d // i ∉ J} ↦ y i.1) =
      (fun i : {i : Fin d // i ∉ J} ↦ x i.1) := by
    ext ⟨i, hi⟩
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [y, hij]
  simp only [embedSign, liftSlice, hproj]
  rfl

private lemma eq_liftSlice_of_mem_inter {d : ℕ} {L : Fin d → ℕ} (hL : ∀ i, 2 < L i)
    (J : Finset (Fin d)) {b : TorusVertex L → Bool}
    (hb : embedSign b ∈ ⋂ j ∈ J, torusShiftInvariantEvent L j) :
    ∃ c : SliceVertex L J → Bool, liftSlice J c = b := by
  let : ∀ i, NeZero (L i) := fun i ↦ ⟨by have := hL i; omega⟩
  have hstep : ∀ j ∈ J, ∀ x : TorusVertex L, b (x + Pi.single j 1) = b x := by
    simp only [Set.mem_iInter, mem_torusShiftInvariantEvent_iff] at hb
    intro j hj x
    have hx := hb j hj x
    simp only [embedSign] at hx
    cases h1 : b (x + Pi.single j 1) <;> cases h2 : b x <;> simp only [h1, h2,
      Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    · norm_num at hx
    · norm_num at hx
  have hnat : ∀ j ∈ J, ∀ (m : ℕ) (x : TorusVertex L),
      b (x + Pi.single j (m : ZMod (L j))) = b x := by
    intro j hj m
    induction m with
    | zero =>
      intro x
      simp
    | succ m ih =>
      intro x
      have heq : x + Pi.single j ((m + 1 : ℕ) : ZMod (L j)) =
          (x + Pi.single j (m : ZMod (L j))) + Pi.single j 1 := by
        ext i
        by_cases hi : i = j
        · subst hi; simp [Nat.cast_add, add_assoc]
        · simp [hi]
      rw [heq, hstep j hj, ih]
  have hzmod : ∀ j ∈ J, ∀ (z : ZMod (L j)) (x : TorusVertex L),
      b (x + Pi.single j z) = b x := by
    intro j hj z x
    simpa [ZMod.natCast_zmod_val] using hnat j hj (ZMod.val z) x
  have hagree : ∀ x₁ x₂ : TorusVertex L,
      (fun i : {i : Fin d // i ∉ J} ↦ x₁ i.1) = (fun i : {i : Fin d // i ∉ J} ↦ x₂ i.1) →
        b x₁ = b x₂ := by
    intro x₁ x₂ hproj
    suffices ∀ m : ℕ, m ≤ d →
        b (fun i : Fin d ↦ if i.1 < m then x₂ i else x₁ i) = b x₁ by
      have hd := this d le_rfl
      have hx₂ : (fun i : Fin d ↦ if i.1 < d then x₂ i else x₁ i) = x₂ := by
        funext i
        exact ite_eq_left_iff.mpr fun h ↦ absurd i.2 h
      rw [hx₂] at hd
      exact hd.symm
    intro m hm
    induction m with
    | zero =>
      have hx₁ : (fun i : Fin d ↦ if i.1 < 0 then x₂ i else x₁ i) = x₁ := by
        funext i
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero _)
      rw [hx₁]
    | succ m ih =>
      have hm' : m < d := hm
      let idx : Fin d := ⟨m, hm'⟩
      let cur : TorusVertex L := fun i : Fin d ↦ if i.1 < m then x₂ i else x₁ i
      have hcur : b cur = b x₁ := ih (Nat.le_of_succ_le hm)
      by_cases hidx : idx ∈ J
      · have heq : (fun i : Fin d ↦ if i.1 < m + 1 then x₂ i else x₁ i) =
            cur + Pi.single idx (x₂ idx - x₁ idx) := by
          ext i
          by_cases hi : i = idx
          · subst hi; simp [cur, idx]
          · have hne : i.1 ≠ m := fun h ↦ hi (Fin.ext h)
            have hlt : i.1 < m + 1 ↔ i.1 < m := by omega
            simp [cur, idx, hi, hlt]
        rw [heq, hzmod idx hidx, hcur]
      · have hxidx : x₂ idx = x₁ idx :=
          (congrFun hproj ⟨idx, hidx⟩).symm
        have heq : (fun i : Fin d ↦ if i.1 < m + 1 then x₂ i else x₁ i) = cur := by
          ext i
          by_cases hi : i = idx
          · subst hi; simp [cur, idx, hxidx]
          · have hne : i.1 ≠ m := fun h ↦ hi (Fin.ext h)
            have hlt : i.1 < m + 1 ↔ i.1 < m := by omega
            simp [cur, hlt]
        rw [heq, hcur]
  refine ⟨fun y ↦ b (fun i ↦ if hi : i ∈ J then 0 else y ⟨i, hi⟩), ?_⟩
  ext x
  refine hagree _ x ?_
  ext ⟨i, hi⟩
  simp [hi]

private lemma bernoulli_torusShiftInvariantEvent_inter_real_pi {d : ℕ} {L : Fin d → ℕ}
    [∀ i, NeZero (L i)] (hL : ∀ i, 2 < L i) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (J : Finset (Fin d)) :
    (Measure.pi (fun _ : TorusVertex L ↦
        ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0, hp1⟩)).real
        (⋂ j ∈ J, torusShiftInvariantEvent L j) =
      (p ^ (∏ j ∈ J, L j) + (1 - p) ^ (∏ j ∈ J, L j)) ^ (∏ j ∈ Finset.univ \ J, L j) := by
  classical
  rw [measureReal_pi_bernoulliMeasure_eq_sum hp0 hp1]
  have hfilter : Finset.univ.filter
      (fun b : TorusVertex L → Bool ↦ embedSign b ∈ ⋂ j ∈ J, torusShiftInvariantEvent L j) =
      Finset.univ.image (liftSlice (L := L) J) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hb ↦ eq_liftSlice_of_mem_inter hL J hb,
      fun ⟨c, hc⟩ ↦ hc ▸ liftSlice_mem_inter J c⟩
  rw [hfilter, Finset.sum_image (liftSlice_injective J).injOn]
  have hterm : ∀ c : SliceVertex L J → Bool,
      bernoulliWeight p (liftSlice J c) =
        ∏ y : SliceVertex L J, (if c y then p else 1 - p) ^ (Fintype.card (FiberVertex L J)) := by
    intro c
    rw [bernoulliWeight]
    have hprod_eq : (∏ x : TorusVertex L, if liftSlice J c x then p else 1 - p) =
        ∏ q : SliceVertex L J × FiberVertex L J, if c q.1 then p else 1 - p :=
      Equiv.prod_comp (torusSplitEquiv L J)
        (fun q ↦ if c q.1 then p else 1 - p)
    rw [hprod_eq, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    dsimp only
    rw [Finset.prod_const (b := if c y then p else 1 - p), Finset.card_univ]
  have hsum : (∑ c : SliceVertex L J → Bool, bernoulliWeight p (liftSlice J c)) =
      (p ^ (Fintype.card (FiberVertex L J)) + (1 - p) ^ (Fintype.card (FiberVertex L J))) ^
        (Fintype.card (SliceVertex L J)) := by
    calc ∑ c : SliceVertex L J → Bool, bernoulliWeight p (liftSlice J c)
        = ∑ c : SliceVertex L J → Bool,
            ∏ y : SliceVertex L J,
              (if c y then p else 1 - p) ^ (Fintype.card (FiberVertex L J)) :=
          Finset.sum_congr rfl fun c _ ↦ hterm c
      _ = ∏ y : SliceVertex L J, ∑ b₀ : Bool,
            (if b₀ then p else 1 - p) ^ (Fintype.card (FiberVertex L J)) :=
          (Fintype.prod_sum fun (_ : SliceVertex L J) (b₀ : Bool) ↦
            (if b₀ then p else 1 - p) ^ (Fintype.card (FiberVertex L J))).symm
      _ = (p ^ (Fintype.card (FiberVertex L J)) +
            (1 - p) ^ (Fintype.card (FiberVertex L J))) ^ (Fintype.card (SliceVertex L J)) := by
          simp
  have hcard_fiber : Fintype.card (FiberVertex L J) = ∏ j ∈ J, L j := by
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    exact Finset.prod_coe_sort J L
  have hcard_slice : Fintype.card (SliceVertex L J) = ∏ j ∈ Finset.univ \ J, L j := by
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    refine (Finset.prod_subtype (Finset.univ \ J) ?_ L).symm
    intro i
    simp
  rw [hsum, hcard_fiber, hcard_slice]

/-- Under the product Bernoulli($p$) measure on `TorusVertex L`, the intersection of coordinate
shift-invariant events over `J : Finset (Fin d)` has probability
$\bigl(p^{\prod_{j \in J} L_j} + (1 - p)^{\prod_{j \in J} L_j}\bigr)^{\prod_{j \notin J} L_j}$. -/
theorem bernoulli_torusShiftInvariantEvent_inter_real {d : ℕ} {L : Fin d → ℕ}
    (hL : ∀ i, 2 < L i) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (J : Finset (Fin d)) :
    let _ : ∀ i, NeZero (L i) := fun i ↦ ⟨by have := hL i; omega⟩
    (Measure.pi (fun _ : TorusVertex L ↦
        ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0, hp1⟩)).real
        (⋂ j ∈ J, torusShiftInvariantEvent L j) =
      (p ^ (∏ j ∈ J, L j) + (1 - p) ^ (∏ j ∈ J, L j)) ^ (∏ j ∈ Finset.univ \ J, L j) := by
  let _ : ∀ i, NeZero (L i) := fun i ↦ ⟨by have := hL i; omega⟩
  exact bernoulli_torusShiftInvariantEvent_inter_real_pi hL hp0 hp1 J

/-! ### Inclusion-Exclusion and Main Lower Bound -/

/-- Exact inclusion-exclusion expansion of the probability that a Bernoulli($p$) potential on
`torusGraph L` is invariant under at least one coordinate shift. -/
theorem bernoulli_torusShiftInvariantEvent_iUnion_real {d : ℕ} {L : Fin d → ℕ}
    (hL : ∀ i, 2 < L i) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let _ : ∀ i, NeZero (L i) := fun i ↦ ⟨by have := hL i; omega⟩
    (Measure.pi (fun _ : TorusVertex L ↦
        ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0, hp1⟩)).real
        (⋃ i : Fin d, torusShiftInvariantEvent L i) =
      ∑ k ∈ Finset.Icc 1 d, (-1 : ℝ) ^ (k - 1) *
        ∑ J ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
          (p ^ (∏ j ∈ J, L j) + (1 - p) ^ (∏ j ∈ J, L j)) ^ (∏ j ∈ Finset.univ \ J, L j) := by
  let _ : ∀ i, NeZero (L i) := fun i ↦ ⟨by have := hL i; omega⟩
  dsimp only
  classical
  let S : Fin d → Finset (TorusVertex L → Bool) := fun i ↦
    Finset.univ.filter fun b ↦ embedSign b ∈ torusShiftInvariantEvent L i
  have hunion : (Measure.pi (fun _ : TorusVertex L ↦
        ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0, hp1⟩)).real
      (⋃ i : Fin d, torusShiftInvariantEvent L i) =
      ∑ b ∈ (Finset.univ : Finset (Fin d)).biUnion S, bernoulliWeight p b := by
    rw [measureReal_pi_bernoulliMeasure_eq_sum hp0 hp1]
    congr 1
    ext b
    simp [S]
  have hinter : ∀ (J : Finset (Fin d)) (hJ : J.Nonempty),
      (∑ b ∈ J.inf' hJ S, bernoulliWeight p b) =
        (p ^ (∏ j ∈ J, L j) + (1 - p) ^ (∏ j ∈ J, L j)) ^ (∏ j ∈ Finset.univ \ J, L j) := by
    intro J hJ
    rw [← bernoulli_torusShiftInvariantEvent_inter_real hL hp0 hp1 J,
      measureReal_pi_bernoulliMeasure_eq_sum hp0 hp1]
    congr 1
    ext b
    simp [S, Finset.mem_inf' hJ]
  rw [hunion, Finset.inclusion_exclusion_sum_biUnion (Finset.univ : Finset (Fin d)) S
    (bernoulliWeight p)]
  let F := (Finset.univ : Finset (Fin d)).powerset.filter (·.Nonempty)
  have hsub_sum : (∑ t : F,
      (-1 : ℝ) ^ (t.1.card + 1) • ∑ b ∈ t.1.inf' (Finset.mem_filter.mp t.2).2 S,
        bernoulliWeight p b) =
      ∑ J ∈ F, if hJ : J.Nonempty then
        (-1 : ℝ) ^ (J.card + 1) • ∑ b ∈ J.inf' hJ S, bernoulliWeight p b else 0 := by
    rw [← Finset.sum_coe_sort F (fun J ↦ if hJ : J.Nonempty then
      (-1 : ℝ) ^ (J.card + 1) • ∑ b ∈ J.inf' hJ S, bernoulliWeight p b else 0)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht : t.1.Nonempty := (Finset.mem_filter.mp t.2).2
    split_ifs
    rfl
  have hfib : (∑ J ∈ F, if hJ : J.Nonempty then
        (-1 : ℝ) ^ (J.card + 1) • ∑ b ∈ J.inf' hJ S, bernoulliWeight p b else 0) =
      ∑ k ∈ Finset.Icc 1 d, ∑ J ∈ F.filter (fun J ↦ J.card = k),
        if hJ : J.Nonempty then
          (-1 : ℝ) ^ (J.card + 1) • ∑ b ∈ J.inf' hJ S, bernoulliWeight p b else 0 := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro J hJ
    simp only [F, Finset.mem_filter, Finset.mem_powerset] at hJ
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr hJ.2.card_pos.ne',
      le_trans (Finset.card_le_card hJ.1) (by simp)⟩
  calc ∑ t : F, (-1 : ℤ) ^ (t.1.card + 1) • ∑ a ∈ t.1.inf' (Finset.mem_filter.mp t.2).2 S,
        bernoulliWeight p a
      = ∑ t : F, (-1 : ℝ) ^ (t.1.card + 1) • ∑ b ∈ t.1.inf' (Finset.mem_filter.mp t.2).2 S,
          bernoulliWeight p b := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp [zsmul_eq_mul]
    _ = ∑ k ∈ Finset.Icc 1 d, ∑ J ∈ F.filter (fun J ↦ J.card = k),
          if hJ : J.Nonempty then
            (-1 : ℝ) ^ (J.card + 1) • ∑ b ∈ J.inf' hJ S, bernoulliWeight p b else 0 :=
        hsub_sum.trans hfib
    _ = ∑ k ∈ Finset.Icc 1 d, (-1 : ℝ) ^ (k - 1) *
          ∑ J ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
            (p ^ (∏ j ∈ J, L j) + (1 - p) ^ (∏ j ∈ J, L j)) ^
              (∏ j ∈ Finset.univ \ J, L j) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpowset : F.filter (fun J ↦ J.card = k) =
            (Finset.univ : Finset (Fin d)).powersetCard k := by
          rw [Finset.powersetCard_eq_filter]
          ext J
          simp only [F, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, Finset.card_pos.mp (by omega)⟩, h.2⟩⟩
        rw [hpowset, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hJ_card : J.card = k := (Finset.mem_powersetCard.mp hJ).2
        have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
        split_ifs
        rw [smul_eq_mul, hinter J hJ_ne]
        congr 1
        have hexp : J.card + 1 = (k - 1) + 2 := by omega
        rw [hexp, pow_add]
        norm_num

/-- Positivity of the inclusion-exclusion lower bound for `1 ≤ d`, `0 ≤ p ≤ 1`, and `2 < L i`. -/
theorem torusGraph_shiftLowerBound_pos {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℕ}
    (hL : ∀ i, 2 < L i) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < ∑ k ∈ Finset.Icc 1 d, (-1 : ℝ) ^ (k - 1) *
      ∑ J ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        (p ^ (∏ j ∈ J, L j) + (1 - p) ^ (∏ j ∈ J, L j)) ^ (∏ j ∈ Finset.univ \ J, L j) := by
  let : ∀ i, NeZero (L i) := fun i ↦ ⟨by have := hL i; omega⟩
  rw [← bernoulli_torusShiftInvariantEvent_iUnion_real hL hp0 hp1]
  let i₀ : Fin d := ⟨0, hd⟩
  have hsub : torusShiftInvariantEvent L i₀ ⊆ ⋃ i : Fin d, torusShiftInvariantEvent L i :=
    Set.subset_iUnion (fun i : Fin d ↦ torusShiftInvariantEvent L i) i₀
  have hbase : 0 < (Measure.pi (fun _ : TorusVertex L ↦
        ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0, hp1⟩)).real
      (torusShiftInvariantEvent L i₀) := by
    have heq : torusShiftInvariantEvent L i₀ =
        ⋂ j ∈ ({i₀} : Finset (Fin d)), torusShiftInvariantEvent L j := by simp
    rw [heq, bernoulli_torusShiftInvariantEvent_inter_real hL hp0 hp1 {i₀}]
    refine pow_pos ?_ _
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · have hLi₀ : L i₀ ≠ 0 := by have := hL i₀; omega
      rw [Finset.prod_singleton, zero_pow hLi₀]
      norm_num
    · exact add_pos_of_pos_of_nonneg (pow_pos hp_pos _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  exact lt_of_lt_of_le hbase (measureReal_mono hsub)

/-- On the $d$-dimensional periodic torus `torusGraph L` with `1 ≤ d` and `∀ i, 2 < L i`, under
independent Bernoulli($p$) onsite potentials on `{1, -1}` (`0 ≤ p ≤ 1`), the probability that the
potential is bad is bounded below by the strictly positive inclusion-exclusion sum over coordinate
shift symmetries. -/
theorem torusGraph_isBadPotential_prob_lower_bound {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℕ}
    (hL : ∀ i, 2 < L i) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let _ : ∀ i, NeZero (L i) := fun i ↦ ⟨by have := hL i; omega⟩
    let bound := ∑ k ∈ Finset.Icc 1 d, (-1 : ℝ) ^ (k - 1) *
      ∑ J ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        (p ^ (∏ j ∈ J, L j) + (1 - p) ^ (∏ j ∈ J, L j)) ^ (∏ j ∈ Finset.univ \ J, L j)
    0 < bound ∧
      bound ≤ (Measure.pi (fun _ : TorusVertex L ↦
          ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0, hp1⟩)).real
        {v : TorusVertex L → ℝ | IsBadPotential (torusGraph L) v} := by
  let _ : ∀ i, NeZero (L i) := fun i ↦ ⟨by have := hL i; omega⟩
  dsimp only
  refine ⟨torusGraph_shiftLowerBound_pos hd hL hp0 hp1, ?_⟩
  rw [← bernoulli_torusShiftInvariantEvent_iUnion_real hL hp0 hp1]
  refine measureReal_mono fun v hv ↦ ?_
  rw [Set.mem_iUnion] at hv
  obtain ⟨i, hi⟩ := hv
  exact isBadPotential_of_mem_torusShiftInvariantEvent (hL i) hi

end Papers.arxiv_2512_00278
